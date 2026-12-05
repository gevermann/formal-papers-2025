module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Egor Shulgin, Sultan AlRashed (Alrashed),
   Francesco Orabona, and Peter Richtárik, "Beyond the Ideal: Analyzing the Inexact Muon Update",
   arXiv:2510.19933 (v1), https://arxiv.org/abs/2510.19933.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Papers.arxiv_2510_19933.Defs
public import Papers.arxiv_2510_19933.SpectralLMO

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Non-Euclidean $(L^0, L^1)$-Smoothness and Heterogeneous Layer-Wise Analysis

Extensions of the deterministic inexact Linear Minimization Oracle (LMO) convergence theory beyond
uniform single-space Lipschitz gradient smoothness under standard Lean axioms:

1. **Non-Euclidean $(L^0, L^1)$-smoothness**: trajectory-wise local $(L^0, L^1)$-smoothness with
   respect to a dual-norm pair $(p, q)$, descent-maximizing adaptive step sizes, strict
   monotonicity of $\phi(t) = t^2 / (L^0 + L^1 t)$ on $[0, \infty)$, per-step and telescoped
   progress bounds, and the $\mathcal{O}(\Delta^0 (1 + \delta)^2 / (1 - \delta)^2 \cdot
   (L^0 / \varepsilon^2 + L^1 / \varepsilon))$ iteration complexity with $L^1 = 0$ and $\delta = 0$
   specializations.
2. **Heterogeneous layer-wise analysis**: multi-block parameter spaces $\prod_{i \in \iota} E_i$
   with layer-specific inner products, dual-norm pairs $(p_i, q_i)$, smoothness constants $L_i$,
   and LMO tolerances $\delta_{k,i}$, establishing the general convergence bound, adaptive
   step-size policy, worst-layer bottleneck complexity, and a concrete matrix-plus-vector witness.

## Main declarations

* `Papers.«arxiv-2510.19933».IsLocalL0L1SmoothStep`,
  `Papers.«arxiv-2510.19933».IsGradientLipschitz.isLocalL0L1SmoothStep`,
  `Papers.«arxiv-2510.19933».l0l1AdaptiveStep`, `Papers.«arxiv-2510.19933».l0l1Progress`,
  `Papers.«arxiv-2510.19933».l0l1Progress_strictMonoOn`,
  `Papers.«arxiv-2510.19933».l0l1_inexactStep_descent`,
  `Papers.«arxiv-2510.19933».l0l1AdaptiveStep_minimizes_quadratic`,
  `Papers.«arxiv-2510.19933».l0l1_adaptiveStep_descent`,
  `Papers.«arxiv-2510.19933».l0l1_adaptive_sum_progress_le`,
  `Papers.«arxiv-2510.19933».l0l1_adaptive_iteration_complexity`,
  `Papers.«arxiv-2510.19933».l0l1_adaptive_iteration_complexity_L1_zero`,
  `Papers.«arxiv-2510.19933».l0l1_adaptive_iteration_complexity_exact`.
* `Papers.«arxiv-2510.19933».IsLayerwiseSmoothStep`,
  `Papers.«arxiv-2510.19933».isLayerwiseSmoothStep_separable`,
  `Papers.«arxiv-2510.19933».layerwise_inexactStep_descent`,
  `Papers.«arxiv-2510.19933».layerwise_general_convergence_bound`,
  `Papers.«arxiv-2510.19933».layerwiseAdaptiveStep`,
  `Papers.«arxiv-2510.19933».layerwise_adaptiveStep_descent`,
  `Papers.«arxiv-2510.19933».layerwise_adaptive_sum_sq_le`,
  `Papers.«arxiv-2510.19933».layerwise_adaptive_iteration_complexity`,
  `Papers.«arxiv-2510.19933».TwoLayerBlock`,
  `Papers.«arxiv-2510.19933».exists_heterogeneous_two_layer_witness`.

## Source correspondence

Read against `arxiv_submission.tex` (`arXiv:2510.19933v1`):
* Section 3.3 (lines 317–329) and Appendix `\ref{app:l0l1_smooth}` (Assumption
  `\ref{assump:l0l1_smoothness}`, `\eqref{eq:l0l1_per_iter_descent}`, and $(L^0, L^1)$-smooth
  iteration complexity theorem, lines 1123–1202): `IsLocalL0L1SmoothStep` through
  `l0l1_adaptive_iteration_complexity_exact`.
* Appendix `\ref{app:layerwise}` (Assumption `\ref{assump:layerwise_smoothness}`, general
  layer-wise convergence theorem, and adaptive layer-wise complexity theorem, lines 1204–1302):
  `IsLayerwiseSmoothStep` through `exists_heterogeneous_two_layer_witness`.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_19933

open Finset Set
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Internal telescoping, optimality, and error-factor helpers -/

section Helpers

private lemma sum_range_sub_succ (φ : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range K, (φ k - φ (k + 1)) = φ 0 - φ K := by
  induction K with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

private lemma grad_eq_zero_of_isGlobalMin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {g : E → E} {x₀ : E}
    (hf_diff : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z) (hmin : ∀ z, f x₀ ≤ f z) : g x₀ = 0 := by
  have hloc : IsLocalMin f x₀ := Filter.Eventually.of_forall hmin
  have hfderiv : innerSL ℝ (g x₀) = 0 := IsLocalMin.hasFDerivAt_eq_zero hloc (hf_diff x₀)
  simpa [innerSL_apply_apply] using DFunLike.congr_fun hfderiv (g x₀)

private lemma hasFDerivAt_half_norm_sq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (z : F) :
    HasFDerivAt (fun y : F ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) (innerSL ℝ z) z := by
  refine (((hasStrictFDerivAt_norm_sq z).hasFDerivAt).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext w; simp [two_smul]; ring

private lemma error_half_ratio_sq_le {δ δMax : ℝ} (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ δMax)
    (hδMax1 : δMax < 1) :
    (1 - δMax) ^ 2 / (2 * (1 + δMax) ^ 2) ≤ (1 - δ) ^ 2 / (2 * (1 + δ) ^ 2) := by
  have h1pMax : 0 < 1 + δMax := by linarith
  have h1p : 0 < 1 + δ := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hsq1 : (1 - δMax) ^ 2 ≤ (1 - δ) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have hsq2 : (1 + δ) ^ 2 ≤ (1 + δMax) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  nlinarith [sq_nonneg (1 - δMax), sq_nonneg (1 + δ)]

end Helpers

/-! ### Non-Euclidean $(L^0, L^1)$-smoothness and adaptive iteration complexity -/

section L0L1Smoothness

/-- Descent-maximizing adaptive step size
`q (g x) * (1 - δ) / ((L₀ + L₁ * q (g x)) * (1 + δ) ^ 2)` for local $(L^0, L^1)$-smoothness. -/
def l0l1AdaptiveStep {E : Type*} (q : E → ℝ) (g : E → E) (L₀ L₁ : ℝ) (x : E) (δ : ℝ) : ℝ :=
  q (g x) * (1 - δ) / ((L₀ + L₁ * q (g x)) * (1 + δ) ^ 2)

/-- Unapplied defining formula of `l0l1AdaptiveStep`. -/
theorem l0l1AdaptiveStep_def {E : Type*} (q : E → ℝ) (g : E → E) (L₀ L₁ : ℝ) :
    l0l1AdaptiveStep q g L₀ L₁ =
      fun x δ ↦ q (g x) * (1 - δ) / ((L₀ + L₁ * q (g x)) * (1 + δ) ^ 2) := by rfl

/-- Pointwise evaluation formula of `l0l1AdaptiveStep`. -/
@[simp, grind =]
theorem l0l1AdaptiveStep_apply {E : Type*} (q : E → ℝ) (g : E → E) (L₀ L₁ : ℝ) (x : E) (δ : ℝ) :
    l0l1AdaptiveStep q g L₀ L₁ x δ =
      q (g x) * (1 - δ) / ((L₀ + L₁ * q (g x)) * (1 + δ) ^ 2) := by rfl

/-- Optimality of `l0l1AdaptiveStep` as the global minimizer of the quadratic per-step upper
bound `-γ * q (g x) * (1 - δ) + ((L₀ + L₁ * q (g x)) / 2) * γ ^ 2 * (1 + δ) ^ 2`. -/
theorem l0l1AdaptiveStep_minimizes_quadratic {E : Type*} {q : E → ℝ} {g : E → E} {L₀ L₁ : ℝ}
    {x : E} {δ : ℝ} (hden : 0 < L₀ + L₁ * q (g x)) (hδ : -1 < δ) (γ : ℝ) :
    -l0l1AdaptiveStep q g L₀ L₁ x δ * q (g x) * (1 - δ) +
        ((L₀ + L₁ * q (g x)) / 2) * l0l1AdaptiveStep q g L₀ L₁ x δ ^ 2 * (1 + δ) ^ 2 ≤
      -γ * q (g x) * (1 - δ) + ((L₀ + L₁ * q (g x)) / 2) * γ ^ 2 * (1 + δ) ^ 2 := by
  let D : ℝ := L₀ + L₁ * q (g x)
  let S : ℝ := 1 + δ
  let γStar : ℝ := q (g x) * (1 - δ) / (D * S ^ 2)
  have hD_ne : D ≠ 0 := hden.ne'
  have hS_ne : S ≠ 0 := (by dsimp [S]; linarith : 0 < S).ne'
  have hdiff : (-γ * q (g x) * (1 - δ) + (D / 2) * γ ^ 2 * S ^ 2) -
      (-γStar * q (g x) * (1 - δ) + (D / 2) * γStar ^ 2 * S ^ 2) =
      (D * S ^ 2 / 2) * (γ - γStar) ^ 2 := by dsimp [γStar]; field_simp; ring
  have hnn : 0 ≤ (D * S ^ 2 / 2) * (γ - γStar) ^ 2 :=
    mul_nonneg (div_nonneg (mul_nonneg hden.le (sq_nonneg S)) zero_le_two) (sq_nonneg _)
  rw [l0l1AdaptiveStep_apply]
  change -γStar * q (g x) * (1 - δ) + (D / 2) * γStar ^ 2 * S ^ 2 ≤
    -γ * q (g x) * (1 - δ) + (D / 2) * γ ^ 2 * S ^ 2
  linarith

/-- Progress function `t ↦ t ^ 2 / (L₀ + L₁ * t)` governing $(L^0, L^1)$-smooth descent. -/
def l0l1Progress (L₀ L₁ t : ℝ) : ℝ := t ^ 2 / (L₀ + L₁ * t)

/-- Unapplied defining formula of `l0l1Progress`. -/
theorem l0l1Progress_def (L₀ L₁ : ℝ) :
    l0l1Progress L₀ L₁ = fun t ↦ t ^ 2 / (L₀ + L₁ * t) := by rfl

/-- Pointwise evaluation formula of `l0l1Progress`. -/
@[simp, grind =]
theorem l0l1Progress_apply (L₀ L₁ t : ℝ) :
    l0l1Progress L₀ L₁ t = t ^ 2 / (L₀ + L₁ * t) := by rfl

private lemma l0l1_denom_pos {L₀ L₁ t : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁)
    (hL_pos : 0 < L₀ + L₁) (ht : 0 < t) : 0 < L₀ + L₁ * t := by
  rcases eq_or_lt_of_le hL₀ with rfl | hL₀_pos
  · simpa using mul_pos (by linarith : 0 < L₁) ht
  · exact add_pos_of_pos_of_nonneg hL₀_pos (mul_nonneg hL₁ ht.le)

/-- Strict monotonicity of `l0l1Progress L₀ L₁` on `[0, ∞)` whenever `0 ≤ L₀`, `0 ≤ L₁`, and
`0 < L₀ + L₁`. -/
theorem l0l1Progress_strictMonoOn {L₀ L₁ : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁)
    (hL_pos : 0 < L₀ + L₁) : StrictMonoOn (l0l1Progress L₀ L₁) (Set.Ici 0) := by
  intro s hs t _ hst
  have hs0 : 0 ≤ s := hs
  have ht_pos : 0 < t := lt_of_le_of_lt hs0 hst
  have hden_t : 0 < L₀ + L₁ * t := l0l1_denom_pos hL₀ hL₁ hL_pos ht_pos
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · simp only [l0l1Progress_apply, sq, zero_mul, zero_div]
    exact div_pos (mul_pos ht_pos ht_pos) hden_t
  · rw [l0l1Progress_apply, l0l1Progress_apply,
      div_lt_div_iff₀ (l0l1_denom_pos hL₀ hL₁ hL_pos hs_pos) hden_t]
    have hfac : t ^ 2 * (L₀ + L₁ * s) - s ^ 2 * (L₀ + L₁ * t) =
        (t - s) * (L₀ * (t + s) + L₁ * (t * s)) := by ring
    have hinner_pos : 0 < L₀ * (t + s) + L₁ * (t * s) := by
      rcases eq_or_lt_of_le hL₀ with rfl | hL₀_pos
      · simpa using mul_pos (by linarith : 0 < L₁) (mul_pos ht_pos hs_pos)
      · exact add_pos_of_pos_of_nonneg (mul_pos hL₀_pos (by linarith))
          (mul_nonneg hL₁ (mul_pos ht_pos hs_pos).le)
    linarith [mul_pos (sub_pos.2 hst) hinner_pos]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Local $(L^0, L^1)$-smoothness of `f` with gradient `g` along `(x, y)` with respect to `(p, q)`:
`f` has Fréchet gradient `g x` at `x` and satisfies
`f y ≤ f x + ⟪g x, y - x⟫_ℝ + ((L₀ + L₁ * q (g x)) / 2) * p (y - x) ^ 2`. -/
def IsLocalL0L1SmoothStep (p q : E → ℝ) (L₀ L₁ : ℝ) (f : E → ℝ) (g : E → E) (x y : E) : Prop :=
  HasFDerivAt f (innerSL ℝ (g x)) x ∧
    f y ≤ f x + ⟪g x, y - x⟫_ℝ + ((L₀ + L₁ * q (g x)) / 2) * p (y - x) ^ 2

/-- Defining formula of `IsLocalL0L1SmoothStep`. -/
theorem isLocalL0L1SmoothStep_def (p q : E → ℝ) (L₀ L₁ : ℝ) (f : E → ℝ) (g : E → E) (x y : E) :
    IsLocalL0L1SmoothStep p q L₀ L₁ f g x y ↔ HasFDerivAt f (innerSL ℝ (g x)) x ∧
      f y ≤ f x + ⟪g x, y - x⟫_ℝ + ((L₀ + L₁ * q (g x)) / 2) * p (y - x) ^ 2 := Iff.rfl

/-- `simp`-normal unfolding of `IsLocalL0L1SmoothStep`. -/
@[simp, grind =]
theorem isLocalL0L1SmoothStep_iff {p q : E → ℝ} {L₀ L₁ : ℝ} {f : E → ℝ} {g : E → E} {x y : E} :
    IsLocalL0L1SmoothStep p q L₀ L₁ f g x y ↔ HasFDerivAt f (innerSL ℝ (g x)) x ∧
      f y ≤ f x + ⟪g x, y - x⟫_ℝ + ((L₀ + L₁ * q (g x)) / 2) * p (y - x) ^ 2 := Iff.rfl

/-- Every globally `L₀`-smooth function (`IsGradientLipschitz p q L₀ f g`) satisfies
`IsLocalL0L1SmoothStep p q L₀ L₁ f g x y` for all `x, y` whenever `0 ≤ L₁`. -/
theorem IsGradientLipschitz.isLocalL0L1SmoothStep {p q : E → ℝ} {L₀ L₁ : ℝ}
    {f : E → ℝ} {g : E → E} (hf : IsGradientLipschitz p q L₀ f g)
    (hd : TauCeti.IsDualNormPair p q) (hL₁ : 0 ≤ L₁) (x y : E) :
    IsLocalL0L1SmoothStep p q L₀ L₁ f g x y := by
  refine isLocalL0L1SmoothStep_iff.2 ⟨(isGradientLipschitz_iff.1 hf).2.1 x, ?_⟩
  have hextra : 0 ≤ (L₁ * q (g x) / 2) * p (y - x) ^ 2 :=
    mul_nonneg (div_nonneg (mul_nonneg hL₁ (hd.nonneg_right (g x))) zero_le_two) (sq_nonneg _)
  linarith [hf.descent_le hd x y]

private lemma l0l1_inexactStep_descent_of_den_nonneg {p q : E → ℝ} {L₀ L₁ : ℝ}
    {f : E → ℝ} {g : E → E} {x dHat : E} {δ γ : ℝ} (hd : TauCeti.IsDualNormPair p q)
    (hden : 0 ≤ L₀ + L₁ * q (g x)) (hγ : 0 ≤ γ) (hlmo : IsInexactLMO p (g x) dHat δ)
    (hsmooth : IsLocalL0L1SmoothStep p q L₀ L₁ f g x (x + γ • dHat)) :
    f (x + γ • dHat) ≤
      f x - γ * q (g x) * (1 - δ) + ((L₀ + L₁ * q (g x)) / 2) * γ ^ 2 * (1 + δ) ^ 2 := by
  have hstep := (isLocalL0L1SmoothStep_iff.1 hsmooth).2
  rw [add_sub_cancel_left, inner_smul_right, hd.smul_left, abs_of_nonneg hγ] at hstep
  have hinner : γ * ⟪g x, dHat⟫_ℝ ≤ -(γ * q (g x) * (1 - δ)) := by nlinarith [hlmo.inner_le hd]
  have hp_le : γ * p dHat ≤ γ * (1 + δ) := mul_le_mul_of_nonneg_left (hlmo.norm_le hd) hγ
  have hp_nn : 0 ≤ γ * p dHat := mul_nonneg hγ (hd.nonneg_left dHat)
  have hnorm_sq : (γ * p dHat) ^ 2 ≤ γ ^ 2 * (1 + δ) ^ 2 :=
    (sq_le_sq' (by linarith) hp_le).trans_eq (by ring)
  have hquad : ((L₀ + L₁ * q (g x)) / 2) * (γ * p dHat) ^ 2 ≤
      ((L₀ + L₁ * q (g x)) / 2) * γ ^ 2 * (1 + δ) ^ 2 := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hnorm_sq (div_nonneg hden zero_le_two)
  linarith

/-- **Per-iteration descent inequality** for local $(L^0, L^1)$-smoothness along
`x + γ • dHat` (`0 ≤ γ`) using a `δ`-inexact LMO output `dHat` for `g x`. -/
theorem l0l1_inexactStep_descent {p q : E → ℝ} {L₀ L₁ : ℝ} {f : E → ℝ} {g : E → E}
    {x dHat : E} {δ γ : ℝ} (hd : TauCeti.IsDualNormPair p q)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hγ : 0 ≤ γ) (hlmo : IsInexactLMO p (g x) dHat δ)
    (hsmooth : IsLocalL0L1SmoothStep p q L₀ L₁ f g x (x + γ • dHat)) :
    f (x + γ • dHat) ≤
      f x - γ * q (g x) * (1 - δ) + ((L₀ + L₁ * q (g x)) / 2) * γ ^ 2 * (1 + δ) ^ 2 :=
  l0l1_inexactStep_descent_of_den_nonneg hd
    (add_nonneg hL₀ (mul_nonneg hL₁ (hd.nonneg_right (g x)))) hγ hlmo hsmooth

/-- **Optimized adaptive descent inequality** for local $(L^0, L^1)$-smoothness when
`0 < L₀ + L₁ * q (g x)` and `δ ≤ 1`. -/
theorem l0l1_adaptiveStep_descent {p q : E → ℝ} {L₀ L₁ : ℝ} {f : E → ℝ} {g : E → E}
    {x dHat : E} {δ : ℝ} (hd : TauCeti.IsDualNormPair p q)
    (hden : 0 < L₀ + L₁ * q (g x)) (hδ : δ ≤ 1) (hlmo : IsInexactLMO p (g x) dHat δ)
    (hsmooth : IsLocalL0L1SmoothStep p q L₀ L₁ f g x
      (x + l0l1AdaptiveStep q g L₀ L₁ x δ • dHat)) :
    f (x + l0l1AdaptiveStep q g L₀ L₁ x δ • dHat) ≤
      f x - ((1 - δ) ^ 2 / (2 * (1 + δ) ^ 2)) * l0l1Progress L₀ L₁ (q (g x)) := by
  let D : ℝ := L₀ + L₁ * q (g x)
  let S : ℝ := 1 + δ
  have hS_pos : 0 < S := by have := hlmo.nonneg; dsimp [S]; linarith
  have hγ_nn : 0 ≤ l0l1AdaptiveStep q g L₀ L₁ x δ :=
    div_nonneg (mul_nonneg (hd.nonneg_right (g x)) (sub_nonneg.2 hδ))
      (mul_pos hden (sq_pos_of_pos hS_pos)).le
  have hstep := l0l1_inexactStep_descent_of_den_nonneg hd hden.le hγ_nn hlmo hsmooth
  have halg : -l0l1AdaptiveStep q g L₀ L₁ x δ * q (g x) * (1 - δ) +
      (D / 2) * l0l1AdaptiveStep q g L₀ L₁ x δ ^ 2 * S ^ 2 =
      -((1 - δ) ^ 2 / (2 * S ^ 2)) * (q (g x) ^ 2 / D) := by
    rw [l0l1AdaptiveStep_apply]
    change -(q (g x) * (1 - δ) / (D * S ^ 2)) * q (g x) * (1 - δ) +
        (D / 2) * (q (g x) * (1 - δ) / (D * S ^ 2)) ^ 2 * S ^ 2 =
      -((1 - δ) ^ 2 / (2 * S ^ 2)) * (q (g x) ^ 2 / D)
    have hD_ne : D ≠ 0 := hden.ne'
    have hS_ne : S ≠ 0 := hS_pos.ne'
    field_simp; ring
  rw [l0l1Progress_apply]
  change f (x + l0l1AdaptiveStep q g L₀ L₁ x δ • dHat) ≤
    f x - ((1 - δ) ^ 2 / (2 * S ^ 2)) * (q (g x) ^ 2 / D)
  linarith

private lemma l0l1_adaptive_step_progress_le {p q : E → ℝ} {L₀ L₁ δ δk : ℝ}
    {f : E → ℝ} {g : E → E} {x xNext dHat : E} (hd : TauCeti.IsDualNormPair p q)
    (hden : 0 < L₀ + L₁ * q (g x)) (hδ1 : δ < 1) (hδk : δk ≤ δ)
    (hlmo : IsInexactLMO p (g x) dHat δk)
    (hx : xNext = x + l0l1AdaptiveStep q g L₀ L₁ x δk • dHat)
    (hsmooth : IsLocalL0L1SmoothStep p q L₀ L₁ f g x xNext) :
    ((1 - δ) ^ 2 / (2 * (1 + δ) ^ 2)) * l0l1Progress L₀ L₁ (q (g x)) ≤ f x - f xNext := by
  have hdesc := l0l1_adaptiveStep_descent hd hden (hδk.trans hδ1.le) hlmo (hx ▸ hsmooth)
  rw [← hx] at hdesc
  have hprog_nn : 0 ≤ l0l1Progress L₀ L₁ (q (g x)) := div_nonneg (sq_nonneg _) hden.le
  linarith [mul_le_mul_of_nonneg_right (error_half_ratio_sq_le hlmo.nonneg hδk hδ1) hprog_nn]

/-- **Global summed progress bound** for local $(L^0, L^1)$-smoothness under adaptive step sizes
and uniformly bounded LMO error `δSeq k ≤ δ < 1`. -/
theorem l0l1_adaptive_sum_progress_le {p q : E → ℝ} {L₀ L₁ fStar δ : ℝ}
    {f : E → ℝ} {g : E → E} {x dHat : ℕ → E} {δSeq : ℕ → ℝ} {K : ℕ}
    (hd : TauCeti.IsDualNormPair p q) (hL₀ : 0 < L₀) (hL₁ : 0 ≤ L₁)
    (hf_low : ∀ z, fStar ≤ f z) (hδ : δ ∈ Set.Ico (0 : ℝ) 1) (hδSeq : ∀ k < K, δSeq k ≤ δ)
    (hlmo : ∀ k < K, IsInexactLMO p (g (x k)) (dHat k) (δSeq k))
    (hx : ∀ k < K, x (k + 1) = x k + l0l1AdaptiveStep q g L₀ L₁ (x k) (δSeq k) • dHat k)
    (hsmooth : ∀ k < K, IsLocalL0L1SmoothStep p q L₀ L₁ f g (x k) (x (k + 1))) :
    ((1 - δ) ^ 2 / (2 * (1 + δ) ^ 2)) *
        ∑ k ∈ Finset.range K, l0l1Progress L₀ L₁ (q (g (x k))) ≤ f (x 0) - fStar := by
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun k hk ↦ ?_).trans
    ((sum_range_sub_succ (fun k ↦ f (x k)) K).trans_le (sub_le_sub_left (hf_low (x K)) _))
  have hk' : k < K := Finset.mem_range.1 hk
  exact l0l1_adaptive_step_progress_le hd
    (add_pos_of_pos_of_nonneg hL₀ (mul_nonneg hL₁ (hd.nonneg_right _)))
    hδ.2 (hδSeq k hk') (hlmo k hk') (hx k hk') (hsmooth k hk')

/-- **Iteration complexity for local $(L^0, L^1)$-smoothness**: for `0 ≤ L₀`, `0 ≤ L₁`,
`0 < L₀ + L₁`, `δ ∈ [0, 1)`, `0 < ε`, and `1 ≤ K`, if
`(2 * (f (x 0) - fStar) * (1 + δ) ^ 2 / (1 - δ) ^ 2) * (L₀ / ε ^ 2 + L₁ / ε) ≤ K`, then the
minimum dual gradient norm over `0 ≤ k < K` is at most `ε`, and there exists `k < K` with
`q (g (x k)) ≤ ε`. -/
theorem l0l1_adaptive_iteration_complexity {p q : E → ℝ} {L₀ L₁ fStar δ ε : ℝ}
    {f : E → ℝ} {g : E → E} {x dHat : ℕ → E} {δSeq : ℕ → ℝ} {K : ℕ}
    (hd : TauCeti.IsDualNormPair p q) (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL_pos : 0 < L₀ + L₁)
    (hf_diff : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z) (hf_low : ∀ z, fStar ≤ f z)
    (hδ : δ ∈ Set.Ico (0 : ℝ) 1) (hε : 0 < ε) (hK : 1 ≤ K) (hδSeq : ∀ k < K, δSeq k ≤ δ)
    (hlmo : ∀ k < K, IsInexactLMO p (g (x k)) (dHat k) (δSeq k))
    (hx : ∀ k < K, x (k + 1) = x k + l0l1AdaptiveStep q g L₀ L₁ (x k) (δSeq k) • dHat k)
    (hsmooth : ∀ k < K, IsLocalL0L1SmoothStep p q L₀ L₁ f g (x k) (x (k + 1)))
    (hcomp : (2 * (f (x 0) - fStar) * (1 + δ) ^ 2 / (1 - δ) ^ 2) *
      (L₀ / ε ^ 2 + L₁ / ε) ≤ (K : ℝ)) :
    ((Finset.range K).inf' (Finset.nonempty_range_iff.2 (by omega)) fun k ↦ q (g (x k))) ≤ ε ∧
      ∃ k < K, q (g (x k)) ≤ ε := by
  let hne : (Finset.range K).Nonempty := Finset.nonempty_range_iff.2 (by omega)
  suffices hinf : ((Finset.range K).inf' hne fun k ↦ q (g (x k))) ≤ ε by
    obtain ⟨k₀, hk₀_mem, hk₀_eq⟩ := Finset.exists_mem_eq_inf' hne (fun k ↦ q (g (x k)))
    exact ⟨hinf, k₀, Finset.mem_range.1 hk₀_mem, hk₀_eq ▸ hinf⟩
  rcases eq_or_lt_of_le (sub_nonneg.2 (hf_low (x 0))) with hΔ0 | _
  · have hg0 : g (x 0) = 0 := grad_eq_zero_of_isGlobalMin hf_diff fun z ↦ by linarith [hf_low z]
    exact (Finset.inf'_le (fun k ↦ q (g (x k))) (Finset.mem_range.2 (show 0 < K by omega))).trans
      (by simp [hg0, hd.map_zero_right, hε.le])
  · by_cases hzero : ∃ k < K, q (g (x k)) = 0
    · obtain ⟨k₀, hk₀, hq0⟩ := hzero
      exact (Finset.inf'_le (fun k ↦ q (g (x k))) (Finset.mem_range.2 hk₀)).trans (hq0 ▸ hε.le)
    · push Not at hzero
      have hq_pos : ∀ k < K, 0 < q (g (x k)) := fun k hk ↦
        lt_of_le_of_ne (hd.nonneg_right _) (Ne.symm (hzero k hk))
      have hsum : ((1 - δ) ^ 2 / (2 * (1 + δ) ^ 2)) *
          ∑ k ∈ Finset.range K, l0l1Progress L₀ L₁ (q (g (x k))) ≤ f (x 0) - fStar := by
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum fun k hk ↦ ?_).trans
          ((sum_range_sub_succ (fun k ↦ f (x k)) K).trans_le (sub_le_sub_left (hf_low (x K)) _))
        have hk' : k < K := Finset.mem_range.1 hk
        exact l0l1_adaptive_step_progress_le hd
          (l0l1_denom_pos hL₀ hL₁ hL_pos (hq_pos k hk')) hδ.2 (hδSeq k hk') (hlmo k hk')
          (hx k hk') (hsmooth k hk')
      let gMin : ℝ := (Finset.range K).inf' hne fun k ↦ q (g (x k))
      have hgMin_nn : 0 ≤ gMin :=
        (Finset.le_inf'_iff hne _).2 fun k _ ↦ hd.nonneg_right (g (x k))
      have hsmono := l0l1Progress_strictMonoOn hL₀ hL₁ hL_pos
      have hsum_lower : (K : ℝ) * l0l1Progress L₀ L₁ gMin ≤
          ∑ k ∈ Finset.range K, l0l1Progress L₀ L₁ (q (g (x k))) := by
        simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum fun k hk ↦
          hsmono.monotoneOn hgMin_nn (hd.nonneg_right _) (Finset.inf'_le _ hk)
      have h1m : 0 < 1 - δ := sub_pos.2 hδ.2
      have h1p : 0 < 1 + δ := by linarith [hδ.1]
      have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.2 (by omega)
      have hden_ε : 0 < L₀ + L₁ * ε := l0l1_denom_pos hL₀ hL₁ hL_pos hε
      have hφ_ε_pos : 0 < l0l1Progress L₀ L₁ ε := div_pos (sq_pos_of_pos hε) hden_ε
      have hrec : (L₀ / ε ^ 2 + L₁ / ε) * l0l1Progress L₀ L₁ ε = 1 := by
        rw [l0l1Progress_apply]
        have h1 : (L₀ / ε ^ 2 + L₁ / ε) * (ε ^ 2 / (L₀ + L₁ * ε)) =
            (L₀ + L₁ * ε) / (L₀ + L₁ * ε) := by have := hε.ne'; field_simp
        rw [h1, div_self hden_ε.ne']
      have hcomp' : 2 * (f (x 0) - fStar) * (1 + δ) ^ 2 / (1 - δ) ^ 2 ≤
          (K : ℝ) * l0l1Progress L₀ L₁ ε := by
        have hm := mul_le_mul_of_nonneg_right hcomp hφ_ε_pos.le
        rwa [mul_assoc, hrec, mul_one] at hm
      have h1 := (mul_le_mul_of_nonneg_left hsum_lower
        (show 0 ≤ (1 - δ) ^ 2 / (2 * (1 + δ) ^ 2) by positivity)).trans hsum
      have h2 : (K : ℝ) * l0l1Progress L₀ L₁ gMin ≤
          2 * (f (x 0) - fStar) * (1 + δ) ^ 2 / (1 - δ) ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left h1
          (show 0 ≤ 2 * (1 + δ) ^ 2 / (1 - δ) ^ 2 by positivity)
        have hcancel : (2 * (1 + δ) ^ 2 / (1 - δ) ^ 2) *
            (((1 - δ) ^ 2 / (2 * (1 + δ) ^ 2)) * ((K : ℝ) * l0l1Progress L₀ L₁ gMin)) =
            (K : ℝ) * l0l1Progress L₀ L₁ gMin := by field_simp
        rw [hcancel] at hm; exact hm.trans_eq (by ring)
      exact (hsmono.le_iff_le hgMin_nn hε.le).1 (le_of_mul_le_mul_left (h2.trans hcomp') hK_pos)

/-- **Specialization at $L^1 = 0$**: setting `L₁ = 0` (`0 < L₀`) recovers the standard
`O(1 / ε ^ 2)` iteration complexity bound. -/
theorem l0l1_adaptive_iteration_complexity_L1_zero {p q : E → ℝ} {L₀ fStar δ ε : ℝ}
    {f : E → ℝ} {g : E → E} {x dHat : ℕ → E} {δSeq : ℕ → ℝ} {K : ℕ}
    (hd : TauCeti.IsDualNormPair p q) (hL₀ : 0 < L₀)
    (hf_diff : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z) (hf_low : ∀ z, fStar ≤ f z)
    (hδ : δ ∈ Set.Ico (0 : ℝ) 1) (hε : 0 < ε) (hK : 1 ≤ K) (hδSeq : ∀ k < K, δSeq k ≤ δ)
    (hlmo : ∀ k < K, IsInexactLMO p (g (x k)) (dHat k) (δSeq k))
    (hx : ∀ k < K, x (k + 1) = x k + l0l1AdaptiveStep q g L₀ 0 (x k) (δSeq k) • dHat k)
    (hsmooth : ∀ k < K, IsLocalL0L1SmoothStep p q L₀ 0 f g (x k) (x (k + 1)))
    (hcomp : (2 * (f (x 0) - fStar) * (1 + δ) ^ 2 / (1 - δ) ^ 2) * (L₀ / ε ^ 2) ≤ (K : ℝ)) :
    ((Finset.range K).inf' (Finset.nonempty_range_iff.2 (by omega)) fun k ↦ q (g (x k))) ≤ ε ∧
      ∃ k < K, q (g (x k)) ≤ ε :=
  l0l1_adaptive_iteration_complexity hd hL₀.le le_rfl (by simpa using hL₀) hf_diff hf_low
    hδ hε hK hδSeq hlmo hx hsmooth (by simpa using hcomp)

/-- **Exact-oracle ($\delta = 0$) specialization**: when `d k` is an exact LMO solution at every
step, `2 * (f (x 0) - fStar) * (L₀ / ε ^ 2 + L₁ / ε) ≤ K` steps guarantee `q (g (x k)) ≤ ε`. -/
theorem l0l1_adaptive_iteration_complexity_exact {p q : E → ℝ} {L₀ L₁ fStar ε : ℝ}
    {f : E → ℝ} {g : E → E} {x d : ℕ → E} {K : ℕ}
    (hd : TauCeti.IsDualNormPair p q) (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hL_pos : 0 < L₀ + L₁)
    (hf_diff : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z) (hf_low : ∀ z, fStar ≤ f z)
    (hε : 0 < ε) (hK : 1 ≤ K) (hlmo : ∀ k < K, IsExactLMO p (g (x k)) (d k))
    (hx : ∀ k < K, x (k + 1) = x k + l0l1AdaptiveStep q g L₀ L₁ (x k) 0 • d k)
    (hsmooth : ∀ k < K, IsLocalL0L1SmoothStep p q L₀ L₁ f g (x k) (x (k + 1)))
    (hcomp : 2 * (f (x 0) - fStar) * (L₀ / ε ^ 2 + L₁ / ε) ≤ (K : ℝ)) :
    ((Finset.range K).inf' (Finset.nonempty_range_iff.2 (by omega)) fun k ↦ q (g (x k))) ≤ ε ∧
      ∃ k < K, q (g (x k)) ≤ ε :=
  l0l1_adaptive_iteration_complexity (δ := 0) (δSeq := fun _ ↦ 0) hd hL₀ hL₁ hL_pos hf_diff
    hf_low ⟨le_rfl, zero_lt_one⟩ hε hK (fun _ _ ↦ le_rfl)
    (fun k hk ↦ (hlmo k hk).isInexactLMO_zero hd) hx hsmooth (by simpa using hcomp)

end L0L1Smoothness

/-! ### Heterogeneous layer-wise smoothness, general bound, and adaptive complexity -/

section LayerwiseAnalysis

/-- Layer-wise adaptive step-size policy
`qNorm i (gLayer X i) * (1 - δ i) / (L i * (1 + δ i) ^ 2)`. -/
def layerwiseAdaptiveStep {ι : Type*} {E : ι → Type*} (qNorm : ∀ i, E i → ℝ) (L : ι → ℝ)
    (gLayer : (∀ i, E i) → ∀ i, E i) (X : ∀ i, E i) (δ : ι → ℝ) (i : ι) : ℝ :=
  qNorm i (gLayer X i) * (1 - δ i) / (L i * (1 + δ i) ^ 2)

/-- Unapplied defining formula of `layerwiseAdaptiveStep`. -/
theorem layerwiseAdaptiveStep_def {ι : Type*} {E : ι → Type*} (qNorm : ∀ i, E i → ℝ)
    (L : ι → ℝ) (gLayer : (∀ i, E i) → ∀ i, E i) :
    layerwiseAdaptiveStep qNorm L gLayer =
      fun X δ i ↦ qNorm i (gLayer X i) * (1 - δ i) / (L i * (1 + δ i) ^ 2) := by rfl

/-- Pointwise evaluation formula of `layerwiseAdaptiveStep`. -/
@[simp, grind =]
theorem layerwiseAdaptiveStep_apply {ι : Type*} {E : ι → Type*} (qNorm : ∀ i, E i → ℝ)
    (L : ι → ℝ) (gLayer : (∀ i, E i) → ∀ i, E i) (X : ∀ i, E i) (δ : ι → ℝ) (i : ι) :
    layerwiseAdaptiveStep qNorm L gLayer X δ i =
      qNorm i (gLayer X i) * (1 - δ i) / (L i * (1 + δ i) ^ 2) := by rfl

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

/-- Layer-wise smoothness of `f : (∀ i, E i) → ℝ` with block partial gradients `gLayer` along
`(X, Y)`: `f` has Fréchet derivative `∑ i, (innerSL ℝ (gLayer X i)).comp (proj i)` at `X` and
`f Y ≤ f X + ∑ i : ι, (⟪gLayer X i, Y i - X i⟫_ℝ + (L i / 2) * pNorm i (Y i - X i) ^ 2)`. -/
def IsLayerwiseSmoothStep (pNorm : ∀ i, E i → ℝ) (L : ι → ℝ) (f : (∀ i, E i) → ℝ)
    (gLayer : (∀ i, E i) → ∀ i, E i) (X Y : ∀ i, E i) : Prop :=
  HasFDerivAt f (∑ i : ι, (innerSL ℝ (gLayer X i)).comp (ContinuousLinearMap.proj i)) X ∧
    f Y ≤ f X + ∑ i : ι, (⟪gLayer X i, Y i - X i⟫_ℝ + (L i / 2) * pNorm i (Y i - X i) ^ 2)

/-- Defining formula of `IsLayerwiseSmoothStep`. -/
theorem isLayerwiseSmoothStep_def (pNorm : ∀ i, E i → ℝ) (L : ι → ℝ) (f : (∀ i, E i) → ℝ)
    (gLayer : (∀ i, E i) → ∀ i, E i) (X Y : ∀ i, E i) :
    IsLayerwiseSmoothStep pNorm L f gLayer X Y ↔
      HasFDerivAt f (∑ i : ι, (innerSL ℝ (gLayer X i)).comp (ContinuousLinearMap.proj i)) X ∧
        f Y ≤ f X + ∑ i : ι, (⟪gLayer X i, Y i - X i⟫_ℝ + (L i / 2) * pNorm i (Y i - X i) ^ 2) :=
  Iff.rfl

/-- `simp`-normal unfolding of `IsLayerwiseSmoothStep`. -/
@[simp, grind =]
theorem isLayerwiseSmoothStep_iff {pNorm : ∀ i, E i → ℝ} {L : ι → ℝ} {f : (∀ i, E i) → ℝ}
    {gLayer : (∀ i, E i) → ∀ i, E i} {X Y : ∀ i, E i} :
    IsLayerwiseSmoothStep pNorm L f gLayer X Y ↔
      HasFDerivAt f (∑ i : ι, (innerSL ℝ (gLayer X i)).comp (ContinuousLinearMap.proj i)) X ∧
        f Y ≤ f X + ∑ i : ι, (⟪gLayer X i, Y i - X i⟫_ℝ + (L i / 2) * pNorm i (Y i - X i) ^ 2) :=
  Iff.rfl

/-- Any separable objective `f X = ∑ i : ι, fBlock i (X i)` whose blocks satisfy
`IsGradientLipschitz (pNorm i) (qNorm i) (L i) (fBlock i) (gBlock i)` satisfies
`IsLayerwiseSmoothStep` globally for all `X, Y`. -/
theorem isLayerwiseSmoothStep_separable {pNorm qNorm : ∀ i, E i → ℝ} {L : ι → ℝ}
    {fBlock : ∀ i, E i → ℝ} {gBlock : ∀ i, E i → E i} {f : (∀ i, E i) → ℝ}
    (hd : ∀ i, TauCeti.IsDualNormPair (pNorm i) (qNorm i))
    (hfBlock : ∀ i, IsGradientLipschitz (pNorm i) (qNorm i) (L i) (fBlock i) (gBlock i))
    (hf_eq : ∀ X, f X = ∑ i : ι, fBlock i (X i)) (X Y : ∀ i, E i) :
    IsLayerwiseSmoothStep pNorm L f (fun Z i ↦ gBlock i (Z i)) X Y := by
  refine isLayerwiseSmoothStep_iff.2 ⟨?_, ?_⟩
  · have hsum := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦
      ((isGradientLipschitz_iff.1 (hfBlock i)).2.1 (X i)).comp X
        ((ContinuousLinearMap.proj (R := ℝ) (φ := E) i).hasFDerivAt (x := X))
    refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun Z ↦ ?_)
    simp [hf_eq Z]
  · rw [hf_eq Y, hf_eq X, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by linarith [(hfBlock i).descent_le (hd i) (X i) (Y i)]

/-- **Per-iteration layer-wise descent inequality** for independent block updates
`Y i = X i + γStep i • dHatStep i` (`0 ≤ γStep i`) using `δStep i`-inexact block LMOs. -/
theorem layerwise_inexactStep_descent {pNorm qNorm : ∀ i, E i → ℝ} {L : ι → ℝ}
    {f : (∀ i, E i) → ℝ} {gLayer : (∀ i, E i) → ∀ i, E i} {X dHatStep : ∀ i, E i}
    {δStep γStep : ι → ℝ} (hd : ∀ i, TauCeti.IsDualNormPair (pNorm i) (qNorm i))
    (hL : ∀ i, 0 ≤ L i) (hγ : ∀ i, 0 ≤ γStep i)
    (hlmo : ∀ i, IsInexactLMO (pNorm i) (gLayer X i) (dHatStep i) (δStep i))
    (hsmooth : IsLayerwiseSmoothStep pNorm L f gLayer X (fun i ↦ X i + γStep i • dHatStep i)) :
    f (fun i ↦ X i + γStep i • dHatStep i) ≤ f X + ∑ i : ι,
      (-γStep i * qNorm i (gLayer X i) * (1 - δStep i) +
        (L i / 2) * γStep i ^ 2 * (1 + δStep i) ^ 2) := by
  refine (isLayerwiseSmoothStep_iff.1 hsmooth).2.trans
    (add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_))
  rw [add_sub_cancel_left, inner_smul_right, (hd i).smul_left, abs_of_nonneg (hγ i)]
  have hinner : γStep i * ⟪gLayer X i, dHatStep i⟫_ℝ ≤
      -γStep i * qNorm i (gLayer X i) * (1 - δStep i) := by
    nlinarith [(hlmo i).inner_le (hd i), hγ i]
  have hp_le : γStep i * pNorm i (dHatStep i) ≤ γStep i * (1 + δStep i) :=
    mul_le_mul_of_nonneg_left ((hlmo i).norm_le (hd i)) (hγ i)
  have hp_nn : 0 ≤ γStep i * pNorm i (dHatStep i) := mul_nonneg (hγ i) ((hd i).nonneg_left _)
  have hsq : (γStep i * pNorm i (dHatStep i)) ^ 2 ≤ γStep i ^ 2 * (1 + δStep i) ^ 2 :=
    (sq_le_sq' (by linarith) hp_le).trans_eq (by ring)
  have hquad : (L i / 2) * (γStep i * pNorm i (dHatStep i)) ^ 2 ≤
      (L i / 2) * γStep i ^ 2 * (1 + δStep i) ^ 2 := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsq (div_nonneg (hL i) zero_le_two)
  linarith

/-- **General convergence bound for the layer-wise inexact LMO method** under nonnegative
time-varying layer-specific step sizes `0 ≤ γ k i`. -/
theorem layerwise_general_convergence_bound {pNorm qNorm : ∀ i, E i → ℝ} {L : ι → ℝ} {fStar : ℝ}
    {f : (∀ i, E i) → ℝ} {gLayer : (∀ i, E i) → ∀ i, E i} {X dHat : ℕ → ∀ i, E i}
    {δ γ : ℕ → ι → ℝ} {K : ℕ} (hd : ∀ i, TauCeti.IsDualNormPair (pNorm i) (qNorm i))
    (hf_low : ∀ Z, fStar ≤ f Z) (hL : ∀ i, 0 ≤ L i) (hγ : ∀ k < K, ∀ i, 0 ≤ γ k i)
    (hlmo : ∀ k < K, ∀ i, IsInexactLMO (pNorm i) (gLayer (X k) i) (dHat k i) (δ k i))
    (hX : ∀ k < K, ∀ i, X (k + 1) i = X k i + γ k i • dHat k i)
    (hsmooth : ∀ k < K, IsLayerwiseSmoothStep pNorm L f gLayer (X k) (X (k + 1))) :
    ∑ k ∈ Finset.range K, ∑ i : ι, γ k i * qNorm i (gLayer (X k) i) * (1 - δ k i) ≤
      (f (X 0) - fStar) +
        (1 / 2) * ∑ k ∈ Finset.range K, ∑ i : ι, L i * γ k i ^ 2 * (1 + δ k i) ^ 2 := by
  have hper : ∀ k ∈ Finset.range K,
      ∑ i : ι, γ k i * qNorm i (gLayer (X k) i) * (1 - δ k i) ≤ (f (X k) - f (X (k + 1))) +
        (1 / 2) * ∑ i : ι, L i * γ k i ^ 2 * (1 + δ k i) ^ 2 := fun k hk ↦ by
    have hk' : k < K := Finset.mem_range.1 hk
    have hX_eq : X (k + 1) = fun i ↦ X k i + γ k i • dHat k i := funext (hX k hk')
    have hdesc := layerwise_inexactStep_descent hd hL (hγ k hk') (hlmo k hk')
      (hX_eq ▸ hsmooth k hk')
    rw [← hX_eq, Finset.sum_add_distrib] at hdesc
    have hneg : ∑ i : ι, (-γ k i * qNorm i (gLayer (X k) i) * (1 - δ k i)) =
        -∑ i : ι, γ k i * qNorm i (gLayer (X k) i) * (1 - δ k i) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hquad : ∑ i : ι, (L i / 2) * γ k i ^ 2 * (1 + δ k i) ^ 2 =
        (1 / 2) * ∑ i : ι, L i * γ k i ^ 2 * (1 + δ k i) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  calc ∑ k ∈ Finset.range K, ∑ i : ι, γ k i * qNorm i (gLayer (X k) i) * (1 - δ k i)
      ≤ ∑ k ∈ Finset.range K, ((f (X k) - f (X (k + 1))) +
          (1 / 2) * ∑ i : ι, L i * γ k i ^ 2 * (1 + δ k i) ^ 2) := Finset.sum_le_sum hper
    _ = (f (X 0) - f (X K)) +
          (1 / 2) * ∑ k ∈ Finset.range K, ∑ i : ι, L i * γ k i ^ 2 * (1 + δ k i) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_range_sub_succ (fun k ↦ f (X k)) K]
    _ ≤ (f (X 0) - fStar) +
          (1 / 2) * ∑ k ∈ Finset.range K, ∑ i : ι, L i * γ k i ^ 2 * (1 + δ k i) ^ 2 :=
        add_le_add (sub_le_sub_left (hf_low (X K)) (f (X 0))) le_rfl

/-- **Per-iteration adaptive layer-wise descent inequality** for `0 < L i` and `δStep i ≤ 1`. -/
theorem layerwise_adaptiveStep_descent {pNorm qNorm : ∀ i, E i → ℝ} {L : ι → ℝ}
    {f : (∀ i, E i) → ℝ} {gLayer : (∀ i, E i) → ∀ i, E i} {X dHatStep : ∀ i, E i}
    {δStep : ι → ℝ} (hd : ∀ i, TauCeti.IsDualNormPair (pNorm i) (qNorm i))
    (hL : ∀ i, 0 < L i) (hδ : ∀ i, δStep i ≤ 1)
    (hlmo : ∀ i, IsInexactLMO (pNorm i) (gLayer X i) (dHatStep i) (δStep i))
    (hsmooth : IsLayerwiseSmoothStep pNorm L f gLayer X
      (fun i ↦ X i + layerwiseAdaptiveStep qNorm L gLayer X δStep i • dHatStep i)) :
    f (fun i ↦ X i + layerwiseAdaptiveStep qNorm L gLayer X δStep i • dHatStep i) ≤
      f X - ∑ i : ι, (qNorm i (gLayer X i) * (1 - δStep i)) ^ 2 /
        (2 * L i * (1 + δStep i) ^ 2) := by
  have hγ : ∀ i, 0 ≤ layerwiseAdaptiveStep qNorm L gLayer X δStep i := fun i ↦
    div_nonneg (mul_nonneg ((hd i).nonneg_right _) (sub_nonneg.2 (hδ i)))
      (mul_nonneg (hL i).le (sq_nonneg _))
  have hdesc := layerwise_inexactStep_descent hd (fun i ↦ (hL i).le) hγ hlmo hsmooth
  have hsum_eq : ∑ i : ι,
      (-layerwiseAdaptiveStep qNorm L gLayer X δStep i * qNorm i (gLayer X i) * (1 - δStep i) +
        (L i / 2) * layerwiseAdaptiveStep qNorm L gLayer X δStep i ^ 2 * (1 + δStep i) ^ 2) =
      -∑ i : ι, (qNorm i (gLayer X i) * (1 - δStep i)) ^ 2 /
        (2 * L i * (1 + δStep i) ^ 2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hLi_ne : L i ≠ 0 := (hL i).ne'
    have h1p_ne : 1 + δStep i ≠ 0 := (by linarith [(hlmo i).nonneg] : 0 < 1 + δStep i).ne'
    rw [layerwiseAdaptiveStep_apply]; field_simp; ring
  linarith

/-- **Global weighted squared gradient sum bound** for the adaptive layer-wise method under
uniform per-layer LMO error bounds `δ k i ≤ δMax i < 1`. -/
theorem layerwise_adaptive_sum_sq_le {pNorm qNorm : ∀ i, E i → ℝ} {L δMax : ι → ℝ} {fStar : ℝ}
    {f : (∀ i, E i) → ℝ} {gLayer : (∀ i, E i) → ∀ i, E i} {X dHat : ℕ → ∀ i, E i}
    {δ : ℕ → ι → ℝ} {K : ℕ} (hd : ∀ i, TauCeti.IsDualNormPair (pNorm i) (qNorm i))
    (hf_low : ∀ Z, fStar ≤ f Z) (hL : ∀ i, 0 < L i)
    (hδMax : ∀ i, δMax i < 1) (hδ : ∀ k < K, ∀ i, δ k i ≤ δMax i)
    (hlmo : ∀ k < K, ∀ i, IsInexactLMO (pNorm i) (gLayer (X k) i) (dHat k i) (δ k i))
    (hX : ∀ k < K, ∀ i,
      X (k + 1) i = X k i + layerwiseAdaptiveStep qNorm L gLayer (X k) (δ k) i • dHat k i)
    (hsmooth : ∀ k < K, IsLayerwiseSmoothStep pNorm L f gLayer (X k) (X (k + 1))) :
    (1 / 2) * ∑ k ∈ Finset.range K, ∑ i : ι,
        ((1 - δMax i) ^ 2 / (1 + δMax i) ^ 2) * (qNorm i (gLayer (X k) i) ^ 2 / L i) ≤
      f (X 0) - fStar := by
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun k hk ↦ ?_).trans
    ((sum_range_sub_succ (fun k ↦ f (X k)) K).trans_le (sub_le_sub_left (hf_low (X K)) _))
  have hk' : k < K := Finset.mem_range.1 hk
  have hX_eq : X (k + 1) =
      fun i ↦ X k i + layerwiseAdaptiveStep qNorm L gLayer (X k) (δ k) i • dHat k i :=
    funext (hX k hk')
  have hdesc := layerwise_adaptiveStep_descent hd hL
    (fun i ↦ (hδ k hk' i).trans (hδMax i).le) (hlmo k hk') (hX_eq ▸ hsmooth k hk')
  rw [← hX_eq] at hdesc
  have hsum_le : (1 / 2) * ∑ i : ι,
        ((1 - δMax i) ^ 2 / (1 + δMax i) ^ 2) * (qNorm i (gLayer (X k) i) ^ 2 / L i) ≤
      ∑ i : ι, (qNorm i (gLayer (X k) i) * (1 - δ k i)) ^ 2 /
        (2 * L i * (1 + δ k i) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hr := error_half_ratio_sq_le ((hlmo k hk' i).nonneg) (hδ k hk' i) (hδMax i)
    have hLi_ne : L i ≠ 0 := (hL i).ne'
    have h1pMax_ne : 1 + δMax i ≠ 0 :=
      (by linarith [(hlmo k hk' i).nonneg, hδ k hk' i] : 0 < 1 + δMax i).ne'
    have h1p_ne : 1 + δ k i ≠ 0 := (by linarith [(hlmo k hk' i).nonneg] : 0 < 1 + δ k i).ne'
    calc (1 / 2) * (((1 - δMax i) ^ 2 / (1 + δMax i) ^ 2) *
            (qNorm i (gLayer (X k) i) ^ 2 / L i))
        = ((1 - δMax i) ^ 2 / (2 * (1 + δMax i) ^ 2)) *
            (qNorm i (gLayer (X k) i) ^ 2 / L i) := by field_simp
      _ ≤ ((1 - δ k i) ^ 2 / (2 * (1 + δ k i) ^ 2)) *
            (qNorm i (gLayer (X k) i) ^ 2 / L i) :=
          mul_le_mul_of_nonneg_right hr (div_nonneg (sq_nonneg _) (hL i).le)
      _ = (qNorm i (gLayer (X k) i) * (1 - δ k i)) ^ 2 /
            (2 * L i * (1 + δ k i) ^ 2) := by field_simp
  linarith

/-- **Iteration complexity with layer-wise adaptive step sizes**: if `0 < L i`,
`δMax i ∈ [0, 1)`, `0 < ε`, `1 ≤ K`, and
`(2 * (f (X 0) - fStar) / ε ^ 2) * sup_j ((1 + δMax j) ^ 2 / (1 - δMax j) ^ 2) ≤ K`, then the
minimum weighted squared gradient norm `∑ i, qNorm i (gLayer (X k) i) ^ 2 / L i` over `k < K` is
at most `ε ^ 2`, and there exists `k < K` achieving `≤ ε ^ 2`. -/
theorem layerwise_adaptive_iteration_complexity [Nonempty ι]
    {pNorm qNorm : ∀ i, E i → ℝ} {L δMax : ι → ℝ} {fStar ε : ℝ} {f : (∀ i, E i) → ℝ}
    {gLayer : (∀ i, E i) → ∀ i, E i} {X dHat : ℕ → ∀ i, E i} {δ : ℕ → ι → ℝ} {K : ℕ}
    (hd : ∀ i, TauCeti.IsDualNormPair (pNorm i) (qNorm i))
    (hf_low : ∀ Z, fStar ≤ f Z) (hL : ∀ i, 0 < L i)
    (hδMax : ∀ i, δMax i ∈ Set.Ico (0 : ℝ) 1) (hε : 0 < ε) (hK : 1 ≤ K)
    (hδ : ∀ k < K, ∀ i, δ k i ≤ δMax i)
    (hlmo : ∀ k < K, ∀ i, IsInexactLMO (pNorm i) (gLayer (X k) i) (dHat k i) (δ k i))
    (hX : ∀ k < K, ∀ i,
      X (k + 1) i = X k i + layerwiseAdaptiveStep qNorm L gLayer (X k) (δ k) i • dHat k i)
    (hsmooth : ∀ k < K, IsLayerwiseSmoothStep pNorm L f gLayer (X k) (X (k + 1)))
    (hcomp : (2 * (f (X 0) - fStar) / ε ^ 2) * Finset.univ.sup' Finset.univ_nonempty
      (fun j ↦ (1 + δMax j) ^ 2 / (1 - δMax j) ^ 2) ≤ (K : ℝ)) :
    ((Finset.range K).inf' (Finset.nonempty_range_iff.2 (by omega))
        fun k ↦ ∑ i : ι, qNorm i (gLayer (X k) i) ^ 2 / L i) ≤ ε ^ 2 ∧
      ∃ k < K, ∑ i : ι, qNorm i (gLayer (X k) i) ^ 2 / L i ≤ ε ^ 2 := by
  let hne : (Finset.range K).Nonempty := Finset.nonempty_range_iff.2 (by omega)
  let Gsq : ℕ → ℝ := fun k ↦ ∑ i : ι, qNorm i (gLayer (X k) i) ^ 2 / L i
  suffices hinf : (Finset.range K).inf' hne Gsq ≤ ε ^ 2 by
    obtain ⟨k₀, hk₀_mem, hk₀_eq⟩ := Finset.exists_mem_eq_inf' hne Gsq
    exact ⟨hinf, k₀, Finset.mem_range.1 hk₀_mem, hk₀_eq.symm.trans_le hinf⟩
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ (1 + δMax j) ^ 2 / (1 - δMax j) ^ 2
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hM_pos : 0 < M := by
    have h1m : 0 < 1 - δMax i₀ := sub_pos.2 (hδMax i₀).2
    have h1p : 0 < 1 + δMax i₀ := by linarith [(hδMax i₀).1]
    exact lt_of_lt_of_le (by positivity)
      (Finset.le_sup' (fun j ↦ (1 + δMax j) ^ 2 / (1 - δMax j) ^ 2) (Finset.mem_univ i₀))
  have hw_le : ∀ i : ι, M⁻¹ ≤ (1 - δMax i) ^ 2 / (1 + δMax i) ^ 2 := fun i ↦ by
    have h1m : 0 < 1 - δMax i := sub_pos.2 (hδMax i).2
    have h1p : 0 < 1 + δMax i := by linarith [(hδMax i).1]
    have hsup := Finset.le_sup' (fun j ↦ (1 + δMax j) ^ 2 / (1 - δMax j) ^ 2) (Finset.mem_univ i)
    exact ((inv_le_inv₀ hM_pos (by positivity)).2 hsup).trans_eq (inv_div _ _)
  have hsum_global := layerwise_adaptive_sum_sq_le hd hf_low hL (fun i ↦ (hδMax i).2)
    hδ hlmo hX hsmooth
  have hsum_Gsq : (1 / 2) * (M⁻¹ * ∑ k ∈ Finset.range K, Gsq k) ≤ f (X 0) - fStar := by
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ 1 / 2)).trans hsum_global
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hw_le i) (div_nonneg (sq_nonneg _) (hL i).le)
  have hmin_sum : (K : ℝ) * (Finset.range K).inf' hne Gsq ≤ ∑ k ∈ Finset.range K, Gsq k := by
    have hle : ∀ k ∈ Finset.range K, (Finset.range K).inf' hne Gsq ≤ Gsq k :=
      fun _ hk ↦ Finset.inf'_le Gsq hk
    simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hle
  have h1 : (1 / 2) * (M⁻¹ * ((K : ℝ) * (Finset.range K).inf' hne Gsq)) ≤ f (X 0) - fStar :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmin_sum (inv_nonneg.2 hM_pos.le))
      (by positivity : (0 : ℝ) ≤ 1 / 2)).trans hsum_Gsq
  have h2 : (K : ℝ) * (Finset.range K).inf' hne Gsq ≤ 2 * (f (X 0) - fStar) * M := by
    have hm := mul_le_mul_of_nonneg_left h1 (mul_nonneg zero_le_two hM_pos.le)
    have hM_ne : M ≠ 0 := hM_pos.ne'
    have hcancel : (2 * M) * ((1 / 2) * (M⁻¹ * ((K : ℝ) * (Finset.range K).inf' hne Gsq))) =
        (K : ℝ) * (Finset.range K).inf' hne Gsq := by field_simp
    rw [hcancel] at hm; exact hm.trans_eq (by ring)
  have h3 : 2 * (f (X 0) - fStar) * M ≤ (K : ℝ) * ε ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right hcomp (sq_nonneg ε)
    have hε_ne : ε ≠ 0 := hε.ne'
    have hcancel : (2 * (f (X 0) - fStar) / ε ^ 2) * M * ε ^ 2 =
        2 * (f (X 0) - fStar) * M := by field_simp
    linarith
  exact le_of_mul_le_mul_left (h2.trans h3) (Nat.cast_pos.2 (by omega))

end LayerwiseAnalysis

/-! ### Heterogeneous two-layer matrix + vector witness -/

section NonVacuity

private def euclidExactDir (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if v = 0 then 0 else -(‖v‖⁻¹ • v)

private lemma norm_euclidExactDir {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    ‖euclidExactDir v‖ = 1 := by
  simp only [euclidExactDir, hv, ↓reduceIte, norm_neg]; exact norm_smul_inv_norm hv

private lemma isExactLMO_euclidExactDir (v : EuclideanSpace ℝ (Fin 2)) :
    IsExactLMO norm v (euclidExactDir v) := by
  rw [isExactLMO_iff_inner_eq TauCeti.isDualNormPair_norm]
  by_cases hv : v = 0
  · simp [euclidExactDir, hv]
  · refine ⟨(norm_euclidExactDir hv).le, ?_⟩
    have hnorm : 0 < ‖v‖ := norm_pos_iff.2 hv
    simp only [euclidExactDir, hv, ↓reduceIte, inner_neg_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp

private def euclidInexactDir (δ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if v = 0 then δ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) else (1 + δ) • euclidExactDir v

private lemma isInexactLMO_euclidInexactDir {δ : ℝ} (hδ : 0 ≤ δ) (v : EuclideanSpace ℝ (Fin 2)) :
    IsInexactLMO norm v (euclidInexactDir δ v) δ := by
  refine isInexactLMO_iff.2 ⟨hδ, euclidExactDir v, isExactLMO_euclidExactDir v, ?_⟩
  have he0 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  by_cases hv : v = 0
  · simp [euclidInexactDir, euclidExactDir, hv, norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ, he0]
  · have hdiff : euclidInexactDir δ v - euclidExactDir v = δ • euclidExactDir v := by
      simp only [euclidInexactDir, hv, ↓reduceIte]; module
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ, norm_euclidExactDir hv, mul_one]

/-- Heterogeneous two-layer parameter block family where layer `0` is `Matrix (Fin 2) (Fin 2) ℝ`
and layer `1` is `EuclideanSpace ℝ (Fin 2)`. -/
abbrev TwoLayerBlock (i : Fin 2) : Type :=
  match i.1 with
  | 0 => Matrix (Fin 2) (Fin 2) ℝ
  | _ + 1 => EuclideanSpace ℝ (Fin 2)

/-- Normed additive group structure on `TwoLayerBlock i` (Frobenius norm on layer `0` and
Euclidean norm on layer `1`). -/
instance instNormedAddCommGroupTwoLayerBlock (i : Fin 2) :
    NormedAddCommGroup (TwoLayerBlock i) :=
  match i with
  | ⟨0, _⟩ => (inferInstance : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℝ))
  | ⟨_ + 1, _⟩ => (inferInstance : NormedAddCommGroup (EuclideanSpace ℝ (Fin 2)))

/-- Real inner product space structure on `TwoLayerBlock i` (Frobenius inner product on layer `0`
and Euclidean inner product on layer `1`). -/
instance instInnerProductSpaceTwoLayerBlock (i : Fin 2) :
    InnerProductSpace ℝ (TwoLayerBlock i) :=
  match i with
  | ⟨0, _⟩ => (inferInstance : InnerProductSpace ℝ (Matrix (Fin 2) (Fin 2) ℝ))
  | ⟨_ + 1, _⟩ => (inferInstance : InnerProductSpace ℝ (EuclideanSpace ℝ (Fin 2)))

private lemma matrixNuclearNorm_le_two_mul_matrixOpNorm (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.nuclearNorm M ≤ 2 * matrixOpNorm M := by
  have h1 : Matrix.nuclearNorm M ≤ Real.sqrt 2 * ‖M‖ := by
    simpa using matrixNuclearNorm_le_sqrt_min_mul_frobenius M
  have hfrob : ‖M‖ ≤ Real.sqrt 2 * matrixOpNorm M := by
    refine (sq_le_sq₀ (norm_nonneg M)
      (mul_nonneg (Real.sqrt_nonneg 2) (matrixOpNorm_nonneg M))).1 ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
    have hcol : ∀ j : Fin 2, ∑ i : Fin 2, M i j * M i j ≤ matrixOpNorm M ^ 2 := fun j ↦ by
      let ej : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single j 1
      have hej : ‖ej‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 j
      let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)
      have hT_op : ‖T‖ = matrixOpNorm M := by
        rw [matrixOpNorm_def, TauCeti.UnitarilyInvariantSeminorm.opNorm_apply]
      have hsq : ‖T ej‖ ^ 2 ≤ matrixOpNorm M ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (matrixOpNorm_nonneg M)).2
          (by simpa [hT_op, hej] using T.le_opNorm ej)
      refine le_trans ?_ hsq
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hval : (T ej).ofLp i = M i j := by
        change (Matrix.toEuclideanLin M ej).ofLp i = M i j
        simp [ej, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      rw [hval, Real.norm_eq_abs, sq_abs, sq]
    exact (Finset.sum_le_sum fun j _ ↦ hcol j).trans_eq (by simp [two_mul])
  calc Matrix.nuclearNorm M
      ≤ Real.sqrt 2 * (Real.sqrt 2 * matrixOpNorm M) :=
        h1.trans (mul_le_mul_of_nonneg_left hfrob (Real.sqrt_nonneg 2))
    _ = 2 * matrixOpNorm M := by rw [← mul_assoc, Real.mul_self_sqrt zero_le_two]

private def matrixExactDir (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if M = 1 then -1 else (exists_isExactLMO_matrixOpNorm 2 M).choose

private lemma isExactLMO_matrixExactDir (M : Matrix (Fin 2) (Fin 2) ℝ) :
    IsExactLMO matrixOpNorm M (matrixExactDir M) := by
  by_cases hM : M = 1
  · subst hM; simp only [matrixExactDir, ↓reduceIte]
    simpa using (isExactLMO_matrixOpNorm_of_svd (n := 2) 1 1 1 (fun _ ↦ 1)
      (fun _ ↦ zero_le_one) (by simp [Matrix.diagonal_one])).1
  · simp only [matrixExactDir, hM, ↓reduceIte]
    exact (exists_isExactLMO_matrixOpNorm 2 M).choose_spec

private def matrixInexactDir (δ : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  matrixExactDir M + δ • matrixExactDir 1

private lemma matrixOpNorm_one_fin_two : matrixOpNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [← Matrix.diagonal_one]; exact matrixOpNorm_diagonal_le _ zero_le_one fun _ ↦ by simp
  · let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
    let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ))
    have hTe₀ : T e₀ = e₀ := by ext i; simp [T, Matrix.toEuclideanLin]
    have hle := T.le_opNorm e₀
    rw [hTe₀, he₀, mul_one] at hle
    rwa [matrixOpNorm_def, TauCeti.UnitarilyInvariantSeminorm.opNorm_apply]

private lemma isInexactLMO_matrixInexactDir {δ : ℝ} (hδ : 0 ≤ δ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    IsInexactLMO matrixOpNorm M (matrixInexactDir δ M) δ := by
  refine isInexactLMO_iff.2 ⟨hδ, matrixExactDir M, isExactLMO_matrixExactDir M, ?_⟩
  have hdiff : matrixInexactDir δ M - matrixExactDir M = -(δ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    simp [matrixInexactDir, matrixExactDir]
  rw [hdiff, matrixOpNorm_neg, matrixOpNorm_smul, abs_of_nonneg hδ, matrixOpNorm_one_fin_two,
    mul_one]

/-- **Heterogeneous two-layer matrix + vector witness**: instantiates both the general layer-wise
convergence bound and the layer-wise adaptive iteration complexity guarantee on `ι = Fin 2` where
block `0` is `Matrix (Fin 2) (Fin 2) ℝ` equipped with `(matrixOpNorm, Matrix.nuclearNorm)`
(`L 0 = 2`, `δMax 0 = 1 / 2`) and block `1` is `EuclideanSpace ℝ (Fin 2)` equipped with
`(norm, norm)` (`L 1 = 1`, `δMax 1 = 1 / 4`), with nonzero initial iterate on both blocks and
strictly infeasible initial LMO outputs (`1 < matrixOpNorm (dHat 0 0)` and `1 < ‖dHat 0 1‖`). -/
theorem exists_heterogeneous_two_layer_witness :
    let pNorm : ∀ i : Fin 2, TwoLayerBlock i → ℝ :=
      fun | ⟨0, _⟩ => matrixOpNorm | ⟨_ + 1, _⟩ => norm
    let qNorm : ∀ i : Fin 2, TwoLayerBlock i → ℝ :=
      fun | ⟨0, _⟩ => Matrix.nuclearNorm | ⟨_ + 1, _⟩ => norm
    let L : Fin 2 → ℝ := ![2, 1]
    let δMax : Fin 2 → ℝ := ![1 / 2, 1 / 4]
    ∃ (f : (∀ i : Fin 2, TwoLayerBlock i) → ℝ)
      (gLayer : (∀ i : Fin 2, TwoLayerBlock i) → ∀ i : Fin 2, TwoLayerBlock i)
      (X dHat : ℕ → ∀ i : Fin 2, TwoLayerBlock i) (K : ℕ),
      (∀ i, TauCeti.IsDualNormPair (pNorm i) (qNorm i)) ∧
      1 ≤ K ∧ X 0 0 ≠ 0 ∧ X 0 1 ≠ 0 ∧
      1 < pNorm 0 (dHat 0 0) ∧ 1 < pNorm 1 (dHat 0 1) ∧
      (∀ Z, (0 : ℝ) ≤ f Z) ∧
      (∀ k < K, ∀ i, IsInexactLMO (pNorm i) (gLayer (X k) i) (dHat k i) (δMax i)) ∧
      (∀ k < K, ∀ i,
        X (k + 1) i = X k i + layerwiseAdaptiveStep qNorm L gLayer (X k) δMax i • dHat k i) ∧
      (∀ k < K, IsLayerwiseSmoothStep pNorm L f gLayer (X k) (X (k + 1))) ∧
      (∑ k ∈ Finset.range K, ∑ i : Fin 2,
          layerwiseAdaptiveStep qNorm L gLayer (X k) δMax i *
            qNorm i (gLayer (X k) i) * (1 - δMax i) ≤
        f (X 0) + (1 / 2) * ∑ k ∈ Finset.range K, ∑ i : Fin 2,
          L i * layerwiseAdaptiveStep qNorm L gLayer (X k) δMax i ^ 2 * (1 + δMax i) ^ 2) ∧
      (∃ k < K, ∑ i : Fin 2, qNorm i (gLayer (X k) i) ^ 2 / L i ≤ 1) := by
  intro pNorm qNorm L δMax
  let fBlock : ∀ i : Fin 2, TwoLayerBlock i → ℝ :=
    fun | ⟨0, _⟩ => fun A ↦ (1 / 2 : ℝ) * ‖A‖ ^ 2 | ⟨_ + 1, _⟩ => fun v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2
  let gBlock : ∀ i : Fin 2, TwoLayerBlock i → TwoLayerBlock i := fun _ z ↦ z
  let f : (∀ i : Fin 2, TwoLayerBlock i) → ℝ := fun Z ↦ ∑ i : Fin 2, fBlock i (Z i)
  let gLayer : (∀ i : Fin 2, TwoLayerBlock i) → ∀ i : Fin 2, TwoLayerBlock i :=
    fun Z i ↦ gBlock i (Z i)
  let x₁ : EuclideanSpace ℝ (Fin 2) :=
    (3 : ℝ) • EuclideanSpace.single 0 1 + (4 : ℝ) • EuclideanSpace.single 1 1
  let X₀ : ∀ i : Fin 2, TwoLayerBlock i := fun | ⟨0, _⟩ => 1 | ⟨_ + 1, _⟩ => x₁
  let dirStep : (∀ i : Fin 2, TwoLayerBlock i) → ∀ i : Fin 2, TwoLayerBlock i :=
    fun Z ↦ fun | ⟨0, _⟩ => matrixInexactDir (1 / 2) (Z 0)
                | ⟨_ + 1, _⟩ => euclidInexactDir (1 / 4) (Z 1)
  let K : ℕ := 243
  let X : ℕ → ∀ i : Fin 2, TwoLayerBlock i := fun k ↦
    Nat.recOn k X₀ fun _ Xk i ↦
      Xk i + layerwiseAdaptiveStep qNorm L gLayer Xk δMax i • dirStep Xk i
  let dHat : ℕ → ∀ i : Fin 2, TwoLayerBlock i := fun k ↦ dirStep (X k)
  have hd : ∀ i : Fin 2, TauCeti.IsDualNormPair (pNorm i) (qNorm i) :=
    Fin.forall_fin_two.2 ⟨isDualNormPair_matrixOpNorm_nuclear, TauCeti.isDualNormPair_norm⟩
  have hfBlock : ∀ i : Fin 2,
      IsGradientLipschitz (pNorm i) (qNorm i) (L i) (fBlock i) (gBlock i) :=
    Fin.forall_fin_two.2
      ⟨isGradientLipschitz_iff.2 ⟨by simp [L], fun A ↦ hasFDerivAt_half_norm_sq A, fun A B ↦ by
          simpa [L, gBlock, pNorm, qNorm] using matrixNuclearNorm_le_two_mul_matrixOpNorm (A - B)⟩,
       isGradientLipschitz_iff.2 ⟨by simp [L], fun v ↦ hasFDerivAt_half_norm_sq v,
          fun u v ↦ by simp [L, gBlock, pNorm, qNorm]⟩⟩
  have hf_low : ∀ Z : ∀ i : Fin 2, TwoLayerBlock i, (0 : ℝ) ≤ f Z := fun Z ↦ by
    have heq : f Z = (1 / 2 : ℝ) * ‖Z 0‖ ^ 2 + (1 / 2 : ℝ) * ‖Z 1‖ ^ 2 :=
      Fin.sum_univ_two (fun i ↦ fBlock i (Z i))
    rw [heq]; positivity
  have hX00_ne : X 0 0 ≠ 0 := fun h ↦ by
    have hop : matrixOpNorm (X 0 0) = 1 := matrixOpNorm_one_fin_two
    rw [h, matrixOpNorm_zero] at hop; norm_num at hop
  have hx₁_ne : x₁ ≠ 0 := fun h0 ↦ by
    have : x₁ 0 = 0 := by simp [h0]
    have : x₁ 0 = 3 := by simp [x₁]
    linarith
  have hdHat00 : 1 < pNorm 0 (dHat 0 0) := by
    have hd0 : dHat 0 0 = -((3 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
      change matrixInexactDir (1 / 2) 1 = _
      simp only [matrixInexactDir, matrixExactDir, ↓reduceIte]
      ext i j; by_cases hij : i = j <;> simp [hij]; ring
    change 1 < matrixOpNorm (dHat 0 0)
    rw [hd0, matrixOpNorm_neg, matrixOpNorm_smul, matrixOpNorm_one_fin_two]; norm_num
  have hdHat01 : 1 < pNorm 1 (dHat 0 1) := by
    have hd1 : dHat 0 1 = (5 / 4 : ℝ) • euclidExactDir x₁ := by
      change euclidInexactDir (1 / 4) x₁ = _
      simp only [euclidInexactDir, hx₁_ne, ↓reduceIte]; norm_num
    change 1 < ‖dHat 0 1‖
    rw [hd1, norm_smul, Real.norm_eq_abs, norm_euclidExactDir hx₁_ne]; norm_num
  have hlmo : ∀ k < K, ∀ i : Fin 2,
      IsInexactLMO (pNorm i) (gLayer (X k) i) (dHat k i) (δMax i) := fun k _ ↦
    Fin.forall_fin_two.2 ⟨isInexactLMO_matrixInexactDir (by norm_num) (X k 0),
      isInexactLMO_euclidInexactDir (by norm_num) (X k 1)⟩
  have hsmooth : ∀ k < K, IsLayerwiseSmoothStep pNorm L f gLayer (X k) (X (k + 1)) :=
    fun k _ ↦ isLayerwiseSmoothStep_separable hd hfBlock (fun _ ↦ rfl) (X k) (X (k + 1))
  have hL_pos : ∀ i : Fin 2, 0 < L i := Fin.forall_fin_two.2 ⟨by simp [L], by simp [L]⟩
  have hδMax_mem : ∀ i : Fin 2, δMax i ∈ Set.Ico (0 : ℝ) 1 :=
    Fin.forall_fin_two.2 ⟨⟨by simp [δMax], by simp [δMax]; norm_num⟩,
      ⟨by simp [δMax], by simp [δMax]; norm_num⟩⟩
  have hγ_nn : ∀ k < K, ∀ i : Fin 2, 0 ≤ layerwiseAdaptiveStep qNorm L gLayer (X k) δMax i :=
    fun k _ i ↦ div_nonneg (mul_nonneg ((hd i).nonneg_right _)
      (sub_nonneg.2 (hδMax_mem i).2.le)) (mul_nonneg (hL_pos i).le (sq_nonneg _))
  have hgen := layerwise_general_convergence_bound (fStar := 0) hd hf_low
    (fun i ↦ (hL_pos i).le) hγ_nn hlmo (fun _ _ _ ↦ rfl) hsmooth
  rw [sub_zero] at hgen
  have hfX0 : f (X 0) = 27 / 2 := by
    have heq : f (X 0) = (1 / 2 : ℝ) * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖x₁‖ ^ 2 := Fin.sum_univ_two (fun i ↦ fBlock i (X 0 i))
    have h0 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 = 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
        Fin.sum_univ_two, Fin.sum_univ_two]; norm_num
    have h1 : ‖x₁‖ ^ 2 = 25 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [x₁]; norm_num
    rw [heq, h0, h1]; norm_num
  have hsup_le : Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin 2 ↦ (1 + δMax j) ^ 2 / (1 - δMax j) ^ 2) ≤ 9 := by
    refine (Finset.sup'_le_iff Finset.univ_nonempty _).2 fun j _ ↦ ?_
    fin_cases j <;> simp [δMax] <;> norm_num
  have hcomp : (2 * (f (X 0) - 0) / (1 : ℝ) ^ 2) * Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin 2 ↦ (1 + δMax j) ^ 2 / (1 - δMax j) ^ 2) ≤ (K : ℝ) := by
    rw [hfX0]
    exact (mul_le_mul_of_nonneg_left hsup_le
      (by norm_num : (0 : ℝ) ≤ 2 * (27 / 2 - 0) / 1 ^ 2)).trans (by norm_num [K])
  obtain ⟨_, hex⟩ := layerwise_adaptive_iteration_complexity (fStar := 0) (ε := 1)
    hd hf_low hL_pos hδMax_mem zero_lt_one (by decide) (fun _ _ _ ↦ le_rfl)
    hlmo (fun _ _ _ ↦ rfl) hsmooth hcomp
  rw [one_pow] at hex
  exact ⟨f, gLayer, X, dHat, K, hd, by decide, hX00_ne, hx₁_ne, hdHat00, hdHat01,
    hf_low, hlmo, fun _ _ _ ↦ rfl, hsmooth, hgen, hex⟩

end NonVacuity

end Papers.arxiv_2510_19933
