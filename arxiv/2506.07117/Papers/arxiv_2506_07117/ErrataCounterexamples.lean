module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jintao Yu, Hongjin He, "A Triple-Bregman
   Balanced Primal-Dual Algorithm for Saddle Point Problems", arXiv:2506.07117 (v1),
   https://arxiv.org/abs/2506.07117. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2506.07117/README.md.
-/

public import Papers.arxiv_2506_07117.Defs

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Genuine Euclidean Counterexamples for Compiled Errata in `arXiv:2506.07117v1`

This module formalizes genuine Euclidean counterexamples on `ℝ` (a complete, proper real Hilbert
space) for the compiled mathematical discrepancies documented in `README.md#formalization-notes` for
Jintao Yu and
Hongjin He, *"A Triple-Bregman Balanced Primal-Dual Algorithm for Saddle Point Problems"*
(`arXiv:2506.07117v1`), under standard Lean axioms. Every counterexample verifies all standing
assumptions of Sections 1–2 (`X, Y` nonempty closed convex, `f, g` proper closed convex, `A`
continuous linear, `1`-strongly convex smooth Euclidean Bregman kernels `z ↦ (1 / 2) * ‖z‖ ^ 2`,
genuine saddle point `(xHat, yHat)` on `X × Y`, and valid `IsTBDASeq` /
`IsImprovedTBDASeqWithBeta` / `IsAccelTBDASeq` trajectories).

## Main declarations

- `Papers.«arxiv-2506.07117».errata_thm3_4_missing_dissipative_counterexample`: refutes Theorem 3.4
  (`\eqref{eq22}`) when no step-size / nonnegativity condition on `tbdaDissipativeTerm` is assumed
  (`5 / 32 > 1 / 20` at `N = 1`).
- `Papers.«arxiv-2506.07117».errata_thm4_1_missing_inv_beta0_counterexample`: refutes the printed
  bound `\eqref{eq26}` in Theorem 4.1 when `β₀ = 1 / 10 < 1` due to the omitted `1 / β₀` factor on
  `μ * D_ψ(xHat, x 0)` (`1 / 8 > 1 / 20` at `N = 1`, simultaneously for `improvedBeta` and
  `improvedBetaMin`).
- `Papers.«arxiv-2506.07117».errata_alg2_min_rule_divergence`: proves that under the printed `min`
  update `\eqref{ubeta}` (`improvedBetaMin`), `1 / β_k → +∞` for all `μ, ρ₁, p, β₀ > 0`, refuting
  Remark 4.2's boundedness (`1 / β_k < 2`) and finite-time stabilization claims.
- `Papers.«arxiv-2506.07117».errata_alg2_min_rule_rate_counterexample`: refutes Theorem 4.1
  (`\eqref{eq26}`) under `improvedBetaMin` even when `β₀ = 100 ≥ 1` and `ρ₁ * σ ≤ μ`.
- `Papers.«arxiv-2506.07117».errata_thm4_1_large_sigma_counterexample`: refutes Theorem 4.1
  (`\eqref{eq26}`) even under the repaired `max` schedule `improvedBeta` with `β₀ = 1` when the
  extrapolation bound `ρ₁ * σ ≤ μ` fails (`7199161 / 2695842 > 105 / 58` at `N = 2`).
- `Papers.«arxiv-2506.07117».errata_thm4_3_large_sigma_counterexample`: refutes Theorem 4.3
  (`\eqref{eq27}`) when `(ω - 1) * σ > 1` (`8408 / 441 > 21 / 4` at `N = 2`).

## Source correspondence

Read against `TBDA_0605.tex` (`arXiv:2506.07117v1`):
- Theorem 3.4 (`\eqref{eq22}`, `TBDA_0605.tex:737–743`):
  `errata_thm3_4_missing_dissipative_counterexample`.
- Algorithm 2 (`\eqref{ubeta}`, `TBDA_0605.tex:788`), Theorem 4.1 (`\label{thm3}`, `\eqref{eq26}`,
  `TBDA_0605.tex:796–811`), and Remark 4.2 (`TBDA_0605.tex:877–883`):
  `errata_thm4_1_missing_inv_beta0_counterexample`, `errata_alg2_min_rule_divergence`,
  `errata_alg2_min_rule_rate_counterexample`, `errata_thm4_1_large_sigma_counterexample`.
- Algorithm 3 (`\label{alg3}`, `TBDA_0605.tex:888–900`) and Theorem 4.3 (`\eqref{dsc}`,
  `\eqref{eq27}`, `TBDA_0605.tex:904–918`): `errata_thm4_3_large_sigma_counterexample`.

## Formalization notes

Compiles genuine Euclidean counterexamples accompanying the sharp repaired theorems in
`Convergence.lean` and `AcceleratedVariants.lean`; see `README.md#formalization-notes` for full
details.
-/

public section

open Filter Set Optimization
open scoped BigOperators Gradient InnerProductSpace Topology

namespace Papers.arxiv_2506_07117

/-! ### Private Euclidean and piecewise-quadratic helpers on `ℝ` -/

section Helpers

private lemma bregmanDivergence_half_sq_real (u v : ℝ) :
    bregmanDivergence (fun z : ℝ ↦ (1 / 2) * ‖z‖ ^ 2) u v = (1 / 2) * (u - v) ^ 2 := by
  rw [bregmanDivergence_half_norm_sq, Real.norm_eq_abs, sq_abs]

private lemma strongConvexOn_half_sq_real :
    StrongConvexOn (Set.univ : Set ℝ) 1 (fun z : ℝ ↦ (1 / 2) * ‖z‖ ^ 2) :=
  strongConvexOn_half_norm_sq convex_univ

private lemma differentiable_half_sq_real :
    Differentiable ℝ (fun z : ℝ ↦ (1 / 2) * ‖z‖ ^ 2) :=
  fun z ↦ (hasFDerivAt_half_norm_sq z).differentiableAt

private abbrev pwQuad (a b c x : ℝ) : ℝ :=
  a * max 0 (-x) + b * max 0 x + c * x ^ 2

private lemma continuous_pwQuad (a b c : ℝ) : Continuous (pwQuad a b c) := by
  unfold pwQuad; fun_prop

private lemma pwQuad_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (x : ℝ) :
    0 ≤ pwQuad a b c x := by
  dsimp [pwQuad]; positivity

private lemma convexOn_pwQuad {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ConvexOn ℝ Set.univ (pwQuad a b c) := by
  refine ⟨convex_univ, fun u _ v _ t₁ t₂ ht₁ ht₂ ht ↦ ?_⟩
  simp only [pwQuad, smul_eq_mul]
  have hm1 : max (0 : ℝ) (-(t₁ * u + t₂ * v)) ≤ t₁ * max 0 (-u) + t₂ * max 0 (-v) := by
    refine max_le (by positivity) ?_
    rw [show -(t₁ * u + t₂ * v) = t₁ * (-u) + t₂ * (-v) by ring]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right 0 (-u)) ht₁)
      (mul_le_mul_of_nonneg_left (le_max_right 0 (-v)) ht₂)
  have hm2 : max (0 : ℝ) (t₁ * u + t₂ * v) ≤ t₁ * max 0 u + t₂ * max 0 v :=
    max_le (by positivity) (add_le_add (mul_le_mul_of_nonneg_left (le_max_right 0 u) ht₁)
      (mul_le_mul_of_nonneg_left (le_max_right 0 v) ht₂))
  have hsq : (t₁ * u + t₂ * v) ^ 2 ≤ t₁ * u ^ 2 + t₂ * v ^ 2 := by
    have hid : t₁ * u ^ 2 + t₂ * v ^ 2 - (t₁ * u + t₂ * v) ^ 2 =
        (t₁ + t₂) * (t₁ * u ^ 2 + t₂ * v ^ 2) - (t₁ * u + t₂ * v) ^ 2 -
          (t₁ + t₂ - 1) * (t₁ * u ^ 2 + t₂ * v ^ 2) := by ring
    have hdiff : (t₁ + t₂) * (t₁ * u ^ 2 + t₂ * v ^ 2) - (t₁ * u + t₂ * v) ^ 2 =
        t₁ * t₂ * (u - v) ^ 2 := by ring
    rw [ht] at hid
    nlinarith [sq_nonneg (u - v), mul_nonneg ht₁ ht₂]
  linarith [mul_le_mul_of_nonneg_left hm1 ha, mul_le_mul_of_nonneg_left hm2 hb,
    mul_le_mul_of_nonneg_left hsq hc]

private lemma convexOn_half_sq_real : ConvexOn ℝ (Set.univ : Set ℝ) (fun x : ℝ ↦ (1 / 2) * x ^ 2) :=
  (convexOn_pwQuad (a := 0) (b := 0) (c := 1 / 2) le_rfl le_rfl (by norm_num)).congr
    fun x _ ↦ by simp [pwQuad]

private lemma convexOn_half_norm_sq_real :
    ConvexOn ℝ (Set.univ : Set ℝ) (fun z : ℝ ↦ (1 / 2) * ‖z‖ ^ 2) :=
  convexOn_half_sq_real.congr fun z _ ↦ by simp [Real.norm_eq_abs, sq_abs]

private lemma relStrongConvex_pwQuad {a b c ρ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : ρ / 2 ≤ c) :
    IsRelativelyStronglyConvexOn Set.univ ρ (fun z : ℝ ↦ (1 / 2) * ‖z‖ ^ 2) (pwQuad a b c) := by
  refine isRelativelyStronglyConvexOn_of_convexOn_sub convex_univ ?_
    fun x _ ↦ differentiable_half_sq_real x
  refine (convexOn_pwQuad ha hb (show 0 ≤ c - ρ / 2 by linarith)).congr fun x _ ↦ ?_
  simp only [pwQuad, Real.norm_eq_abs, sq_abs]; ring

private lemma isProper_coe_real (h : ℝ → ℝ) : TauCeti.IsProper (fun x : ℝ ↦ (h x : EReal)) :=
  TauCeti.isProper_iff.mpr ⟨fun x ↦ EReal.coe_ne_bot (h x), ⟨0, EReal.coe_ne_top (h 0)⟩⟩

private lemma isSaddlePointOn_zero_coupling {f g : ℝ → ℝ} (hf0 : f 0 = 0) (hf : ∀ x, 0 ≤ f x)
    (hg0 : g 0 = 0) (hg : ∀ y, 0 ≤ g y) :
    IsSaddlePointOn Set.univ Set.univ (saddleLagrangian f g (0 : ℝ →L[ℝ] ℝ)) 0 0 := by
  intro x _ y _
  simp only [saddleLagrangian_apply, zero_apply, inner_zero_left, hf0, hg0]
  linarith [hf x, hg y]

private lemma isMinOn_dual_half_sq_zero {τ_w : ℝ} (hτ : 0 ≤ τ_w) (xAnchor : ℝ) :
    IsMinOn (dualSubproblemObj (fun y : ℝ ↦ (1 / 2) * y ^ 2) (0 : ℝ →L[ℝ] ℝ)
      (fun z : ℝ ↦ (1 / 2) * ‖z‖ ^ 2) τ_w xAnchor 0) Set.univ 0 := by
  intro y _
  change dualSubproblemObj _ _ _ _ _ _ 0 ≤ dualSubproblemObj _ _ _ _ _ _ y
  simp only [dualSubproblemObj_apply, zero_apply, inner_zero_left, sub_zero,
    bregmanDivergence_half_sq_real]
  linarith [show 0 ≤ (1 / 2) * y ^ 2 + τ_w * (1 / 2 * y ^ 2) by positivity]

private lemma dissipative_zero_dual_thm4_1 {σ γ μ τ_w ρ₁ c₁ c₂ c₃ x_k x_next : ℝ}
    (hμ : 0 ≤ μ) (hσ : 0 ≤ σ) (hρ₁ : 0 ≤ ρ₁) (hc₁ : c₁ ≤ μ * (1 + σ)) :
    let q : ℝ → ℝ := fun z ↦ (1 / 2) * ‖z‖ ^ 2
    c₁ * bregmanDivergence q x_next x_k + c₂ * bregmanDivergence q 0 0 +
        c₃ * bregmanDivergence q 0 0 ≤
      tbdaDissipativeTerm (0 : ℝ →L[ℝ] ℝ) q q q σ γ μ τ_w x_k x_next 0 0 0 +
        σ * ρ₁ * bregmanDivergence q x_k x_next := by
  intro q; rw [tbdaDissipativeTerm_def]
  simp only [bregmanDivergence_self, mul_zero, add_zero, sub_zero, inner_zero_right, q,
    bregmanDivergence_half_sq_real]
  linarith [mul_nonneg (show 0 ≤ μ * (1 + σ) - c₁ by linarith)
      (show 0 ≤ (1 / 2 : ℝ) * (x_next - x_k) ^ 2 by positivity),
    mul_nonneg (show 0 ≤ μ * σ + σ * ρ₁ by positivity)
      (show 0 ≤ (1 / 2 : ℝ) * (x_k - x_next) ^ 2 by positivity)]

private lemma dissipative_zero_dual_thm4_3 {σ γ μ τ_w ρ₁ ρ₂ c₁ c₂ c₃ x_k x_next : ℝ}
    (hμ : 0 ≤ μ) (hσ : 0 ≤ σ) (hρ₁ : 0 ≤ ρ₁) (hc₁ : c₁ ≤ μ * (1 + σ)) :
    let q : ℝ → ℝ := fun z ↦ (1 / 2) * ‖z‖ ^ 2
    c₁ * bregmanDivergence q x_next x_k + c₂ * bregmanDivergence q 0 0 +
        c₃ * bregmanDivergence q 0 0 ≤
      tbdaDissipativeTerm (0 : ℝ →L[ℝ] ℝ) q q q σ γ μ τ_w x_k x_next 0 0 0 +
        σ * ρ₁ * bregmanDivergence q x_k x_next + ρ₂ * bregmanDivergence q 0 0 :=
  (dissipative_zero_dual_thm4_1 (γ := γ) (τ_w := τ_w) (c₂ := c₂) (c₃ := c₃)
    (x_k := x_k) (x_next := x_next) hμ hσ hρ₁ hc₁).trans_eq (by simp)

private lemma sum_Icc_one_one (u : ℕ → ℝ) : ∑ k ∈ Finset.Icc 1 1, u k = u 1 := by simp

private lemma sum_Icc_one_two (u : ℕ → ℝ) : ∑ k ∈ Finset.Icc 1 2, u k = u 1 + u 2 := by
  rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]

private lemma improvedBetaMin_pos {μ ρ₁ p β₀ : ℝ} (hμ : 0 < μ) (hρ₁ : 0 < ρ₁) (hp : 0 < p)
    (hβ₀ : 0 < β₀) : ∀ k : ℕ, 0 < improvedBetaMin μ ρ₁ p β₀ k
  | 0 => by simpa using hβ₀
  | k + 1 => by
    rw [improvedBetaMin_succ]
    exact lt_min (div_pos (mul_pos hμ (improvedBetaMin_pos hμ hρ₁ hp hβ₀ k)) (by linarith))
      (one_div_pos.mpr hp)

private lemma standing_zero_coupling_half_sq {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ Set.univ f)
    (hf_cont : Continuous f) (hf0 : f 0 = 0) (hf_nn : ∀ x, 0 ≤ f x) :
    let X : Set ℝ := Set.univ
    let g : ℝ → ℝ := fun y ↦ (1 / 2) * y ^ 2
    let q : ℝ → ℝ := fun z ↦ (1 / 2) * ‖z‖ ^ 2
    X.Nonempty ∧ IsClosed X ∧ Convex ℝ X ∧
      ConvexOn ℝ X f ∧ LowerSemicontinuousOn f X ∧ Continuous f ∧
      TauCeti.IsProper (fun x : ℝ ↦ (f x : EReal)) ∧
      ConvexOn ℝ X g ∧ LowerSemicontinuousOn g X ∧ Continuous g ∧
      TauCeti.IsProper (fun y : ℝ ↦ (g y : EReal)) ∧
      StrongConvexOn X 1 q ∧ ConvexOn ℝ X q ∧ Differentiable ℝ q ∧
      (0 : ℝ) ∈ X ∧ IsSaddlePointOn X X (saddleLagrangian f g (0 : ℝ →L[ℝ] ℝ)) 0 0 := by
  intro X g q
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  exact ⟨univ_nonempty, isClosed_univ, convex_univ,
    hf_cvx, hf_cont.continuousOn.lowerSemicontinuousOn, hf_cont, isProper_coe_real f,
    convexOn_half_sq_real, hg_cont.continuousOn.lowerSemicontinuousOn, hg_cont,
    isProper_coe_real g, strongConvexOn_half_sq_real, convexOn_half_norm_sq_real,
    differentiable_half_sq_real, trivial,
    isSaddlePointOn_zero_coupling hf0 hf_nn (by norm_num [g]) (fun v ↦ by dsimp [g]; positivity)⟩

end Helpers

/-! ### 1. Counterexample to Theorem 3.4 (`\eqref{eq22}`) without a dissipative step-size bound -/

/-- **Counterexample to Theorem 3.4 (`\eqref{eq22}`, `TBDA_0605.tex:737–743`)**: on `X = Y = ℝ`
with `f(x) = g(x) = (1 / 2) * x ^ 2`, `A = id`, `φ = ψ = φ₂ = (1 / 2) * ‖·‖ ^ 2`, saddle point
`(0, 0)`, `σ = γ = μ = 1`, `τ = 1 / 10`, and `(x 0, y 0) = (0, 1)`, every standing assumption and
`IsTBDASeq` hold, whereas at `N = 1` the ergodic primal-dual gap is `5 / 32 > 1 / 20`. -/
theorem errata_thm3_4_missing_dissipative_counterexample :
    let X : Set ℝ := Set.univ
    let f : ℝ → ℝ := fun x ↦ (1 / 2) * x ^ 2
    let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let q : ℝ → ℝ := fun z ↦ (1 / 2) * ‖z‖ ^ 2
    let (σ, γ, μ, τ) : ℝ × ℝ × ℝ × ℝ := (1, 1, 1, 1 / 10)
    X.Nonempty ∧ IsClosed X ∧ Convex ℝ X ∧
      ConvexOn ℝ X f ∧ LowerSemicontinuousOn f X ∧ Continuous f ∧
      TauCeti.IsProper (fun x : ℝ ↦ (f x : EReal)) ∧
      StrongConvexOn X 1 q ∧ ConvexOn ℝ X q ∧ Differentiable ℝ q ∧
      0 < σ ∧ 0 < γ ∧ 0 < μ ∧ 0 < τ ∧ 0 < (1 : ℕ) ∧
      (0 : ℝ) ∈ X ∧ IsSaddlePointOn X X (saddleLagrangian f f A) 0 0 ∧
      ∃ x yTilde xBar y : ℕ → ℝ,
        x 0 = 0 ∧ y 0 = 1 ∧
        IsTBDASeq X X f f A q q q σ γ μ τ x yTilde xBar y ∧
        primalDualGap f f A 0 0 (ergodicPrimal σ x 1) (ergodicDual yTilde 1) = 5 / 32 ∧
        (1 / (1 : ℝ)) * (μ * bregmanDivergence q 0 (x 0) +
          τ * bregmanDivergence q 0 (y 0) + σ * primalGap f A 0 0 (x 0)) = 1 / 20 ∧
        (1 / (1 : ℝ)) * (μ * bregmanDivergence q 0 (x 0) +
          τ * bregmanDivergence q 0 (y 0) + σ * primalGap f A 0 0 (x 0)) <
          primalDualGap f f A 0 0 (ergodicPrimal σ x 1) (ergodicDual yTilde 1) := by
  intro X f A q
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hsad : IsSaddlePointOn X X (saddleLagrangian f f A) 0 0 := by
    intro u _ v _
    simp only [saddleLagrangian_apply, map_zero, inner_zero_left, inner_zero_right, f]
    nlinarith [sq_nonneg u, sq_nonneg v]
  refine ⟨univ_nonempty, isClosed_univ, convex_univ,
    convexOn_half_sq_real, hf_cont.continuousOn.lowerSemicontinuousOn, hf_cont,
    isProper_coe_real f, strongConvexOn_half_sq_real, convexOn_half_norm_sq_real,
    differentiable_half_sq_real, zero_lt_one, zero_lt_one, zero_lt_one, by norm_num, by decide,
    trivial, hsad, ?_⟩
  have hstep0 : IsTBDAStep X X f f A q q q 1 1 1 (1 / 10) 0 1 (1 / 2) (-1 / 4) (-1 / 2)
      (-4 / 11) := by
    rw [isTBDAStep_iff]
    refine ⟨trivial, fun u _ ↦ ?_, trivial, fun u _ ↦ ?_, by norm_num, trivial, fun u _ ↦ ?_⟩
    · change dualSubproblemObj f A q 1 0 1 (1 / 2) ≤ dualSubproblemObj f A q 1 0 1 u
      simp only [dualSubproblemObj_apply, A, ContinuousLinearMap.id_apply, inner_zero_left,
        q, bregmanDivergence_half_sq_real, f]
      nlinarith [sq_nonneg (u - 1 / 2)]
    · change primalSubproblemObj f A q 1 (1 / 2) 0 (-1 / 4) ≤
        primalSubproblemObj f A q 1 (1 / 2) 0 u
      simp only [primalSubproblemObj_apply, A, ContinuousLinearMap.id_apply, RCLike.inner_apply,
        conj_trivial, q, bregmanDivergence_half_sq_real, f]
      nlinarith [sq_nonneg (u + 1 / 4)]
    · change dualSubproblemObj f A q (1 / 10) (-1 / 2) 1 (-4 / 11) ≤
        dualSubproblemObj f A q (1 / 10) (-1 / 2) 1 u
      simp only [dualSubproblemObj_apply, A, ContinuousLinearMap.id_apply, RCLike.inner_apply,
        conj_trivial, q, bregmanDivergence_half_sq_real, f]
      nlinarith [sq_nonneg (u + 4 / 11)]
  let tail := tbdaSeq X X f f A q q q 1 1 1 (1 / 10) (-1 / 4) (-4 / 11)
  have htail := isTBDASeq_tbdaSeq isClosed_univ convex_univ isClosed_univ convex_univ
    convexOn_half_sq_real hf_cont.continuousOn.lowerSemicontinuousOn
    convexOn_half_sq_real hf_cont.continuousOn.lowerSemicontinuousOn A
    strongConvexOn_half_sq_real differentiable_half_sq_real.continuous.continuousOn zero_lt_one
    strongConvexOn_half_sq_real differentiable_half_sq_real.continuous.continuousOn zero_lt_one
    strongConvexOn_half_sq_real differentiable_half_sq_real.continuous.continuousOn zero_lt_one
    1 zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 1 / 10)
    (mem_univ (-1 / 4 : ℝ)) (mem_univ (-4 / 11 : ℝ))
  let x : ℕ → ℝ | 0 => 0 | k + 1 => (tail k).1
  let y : ℕ → ℝ | 0 => 1 | k + 1 => (tail k).2.2.2
  let yTilde : ℕ → ℝ | 0 => 1 | 1 => 1 / 2 | k + 2 => (tail (k + 1)).2.1
  let xBar : ℕ → ℝ | 0 => 0 | 1 => -1 / 2 | k + 2 => (tail (k + 1)).2.2.1
  have hx1 : x 1 = -1 / 4 := by simp [x, tail, tbdaSeq_zero]
  have hergP : ergodicPrimal 1 x 1 = -1 / 4 := by
    rw [ergodicPrimal_apply, sum_Icc_one_one, hx1]; norm_num
  have hergD : ergodicDual yTilde 1 = 1 / 2 := by
    rw [ergodicDual_apply, sum_Icc_one_one]; norm_num [yTilde]
  have hgap : primalDualGap f f A 0 0 (ergodicPrimal 1 x 1) (ergodicDual yTilde 1) = 5 / 32 := by
    rw [hergP, hergD, primalDualGap_eq_saddleLagrangian_sub]
    simp only [saddleLagrangian_apply, map_zero, inner_zero_left, inner_zero_right, f]; norm_num
  have hrhs : (1 / (1 : ℝ)) * (1 * bregmanDivergence q 0 (x 0) +
      (1 / 10) * bregmanDivergence q 0 (y 0) + 1 * primalGap f A 0 0 (x 0)) = 1 / 20 := by
    change (1 / (1 : ℝ)) * (1 * bregmanDivergence q 0 0 +
      (1 / 10) * bregmanDivergence q 0 1 + 1 * primalGap f A 0 0 0) = 1 / 20
    rw [primalGap_self, bregmanDivergence_self, bregmanDivergence_half_sq_real]; norm_num
  refine ⟨x, yTilde, xBar, y, rfl, rfl, ?_, hgap, hrhs, by rw [hgap, hrhs]; norm_num⟩
  rw [isTBDASeq_iff]; refine ⟨trivial, trivial, fun k ↦ ?_⟩
  cases k with
  | zero => simpa [x, y, yTilde, xBar, tail, tbdaSeq_zero] using hstep0
  | succ m => exact (isTBDASeq_iff.mp htail).2.2 m

/-! ### 2a. Counterexample to Theorem 4.1 (`\eqref{eq26}`) when `β₀ < 1` -/

/-- **Counterexample to Theorem 4.1 (`\eqref{eq26}`, `TBDA_0605.tex:796–811`) for `β₀ < 1`**: with
`β₀ = 1 / 10`, `σ = 0`, `μ = γ = ρ₁ = p = 1`, `A = 0`, `f(x) = g(x) = (1 / 2) * x ^ 2`,
`(x 0, y 0) = (1, 0)`, and `N = 1`, all hypotheses of Theorem 4.1 hold for both `improvedBeta` and
`improvedBetaMin`, yet `primalDualGap = 1 / 8 > 1 / 20 = RHS` due to the omitted `1 / β₀` factor. -/
theorem errata_thm4_1_missing_inv_beta0_counterexample :
    let X : Set ℝ := Set.univ
    let f : ℝ → ℝ := fun x ↦ (1 / 2) * x ^ 2
    let A : ℝ →L[ℝ] ℝ := 0
    let q : ℝ → ℝ := fun z ↦ (1 / 2) * ‖z‖ ^ 2
    let (σ, γ, μ, ρ₁, p, β₀) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ := (0, 1, 1, 1, 1, 1 / 10)
    let βMax : ℕ → ℝ := improvedBeta μ ρ₁ p β₀
    let βMin : ℕ → ℝ := improvedBetaMin μ ρ₁ p β₀
    X.Nonempty ∧ IsClosed X ∧ Convex ℝ X ∧ ConvexOn ℝ X f ∧ LowerSemicontinuousOn f X ∧
      Continuous f ∧ TauCeti.IsProper (fun x : ℝ ↦ (f x : EReal)) ∧
      IsRelativelyStronglyConvexOn X ρ₁ q f ∧ StrongConvexOn X 1 q ∧ ConvexOn ℝ X q ∧
      Differentiable ℝ q ∧ 0 < γ ∧ 0 < μ ∧ 0 < ρ₁ ∧ 0 ≤ σ ∧ 0 < p ∧ p < 2 ∧ 0 < β₀ ∧
      ρ₁ * σ ≤ μ ∧ 0 < (1 : ℕ) ∧ (0 : ℝ) ∈ X ∧ IsSaddlePointOn X X (saddleLagrangian f f A) 0 0 ∧
      ∃ (x yTilde xBar y : ℕ → ℝ) (c₁ c₂ c₃ : ℝ), x 0 = 1 ∧ y 0 = 0 ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
        IsImprovedTBDASeqWithBeta X X f f A q q q σ γ μ βMax x yTilde xBar y ∧
        IsImprovedTBDASeqWithBeta X X f f A q q q σ γ μ βMin x yTilde xBar y ∧
        (∀ β ∈ ({βMax, βMin} : Set (ℕ → ℝ)),
          (∀ k : ℕ, c₁ * bregmanDivergence q (x (k + 1)) (x k) +
              c₂ * bregmanDivergence q (y (k + 1)) (yTilde (k + 1)) +
              c₃ * bregmanDivergence q (yTilde (k + 1)) (y k) ≤
            tbdaDissipativeTerm A q q q σ γ μ (γ * β k) (x k) (x (k + 1)) (y k)
              (yTilde (k + 1)) (y (k + 1)) + σ * ρ₁ * bregmanDivergence q (x k) (x (k + 1))) ∧
          primalDualGap f f A 0 0 (improvedErgodicPrimal σ β x xBar 1)
            (improvedErgodicDual β yTilde 1) = 1 / 8 ∧
          (1 / improvedTimeSum β 1) * (β₀ * γ * bregmanDivergence q 0 (y 0) +
            μ * bregmanDivergence q 0 (x 0) + (1 / β₀) * σ * primalGap f A 0 0 (x 0)) = 1 / 20 ∧
          (1 / improvedTimeSum β 1) * (β₀ * γ * bregmanDivergence q 0 (y 0) +
            μ * bregmanDivergence q 0 (x 0) + (1 / β₀) * σ * primalGap f A 0 0 (x 0)) <
            primalDualGap f f A 0 0 (improvedErgodicPrimal σ β x xBar 1)
              (improvedErgodicDual β yTilde 1)) := by
  intro X f A q; dsimp only
  let βMax : ℕ → ℝ := improvedBeta 1 1 1 (1 / 10)
  let βMin : ℕ → ℝ := improvedBetaMin 1 1 1 (1 / 10)
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hst := standing_zero_coupling_half_sq convexOn_half_sq_real hf_cont (by norm_num [f])
    (fun u ↦ mul_nonneg (by norm_num) (sq_nonneg u))
  have hf_pw : f = pwQuad 0 0 (1 / 2) := funext fun x ↦ by simp [f, pwQuad]
  have hf_rel : IsRelativelyStronglyConvexOn X 1 q f :=
    hf_pw ▸ relStrongConvex_pwQuad le_rfl le_rfl (by norm_num)
  rcases hst with ⟨hXne, hXcl, hXcvx, hf_cvx, hf_lsc, _, hf_prop, _, _, _, _,
    hq_sc, hq_cvx, hq_diff, h0X, hsad⟩
  refine ⟨hXne, hXcl, hXcvx, hf_cvx, hf_lsc, hf_cont, hf_prop, hf_rel, hq_sc, hq_cvx, hq_diff,
    zero_lt_one, zero_lt_one, zero_lt_one, le_rfl, zero_lt_one, by norm_num, by norm_num,
    by norm_num, by decide, h0X, hsad, ?_⟩
  let x : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  let z0 : ℕ → ℝ := fun _ ↦ 0
  have hseq_of_nn : ∀ {β : ℕ → ℝ}, (∀ k, 0 ≤ β k) →
      IsImprovedTBDASeqWithBeta X X f f A q q q 0 1 1 β x z0 x z0 := by
    intro β hβ; rw [isImprovedTBDASeqWithBeta_iff]
    refine ⟨trivial, trivial, fun k ↦ isTBDAStep_iff.mpr
      ⟨trivial, isMinOn_dual_half_sq_zero zero_le_one (x k), trivial, fun u _ ↦ ?_,
        by simp, trivial, isMinOn_dual_half_sq_zero (mul_nonneg zero_le_one (hβ k)) _⟩⟩
    change primalSubproblemObj f A q 1 0 (x k) (x (k + 1)) ≤ primalSubproblemObj f A q 1 0 (x k) u
    simp only [primalSubproblemObj_apply, A, zero_apply, inner_zero_left,
      q, bregmanDivergence_half_sq_real, f]
    rw [show x (k + 1) = x k * (1 / 2) from pow_succ (1 / 2 : ℝ) k]
    nlinarith [sq_nonneg (u - x k * (1 / 2))]
  have hβMax_nn : ∀ k : ℕ, 0 ≤ βMax k := fun k ↦ by
    cases k with
    | zero => rw [show βMax 0 = 1 / 10 from improvedBeta_zero 1 1 1 (1 / 10)]; norm_num
    | succ m =>
      dsimp [βMax]; rw [improvedBeta_succ]; exact le_trans (by norm_num) (le_max_right _ _)
  have hβMin_nn : ∀ k : ℕ, 0 ≤ βMin k := fun k ↦
    (improvedBetaMin_pos zero_lt_one zero_lt_one zero_lt_one (by norm_num) k).le
  refine ⟨x, z0, x, z0, 1, 1, 1, by simp [x], rfl, zero_lt_one, zero_lt_one, zero_lt_one,
    hseq_of_nn hβMax_nn, hseq_of_nn hβMin_nn, fun β hβ_mem ↦ ?_⟩
  have hβ0 : β 0 = 1 / 10 := by
    rcases Set.mem_insert_iff.mp hβ_mem with rfl | h2
    · exact improvedBeta_zero 1 1 1 (1 / 10)
    · rw [Set.mem_singleton_iff.mp h2]; exact improvedBetaMin_zero 1 1 1 (1 / 10)
  have ht1 : improvedTimeSum β 1 = 10 := by
    rw [improvedTimeSum_apply, sum_Icc_one_one, Nat.sub_self, hβ0]; norm_num
  have hgap : primalDualGap f f A 0 0 (improvedErgodicPrimal 0 β x x 1)
      (improvedErgodicDual β z0 1) = 1 / 8 := by
    have hergP : improvedErgodicPrimal 0 β x x 1 = 1 / 2 := by
      rw [improvedErgodicPrimal_apply, ht1, sum_Icc_one_one, Nat.sub_self, hβ0]; norm_num [x]
    have hergD : improvedErgodicDual β z0 1 = 0 := by
      rw [improvedErgodicDual_apply, sum_Icc_one_one]; simp [z0]
    rw [hergP, hergD, primalDualGap_eq_saddleLagrangian_sub]
    simp only [saddleLagrangian_apply, A, zero_apply, inner_zero_left, f]; norm_num
  have hrhs : (1 / improvedTimeSum β 1) * ((1 / 10) * 1 * bregmanDivergence q 0 (z0 0) +
      1 * bregmanDivergence q 0 (x 0) +
      (1 / (1 / 10 : ℝ)) * 0 * primalGap f A 0 0 (x 0)) = 1 / 20 := by
    rw [ht1, bregmanDivergence_half_sq_real, bregmanDivergence_half_sq_real]; norm_num [z0, x]
  exact ⟨fun k ↦ dissipative_zero_dual_thm4_1 zero_le_one le_rfl zero_le_one (by norm_num),
    hgap, hrhs, by rw [hgap, hrhs]; norm_num⟩

/-! ### 2b. Divergence of `1 / improvedBetaMin` and counterexample to Theorem 4.1 -/

/-- **Divergence of `1 / β_k` under the printed `min` schedule `\eqref{ubeta}`**
(`TBDA_0605.tex:788, 877–883`): for all `0 < μ`, `0 < ρ₁`, `0 < p`, and `0 < β₀`,
`1 / improvedBetaMin μ ρ₁ p β₀ k → +∞` as `k → ∞`; in particular `2 ≤ 1 / β_k` eventually and
`1 / β_k` never stabilizes after finitely many iterations, refuting Remark 4.2. -/
theorem errata_alg2_min_rule_divergence {μ ρ₁ p β₀ : ℝ} (hμ : 0 < μ) (hρ₁ : 0 < ρ₁)
    (hp : 0 < p) (hβ₀ : 0 < β₀) :
    (∀ k : ℕ, 0 < improvedBetaMin μ ρ₁ p β₀ k) ∧
      Tendsto (fun k : ℕ ↦ 1 / improvedBetaMin μ ρ₁ p β₀ k) atTop atTop ∧
      (∃ k : ℕ, 2 ≤ 1 / improvedBetaMin μ ρ₁ p β₀ k) ∧
      ¬ ∃ K : ℕ, ∀ k ≥ K,
        1 / improvedBetaMin μ ρ₁ p β₀ k = 1 / improvedBetaMin μ ρ₁ p β₀ K := by
  have hpos := improvedBetaMin_pos hμ hρ₁ hp hβ₀
  have hμρ : 0 < μ + ρ₁ := by linarith
  have hgeom : ∀ k : ℕ, improvedBetaMin μ ρ₁ p β₀ k ≤ β₀ * (μ / (μ + ρ₁)) ^ k := fun k ↦ by
    induction k with
    | zero => simp [improvedBetaMin_zero]
    | succ m ih =>
      rw [improvedBetaMin_succ]
      calc
        min (μ * improvedBetaMin μ ρ₁ p β₀ m / (μ + ρ₁)) (1 / p)
            ≤ (μ / (μ + ρ₁)) * improvedBetaMin μ ρ₁ p β₀ m := by
              rw [← mul_div_right_comm]; exact min_le_left _ _
        _ ≤ (μ / (μ + ρ₁)) * (β₀ * (μ / (μ + ρ₁)) ^ m) :=
              mul_le_mul_of_nonneg_left ih (div_nonneg hμ.le hμρ.le)
        _ = β₀ * (μ / (μ + ρ₁)) ^ (m + 1) := by rw [pow_succ]; ring
  have hinv_ge : ∀ k : ℕ,
      (1 / β₀) * ((μ + ρ₁) / μ) ^ k ≤ 1 / improvedBetaMin μ ρ₁ p β₀ k := fun k ↦ by
    have h1 := one_div_le_one_div_of_le (hpos k) (hgeom k)
    rwa [one_div, mul_inv, ← one_div, ← inv_pow, inv_div] at h1
  have hgt1 : 1 < (μ + ρ₁) / μ := (one_lt_div hμ).mpr (by linarith)
  have htend : Tendsto (fun k : ℕ ↦ 1 / improvedBetaMin μ ρ₁ p β₀ k) atTop atTop :=
    tendsto_atTop_mono hinv_ge
      (Tendsto.const_mul_atTop (one_div_pos.mpr hβ₀) (tendsto_pow_atTop_atTop_of_one_lt hgt1))
  refine ⟨hpos, htend, (tendsto_atTop.mp htend 2).exists, ?_⟩
  rintro ⟨K, hstab⟩
  obtain ⟨k, hk⟩ := (eventually_ge_atTop K).and
    (tendsto_atTop.mp htend (1 / improvedBetaMin μ ρ₁ p β₀ K + 1)) |>.exists
  linarith [hstab k hk.1, hk.2]

/-- **Counterexample to Theorem 4.1 (`\eqref{eq26}`) under `improvedBetaMin` even with `β₀ ≥ 1` and
`ρ₁ * σ ≤ μ`** (`TBDA_0605.tex:788, 796–811`): with
`f(x) = 1000 * max 0 (-x) + max 0 x + (1 / 4) * x ^ 2`, `g(y) = (1 / 2) * y ^ 2`, `A = 0`,
`γ = μ = σ = p = 1`, `ρ₁ = 1 / 2`, `β₀ = 100`, `(x 0, y 0) = (2, 0)`, and `N = 2`, every hypothesis
of Theorem 4.1 holds under `improvedBetaMin`, while both the printed bound `\eqref{eq26}` and its
`1 / β₀`-repaired form fail (`> 640` vs `203 / 101` and `5 / 101`). -/
theorem errata_alg2_min_rule_rate_counterexample :
    let X : Set ℝ := Set.univ
    let f : ℝ → ℝ := fun x ↦ 1000 * max 0 (-x) + max 0 x + (1 / 4) * x ^ 2
    let g : ℝ → ℝ := fun y ↦ (1 / 2) * y ^ 2
    let A : ℝ →L[ℝ] ℝ := 0
    let q : ℝ → ℝ := fun z ↦ (1 / 2) * ‖z‖ ^ 2
    let (σ, γ, μ, ρ₁, p, β₀) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ := (1, 1, 1, 1 / 2, 1, 100)
    let β : ℕ → ℝ := improvedBetaMin μ ρ₁ p β₀
    X.Nonempty ∧ IsClosed X ∧ Convex ℝ X ∧
      ConvexOn ℝ X f ∧ LowerSemicontinuousOn f X ∧ Continuous f ∧
      TauCeti.IsProper (fun x : ℝ ↦ (f x : EReal)) ∧
      IsRelativelyStronglyConvexOn X ρ₁ q f ∧
      ConvexOn ℝ X g ∧ LowerSemicontinuousOn g X ∧ Continuous g ∧
      TauCeti.IsProper (fun y : ℝ ↦ (g y : EReal)) ∧
      StrongConvexOn X 1 q ∧ ConvexOn ℝ X q ∧ Differentiable ℝ q ∧
      0 < γ ∧ 0 < μ ∧ 0 < ρ₁ ∧ 0 < σ ∧ 0 < p ∧ p < 2 ∧ 1 ≤ β₀ ∧ ρ₁ * σ ≤ μ ∧ 0 < (2 : ℕ) ∧
      (0 : ℝ) ∈ X ∧ IsSaddlePointOn X X (saddleLagrangian f g A) 0 0 ∧
      ∃ (x yTilde xBar y : ℕ → ℝ) (c₁ c₂ c₃ : ℝ), x 0 = 2 ∧ y 0 = 0 ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
        IsImprovedTBDASeqWithBeta X X f g A q q q σ γ μ β x yTilde xBar y ∧
        (∀ j : ℕ, c₁ * bregmanDivergence q (x (j + 1)) (x j) +
            c₂ * bregmanDivergence q (y (j + 1)) (yTilde (j + 1)) +
            c₃ * bregmanDivergence q (yTilde (j + 1)) (y j) ≤
          tbdaDissipativeTerm A q q q σ γ μ (γ * β j) (x j) (x (j + 1)) (y j)
            (yTilde (j + 1)) (y (j + 1)) + σ * ρ₁ * bregmanDivergence q (x j) (x (j + 1))) ∧
        (1 / improvedTimeSum β 2) * (β₀ * γ * bregmanDivergence q 0 (y 0) +
          μ * bregmanDivergence q 0 (x 0) + (1 / β₀) * σ * primalGap f A 0 0 (x 0)) <
          primalDualGap f g A 0 0 (improvedErgodicPrimal σ β x xBar 2)
            (improvedErgodicDual β yTilde 2) ∧
        (1 / improvedTimeSum β 2) * (γ * bregmanDivergence q 0 (y 0) +
          (μ / β₀) * bregmanDivergence q 0 (x 0) + (σ / β₀) * primalGap f A 0 0 (x 0)) <
          primalDualGap f g A 0 0 (improvedErgodicPrimal σ β x xBar 2)
            (improvedErgodicDual β yTilde 2) := by
  intro X f g A q; dsimp only
  let β : ℕ → ℝ := improvedBetaMin 1 (1 / 2) 1 100
  have hf_pw : f = pwQuad 1000 1 (1 / 4) := funext fun x ↦ by simp [f, pwQuad]
  have hf_cvx : ConvexOn ℝ X f := hf_pw ▸ convexOn_pwQuad (by norm_num) zero_le_one (by norm_num)
  have hf_cont : Continuous f := hf_pw ▸ continuous_pwQuad 1000 1 (1 / 4)
  have hf_rel : IsRelativelyStronglyConvexOn X (1 / 2) q f :=
    hf_pw ▸ relStrongConvex_pwQuad (by norm_num) zero_le_one (by norm_num)
  rcases standing_zero_coupling_half_sq hf_cvx hf_cont (by simp [f])
    (fun u ↦ by rw [hf_pw]; exact pwQuad_nonneg (by norm_num) zero_le_one (by norm_num) u) with
    ⟨hXne, hXcl, hXcvx, _, hf_lsc, _, hf_prop, hg_cvx, hg_lsc, hg_cont, hg_prop,
      hq_sc, hq_cvx, hq_diff, h0X, hsad⟩
  refine ⟨hXne, hXcl, hXcvx, hf_cvx, hf_lsc, hf_cont, hf_prop, hf_rel, hg_cvx, hg_lsc, hg_cont,
    hg_prop, hq_sc, hq_cvx, hq_diff, zero_lt_one, zero_lt_one, by norm_num, zero_lt_one,
    zero_lt_one, by norm_num, by norm_num, by norm_num, by decide, h0X, hsad, ?_⟩
  let x : ℕ → ℝ | 0 => 2 | 1 => 2 / 3 | _ + 2 => 0
  let xBar : ℕ → ℝ | 0 => 2 | 1 => -2 / 3 | 2 => -2 / 3 | _ + 3 => 0
  let z0 : ℕ → ℝ := fun _ ↦ 0
  have hβ_nn : ∀ k : ℕ, 0 ≤ β k := fun k ↦
    (improvedBetaMin_pos zero_lt_one (by norm_num) zero_lt_one (by norm_num) k).le
  have hseq : IsImprovedTBDASeqWithBeta X X f g A q q q 1 1 1 β x z0 xBar z0 := by
    rw [isImprovedTBDASeqWithBeta_iff]
    refine ⟨trivial, trivial, fun k ↦ isTBDAStep_iff.mpr
      ⟨trivial, isMinOn_dual_half_sq_zero zero_le_one (x k), trivial, fun u _ ↦ ?_,
        by rcases k with _ | _ | m <;> norm_num [x, xBar], trivial,
        isMinOn_dual_half_sq_zero (mul_nonneg zero_le_one (hβ_nn k)) _⟩⟩
    change primalSubproblemObj f A q 1 0 (x k) (x (k + 1)) ≤ primalSubproblemObj f A q 1 0 (x k) u
    simp only [primalSubproblemObj_apply, A, zero_apply, inner_zero_left,
      q, bregmanDivergence_half_sq_real, f]
    rcases k with _ | m
    · dsimp [x]
      rw [show max (0 : ℝ) (2 / 3) = 2 / 3 by norm_num,
        show max (0 : ℝ) (-(2 / 3 : ℝ)) = 0 by norm_num]
      rcases le_total 0 u with hu | hu
      · rw [max_eq_right hu, max_eq_left (neg_nonpos.mpr hu)]; nlinarith [sq_nonneg (u - 2 / 3)]
      · rw [max_eq_left hu, max_eq_right (neg_nonneg.mpr hu)]; nlinarith [sq_nonneg u]
    · have hxm_next : x (m + 2) = 0 := rfl
      have hxm_bd : 0 ≤ x (m + 1) ∧ x (m + 1) ≤ 1 := by cases m <;> norm_num [x]
      rw [hxm_next, show max (0 : ℝ) (-0) = 0 by norm_num, show max (0 : ℝ) 0 = 0 by norm_num]
      rcases le_total 0 u with hu | hu
      · rw [max_eq_right hu, max_eq_left (neg_nonpos.mpr hu)]
        nlinarith [sq_nonneg u, mul_nonneg hu (sub_nonneg.mpr hxm_bd.2)]
      · rw [max_eq_left hu, max_eq_right (neg_nonneg.mpr hu)]
        nlinarith [sq_nonneg u, mul_nonneg (neg_nonneg.mpr hu) hxm_bd.1]
  have hβ0 : β 0 = 100 := improvedBetaMin_zero 1 (1 / 2) 1 100
  have hβ1 : β 1 = 1 := by dsimp [β]; rw [improvedBetaMin_succ, improvedBetaMin_zero]; norm_num
  have ht2 : improvedTimeSum β 2 = 101 / 100 := by
    rw [improvedTimeSum_apply, sum_Icc_one_two, show 1 - 1 = 0 from rfl,
      show 2 - 1 = 1 from rfl, hβ0, hβ1]; norm_num
  have hergP : improvedErgodicPrimal 1 β x xBar 2 = -98 / 153 := by
    rw [improvedErgodicPrimal_apply, ht2, sum_Icc_one_two, show 1 - 1 = 0 from rfl,
      show 2 - 1 = 1 from rfl, hβ0, hβ1]; norm_num [x, xBar]
  have hergD : improvedErgodicDual β z0 2 = 0 := by
    rw [improvedErgodicDual_apply, sum_Icc_one_two]; simp [z0]
  have hgap : 640 < primalDualGap f g A 0 0 (improvedErgodicPrimal 1 β x xBar 2)
      (improvedErgodicDual β z0 2) := by
    rw [hergP, hergD, primalDualGap_eq_saddleLagrangian_sub]
    simp only [saddleLagrangian_apply, A, zero_apply, inner_zero_left, f, g]; norm_num
  have hp0 : primalGap f A 0 0 (x 0) = 3 := by
    rw [primalGap_apply]; simp only [A, map_zero, inner_zero_right, x, f]; norm_num
  refine ⟨x, z0, xBar, z0, 1, 1, 1, rfl, rfl, zero_lt_one, zero_lt_one, zero_lt_one, hseq,
    fun k ↦ dissipative_zero_dual_thm4_1 zero_le_one zero_le_one (by norm_num) (by norm_num),
    ?_, ?_⟩
  · have hrhs1 : (1 / improvedTimeSum β 2) * (100 * 1 * bregmanDivergence q 0 (z0 0) +
        1 * bregmanDivergence q 0 (x 0) + (1 / 100 : ℝ) * 1 * primalGap f A 0 0 (x 0)) =
        203 / 101 := by
      rw [ht2, hp0, bregmanDivergence_half_sq_real, bregmanDivergence_half_sq_real]
      norm_num [z0, x]
    linarith
  · have hrhs2 : (1 / improvedTimeSum β 2) * (1 * bregmanDivergence q 0 (z0 0) +
        ((1 : ℝ) / 100) * bregmanDivergence q 0 (x 0) +
        ((1 : ℝ) / 100) * primalGap f A 0 0 (x 0)) = 5 / 101 := by
      rw [ht2, hp0, bregmanDivergence_half_sq_real, bregmanDivergence_half_sq_real]
      norm_num [z0, x]
    linarith

/-! ### 2c & 3. Large-extrapolation (`σ = 10`) counterexamples to Theorems 4.1 and 4.3 -/

section LargeSigmaShared

private lemma isMinOn_primal_steep_neg {a : ℝ} (ha : 0 ≤ a) :
    IsMinOn (primalSubproblemObj (fun x : ℝ ↦ 100 * max 0 (-x) + (1 / 2) * x ^ 2)
      (0 : ℝ →L[ℝ] ℝ) (fun z : ℝ ↦ (1 / 2) * ‖z‖ ^ 2) (1 / 2) 0 a) Set.univ (a / 3) := by
  intro u _
  change primalSubproblemObj _ (0 : ℝ →L[ℝ] ℝ) _ (1 / 2) 0 a (a / 3) ≤
    primalSubproblemObj _ (0 : ℝ →L[ℝ] ℝ) _ (1 / 2) 0 a u
  simp only [primalSubproblemObj_apply, inner_zero_right, bregmanDivergence_half_sq_real]
  rw [max_eq_left (show -(a / 3) ≤ 0 by linarith)]
  rcases le_total 0 u with hu | hu
  · rw [max_eq_left (neg_nonpos.mpr hu)]; nlinarith [sq_nonneg (u - a / 3)]
  · rw [max_eq_right (neg_nonneg.mpr hu)]
    nlinarith [sq_nonneg u, sq_nonneg a, mul_nonneg ha (neg_nonneg.mpr hu)]

end LargeSigmaShared

/-- **Counterexample to Theorem 4.1 (`\eqref{eq26}`) when `ρ₁ * σ > μ` even under the repaired
`improvedBeta` schedule with `β₀ = 1`** (`TBDA_0605.tex:796–811, 863`): with `β₀ = 1`, `μ = 1 / 2`,
`ρ₁ = 1`, `σ = 10`, `p = 19 / 10 ∈ (0, 2)`, `γ = 1`, `A = 0`,
`f(x) = 100 * max 0 (-x) + (1 / 2) * x ^ 2`, `g(y) = (1 / 2) * y ^ 2`, `(x 0, y 0) = (1, 0)`, and
`N = 2`, every hypothesis of Theorem 4.1 under `improvedBeta` holds except `ρ₁ * σ ≤ μ`, while
`\eqref{eq26}` fails (`7199161 / 2695842 > 105 / 58`). -/
theorem errata_thm4_1_large_sigma_counterexample :
    let X : Set ℝ := Set.univ
    let f : ℝ → ℝ := fun x ↦ 100 * max 0 (-x) + (1 / 2) * x ^ 2
    let g : ℝ → ℝ := fun y ↦ (1 / 2) * y ^ 2
    let A : ℝ →L[ℝ] ℝ := 0
    let q : ℝ → ℝ := fun z ↦ (1 / 2) * ‖z‖ ^ 2
    let (σ, γ, μ, ρ₁, p, β₀) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ := (10, 1, 1 / 2, 1, 19 / 10, 1)
    let β : ℕ → ℝ := improvedBeta μ ρ₁ p β₀
    X.Nonempty ∧ IsClosed X ∧ Convex ℝ X ∧
      ConvexOn ℝ X f ∧ LowerSemicontinuousOn f X ∧ Continuous f ∧
      TauCeti.IsProper (fun x : ℝ ↦ (f x : EReal)) ∧
      IsRelativelyStronglyConvexOn X ρ₁ q f ∧
      ConvexOn ℝ X g ∧ LowerSemicontinuousOn g X ∧ Continuous g ∧
      TauCeti.IsProper (fun y : ℝ ↦ (g y : EReal)) ∧
      StrongConvexOn X 1 q ∧ ConvexOn ℝ X q ∧ Differentiable ℝ q ∧
      0 < γ ∧ 0 < μ ∧ 0 < ρ₁ ∧ 0 < σ ∧ 0 < p ∧ p < 2 ∧ β₀ = 1 ∧ μ < ρ₁ * σ ∧ 0 < (2 : ℕ) ∧
      (0 : ℝ) ∈ X ∧ IsSaddlePointOn X X (saddleLagrangian f g A) 0 0 ∧
      ∃ (x yTilde xBar y : ℕ → ℝ) (c₁ c₂ c₃ : ℝ), x 0 = 1 ∧ y 0 = 0 ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
        IsImprovedTBDASeqWithBeta X X f g A q q q σ γ μ β x yTilde xBar y ∧
        (∀ n : ℕ, c₁ * bregmanDivergence q (x (n + 1)) (x n) +
            c₂ * bregmanDivergence q (y (n + 1)) (yTilde (n + 1)) +
            c₃ * bregmanDivergence q (yTilde (n + 1)) (y n) ≤
          tbdaDissipativeTerm A q q q σ γ μ (γ * β n) (x n) (x (n + 1)) (y n)
            (yTilde (n + 1)) (y (n + 1)) + σ * ρ₁ * bregmanDivergence q (x n) (x (n + 1))) ∧
        primalDualGap f g A 0 0 (improvedErgodicPrimal σ β x xBar 2)
          (improvedErgodicDual β yTilde 2) = 7199161 / 2695842 ∧
        (1 / improvedTimeSum β 2) * (β₀ * γ * bregmanDivergence q 0 (y 0) +
          μ * bregmanDivergence q 0 (x 0) + (1 / β₀) * σ * primalGap f A 0 0 (x 0)) = 105 / 58 ∧
        (1 / improvedTimeSum β 2) * (β₀ * γ * bregmanDivergence q 0 (y 0) +
          μ * bregmanDivergence q 0 (x 0) + (1 / β₀) * σ * primalGap f A 0 0 (x 0)) <
          primalDualGap f g A 0 0 (improvedErgodicPrimal σ β x xBar 2)
            (improvedErgodicDual β yTilde 2) := by
  intro X f g A q; dsimp only
  let β : ℕ → ℝ := improvedBeta (1 / 2) 1 (19 / 10) 1
  have hf_pw : f = pwQuad 100 0 (1 / 2) := funext fun x ↦ by simp [f, pwQuad]
  have hf_cvx : ConvexOn ℝ X f := hf_pw ▸ convexOn_pwQuad (by norm_num) le_rfl (by norm_num)
  have hf_cont : Continuous f := hf_pw ▸ continuous_pwQuad 100 0 (1 / 2)
  have hf_rel : IsRelativelyStronglyConvexOn X 1 q f :=
    hf_pw ▸ relStrongConvex_pwQuad (by norm_num) le_rfl (by norm_num)
  rcases standing_zero_coupling_half_sq hf_cvx hf_cont (by simp [f])
    (fun u ↦ by rw [hf_pw]; exact pwQuad_nonneg (by norm_num) le_rfl (by norm_num) u) with
    ⟨hXne, hXcl, hXcvx, _, hf_lsc, _, hf_prop, hg_cvx, hg_lsc, hg_cont, hg_prop,
      hq_sc, hq_cvx, hq_diff, h0X, hsad⟩
  refine ⟨hXne, hXcl, hXcvx, hf_cvx, hf_lsc, hf_cont, hf_prop, hf_rel, hg_cvx, hg_lsc, hg_cont,
    hg_prop, hq_sc, hq_cvx, hq_diff, zero_lt_one, by norm_num, zero_lt_one, by norm_num,
    by norm_num, by norm_num, rfl, by norm_num, by decide, h0X, hsad, ?_⟩
  let x : ℕ → ℝ := fun k ↦ (1 / 3 : ℝ) ^ k
  let xBar : ℕ → ℝ | 0 => 1 | k + 1 => x (k + 1) + (10 : ℝ) • (x (k + 1) - x k)
  let z0 : ℕ → ℝ := fun _ ↦ 0
  have hβ_nn : ∀ k : ℕ, 0 ≤ β k := fun k ↦ by
    cases k with
    | zero => rw [show β 0 = 1 from improvedBeta_zero (1 / 2) 1 (19 / 10) 1]; norm_num
    | succ m => dsimp [β]; rw [improvedBeta_succ]; exact le_trans (by norm_num) (le_max_right _ _)
  have hseq : IsImprovedTBDASeqWithBeta X X f g A q q q 10 1 (1 / 2) β x z0 xBar z0 := by
    rw [isImprovedTBDASeqWithBeta_iff]
    refine ⟨trivial, trivial, fun k ↦ isTBDAStep_iff.mpr
      ⟨trivial, isMinOn_dual_half_sq_zero zero_le_one (x k), trivial, ?_, rfl,
        trivial, isMinOn_dual_half_sq_zero (mul_nonneg zero_le_one (hβ_nn k)) _⟩⟩
    rw [show x (k + 1) = x k / 3 by simp [x, pow_succ]; ring]
    exact isMinOn_primal_steep_neg (by dsimp [x]; positivity)
  have hβ0 : β 0 = 1 := improvedBeta_zero (1 / 2) 1 (19 / 10) 1
  have hβ1 : β 1 = 10 / 19 := by dsimp [β]; rw [improvedBeta_succ, improvedBeta_zero]; norm_num
  have ht2 : improvedTimeSum β 2 = 29 / 10 := by
    rw [improvedTimeSum_apply, sum_Icc_one_two, show 1 - 1 = 0 from rfl,
      show 2 - 1 = 1 from rfl, hβ0, hβ1]; norm_num
  have hergP : improvedErgodicPrimal 10 β x xBar 2 = -31 / 1161 := by
    rw [improvedErgodicPrimal_apply, ht2, sum_Icc_one_two, show 1 - 1 = 0 from rfl,
      show 2 - 1 = 1 from rfl, hβ0, hβ1]; norm_num [x, xBar]
  have hergD : improvedErgodicDual β z0 2 = 0 := by
    rw [improvedErgodicDual_apply, sum_Icc_one_two]; simp [z0]
  have hgap : primalDualGap f g A 0 0 (improvedErgodicPrimal 10 β x xBar 2)
      (improvedErgodicDual β z0 2) = 7199161 / 2695842 := by
    rw [hergP, hergD, primalDualGap_eq_saddleLagrangian_sub]
    simp only [saddleLagrangian_apply, A, zero_apply, inner_zero_left, f, g]; norm_num
  have hp0 : primalGap f A 0 0 (x 0) = 1 / 2 := by
    rw [primalGap_apply]; simp only [A, map_zero, inner_zero_right, x, f]; norm_num
  have hrhs : (1 / improvedTimeSum β 2) * (1 * 1 * bregmanDivergence q 0 (z0 0) +
      (1 / 2) * bregmanDivergence q 0 (x 0) +
      (1 / (1 : ℝ)) * 10 * primalGap f A 0 0 (x 0)) = 105 / 58 := by
    rw [ht2, hp0, bregmanDivergence_half_sq_real, bregmanDivergence_half_sq_real]; norm_num [z0, x]
  exact ⟨x, z0, xBar, z0, 1 / 2, 1, 1, by simp [x], rfl, by norm_num, zero_lt_one, zero_lt_one,
    hseq, fun k ↦ dissipative_zero_dual_thm4_1 (by norm_num) (by norm_num) zero_le_one
      (by norm_num), hgap, hrhs, by rw [hgap, hrhs]; norm_num⟩

/-- **Counterexample to Theorem 4.3 (`\eqref{eq27}`, `TBDA_0605.tex:904–918`) when
`(ω - 1) * σ > 1`**: on `X = Y = ℝ` with `f(x) = 100 * max 0 (-x) + (1 / 2) * x ^ 2` (`ρ₁ = 1`),
`g(y) = (1 / 2) * y ^ 2` (`ρ₂ = 1`), `A = 0`, `ω = 3 > 1` (`μ = τ = 1 / 2`), `γ = 1`, `σ = 10 > 0`,
`(x 0, y 0) = (1, 0)`, and `N = 2`, every hypothesis of Theorem 4.3 (including relative strong
convexity of `f` and `g`, `IsAccelTBDASeq`, and `\eqref{dsc}` with `c₁ = 1 / 2, c₂ = c₃ = 1` for
all `k : ℕ`) holds, while `primalDualGap = 8408 / 441 > 21 / 4 = RHS`. -/
theorem errata_thm4_3_large_sigma_counterexample :
    let X : Set ℝ := Set.univ
    let f : ℝ → ℝ := fun x ↦ 100 * max 0 (-x) + (1 / 2) * x ^ 2
    let g : ℝ → ℝ := fun y ↦ (1 / 2) * y ^ 2
    let A : ℝ →L[ℝ] ℝ := 0
    let q : ℝ → ℝ := fun z ↦ (1 / 2) * ‖z‖ ^ 2
    let (σ, γ, ρ₁, ρ₂, ω) : ℝ × ℝ × ℝ × ℝ × ℝ := (10, 1, 1, 1, 3)
    X.Nonempty ∧ IsClosed X ∧ Convex ℝ X ∧ ConvexOn ℝ X f ∧ LowerSemicontinuousOn f X ∧
      Continuous f ∧ TauCeti.IsProper (fun x : ℝ ↦ (f x : EReal)) ∧
      IsRelativelyStronglyConvexOn X ρ₁ q f ∧ ConvexOn ℝ X g ∧ LowerSemicontinuousOn g X ∧
      Continuous g ∧ TauCeti.IsProper (fun y : ℝ ↦ (g y : EReal)) ∧
      IsRelativelyStronglyConvexOn X ρ₂ q g ∧ StrongConvexOn X 1 q ∧ ConvexOn ℝ X q ∧
      Differentiable ℝ q ∧ 0 < γ ∧ 0 < ρ₁ ∧ 0 < ρ₂ ∧ 1 < ω ∧ 0 < σ ∧ 1 < (ω - 1) * σ ∧
      0 < (2 : ℕ) ∧ (0 : ℝ) ∈ X ∧ IsSaddlePointOn X X (saddleLagrangian f g A) 0 0 ∧
      ∃ (x yTilde xBar y : ℕ → ℝ) (c₁ c₂ c₃ : ℝ),
        x 0 = 1 ∧ y 0 = 0 ∧ c₁ = 1 / 2 ∧ c₂ = 1 ∧ c₃ = 1 ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
        IsAccelTBDASeq X X f g A q q q σ γ ρ₁ ρ₂ ω x yTilde xBar y ∧
        (∀ k : ℕ, c₁ * bregmanDivergence q (x (k + 1)) (x k) +
            c₂ * bregmanDivergence q (y (k + 1)) (yTilde (k + 1)) +
            c₃ * bregmanDivergence q (yTilde (k + 1)) (y k) ≤
          tbdaDissipativeTerm A q q q σ γ (ρ₁ / (ω - 1)) (ρ₂ / (ω - 1)) (x k) (x (k + 1))
            (y k) (yTilde (k + 1)) (y (k + 1)) + σ * ρ₁ * bregmanDivergence q (x k) (x (k + 1)) +
            ρ₂ * bregmanDivergence q (y (k + 1)) (yTilde (k + 1))) ∧
        primalDualGap f g A 0 0 (accelErgodicPrimal σ ω x xBar 2)
          (accelErgodicDual ω yTilde 2) = 8408 / 441 ∧
        (1 / (ω ^ ((2 : ℤ) - 2))) * ((ρ₂ / (ω - 1)) * bregmanDivergence q 0 (y 0) +
          (ρ₁ / (ω - 1)) * bregmanDivergence q 0 (x 0) + σ * primalGap f A 0 0 (x 0)) = 21 / 4 ∧
        (1 / (ω ^ ((2 : ℤ) - 2))) * ((ρ₂ / (ω - 1)) * bregmanDivergence q 0 (y 0) +
          (ρ₁ / (ω - 1)) * bregmanDivergence q 0 (x 0) + σ * primalGap f A 0 0 (x 0)) <
          primalDualGap f g A 0 0 (accelErgodicPrimal σ ω x xBar 2)
            (accelErgodicDual ω yTilde 2) := by
  intro X f g A q; dsimp only
  have hf_pw : f = pwQuad 100 0 (1 / 2) := funext fun x ↦ by simp [f, pwQuad]
  have hf_cvx : ConvexOn ℝ X f := hf_pw ▸ convexOn_pwQuad (by norm_num) le_rfl (by norm_num)
  have hf_cont : Continuous f := hf_pw ▸ continuous_pwQuad 100 0 (1 / 2)
  have hf_rel : IsRelativelyStronglyConvexOn X 1 q f :=
    hf_pw ▸ relStrongConvex_pwQuad (by norm_num) le_rfl (by norm_num)
  have hg_pw : g = pwQuad 0 0 (1 / 2) := funext fun y ↦ by simp [g, pwQuad]
  have hg_rel : IsRelativelyStronglyConvexOn X 1 q g :=
    hg_pw ▸ relStrongConvex_pwQuad le_rfl le_rfl (by norm_num)
  rcases standing_zero_coupling_half_sq hf_cvx hf_cont (by simp [f])
    (fun u ↦ by rw [hf_pw]; exact pwQuad_nonneg (by norm_num) le_rfl (by norm_num) u) with
    ⟨hXne, hXcl, hXcvx, _, hf_lsc, _, hf_prop, hg_cvx, hg_lsc, hg_cont, hg_prop,
      hq_sc, hq_cvx, hq_diff, h0X, hsad⟩
  refine ⟨hXne, hXcl, hXcvx, hf_cvx, hf_lsc, hf_cont, hf_prop, hf_rel, hg_cvx, hg_lsc, hg_cont,
    hg_prop, hg_rel, hq_sc, hq_cvx, hq_diff, zero_lt_one, zero_lt_one, zero_lt_one,
    by norm_num, by norm_num, by norm_num, by decide, h0X, hsad, ?_⟩
  let x : ℕ → ℝ := fun k ↦ (1 / 3 : ℝ) ^ k
  let xBar : ℕ → ℝ | 0 => 1 | k + 1 => x (k + 1) + (10 : ℝ) • (x (k + 1) - x k)
  let z0 : ℕ → ℝ := fun _ ↦ 0
  have hseq : IsAccelTBDASeq X X f g A q q q 10 1 1 1 3 x z0 xBar z0 := by
    rw [isAccelTBDASeq_iff, isTBDASeq_iff]
    refine ⟨trivial, trivial, fun k ↦ ?_⟩
    rw [isTBDAStep_iff, show (1 : ℝ) / (3 - 1) = 1 / 2 by norm_num]
    refine ⟨trivial, isMinOn_dual_half_sq_zero zero_le_one (x k), trivial, ?_, rfl,
      trivial, isMinOn_dual_half_sq_zero (by norm_num) _⟩
    rw [show x (k + 1) = x k / 3 by simp [x, pow_succ]; ring]
    exact isMinOn_primal_steep_neg (by dsimp [x]; positivity)
  have hergP : accelErgodicPrimal 10 3 x xBar 2 = -4 / 21 := by
    rw [accelErgodicPrimal_apply, sum_Icc_one_two, sum_Icc_one_two]; norm_num [x, xBar]
  have hergD : accelErgodicDual 3 z0 2 = 0 := by
    rw [accelErgodicDual_apply, sum_Icc_one_two, sum_Icc_one_two]; simp [z0]
  have hgap : primalDualGap f g A 0 0 (accelErgodicPrimal 10 3 x xBar 2)
      (accelErgodicDual 3 z0 2) = 8408 / 441 := by
    rw [hergP, hergD, primalDualGap_eq_saddleLagrangian_sub]
    simp only [saddleLagrangian_apply, A, zero_apply, inner_zero_left, f, g]; norm_num
  have hp0 : primalGap f A 0 0 (x 0) = 1 / 2 := by
    rw [primalGap_apply]; simp only [A, map_zero, inner_zero_right, x, f]; norm_num
  have hrhs : (1 / ((3 : ℝ) ^ ((2 : ℤ) - 2))) * ((1 / (3 - 1)) * bregmanDivergence q 0 (z0 0) +
      (1 / (3 - 1)) * bregmanDivergence q 0 (x 0) +
      10 * primalGap f A 0 0 (x 0)) = 21 / 4 := by
    rw [hp0, bregmanDivergence_half_sq_real, bregmanDivergence_half_sq_real]; norm_num [z0, x]
  exact ⟨x, z0, xBar, z0, 1 / 2, 1, 1, by simp [x], rfl, rfl, rfl, rfl, by norm_num,
    zero_lt_one, zero_lt_one, hseq,
    fun k ↦ dissipative_zero_dual_thm4_3 (by norm_num) (by norm_num) zero_le_one (by norm_num),
    hgap, hrhs, by rw [hgap, hrhs]; norm_num⟩

end Papers.arxiv_2506_07117
