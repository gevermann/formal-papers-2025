module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Ren, Peyman Mohajerin Esfahani, Angelos
   Georghiou, "Inverse Optimization via Learning Feasible Regions", arXiv:2505.15025 (v1,
   arXiv:2505.15025v1), https://arxiv.org/abs/2505.15025. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_15025.ExactReformulation

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Nesterov Smoothing and Equality-Constraint Lagrangians

Formalizes Appendix D (`\label{app:smoothing}`, `\label{def:Nesterov smoothing}`, `\eqref{J}`,
`\eqref{predictability_problem_J}`, `\eqref{J_eps}`, `\eqref{pred_smooth}`) of *Inverse
Optimization via Learning Feasible Regions* (`arXiv:2505.15025v1`) under standard Lean axioms:

1. **Nesterov's smoothing (`\label{def:Nesterov smoothing}`)**: Hilbert-space sandwich
   `J_ε ≤ J ≤ J_ε + ε D`, unique `‖A‖ / (ε σ)`-Lipschitz maximizer, gradient `A* (u x)`,
   `‖A‖² / (ε σ)`-smoothness, and disproof of unscaled `1/ε` and `ε/2` constants.
2. **Equality-constraint and quadratic-proximal Lagrangians (`\eqref{J}`,
   `\eqref{predictability_problem_J}`, `\eqref{J_eps}`, `\eqref{pred_smooth}`)**: `0`/`⊤` indicator
   characterization, exact equivalence with `reformPredOptVal`, quadratic proximal evaluation,
   squared-loss cancellation at `ε = N/2`, and disproof of unsquared cancellation.

## Main declarations

- `Papers.«arxiv-2505.15025».maxLinearConjugate`, `Papers.«arxiv-2505.15025».nesterovSmooth`,
  `Papers.«arxiv-2505.15025».nesterovSmooth_sandwich`,
  `Papers.«arxiv-2505.15025».exists_lipschitz_argmax_nesterovSmooth`,
  `Papers.«arxiv-2505.15025».hasGradientAt_and_lipschitz_grad_nesterovSmooth`,
  `Papers.«arxiv-2505.15025».erratum_nesterov_smoothing_constants_disproof`.
- `Papers.«arxiv-2505.15025».eqConstraintLagrangian`,
  `Papers.«arxiv-2505.15025».eqConstraintLagrangian_eq_top_of_ne`,
  `Papers.«arxiv-2505.15025».eqConstraintLagrangian_eq_zero_iff`,
  `Papers.«arxiv-2505.15025».PredPenalizedSampleFeasible`,
  `Papers.«arxiv-2505.15025».predPenalizedOptVal`,
  `Papers.«arxiv-2505.15025».predictability_problem_J_eq_reformPredOptVal`,
  `Papers.«arxiv-2505.15025».smoothedEqLagrangian`,
  `Papers.«arxiv-2505.15025».smoothedEqLagrangian_eq`,
  `Papers.«arxiv-2505.15025».squared_predSmooth_eq_at_half_N`,
  `Papers.«arxiv-2505.15025».erratum_pred_smooth_linear_norm_disproof`.

## Source correspondence

Anchored to `ICML_2025_CameraReady.tex`, Appendix D
(`\label{app:smoothing}`, lines 871--915):
- Definition `\ref{def:Nesterov smoothing}` (lines 875--879): `maxLinearConjugate`,
  `nesterovSmooth`, `nesterovSmooth_sandwich`, `exists_lipschitz_argmax_nesterovSmooth`,
  `hasGradientAt_and_lipschitz_grad_nesterovSmooth`,
  `erratum_nesterov_smoothing_constants_disproof`.
- Equations `\eqref{J}`, `\eqref{predictability_problem_J}`, `\eqref{J_eps}`, `\eqref{pred_smooth}`
  (lines 884--912): `eqConstraintLagrangian`, `predPenalizedOptVal`,
  `predictability_problem_J_eq_reformPredOptVal`, `smoothedEqLagrangian`,
  `smoothedEqLagrangian_eq`, `squared_predSmooth_eq_at_half_N`,
  `erratum_pred_smooth_linear_norm_disproof`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2505_15025

/-! ### 1. Nesterov's Smoothing -/

section NesterovSmoothing

/-- Nonsmooth conjugate-type supremum `J(x) = sup_{y ∈ Y} (⟪A x + b, y⟫ - φ(y))`. -/
noncomputable def maxLinearConjugate {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : E →L[ℝ] F) (b : F) (phi : F → ℝ)
    (Y : Set F) (x : E) : ℝ :=
  sSup ((fun y : F ↦ inner ℝ (A x + b) y - phi y) '' Y)

/-- Nesterov's smoothed value `J_ε(x) = sup_{y ∈ Y} (⟪A x + b, y⟫ - φ(y) - ε d(y))`. -/
noncomputable def nesterovSmooth {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : E →L[ℝ] F) (b : F) (phi d : F → ℝ)
    (eps : ℝ) (Y : Set F) (x : E) : ℝ :=
  sSup ((fun y : F ↦ inner ℝ (A x + b) y - phi y - eps * d y) '' Y)

/-- **Uniform Nesterov approximation sandwich**:
`J_ε(x) ≤ J(x) ≤ J_ε(x) + ε D` when `0 ≤ d y ≤ D` on `Y` and `0 ≤ eps`. -/
theorem nesterovSmooth_sandwich {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : E →L[ℝ] F) (b : F) (phi d : F → ℝ)
    {eps D : ℝ} (heps : 0 ≤ eps) {Y : Set F} (hYne : Y.Nonempty) (hYcomp : IsCompact Y)
    (hphi_cont : ContinuousOn phi Y) (hd_cont : ContinuousOn d Y)
    (hd_nn : ∀ y ∈ Y, 0 ≤ d y) (hd_le : ∀ y ∈ Y, d y ≤ D) (x : E) :
    nesterovSmooth A b phi d eps Y x ≤ maxLinearConjugate A b phi Y x ∧
      maxLinearConjugate A b phi Y x ≤ nesterovSmooth A b phi d eps Y x + eps * D := by
  have himg1 : BddAbove ((fun y : F ↦ inner ℝ (A x + b) y - phi y) '' Y) :=
    (hYcomp.image_of_continuousOn (((continuous_const.inner continuous_id).continuousOn).sub
      hphi_cont)).bddAbove
  have himg2 : BddAbove ((fun y : F ↦ inner ℝ (A x + b) y - phi y - eps * d y) '' Y) :=
    (hYcomp.image_of_continuousOn ((((continuous_const.inner continuous_id).continuousOn).sub
      hphi_cont).sub (continuousOn_const.mul hd_cont))).bddAbove
  constructor
  · refine csSup_le (hYne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    have hle : inner ℝ (A x + b) y - phi y - eps * d y ≤ inner ℝ (A x + b) y - phi y := by
      linarith [mul_nonneg heps (hd_nn y hy)]
    exact hle.trans (le_csSup himg1 ⟨y, hy, rfl⟩)
  · refine csSup_le (hYne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    have hsup : inner ℝ (A x + b) y - phi y - eps * d y ≤ nesterovSmooth A b phi d eps Y x :=
      le_csSup himg2 ⟨y, hy, rfl⟩
    have hmul : eps * d y ≤ eps * D := mul_le_mul_of_nonneg_left (hd_le y hy) heps
    change inner ℝ (A x + b) y - phi y ≤ nesterovSmooth A b phi d eps Y x + eps * D
    linarith

private lemma strongConcaveOn_nesterovObjective {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : E →L[ℝ] F)
    (b : F) (phi d : F → ℝ) {eps sigma : ℝ} (heps : 0 < eps) {Y : Set F}
    (hphi_conv : ConvexOn ℝ Y phi) (hd_sc : StrongConvexOn Y sigma d) (x : E) :
    StrongConcaveOn Y (eps * sigma) (fun y : F ↦ inner ℝ (A x + b) y - phi y - eps * d y) := by
  rw [Optimization.strongConcaveOn_iff_strongConvexOn_neg]
  have hneg : (-fun y : F ↦ inner ℝ (A x + b) y - phi y - eps * d y) =
      fun y : F ↦ (phi y - inner ℝ (A x + b) y) + eps * d y := by
    ext y; simp; ring
  rw [hneg]
  refine ⟨hphi_conv.1, fun y₁ hy₁ y₂ hy₂ a b' ha hb' hab ↦ ?_⟩
  have h1 := hphi_conv.2 hy₁ hy₂ ha hb' hab
  have h2 := hd_sc.2 hy₁ hy₂ ha hb' hab
  have hlin : a * inner ℝ (A x + b) y₁ + b' * inner ℝ (A x + b) y₂ =
      inner ℝ (A x + b) (a • y₁ + b' • y₂) := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
  simp only [smul_eq_mul] at h1 h2 ⊢
  nlinarith [heps]

/-- **Unique maximizer and Lipschitz argmax stability for `nesterovSmooth`**:
when `Y` is nonempty, closed, convex, `phi` is convex continuous on `Y`, `d` is `σ`-strongly
convex continuous on `Y` (`0 < σ`), and `0 < ε`, there exists a unique maximizer `u x ∈ Y` for
every `x`, and `‖u x₁ - u x₂‖ ≤ (‖A‖ / (ε * σ)) * ‖x₁ - x₂‖`. -/
theorem exists_lipschitz_argmax_nesterovSmooth {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : E →L[ℝ] F) (b : F) (phi d : F → ℝ) {eps sigma : ℝ} (heps : 0 < eps) (hsigma : 0 < sigma)
    {Y : Set F} (hYne : Y.Nonempty) (hYcl : IsClosed Y) (hphi_conv : ConvexOn ℝ Y phi)
    (hphi_cont : ContinuousOn phi Y) (hd_sc : StrongConvexOn Y sigma d)
    (hd_cont : ContinuousOn d Y) :
    ∃ u : E → F,
      (∀ x : E, u x ∈ Y ∧ IsMaxOn (fun y ↦ inner ℝ (A x + b) y - phi y - eps * d y) Y (u x)) ∧
      (∀ x₁ x₂ : E, ‖u x₁ - u x₂‖ ≤ (‖A‖ / (eps * sigma)) * ‖x₁ - x₂‖) := by
  have hex : ∀ x : E, ∃! y : F,
      y ∈ Y ∧ IsMaxOn (fun w ↦ inner ℝ (A x + b) w - phi w - eps * d w) Y y := fun x ↦
    Optimization.existsUnique_isMaxOn_of_strongConcaveOn hYne hYcl
      ((((continuous_const.inner continuous_id).continuousOn).sub hphi_cont).sub
        (continuousOn_const.mul hd_cont))
      (strongConcaveOn_nesterovObjective A b phi d heps hphi_conv hd_sc x)
      (mul_pos heps hsigma)
  choose u hu_spec _ using hex
  refine ⟨u, hu_spec, fun x₁ x₂ ↦ ?_⟩
  by_cases heq : u x₁ = u x₂
  · rw [heq, sub_self, norm_zero]
    exact mul_nonneg (div_nonneg (norm_nonneg A) (mul_pos heps hsigma).le) (norm_nonneg _)
  · have hsc1 := strongConcaveOn_nesterovObjective A b phi d heps hphi_conv hd_sc x₁
    have hsc2 := strongConcaveOn_nesterovObjective A b phi d heps hphi_conv hd_sc x₂
    have hg1 := Optimization.half_mul_norm_sub_sq_le_sub_of_isMaxOn_strongConcaveOn hsc1
      (hu_spec x₁).2 (hu_spec x₁).1 (hu_spec x₂).1
    have hg2 := Optimization.half_mul_norm_sub_sq_le_sub_of_isMaxOn_strongConcaveOn hsc2
      (hu_spec x₂).2 (hu_spec x₂).1 (hu_spec x₁).1
    have hsum : (eps * sigma) * ‖u x₁ - u x₂‖ ^ 2 ≤ inner ℝ (A (x₁ - x₂)) (u x₁ - u x₂) := by
      have hsub1 : (inner ℝ (A x₁ + b) (u x₁) - phi (u x₁) - eps * d (u x₁)) -
          (inner ℝ (A x₁ + b) (u x₂) - phi (u x₂) - eps * d (u x₂)) +
          ((inner ℝ (A x₂ + b) (u x₂) - phi (u x₂) - eps * d (u x₂)) -
            (inner ℝ (A x₂ + b) (u x₁) - phi (u x₁) - eps * d (u x₁))) =
          inner ℝ (A (x₁ - x₂)) (u x₁ - u x₂) := by
        rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
          inner_add_left, inner_add_left, inner_add_left, inner_add_left]
        ring
      rw [norm_sub_rev (u x₂) (u x₁)] at hg1
      linarith
    have hcs : inner ℝ (A (x₁ - x₂)) (u x₁ - u x₂) ≤ ‖A‖ * ‖x₁ - x₂‖ * ‖u x₁ - u x₂‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _))
    have hpos : 0 < ‖u x₁ - u x₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
    have hmul : (eps * sigma) * ‖u x₁ - u x₂‖ ≤ ‖A‖ * ‖x₁ - x₂‖ :=
      le_of_mul_le_mul_right (by nlinarith [hsum.trans hcs]) hpos
    rw [div_mul_eq_mul_div, le_div_iff₀' (mul_pos heps hsigma)]
    exact hmul

/-- **Exact gradient and `(‖A‖² / (ε σ))`-Lipschitz smoothness of `nesterovSmooth`**:
when `u x ∈ Y` is a Lipschitz maximizer selection, `HasGradientAt (nesterovSmooth ...) (A* (u x)) x`
and `‖∇ nesterovSmooth(x₁) - ∇ nesterovSmooth(x₂)‖ ≤ (‖A‖² / (ε σ)) * ‖x₁ - x₂‖`. -/
theorem hasGradientAt_and_lipschitz_grad_nesterovSmooth {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (A : E →L[ℝ] F) (b : F) (phi d : F → ℝ) {eps sigma : ℝ}
    (heps : 0 < eps) (hsigma : 0 < sigma) {Y : Set F} (hYne : Y.Nonempty) (hYcl : IsClosed Y)
    (hphi_conv : ConvexOn ℝ Y phi) (hphi_cont : ContinuousOn phi Y)
    (hd_sc : StrongConvexOn Y sigma d) (hd_cont : ContinuousOn d Y) :
    ∃ u : E → F,
      (∀ x : E, u x ∈ Y ∧ HasGradientAt (nesterovSmooth A b phi d eps Y) (A.adjoint (u x)) x) ∧
      (∀ x₁ x₂ : E, ‖A.adjoint (u x₁) - A.adjoint (u x₂)‖ ≤
        (‖A‖ ^ 2 / (eps * sigma)) * ‖x₁ - x₂‖) := by
  obtain ⟨u, hu_max, hu_lip⟩ := exists_lipschitz_argmax_nesterovSmooth A b phi d heps hsigma
    hYne hYcl hphi_conv hphi_cont hd_sc hd_cont
  have hu_cont : Continuous u := by
    rw [continuous_iff_continuousAt]; intro x₀
    exact Metric.continuousAt_iff.mpr fun δ hδ ↦ by
      let L : ℝ := ‖A‖ / (eps * sigma) + 1
      have hL : 0 < L := by positivity [norm_nonneg A, mul_pos heps hsigma]
      refine ⟨δ / L, div_pos hδ hL, fun x hx ↦ ?_⟩
      have h1 := hu_lip x x₀
      have h2 : (‖A‖ / (eps * sigma)) * ‖x - x₀‖ ≤ L * ‖x - x₀‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      rw [dist_eq_norm] at hx ⊢
      have h3 : L * ‖x - x₀‖ < δ := (mul_lt_mul_of_pos_left hx hL).trans_eq
        (mul_div_cancel₀ δ hL.ne')
      exact (h1.trans h2).trans_lt h3
  refine ⟨u, fun x ↦ ⟨(hu_max x).1, ?_⟩, fun x₁ x₂ ↦ ?_⟩
  · have hφ : ∀ p : E × F,
        HasGradientAt (fun w : E ↦ inner ℝ (A w + b) p.2 - phi p.2 - eps * d p.2)
          (A.adjoint p.2) p.1 := fun p ↦ by
      have heq : (fun w : E ↦ inner ℝ (A w + b) p.2 - phi p.2 - eps * d p.2) =
          fun w : E ↦ inner ℝ (A.adjoint p.2) w + (inner ℝ b p.2 - phi p.2 - eps * d p.2) := by
        ext w; rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left, real_inner_comm]; ring
      rw [heq, hasGradientAt_iff_hasFDerivAt]
      have hdual : (InnerProductSpace.toDual ℝ E (A.adjoint p.2) : E →L[ℝ] ℝ) =
          innerSL ℝ (A.adjoint p.2) := by
        ext w; simp [InnerProductSpace.toDual_apply_apply]
      rw [hdual]
      exact ((innerSL ℝ (A.adjoint p.2)).hasFDerivAt.add_const _ :
        HasFDerivAt (fun w : E ↦ innerSL ℝ (A.adjoint p.2) w +
          (inner ℝ b p.2 - phi p.2 - eps * d p.2)) (innerSL ℝ (A.adjoint p.2)) p.1)
    exact Optimization.hasGradientAt_sSup_of_isMaxOn (gx := fun _ y ↦ A.adjoint y)
      (Eventually.of_forall hu_max) hu_cont.continuousAt (Eventually.of_forall hφ)
      ((A.adjoint.continuous.comp continuous_snd).continuousAt :
        ContinuousAt (fun p : E × F ↦ A.adjoint p.2) (x, u x))
  · rw [← map_sub]
    calc ‖A.adjoint (u x₁ - u x₂)‖ ≤ ‖A.adjoint‖ * ‖u x₁ - u x₂‖ := A.adjoint.le_opNorm _
      _ = ‖A‖ * ‖u x₁ - u x₂‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ ‖A‖ * ((‖A‖ / (eps * sigma)) * ‖x₁ - x₂‖) :=
        mul_le_mul_of_nonneg_left (hu_lip x₁ x₂) (norm_nonneg A)
      _ = (‖A‖ ^ 2 / (eps * sigma)) * ‖x₁ - x₂‖ := by ring

/-- Counterexample showing that unscaled `ε / 2` approximation-gap and `1 / ε` gradient-Lipschitz
constants fail for `nesterovSmooth` when `‖A‖ > 1` or `max_Y d > 1 / 2`: on `E = F = ℝ`,
`Y = [-2, 2]`, `A = (2 : ℝ) • id`, `b = 0`, `φ = 0`, and `1`-strongly convex `d(y) = (1/2) y²`
(`min_Y d = 0`):
(1) At `x = 1/2 ∈ Y, ε = 1`, `J(1/2) - J_ε(1/2) = 3/2 > 1/2 = ε / 2`;
(2) On `x₁ = 0, x₂ = 1/2, ε = 1`, `|∇J_ε(1/2) - ∇J_ε(0)| = 2 > 1/2 = (1/ε) |1/2 - 0|`. -/
theorem erratum_nesterov_smoothing_constants_disproof :
    let A : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let d : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * y ^ 2
    let Y : Set ℝ := Set.Icc (-2) 2
    (StrongConvexOn Y 1 d ∧ ContinuousOn d Y ∧ (0 : ℝ) ∈ Y ∧ d 0 = 0 ∧
      ∀ y ∈ Y, 0 ≤ d y) ∧
    (maxLinearConjugate A 0 0 Y (1 / 2) - nesterovSmooth A 0 0 d 1 Y (1 / 2) = 3 / 2 ∧
      (1 / 2 : ℝ) < 3 / 2) ∧
    (HasDerivAt (nesterovSmooth A 0 0 d 1 Y) 0 0 ∧
      HasDerivAt (nesterovSmooth A 0 0 d 1 Y) 2 (1 / 2) ∧
      (1 / (1 : ℝ)) * |(1 / 2 : ℝ) - 0| < |(2 : ℝ) - 0|) := by
  intro A d Y
  have hd_prop : StrongConvexOn Y 1 d ∧ ContinuousOn d Y ∧ (0 : ℝ) ∈ Y ∧ d 0 = 0 ∧
      ∀ y ∈ Y, 0 ≤ d y := by
    refine ⟨⟨convex_Icc _ _, fun x _ y _ a b ha hb hab ↦ ?_⟩, ?_, by norm_num [Y], by norm_num [d],
      fun y _ ↦ by dsimp [d]; positivity⟩
    · simp only [d, smul_eq_mul, Real.norm_eq_abs, sq_abs]
      have hid : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
        calc a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
            = a * (a + b) * x ^ 2 + b * (a + b) * y ^ 2 - (a * x + b * y) ^ 2 := by
                rw [hab]; ring
          _ = a * b * (x - y) ^ 2 := by ring
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y)), hid]
    · exact (continuous_const.mul (continuous_pow 2)).continuousOn
  have hJeps : ∀ x : ℝ, |x| ≤ 1 → nesterovSmooth A 0 0 d 1 Y x = 2 * x ^ 2 := fun x hx ↦ by
    have hmax : IsMaxOn (fun y : ℝ ↦ inner ℝ (A x + 0) y - 0 - 1 * d y) Y (2 * x) := fun y _ ↦ by
      simp only [A, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        add_zero, RCLike.inner_apply, conj_trivial, sub_zero, one_mul, d]
      change y * (2 * x) - (1 / 2 : ℝ) * y ^ 2 ≤ (2 * x) * (2 * x) - (1 / 2 : ℝ) * (2 * x) ^ 2
      nlinarith [sq_nonneg (y - 2 * x)]
    have h2x_mem : 2 * x ∈ Y := ⟨by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hx).2]⟩
    have hval : nesterovSmooth A 0 0 d 1 Y x = inner ℝ (A x + 0) (2 * x) - 0 - 1 * d (2 * x) := by
      rw [nesterovSmooth, IsGreatest.csSup_eq]
      exact ⟨⟨2 * x, h2x_mem, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmax hy⟩
    rw [hval]
    simp only [A, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      add_zero, RCLike.inner_apply, conj_trivial, sub_zero, one_mul, d]
    ring
  have hJ_half : maxLinearConjugate A 0 0 Y (1 / 2) = 2 := by
    have hmax : IsMaxOn (fun y : ℝ ↦ inner ℝ (A (1 / 2) + 0) y - 0) Y 2 := fun y hy ↦ by
      simp only [A, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        add_zero, RCLike.inner_apply, conj_trivial, sub_zero]
      change y * (2 * (1 / 2 : ℝ)) ≤ 2 * (2 * (1 / 2 : ℝ)); linarith [hy.2]
    have hval : maxLinearConjugate A 0 0 Y (1 / 2) = inner ℝ (A (1 / 2) + 0) 2 - 0 := by
      rw [maxLinearConjugate, IsGreatest.csSup_eq]
      exact ⟨⟨2, by norm_num [Y], rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmax hy⟩
    rw [hval]; simp [A]
  have hJeps_half : nesterovSmooth A 0 0 d 1 Y (1 / 2) = 1 / 2 := by
    rw [hJeps (1 / 2) (by norm_num)]; norm_num
  have hd_zero : HasDerivAt (nesterovSmooth A 0 0 d 1 Y) 0 0 := by
    have hev : nesterovSmooth A 0 0 d 1 Y =ᶠ[𝓝 0] (fun x : ℝ ↦ 2 * x ^ 2) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1)] with x hx
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx; exact hJeps x hx.le
    exact (by simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul 2 :
      HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2) 0 0).congr_of_eventuallyEq hev
  have hd_half : HasDerivAt (nesterovSmooth A 0 0 d 1 Y) 2 (1 / 2) := by
    have hev : nesterovSmooth A 0 0 d 1 Y =ᶠ[𝓝 (1 / 2 : ℝ)] (fun x : ℝ ↦ 2 * x ^ 2) := by
      filter_upwards [Metric.ball_mem_nhds (1 / 2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
      rw [Metric.mem_ball, Real.dist_eq] at hx
      exact hJeps x (abs_le.mpr ⟨by linarith [(abs_lt.mp hx).1], by linarith [(abs_lt.mp hx).2]⟩)
    exact (by simpa using (hasDerivAt_pow 2 (1 / 2 : ℝ)).const_mul 2 :
      HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2) 2 (1 / 2)).congr_of_eventuallyEq hev
  refine ⟨hd_prop, ⟨by rw [hJ_half, hJeps_half]; norm_num, by norm_num⟩,
    hd_zero, hd_half, by norm_num⟩

end NesterovSmoothing

/-! ### 2. Equality-Constraint and Quadratic-Proximal Lagrangians -/

section SmoothedLagrangian

/-- Unsmoothed equality-constraint penalization Lagrangian:
`J(θ, Z) = sup_β ∑ i, ⟪β_i, x_i + γ_i - (A_θ(s_i) z_i + b_θ(s_i))⟫` in `EReal`. -/
noncomputable def eqConstraintLagrangian {n N : ℕ}
    (xData gamma Azb : Fin N → EuclideanSpace ℝ (Fin n)) : EReal :=
  sSup (Set.range fun beta : Fin N → EuclideanSpace ℝ (Fin n) ↦
    ((∑ i : Fin N, inner ℝ (beta i) (xData i + gamma i - Azb i) : ℝ) : EReal))

/-- When any equality residual `xData i + gamma i - Azb i` is nonzero, scaling
`beta i := t • (xData i + gamma i - Azb i)` drives `eqConstraintLagrangian` to `⊤`. -/
theorem eqConstraintLagrangian_eq_top_of_ne {n N : ℕ}
    {xData gamma Azb : Fin N → EuclideanSpace ℝ (Fin n)}
    (hne : ∃ i, xData i + gamma i ≠ Azb i) :
    eqConstraintLagrangian xData gamma Azb = ⊤ := by
  obtain ⟨i₀, hi₀⟩ := hne
  let r : Fin N → EuclideanSpace ℝ (Fin n) := fun i ↦ xData i + gamma i - Azb i
  have hpos : 0 < ‖r i₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hi₀))
  rw [EReal.eq_top_iff_forall_lt]; intro y
  let t : ℝ := (|y| + 1) / ‖r i₀‖ ^ 2
  have ht : 0 < t := div_pos (by positivity) hpos
  let beta : Fin N → EuclideanSpace ℝ (Fin n) := fun i ↦ t • r i
  have hsingle : t * ‖r i₀‖ ^ 2 ≤ ∑ i : Fin N, inner ℝ (beta i) (r i) := by
    have hterm : ∀ i : Fin N, inner ℝ (beta i) (r i) = t * ‖r i‖ ^ 2 := fun i ↦ by
      rw [inner_smul_left, real_inner_self_eq_norm_sq]; simp
    simp_rw [hterm]
    exact Finset.single_le_sum (fun i _ ↦ mul_nonneg ht.le (sq_nonneg ‖r i‖)) (Finset.mem_univ i₀)
  have ht_mul : t * ‖r i₀‖ ^ 2 = |y| + 1 := div_mul_cancel₀ (|y| + 1) hpos.ne'
  exact (EReal.coe_lt_coe_iff.mpr (by linarith [le_abs_self y])).trans_le (le_sSup ⟨beta, rfl⟩)

/-- Exact indicator characterization of `eqConstraintLagrangian`:
`eqConstraintLagrangian xData gamma Azb = 0 ↔ ∀ i, xData i + gamma i = Azb i`. -/
theorem eqConstraintLagrangian_eq_zero_iff {n N : ℕ}
    {xData gamma Azb : Fin N → EuclideanSpace ℝ (Fin n)} :
    eqConstraintLagrangian xData gamma Azb = 0 ↔ ∀ i, xData i + gamma i = Azb i := by
  refine ⟨fun h0 ↦ ?_, fun heq ↦ ?_⟩
  · by_contra hnot; push Not at hnot
    rw [eqConstraintLagrangian_eq_top_of_ne hnot] at h0; exact absurd h0 (by decide)
  · have hrange : (Set.range fun beta : Fin N → EuclideanSpace ℝ (Fin n) ↦
        ((∑ i : Fin N, inner ℝ (beta i) (xData i + gamma i - Azb i) : ℝ) : EReal)) = {0} := by
      ext v; simp only [Set.mem_range, Set.mem_singleton_iff]
      refine ⟨fun ⟨beta, hb⟩ ↦ ?_, fun hv ↦ hv ▸ ⟨0, by simp⟩⟩
      rw [← hb]; have hzero : ∀ i, xData i + gamma i - Azb i = 0 := fun i ↦ sub_eq_zero.mpr (heq i)
      simp [hzero]
    rw [eqConstraintLagrangian, hrange, sSup_singleton]

/-- Per-sample dualized predictability constraints prior to enforcing the affine-image equality
constraint `x_i + γ_i = A_θ(s_i) z_i + b_θ(s_i)`. -/
def PredPenalizedSampleFeasible {n l p : ℕ} (H : Matrix (Fin l) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin l)) (Kcone : ProperCone ℝ (EuclideanSpace ℝ (Fin l)))
    (c x : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin n) (Fin p) ℝ)
    (b γ : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin p))
    (lam : EuclideanSpace ℝ (Fin l)) : Prop :=
  z ∈ conicPrimitiveSet H h Kcone ∧
    lam ∈ ProperCone.innerDual (Kcone : Set (EuclideanSpace ℝ (Fin l))) ∧
    matMulCLM Aᵀ c - matMulCLM Hᵀ lam = 0 ∧
    inner ℝ c (x + γ - b) - inner ℝ lam h ≤ 0

@[simp, grind =] lemma predPenalizedSampleFeasible_iff {n l p : ℕ}
    {H : Matrix (Fin l) (Fin p) ℝ} {h : EuclideanSpace ℝ (Fin l)}
    {Kcone : ProperCone ℝ (EuclideanSpace ℝ (Fin l))}
    {c x : EuclideanSpace ℝ (Fin n)} {A : Matrix (Fin n) (Fin p) ℝ}
    {b γ : EuclideanSpace ℝ (Fin n)} {z : EuclideanSpace ℝ (Fin p)}
    {lam : EuclideanSpace ℝ (Fin l)} :
    PredPenalizedSampleFeasible H h Kcone c x A b γ z lam ↔
      z ∈ conicPrimitiveSet H h Kcone ∧
        lam ∈ ProperCone.innerDual (Kcone : Set (EuclideanSpace ℝ (Fin l))) ∧
        matMulCLM Aᵀ c - matMulCLM Hᵀ lam = 0 ∧
        inner ℝ c (x + γ - b) - inner ℝ lam h ≤ 0 := .rfl

/-- Optimal value of the equality-dualized predictability program with objective
`(1 / N) ∑ ‖γ_i‖ + eqConstraintLagrangian`. -/
noncomputable def predPenalizedOptVal {n l p K N : ℕ}
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin l) (Fin p) ℝ) (h : EuclideanSpace ℝ (Fin l))
    (Kcone : ProperCone ℝ (EuclideanSpace ℝ (Fin l)))
    (xData : Fin N → EuclideanSpace ℝ (Fin n)) (sData : Fin N → EuclideanSpace ℝ (Fin K)) : EReal :=
  sInf {v : EReal | ∃ (A0 : Matrix (Fin n) (Fin p) ℝ) (A1 : Fin K → Matrix (Fin n) (Fin p) ℝ)
    (b0 : EuclideanSpace ℝ (Fin n)) (b1 : Fin K → EuclideanSpace ℝ (Fin n))
    (γ : Fin N → EuclideanSpace ℝ (Fin n)) (z : Fin N → EuclideanSpace ℝ (Fin p))
    (lam : Fin N → EuclideanSpace ℝ (Fin l)),
      (∀ i, PredPenalizedSampleFeasible H h Kcone (c (sData i)) (xData i)
        (affineMatrixParam A0 A1 (sData i)) (affineVecParam b0 b1 (sData i))
        (γ i) (z i) (lam i)) ∧
      v = ((N : ℝ)⁻¹ : EReal) * ∑ i : Fin N, (‖γ i‖ : EReal) +
        eqConstraintLagrangian xData γ
          (fun i ↦ matMulCLM (affineMatrixParam A0 A1 (sData i)) (z i) +
            affineVecParam b0 b1 (sData i))}

/-- Dualizing `x_i + γ_i = A_θ(s_i) z_i + b_θ(s_i)` via `eqConstraintLagrangian` preserves the
exact optimal value `reformPredOptVal`. -/
theorem predictability_problem_J_eq_reformPredOptVal {n l p K N : ℕ}
    (c : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin l) (Fin p) ℝ) (h : EuclideanSpace ℝ (Fin l))
    (Kcone : ProperCone ℝ (EuclideanSpace ℝ (Fin l)))
    (xData : Fin N → EuclideanSpace ℝ (Fin n)) (sData : Fin N → EuclideanSpace ℝ (Fin K)) :
    predPenalizedOptVal c H h Kcone xData sData =
      reformPredOptVal c H h Kcone xData sData := by
  refine le_antisymm (le_sInf ?_) (le_sInf ?_)
  · rintro _ ⟨A0, A1, b0, b1, γ, z, lam, hfeas, rfl⟩
    have hp : ∀ i, PredPenalizedSampleFeasible H h Kcone (c (sData i)) (xData i)
        (affineMatrixParam A0 A1 (sData i)) (affineVecParam b0 b1 (sData i))
        (γ i) (z i) (lam i) := fun i ↦
      let ⟨hz, hlam, _, hstat, hineq⟩ := hfeas i; ⟨hz, hlam, hstat, hineq⟩
    have hJ : eqConstraintLagrangian xData γ
        (fun i ↦ matMulCLM (affineMatrixParam A0 A1 (sData i)) (z i) +
          affineVecParam b0 b1 (sData i)) = 0 :=
      eqConstraintLagrangian_eq_zero_iff.mpr fun i ↦ (hfeas i).2.2.1
    rw [← add_zero (((N : ℝ)⁻¹ : EReal) * ∑ i : Fin N, (‖γ i‖ : EReal)), ← hJ]
    refine sInf_le ?_; exact ⟨A0, A1, b0, b1, γ, z, lam, hp, rfl⟩
  · rintro _ ⟨A0, A1, b0, b1, γ, z, lam, hp, rfl⟩
    by_cases heq : ∀ i, xData i + γ i =
        matMulCLM (affineMatrixParam A0 A1 (sData i)) (z i) + affineVecParam b0 b1 (sData i)
    · have hfeas : ∀ i, PredReformFeasible H h Kcone (c (sData i)) (xData i)
          (affineMatrixParam A0 A1 (sData i)) (affineVecParam b0 b1 (sData i))
          (γ i) (z i) (lam i) := fun i ↦
        let ⟨hz, hlam, hstat, hineq⟩ := hp i; ⟨hz, hlam, heq i, hstat, hineq⟩
      rw [eqConstraintLagrangian_eq_zero_iff.mpr heq, add_zero]
      exact sInf_le ⟨A0, A1, b0, b1, γ, z, lam, hfeas, rfl⟩
    · push Not at heq
      have hnn : (0 : EReal) ≤ ((N : ℝ)⁻¹ : EReal) * ∑ i : Fin N, (‖γ i‖ : EReal) :=
        EReal.mul_nonneg (EReal.coe_nonneg.mpr (inv_nonneg.mpr (Nat.cast_nonneg N)))
          (Finset.sum_nonneg fun _ _ ↦ EReal.coe_nonneg.mpr (norm_nonneg _))
      rw [eqConstraintLagrangian_eq_top_of_ne heq]
      cases hval : ((N : ℝ)⁻¹ : EReal) * ∑ i : Fin N, (‖γ i‖ : EReal) with
      | bot => rw [hval] at hnn; exact absurd hnn (by decide)
      | top => simp
      | coe _ => simp

/-- Quadratic-proximal smoothed equality-constraint Lagrangian:
`sup_β ∑ i, (⟪β_i, x_i + γ_i - Azb_i⟫ - (ε / 2) ‖β_i + ε⁻¹ • γ_i‖²)`. -/
noncomputable def smoothedEqLagrangian {n N : ℕ} (eps : ℝ)
    (xData gamma Azb : Fin N → EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup (Set.range fun beta : Fin N → EuclideanSpace ℝ (Fin n) ↦
    ∑ i : Fin N, (inner ℝ (beta i) (xData i + gamma i - Azb i) -
      (eps / 2) * ‖beta i + eps⁻¹ • gamma i‖ ^ 2))

private lemma smoothedEqLagrangian_term_identity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {eps : ℝ} (heps : eps ≠ 0) (r g b : E) :
    inner ℝ b (r + g) - (eps / 2) * ‖b + eps⁻¹ • g‖ ^ 2 =
      ((1 / (2 * eps)) * ‖r‖ ^ 2 - (1 / (2 * eps)) * ‖g‖ ^ 2) -
        (eps / 2) * ‖b - eps⁻¹ • r‖ ^ 2 := by
  have h1 : ‖b + eps⁻¹ • g‖ ^ 2 = ‖b‖ ^ 2 + 2 * eps⁻¹ * inner ℝ b g + eps⁻¹ ^ 2 * ‖g‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right, mul_pow, sq_abs]; ring
  have h2 : ‖b - eps⁻¹ • r‖ ^ 2 = ‖b‖ ^ 2 - 2 * eps⁻¹ * inner ℝ b r + eps⁻¹ ^ 2 * ‖r‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right, mul_pow, sq_abs]; ring
  rw [h1, h2, inner_add_right]; field_simp [heps]; ring

/-- Closed-form quadratic evaluation of `smoothedEqLagrangian`: for `0 < ε`,
`smoothedEqLagrangian eps xData gamma Azb` equals
`∑ i, ((1 / (2 * eps)) * ‖xData i - Azb i‖² - (1 / (2 * eps)) * ‖gamma i‖²)`. -/
theorem smoothedEqLagrangian_eq {n N : ℕ} {eps : ℝ} (heps : 0 < eps)
    (xData gamma Azb : Fin N → EuclideanSpace ℝ (Fin n)) :
    smoothedEqLagrangian eps xData gamma Azb =
      ∑ i : Fin N, ((1 / (2 * eps)) * ‖xData i - Azb i‖ ^ 2 -
        (1 / (2 * eps)) * ‖gamma i‖ ^ 2) := by
  refine IsGreatest.csSup_eq ⟨⟨fun i ↦ eps⁻¹ • (xData i - Azb i),
    Finset.sum_congr rfl fun i _ ↦ ?_⟩, ?_⟩
  · have hid := smoothedEqLagrangian_term_identity heps.ne' (xData i - Azb i) (gamma i)
      (eps⁻¹ • (xData i - Azb i))
    rw [show xData i + gamma i - Azb i = (xData i - Azb i) + gamma i by abel, hid, sub_self,
      norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero]
  · rintro _ ⟨beta, rfl⟩
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hid := smoothedEqLagrangian_term_identity heps.ne' (xData i - Azb i) (gamma i) (beta i)
    rw [show xData i + gamma i - Azb i = (xData i - Azb i) + gamma i by abel, hid]
    linarith [mul_nonneg (div_nonneg heps.le two_pos.le)
      (sq_nonneg ‖beta i - eps⁻¹ • (xData i - Azb i)‖)]

/-- Exact squared-loss cancellation at `ε = N / 2`: for squared predictability loss
`(N : ℝ)⁻¹ * ∑ i, ‖γ_i‖²`, adding `smoothedEqLagrangian ((N : ℝ) / 2)` cancels `γ_i` identically
to `(N : ℝ)⁻¹ * ∑ i, ‖x_i - Azb_i‖²`. -/
theorem squared_predSmooth_eq_at_half_N {n N : ℕ} (hN : 0 < N)
    (xData gamma Azb : Fin N → EuclideanSpace ℝ (Fin n)) :
    (N : ℝ)⁻¹ * (∑ i : Fin N, ‖gamma i‖ ^ 2) +
        smoothedEqLagrangian ((N : ℝ) / 2) xData gamma Azb =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ‖xData i - Azb i‖ ^ 2 := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [smoothedEqLagrangian_eq (div_pos (Nat.cast_pos.mpr hN) two_pos)]
  have hcoeff : 1 / (2 * ((N : ℝ) / 2)) = (N : ℝ)⁻¹ := by field_simp [hNne]
  simp_rw [hcoeff, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

/-- Counterexample showing that combining the unsquared norm objective `(N : ℝ)⁻¹ * ∑ i, ‖γ_i‖`
with `smoothedEqLagrangian` at `ε = N / 2` does not cancel `γ_i`: for `N = 2, ε = 1` and
`xData = Azb = 0`, the sum equals `(1/2) ∑ (‖γ_i‖ - ‖γ_i‖²)`, evaluating to `-6` at `γ_i = !₂[3]`
and unbounded below as `‖γ_i‖ → ∞`. -/
theorem erratum_pred_smooth_linear_norm_disproof :
    let eps : ℝ := (2 : ℝ) / 2
    (∀ (M : ℝ), ∃ gamma : Fin 2 → EuclideanSpace ℝ (Fin 1),
      (2 : ℝ)⁻¹ * (∑ i : Fin 2, ‖gamma i‖) + smoothedEqLagrangian eps 0 gamma 0 < M) ∧
    (let gamma : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ !₂[3];
      (2 : ℝ)⁻¹ * (∑ i : Fin 2, ‖gamma i‖) + smoothedEqLagrangian eps 0 gamma 0 = -6) := by
  intro eps
  have hform (gamma : Fin 2 → EuclideanSpace ℝ (Fin 1)) :
      (2 : ℝ)⁻¹ * (∑ i : Fin 2, ‖gamma i‖) + smoothedEqLagrangian eps 0 gamma 0 =
        (2 : ℝ)⁻¹ * ∑ i : Fin 2, (‖gamma i‖ - ‖gamma i‖ ^ 2) := by
    rw [show eps = 1 by norm_num [eps], smoothedEqLagrangian_eq zero_lt_one]
    simp [Finset.sum_sub_distrib]; ring
  refine ⟨fun M ↦ ?_, ?_⟩
  · let t : ℝ := max 2 (|M| + 2)
    let gamma : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ !₂[t]
    have ht_ge : 2 ≤ t := le_max_left _ _
    have hn (i : Fin 2) : ‖gamma i‖ = t := by
      rw [EuclideanSpace.norm_eq]; simp [gamma, Real.sqrt_sq (by linarith : 0 ≤ t)]
    have hval : (2 : ℝ)⁻¹ * (∑ i : Fin 2, ‖gamma i‖) + smoothedEqLagrangian eps 0 gamma 0 =
        t - t ^ 2 := by rw [hform]; simp [hn]; ring
    exact ⟨gamma, hval ▸ by nlinarith [le_max_right 2 (|M| + 2), neg_le_abs M, le_abs_self M]⟩
  · intro gamma; rw [hform]
    have hn (i : Fin 2) : ‖gamma i‖ = 3 := by
      rw [EuclideanSpace.norm_eq]; simp [gamma, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    simp [hn]; norm_num

end SmoothedLagrangian

end Papers.arxiv_2505_15025
