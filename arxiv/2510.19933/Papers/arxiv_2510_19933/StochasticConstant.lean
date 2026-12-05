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

public import Papers.arxiv_2510_19933.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Stochastic Inexact LMO with Momentum: Constant-Parameter Analysis

Convergence analysis of the inexact Linear Minimization Oracle (LMO) algorithm with momentum under
unbiased bounded-variance stochastic gradient noise and dual-norm compatibility on general real
Hilbert spaces, formalized under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.19933».momentum_error_one_step_repaired_le`,
  `Papers.«arxiv-2510.19933».momentum_error_one_step_const_le`,
  `Papers.«arxiv-2510.19933».momentum_error_unrolled_const_le`: repaired time-varying one-step,
  constant-parameter one-step, and unrolled non-asymptotic expected momentum deviation bounds.
* `Papers.«arxiv-2510.19933».stochastic_avg_grad_norm_const_le`,
  `Papers.«arxiv-2510.19933».stochastic_avg_grad_norm_const_appendix_le`: constant-parameter
  convergence bounds for the average expected dual gradient norm.
* `Papers.«arxiv-2510.19933».stochasticOptimalAlpha`,
  `Papers.«arxiv-2510.19933».stochasticOptimalGamma`,
  `Papers.«arxiv-2510.19933».stochastic_optimal_appendix_bound_eq`,
  `Papers.«arxiv-2510.19933».stochastic_avg_grad_norm_optimal_appendix_le`: optimal constant
  schedules from the five-term bound and explicit $O(K^{-1/4}) + O(K^{-1/2}) + O(K^{-3/4})$ rate.
* `Papers.«arxiv-2510.19933».stochasticMainAlpha`,
  `Papers.«arxiv-2510.19933».stochasticMainGamma`,
  `Papers.«arxiv-2510.19933».stochastic_avg_grad_norm_optimal_main_le`: normalized main-text
  schedules and explicit $O(K^{-1/4})$ convergence bound.

## Source correspondence

Read against `arxiv_submission.tex` (`arXiv:2510.19933v1`):
* Lemma `\ref{lemma:inexact_momentum_error_main}` (lines 266–273, Appendix B.3 lines 719–785):
  `momentum_error_one_step_repaired_le`, `momentum_error_one_step_const_le`,
  `momentum_error_unrolled_const_le`.
* Theorem `\ref{thm:stochastic}` (lines 280–287, Appendix B.3 lines 787–859):
  `stochastic_avg_grad_norm_const_le`, `stochastic_avg_grad_norm_const_appendix_le`.
* Corollary `\ref{cor:stochastic_optimal_rate}` (lines 295–309, Appendix B.3 lines 852–959):
  `stochasticOptimalAlpha`, `stochasticOptimalGamma`, `stochastic_optimal_appendix_bound_eq`,
  `stochastic_avg_grad_norm_optimal_appendix_le`, `stochasticMainAlpha`, `stochasticMainGamma`,
  `stochastic_avg_grad_norm_optimal_main_le`. For time-varying step sizes, the literal display in
  Lemma `\ref{lemma:inexact_momentum_error_main}` writes step index $k$ rather than the previous
  step index in the gradient-drift term (documented in `Papers/arxiv-2510.19933/Errata.lean` and
  `README.md#formalization-notes`); `momentum_error_one_step_repaired_le` proves the repaired
  time-varying bound, while `momentum_error_one_step_const_le` and
  `momentum_error_unrolled_const_le` establish both constant-parameter bounds.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_19933

open Filter Finset MeasureTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace

/-! ### Measurability, uniform iterate bounds, and automatic integrability -/

section IntegrabilityHelpers

private lemma nonempty_of_probMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] : Nonempty Ω := by
  by_contra h; rw [not_nonempty_iff] at h
  have h1 := measure_univ (μ := μ)
  rw [Set.eq_empty_of_isEmpty (Set.univ : Set Ω), measure_empty] at h1; exact one_ne_zero h1.symm

private lemma integral_add3_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f₁ f₂ : Ω → ℝ} (c : ℝ) (hf₁ : Integrable f₁ μ)
    (hf₂ : Integrable f₂ μ) : ∫ ω, (f₁ ω + f₂ ω + c) ∂μ = ∫ ω, f₁ ω ∂μ + ∫ ω, f₂ ω ∂μ + c := by
  rw [integral_add (f := fun ω ↦ f₁ ω + f₂ ω) (g := fun _ ↦ c) (hf₁.add hf₂)
    (integrable_const c), integral_add hf₁ hf₂, integral_const, probReal_univ, one_smul]

private lemma integrable_dualNorm_of_memLp2 {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure Ω} [IsFiniteMeasure μ]
    {p q : E → ℝ} {ρ : ℝ} {Z : Ω → E} (hd : TauCeti.IsDualNormPair p q) (hρ : 0 ≤ ρ)
    (hcompat : ∀ v : E, q v ≤ ρ * ‖v‖) (hZ : MemLp Z 2 μ) : Integrable (fun ω ↦ q (Z ω)) μ := by
  have hq_cont := isDualNormPair_continuous_right_of_le_norm hd hρ hcompat
  refine (((hZ.integrable one_le_two).norm).const_mul ρ).mono'
    (hq_cont.comp_aestronglyMeasurable hZ.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (hd.nonneg_right _)]; exact hcompat _

private lemma stronglyAdapted_of_inexactLMO_iterates {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ℱ : Filtration ℕ mΩ} {x dHat : ℕ → Ω → E}
    {x₀ : E} {γ : ℕ → ℝ} (hx0 : ∀ ω, x 0 ω = x₀)
    (hdHat_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (dHat k))
    (hx : ∀ k ω, x (k + 1) ω = x k ω + γ k • dHat k ω) : StronglyAdapted ℱ x := by
  intro k; induction k with
  | zero => rw [funext hx0]; exact stronglyMeasurable_const
  | succ k ih =>
    rw [show x (k + 1) = fun ω ↦ x k ω + γ k • dHat k ω from funext (hx k)]
    exact (ih.mono (ℱ.mono (Nat.le_succ k))).add ((hdHat_sm k).const_smul (γ k))

private lemma stronglyMeasurable_momentum_iterates {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {g : E → E} {x gStoch m : ℕ → Ω → E} {α : ℕ → ℝ} {σ : ℝ} (hg_cont : Continuous g)
    (hx_adapt : StronglyAdapted ℱ x) (horacle : IsStochasticGradientOracle μ ℱ g x gStoch σ)
    (hm0 : m 0 = gStoch 0) (hm : ∀ k ω, m (k + 1) ω = (1 - α k) • m k ω + α k • gStoch k ω) :
    ∀ k, StronglyMeasurable (m k) := by
  have hg_sm : ∀ k, StronglyMeasurable (fun ω ↦ g (x k ω)) := fun k ↦
    hg_cont.comp_stronglyMeasurable ((hx_adapt k).mono (ℱ.le k))
  have hgStoch_sm : ∀ k, StronglyMeasurable (gStoch k) := fun k ↦ by
    have hnoise := ((isStochasticGradientOracle_iff.1 horacle).2.1 k).mono (ℱ.le (k + 1))
    rw [show gStoch k = fun ω ↦ (gStoch k ω - g (x k ω)) + g (x k ω) by ext ω; abel]
    exact hnoise.add (hg_sm k)
  intro k; induction k with
  | zero => rw [hm0]; exact hgStoch_sm 0
  | succ k ih =>
    rw [show m (k + 1) = fun ω ↦ (1 - α k) • m k ω + α k • gStoch k ω from funext (hm k)]
    exact (ih.const_smul (1 - α k)).add ((hgStoch_sm k).const_smul (α k))

private lemma drift_dualNorm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p q : E → ℝ} {L γ δ : ℝ} {f : E → ℝ} {g : E → E} {x mNext dHat : E}
    (hd : TauCeti.IsDualNormPair p q) (hf : IsGradientLipschitz p q L f g)
    (hlmo : IsInexactLMO p mNext dHat δ) (hγ : 0 ≤ γ) :
    q (g x - g (x + γ • dHat)) ≤ L * γ * (1 + δ) := by
  calc q (g x - g (x + γ • dHat))
      ≤ L * p (x - (x + γ • dHat)) := (isGradientLipschitz_iff.1 hf).2.2 x (x + γ • dHat)
    _ = L * (γ * p dHat) := by
        rw [show x - (x + γ • dHat) = -(γ • dHat) by abel, hd.neg_left, hd.smul_left,
          abs_of_nonneg hγ]
    _ ≤ L * (γ * (1 + δ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hlmo.norm_le hd) hγ) hf.nonneg
    _ = L * γ * (1 + δ) := by ring

private lemma integrable_dualNorm_momentum_error {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {p q : E → ℝ} {L ρ σ : ℝ} {f : E → ℝ} {g : E → E}
    {x gStoch m dHat : ℕ → Ω → E} {α γ δ : ℕ → ℝ} (hd : TauCeti.IsDualNormPair p q) (hρ : 0 ≤ ρ)
    (hcompat : ∀ v : E, q v ≤ ρ * ‖v‖) (hf : IsGradientLipschitz p q L f g)
    (hg_cont : Continuous g) (hx_adapt : StronglyAdapted ℱ x)
    (horacle : IsStochasticGradientOracle μ ℱ g x gStoch σ) (hm0 : m 0 = gStoch 0)
    (hm : ∀ k ω, m (k + 1) ω = (1 - α k) • m k ω + α k • gStoch k ω)
    (hlmo : ∀ k ω, IsInexactLMO p (m (k + 1) ω) (dHat k ω) (δ k))
    (hx : ∀ k ω, x (k + 1) ω = x k ω + γ k • dHat k ω) (hγ : ∀ k, 0 ≤ γ k) :
    ∀ k, Integrable (fun ω ↦ q (m (k + 1) ω - g (x k ω))) μ := by
  have hq_cont := isDualNormPair_continuous_right_of_le_norm hd hρ hcompat
  have hm_sm := stronglyMeasurable_momentum_iterates hg_cont hx_adapt horacle hm0 hm
  have hg_sm : ∀ k, StronglyMeasurable (fun ω ↦ g (x k ω)) := fun k ↦
    hg_cont.comp_stronglyMeasurable ((hx_adapt k).mono (ℱ.le k))
  have hqξ_int : ∀ k, Integrable (fun ω ↦ q (gStoch k ω - g (x k ω))) μ := fun k ↦
    integrable_dualNorm_of_memLp2 hd hρ hcompat ((isStochasticGradientOracle_iff.1 horacle).2.2.1 k)
  intro k; induction k with
  | zero =>
    refine (hqξ_int 0).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only; congr 1; rw [hm 0 ω, congr_fun hm0 ω]; module
  | succ k ih =>
    have hsm := hq_cont.comp_stronglyMeasurable ((hm_sm (k + 2)).sub (hg_sm (k + 1)))
    refine (((ih.const_mul |1 - α (k + 1)|).add
      ((hqξ_int (k + 1)).const_mul |α (k + 1)|)).add
      (integrable_const (|1 - α (k + 1)| * (L * γ k * (1 + δ k))))).mono'
      hsm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hd.nonneg_right _)]
    have hdecomp : m (k + 2) ω - g (x (k + 1) ω) =
        (1 - α (k + 1)) • (m (k + 1) ω - g (x k ω)) +
          α (k + 1) • (gStoch (k + 1) ω - g (x (k + 1) ω)) +
          (1 - α (k + 1)) • (g (x k ω) - g (x (k + 1) ω)) := by rw [hm (k + 1) ω]; module
    have htri1 := isDualNormPair_add_le_right hd
      ((1 - α (k + 1)) • (m (k + 1) ω - g (x k ω)) +
        α (k + 1) • (gStoch (k + 1) ω - g (x (k + 1) ω)))
      ((1 - α (k + 1)) • (g (x k ω) - g (x (k + 1) ω)))
    have htri2 := isDualNormPair_add_le_right hd
      ((1 - α (k + 1)) • (m (k + 1) ω - g (x k ω)))
      (α (k + 1) • (gStoch (k + 1) ω - g (x (k + 1) ω)))
    rw [hd.smul_right] at htri1; rw [hd.smul_right, hd.smul_right] at htri2
    have hdr_le : |1 - α (k + 1)| * q (g (x k ω) - g (x (k + 1) ω)) ≤
        |1 - α (k + 1)| * (L * γ k * (1 + δ k)) := by
      rw [hx k ω]
      exact mul_le_mul_of_nonneg_left (drift_dualNorm_le hd hf (hlmo k ω) (hγ k)) (abs_nonneg _)
    dsimp only [Pi.add_apply]
    rw [hdecomp]; linarith

private lemma exists_primal_dist_bound_iterates {Ω E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p q : E → ℝ} {x m dHat : ℕ → Ω → E}
    {x₀ : E} {γ δ : ℕ → ℝ} (hd : TauCeti.IsDualNormPair p q) (hx0 : ∀ ω, x 0 ω = x₀)
    (hlmo : ∀ k ω, IsInexactLMO p (m (k + 1) ω) (dHat k ω) (δ k))
    (hx : ∀ k ω, x (k + 1) ω = x k ω + γ k • dHat k ω) (hγ : ∀ k, 0 ≤ γ k) (k : ℕ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ ω, p (x k ω - x₀) ≤ R := by
  induction k with
  | zero => exact ⟨0, le_rfl, fun ω ↦ by rw [hx0 ω, sub_self, hd.map_zero_left]⟩
  | succ k ih =>
    obtain ⟨R, hR0, hR⟩ := ih
    refine ⟨R + γ k * (1 + max (0 : ℝ) (δ k)),
      add_nonneg hR0 (mul_nonneg (hγ k) (add_nonneg zero_le_one (le_max_left 0 _))), fun ω ↦ ?_⟩
    rw [show x (k + 1) ω - x₀ = (x k ω - x₀) + γ k • dHat k ω by rw [hx k ω]; abel]
    calc p ((x k ω - x₀) + γ k • dHat k ω)
        ≤ p (x k ω - x₀) + p (γ k • dHat k ω) := isDualNormPair_add_le_left hd _ _
      _ = p (x k ω - x₀) + γ k * p (dHat k ω) := by rw [hd.smul_left, abs_of_nonneg (hγ k)]
      _ ≤ R + γ k * (1 + δ k) :=
          add_le_add (hR ω) (mul_le_mul_of_nonneg_left ((hlmo k ω).norm_le hd) (hγ k))
      _ ≤ R + γ k * (1 + max (0 : ℝ) (δ k)) := add_le_add_right
          (mul_le_mul_of_nonneg_left (add_le_add_right (le_max_right 0 (δ k)) 1) (hγ k)) R

private lemma integrable_dualNorm_grad_iterates {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {p q : E → ℝ} {L ρ : ℝ} {f : E → ℝ} {g : E → E}
    {x m dHat : ℕ → Ω → E} {x₀ : E} {γ δ : ℕ → ℝ} (hd : TauCeti.IsDualNormPair p q) (hρ : 0 ≤ ρ)
    (hcompat : ∀ v : E, q v ≤ ρ * ‖v‖) (hf : IsGradientLipschitz p q L f g)
    (hg_cont : Continuous g) (hx0 : ∀ ω, x 0 ω = x₀)
    (hdHat_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (dHat k))
    (hlmo : ∀ k ω, IsInexactLMO p (m (k + 1) ω) (dHat k ω) (δ k))
    (hx : ∀ k ω, x (k + 1) ω = x k ω + γ k • dHat k ω) (hγ : ∀ k, 0 ≤ γ k) (k : ℕ) :
    Integrable (fun ω ↦ q (g (x k ω))) μ := by
  have hx_adapt := stronglyAdapted_of_inexactLMO_iterates hx0 hdHat_sm hx
  have hsm := (isDualNormPair_continuous_right_of_le_norm hd hρ hcompat).comp_stronglyMeasurable
    (hg_cont.comp_stronglyMeasurable ((hx_adapt k).mono (ℱ.le k)))
  obtain ⟨R, _, hR⟩ := exists_primal_dist_bound_iterates hd hx0 hlmo hx hγ k
  refine (integrable_const (L * R + q (g x₀))).mono' hsm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (hd.nonneg_right _)]
  have htri := isDualNormPair_add_le_right hd (g (x k ω) - g x₀) (g x₀)
  rw [sub_add_cancel] at htri
  linarith [((isGradientLipschitz_iff.1 hf).2.2 (x k ω) x₀).trans
    (mul_le_mul_of_nonneg_left (hR ω) hf.nonneg)]

private lemma integrable_obj_iterates {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {p q : E → ℝ} {L : ℝ} {f : E → ℝ} {g : E → E}
    {x m dHat : ℕ → Ω → E} {x₀ : E} {γ δ : ℕ → ℝ} (hd : TauCeti.IsDualNormPair p q)
    (hf : IsGradientLipschitz p q L f g) (hx0 : ∀ ω, x 0 ω = x₀)
    (hdHat_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (dHat k))
    (hlmo : ∀ k ω, IsInexactLMO p (m (k + 1) ω) (dHat k ω) (δ k))
    (hx : ∀ k ω, x (k + 1) ω = x k ω + γ k • dHat k ω) (hγ : ∀ k, 0 ≤ γ k) (k : ℕ) :
    Integrable (fun ω ↦ f (x k ω)) μ := by
  have hx_adapt := stronglyAdapted_of_inexactLMO_iterates hx0 hdHat_sm hx
  have hsm := hf.continuous.comp_stronglyMeasurable ((hx_adapt k).mono (ℱ.le k))
  obtain ⟨R, hR0, hR⟩ := exists_primal_dist_bound_iterates hd hx0 hlmo hx hγ k
  refine (integrable_const (|f x₀| + (L * R + q (g x₀)) * R + (L / 2) * R ^ 2)).mono'
    hsm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  have hL := hf.nonneg; have hp_le := hR ω; have hp_nn := hd.nonneg_left (x k ω - x₀)
  have hp_sq : p (x k ω - x₀) ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith) hp_le
  have hup := hf.descent_le hd x₀ (x k ω); have hlow := hf.descent_le hd (x k ω) x₀
  have hp_symm : p (x₀ - x k ω) = p (x k ω - x₀) := by rw [← neg_sub, hd.neg_left]
  rw [hp_symm] at hlow
  have hin1 : ⟪g x₀, x k ω - x₀⟫_ℝ ≤ q (g x₀) * R :=
    (hd.symm.inner_le _ _).trans (mul_le_mul_of_nonneg_left hp_le (hd.nonneg_right _))
  have htri := isDualNormPair_add_le_right hd (g (x k ω) - g x₀) (g x₀)
  rw [sub_add_cancel] at htri
  have hq_gx : q (g (x k ω)) ≤ L * R + q (g x₀) := by
    linarith [((isGradientLipschitz_iff.1 hf).2.2 (x k ω) x₀).trans
      (mul_le_mul_of_nonneg_left hp_le hL)]
  have hin2 : ⟪g (x k ω), x₀ - x k ω⟫_ℝ ≤ (L * R + q (g x₀)) * R := by
    refine (hd.symm.inner_le _ _).trans ?_; rw [hp_symm]
    exact mul_le_mul hq_gx hp_le hp_nn (add_nonneg (mul_nonneg hL hR0) (hd.nonneg_right _))
  have hquad : (L / 2) * p (x k ω - x₀) ^ 2 ≤ (L / 2) * R ^ 2 :=
    mul_le_mul_of_nonneg_left hp_sq (by positivity)
  have habs_fx0 := abs_le.1 (le_rfl : |f x₀| ≤ |f x₀|)
  constructor <;> nlinarith

end IntegrabilityHelpers

/-! ### Expected momentum error bounds -/

section MomentumError

private lemma self_le_sqrt_div_sqrt_two_sub {α : ℝ} (hα : α ∈ Set.Ioc 0 1) :
    α ≤ Real.sqrt α / Real.sqrt (2 - α) := by
  rw [le_div_iff₀ (Real.sqrt_pos.2 (by linarith [hα.2]))]
  calc α * Real.sqrt (2 - α)
      = Real.sqrt (α ^ 2) * Real.sqrt (2 - α) := by rw [Real.sqrt_sq hα.1.le]
    _ = Real.sqrt (α ^ 2 * (2 - α)) := (Real.sqrt_mul (sq_nonneg α) (2 - α)).symm
    _ ≤ Real.sqrt α := by
        refine Real.sqrt_le_sqrt ?_
        have hfac : α - α ^ 2 * (2 - α) = α * (1 - α) ^ 2 := by ring
        linarith [mul_nonneg hα.1.le (sq_nonneg (1 - α))]

/-- **Repaired one-step expected momentum deviation bound** for time-varying parameters
`α k ∈ (0, 1]` and `0 ≤ γ k`. -/
theorem momentum_error_one_step_repaired_le
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {p q : E → ℝ} {L ρ σ : ℝ}
    {f : E → ℝ} {g : E → E} {x gStoch m dHat : ℕ → Ω → E} {α γ δ : ℕ → ℝ}
    (hd : TauCeti.IsDualNormPair p q) (hρ : 0 < ρ) (hcompat : ∀ v : E, q v ≤ ρ * ‖v‖)
    (hf : IsGradientLipschitz p q L f g) (hg_cont : Continuous g) (hx_adapt : StronglyAdapted ℱ x)
    (horacle : IsStochasticGradientOracle μ ℱ g x gStoch σ) (hm0 : m 0 = gStoch 0)
    (hm : ∀ k ω, m (k + 1) ω = (1 - α k) • m k ω + α k • gStoch k ω)
    (hlmo : ∀ k ω, IsInexactLMO p (m (k + 1) ω) (dHat k ω) (δ k))
    (hx : ∀ k ω, x (k + 1) ω = x k ω + γ k • dHat k ω)
    (hα : ∀ k, α k ∈ Set.Ioc 0 1) (hγ : ∀ k, 0 ≤ γ k) (k : ℕ) :
    ∫ ω, q (m (k + 2) ω - g (x (k + 1) ω)) ∂μ ≤
      (1 - α (k + 1)) * ∫ ω, q (m (k + 1) ω - g (x k ω)) ∂μ +
        ρ * σ * Real.sqrt (α (k + 1)) / Real.sqrt (2 - α (k + 1)) + L * γ k * (1 + δ k) := by
  have hm_int := integrable_dualNorm_momentum_error hd hρ.le hcompat hf hg_cont
    hx_adapt horacle hm0 hm hlmo hx hγ
  have hα_pos := (hα (k + 1)).1; have h1α_nn : 0 ≤ 1 - α (k + 1) := sub_nonneg.2 (hα (k + 1)).2
  have hqξ_int := integrable_dualNorm_of_memLp2 hd hρ.le hcompat
    ((isStochasticGradientOracle_iff.1 horacle).2.2.1 (k + 1))
  have hint_le : ∫ ω, q (m (k + 2) ω - g (x (k + 1) ω)) ∂μ ≤
      ∫ ω, ((1 - α (k + 1)) * q (m (k + 1) ω - g (x k ω)) +
        α (k + 1) * q (gStoch (k + 1) ω - g (x (k + 1) ω)) + L * γ k * (1 + δ k)) ∂μ := by
    refine integral_mono (hm_int (k + 1))
      ((((hm_int k).const_mul _).add (hqξ_int.const_mul _)).add (integrable_const _)) fun ω ↦ ?_
    have hdecomp : m (k + 2) ω - g (x (k + 1) ω) =
        (1 - α (k + 1)) • (m (k + 1) ω - g (x k ω)) +
          α (k + 1) • (gStoch (k + 1) ω - g (x (k + 1) ω)) +
          (1 - α (k + 1)) • (g (x k ω) - g (x (k + 1) ω)) := by rw [hm (k + 1) ω]; module
    have htri1 := isDualNormPair_add_le_right hd
      ((1 - α (k + 1)) • (m (k + 1) ω - g (x k ω)) +
        α (k + 1) • (gStoch (k + 1) ω - g (x (k + 1) ω)))
      ((1 - α (k + 1)) • (g (x k ω) - g (x (k + 1) ω)))
    have htri2 := isDualNormPair_add_le_right hd
      ((1 - α (k + 1)) • (m (k + 1) ω - g (x k ω)))
      (α (k + 1) • (gStoch (k + 1) ω - g (x (k + 1) ω)))
    rw [hd.smul_right, abs_of_nonneg h1α_nn] at htri1
    rw [hd.smul_right, hd.smul_right, abs_of_nonneg h1α_nn, abs_of_nonneg hα_pos.le] at htri2
    have hdr_raw : q (g (x k ω) - g (x (k + 1) ω)) ≤ L * γ k * (1 + δ k) := by
      rw [hx k ω]; exact drift_dualNorm_le hd hf (hlmo k ω) (hγ k)
    have hdr : (1 - α (k + 1)) * q (g (x k ω) - g (x (k + 1) ω)) ≤ L * γ k * (1 + δ k) :=
      (mul_le_mul_of_nonneg_left hdr_raw h1α_nn).trans
        (mul_le_of_le_one_left ((hd.nonneg_right _).trans hdr_raw) (by linarith))
    rw [hdecomp]; linarith
  rw [integral_add3_const _ ((hm_int k).const_mul _) (hqξ_int.const_mul _),
    integral_const_mul, integral_const_mul] at hint_le
  have hnoise_le : α (k + 1) * ∫ ω, q (gStoch (k + 1) ω - g (x (k + 1) ω)) ∂μ ≤
      ρ * σ * Real.sqrt (α (k + 1)) / Real.sqrt (2 - α (k + 1)) := by
    calc α (k + 1) * ∫ ω, q (gStoch (k + 1) ω - g (x (k + 1) ω)) ∂μ
        ≤ (ρ * σ) * α (k + 1) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right
            (horacle.integral_dualNorm_le hd hρ.le hcompat (k + 1)) hα_pos.le
      _ ≤ (ρ * σ) * (Real.sqrt (α (k + 1)) / Real.sqrt (2 - α (k + 1))) :=
          mul_le_mul_of_nonneg_left (self_le_sqrt_div_sqrt_two_sub (hα (k + 1)))
            (mul_nonneg hρ.le horacle.nonneg)
      _ = ρ * σ * Real.sqrt (α (k + 1)) / Real.sqrt (2 - α (k + 1)) := by ring
  linarith

/-- **Constant-parameter one-step expected momentum deviation bound** for `α ∈ (0, 1)`, `0 ≤ γ`,
and `1 ≤ k`. -/
theorem momentum_error_one_step_const_le
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {p q : E → ℝ}
    {L ρ σ α γ δ : ℝ} {f : E → ℝ} {g : E → E} {x gStoch m dHat : ℕ → Ω → E}
    (hd : TauCeti.IsDualNormPair p q) (hρ : 0 < ρ) (hcompat : ∀ v : E, q v ≤ ρ * ‖v‖)
    (hf : IsGradientLipschitz p q L f g) (hg_cont : Continuous g) (hx_adapt : StronglyAdapted ℱ x)
    (horacle : IsStochasticGradientOracle μ ℱ g x gStoch σ) (hm0 : m 0 = gStoch 0)
    (hm : ∀ k ω, m (k + 1) ω = (1 - α) • m k ω + α • gStoch k ω)
    (hlmo : ∀ k ω, IsInexactLMO p (m (k + 1) ω) (dHat k ω) δ)
    (hx : ∀ k ω, x (k + 1) ω = x k ω + γ • dHat k ω)
    (hα : α ∈ Set.Ioo 0 1) (hγ : 0 ≤ γ) {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, q (m (k + 1) ω - g (x k ω)) ∂μ ≤
      (1 - α) * ∫ ω, q (m k ω - g (x (k - 1) ω)) ∂μ +
        ρ * σ * Real.sqrt α / Real.sqrt (2 - α) + L * γ * (1 + δ) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa using momentum_error_one_step_repaired_le hd hρ hcompat hf hg_cont hx_adapt horacle hm0
    (α := fun _ ↦ α) (γ := fun _ ↦ γ) (δ := fun _ ↦ δ) hm hlmo hx
    (fun _ ↦ ⟨hα.1, hα.2.le⟩) (fun _ ↦ hγ) j

private lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, r ^ j ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.2 hr1
  rw [geom_sum_eq hr1.ne, show (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) by
    have hr_ne : r - 1 ≠ 0 := by linarith
    field_simp [hr_ne, h1r.ne']; ring]
  exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr0 n)) h1r.le

/-- **Unrolled expected momentum deviation bound** for constant parameters `α ∈ (0, 1)` and
`0 ≤ γ` across all iterations `k : ℕ`. -/
theorem momentum_error_unrolled_const_le
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {p q : E → ℝ} {L ρ σ α γ δ : ℝ} {f : E → ℝ} {g : E → E} {x gStoch m dHat : ℕ → Ω → E}
    (hd : TauCeti.IsDualNormPair p q) (hρ : 0 < ρ) (hcompat : ∀ v : E, q v ≤ ρ * ‖v‖)
    (hf : IsGradientLipschitz p q L f g) (hg_cont : Continuous g) (hx_adapt : StronglyAdapted ℱ x)
    (horacle : IsStochasticGradientOracle μ ℱ g x gStoch σ) (hm0 : m 0 = gStoch 0)
    (hm : ∀ k ω, m (k + 1) ω = (1 - α) • m k ω + α • gStoch k ω)
    (hlmo : ∀ k ω, IsInexactLMO p (m (k + 1) ω) (dHat k ω) δ)
    (hx : ∀ k ω, x (k + 1) ω = x k ω + γ • dHat k ω)
    (hα : α ∈ Set.Ioo 0 1) (hγ : 0 ≤ γ) (k : ℕ) :
    ∫ ω, q (m (k + 1) ω - g (x k ω)) ∂μ ≤
      (1 - α) ^ (k + 1) * (ρ * σ) +
        ρ * σ * Real.sqrt α / Real.sqrt (2 - α) + L * γ * (1 + δ) / α := by
  have hα0 : 0 < α := hα.1; have h1α0 : 0 < 1 - α := sub_pos.2 hα.2
  have hm_int := integrable_dualNorm_momentum_error hd hρ.le hcompat hf hg_cont hx_adapt horacle
    hm0 (α := fun _ ↦ α) (γ := fun _ ↦ γ) (δ := fun _ ↦ δ) hm hlmo hx (fun _ ↦ hγ) k
  let c : ℕ → ℝ := fun i ↦ (1 - α) ^ (k - i) * α
  let V : Ω → E := fun ω ↦ ∑ i ∈ Finset.range (k + 1), c i • (gStoch i ω - g (x i ω))
  have hξ_L2 := (isStochasticGradientOracle_iff.1 horacle).2.2.1
  have hV_L2 : MemLp V 2 μ := by
    rw [show V = MeasureTheory.weightedNoiseSum (fun i (_ : Ω) ↦ c i)
      (fun i ω ↦ gStoch i ω - g (x i ω)) (k + 1) by
      ext ω; exact (MeasureTheory.weightedNoiseSum_def (fun i (_ : Ω) ↦ c i)
        (fun i ω ↦ gStoch i ω - g (x i ω)) (k + 1) ω).symm]
    exact MeasureTheory.memLp_weightedNoiseSum (fun i ↦ (hξ_L2 i).const_smul (c i)) (k + 1)
  have hqV_int := integrable_dualNorm_of_memLp2 hd hρ.le hcompat hV_L2
  have hq0_int := integrable_dualNorm_of_memLp2 hd hρ.le hcompat (hξ_L2 0)
  let driftConst : ℝ := ∑ i ∈ Finset.Ico 1 (k + 1), (1 - α) ^ (k + 1 - i) * (L * γ * (1 + δ))
  have hint_le : ∫ ω, q (m (k + 1) ω - g (x k ω)) ∂μ ≤
      ∫ ω, ((1 - α) ^ (k + 1) * q (gStoch 0 ω - g (x 0 ω)) + q (V ω) + driftConst) ∂μ := by
    refine integral_mono hm_int
      (((hq0_int.const_mul _).add hqV_int).add (integrable_const _)) fun ω ↦ ?_
    have hunroll := momentum_error_unroll (fun t ↦ m t ω) (fun t ↦ gStoch t ω)
      (fun t ↦ g (x t ω)) (fun _ ↦ α) (fun t ↦ hm t ω) k
    have hnoise_eq : (∑ i ∈ Finset.range (k + 1),
        ((∏ _j ∈ Finset.Ico (i + 1) (k + 1), (1 - α)) * α) • (gStoch i ω - g (x i ω))) = V ω :=
      Finset.sum_congr rfl fun i hi ↦ by
        have := Finset.mem_range.1 hi
        rw [Finset.prod_const, Nat.card_Ico, show k + 1 - (i + 1) = k - i by omega]
    rw [congr_fun hm0 ω, Finset.prod_const, Finset.card_range, hnoise_eq] at hunroll
    have htri1 := isDualNormPair_add_le_right hd
      ((1 - α) ^ (k + 1) • (gStoch 0 ω - g (x 0 ω)) + V ω)
      (∑ i ∈ Finset.Ico 1 (k + 1),
        (∏ _j ∈ Finset.Ico i (k + 1), (1 - α)) • (g (x (i - 1) ω) - g (x i ω)))
    have htri2 := isDualNormPair_add_le_right hd
      ((1 - α) ^ (k + 1) • (gStoch 0 ω - g (x 0 ω))) (V ω)
    rw [hd.smul_right, abs_of_nonneg (pow_nonneg h1α0.le (k + 1))] at htri2
    have hsum_drift : q (∑ i ∈ Finset.Ico 1 (k + 1),
        (∏ _j ∈ Finset.Ico i (k + 1), (1 - α)) • (g (x (i - 1) ω) - g (x i ω))) ≤ driftConst := by
      have hsubadd : ∀ s : Finset ℕ, ∀ φ : ℕ → E, q (∑ i ∈ s, φ i) ≤ ∑ i ∈ s, q (φ i) :=
        fun s φ ↦ by
          classical
          induction s using Finset.induction_on with
          | empty => simp [hd.map_zero_right]
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            linarith [isDualNormPair_add_le_right hd (φ a) (∑ i ∈ s, φ i)]
      refine (hsubadd _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
      have hi1 : 1 ≤ i := (Finset.mem_Ico.1 hi).1
      rw [Finset.prod_const, Nat.card_Ico, hd.smul_right, abs_of_nonneg (pow_nonneg h1α0.le _)]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg h1α0.le _)
      rw [show x i ω = x (i - 1) ω + γ • dHat (i - 1) ω by
        simpa [Nat.sub_add_cancel hi1] using hx (i - 1) ω]
      exact drift_dualNorm_le hd hf (hlmo (i - 1) ω) hγ
    rw [hunroll]; linarith
  rw [integral_add3_const _ (hq0_int.const_mul _) hqV_int, integral_const_mul] at hint_le
  have hinit_le : (1 - α) ^ (k + 1) * ∫ ω, q (gStoch 0 ω - g (x 0 ω)) ∂μ ≤
      (1 - α) ^ (k + 1) * (ρ * σ) :=
    mul_le_mul_of_nonneg_left (horacle.integral_dualNorm_le hd hρ.le hcompat 0)
      (pow_nonneg h1α0.le _)
  have hnoise_le : ∫ ω, q (V ω) ∂μ ≤ ρ * σ * Real.sqrt α / Real.sqrt (2 - α) := by
    have hsum_c : ∑ i ∈ Finset.range (k + 1), c i ^ 2 ≤ α / (2 - α) := by
      have hreindex : ∑ i ∈ Finset.range (k + 1), c i ^ 2 =
          α ^ 2 * ∑ j ∈ Finset.range (k + 1), ((1 - α) ^ 2) ^ j := by
        rw [← Finset.sum_range_reflect (fun j ↦ c j ^ 2) (k + 1), Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_; dsimp only [c]
        rw [show k - (k + 1 - 1 - j) = j by have := Finset.mem_range.1 hj; omega,
          mul_pow, ← pow_mul, mul_comm j 2, pow_mul, mul_comm]
      have hgeom := geom_sum_le_inv_one_sub (sq_nonneg (1 - α)) (by nlinarith) (k + 1)
      rw [show 1 - (1 - α) ^ 2 = α * (2 - α) by ring] at hgeom; rw [hreindex]
      refine (mul_le_mul_of_nonneg_left hgeom (sq_nonneg α)).trans_eq ?_
      have h2a : 2 - α ≠ 0 := by linarith [hα.2]
      field_simp [hα0.ne', h2a]
    calc ∫ ω, q (V ω) ∂μ
        ≤ ρ * σ * Real.sqrt (∑ i ∈ Finset.range (k + 1), c i ^ 2) :=
          horacle.integral_dualNorm_sum_smul_le hd hρ.le hcompat c (k + 1)
      _ ≤ ρ * σ * Real.sqrt (α / (2 - α)) := mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt hsum_c) (mul_nonneg hρ.le horacle.nonneg)
      _ = ρ * σ * Real.sqrt α / Real.sqrt (2 - α) := by rw [Real.sqrt_div hα0.le, mul_div_assoc]
  have hdrift_le : driftConst ≤ L * γ * (1 + δ) / α := by
    obtain ⟨ω₀⟩ := nonempty_of_probMeasure μ
    have hδ_nn := (hlmo 0 ω₀).nonneg
    have hLγ_nn : 0 ≤ L * γ * (1 + δ) := by have := hf.nonneg; positivity
    have hreindex : driftConst =
        (L * γ * (1 + δ)) * ((1 - α) * ∑ j ∈ Finset.range k, (1 - α) ^ j) := by
      dsimp only [driftConst]
      rw [Finset.sum_Ico_eq_sum_range, show k + 1 - 1 = k by omega,
        ← Finset.sum_range_reflect _ k, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [show k + 1 - (1 + (k - 1 - j)) = j + 1 by have := Finset.mem_range.1 hj; omega, pow_succ']
      ring
    have hgeom := geom_sum_le_inv_one_sub h1α0.le (by linarith : 1 - α < 1) k
    rw [show 1 - (1 - α) = α by ring] at hgeom; rw [hreindex]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) hgeom
      (Finset.sum_nonneg fun j _ ↦ pow_nonneg h1α0.le j) zero_le_one) hLγ_nn).trans_eq (by ring)
  linarith

end MomentumError

/-! ### Constant-parameter stochastic convergence guarantees -/

section ConstantParameterConvergence

private lemma sum_range_succ_eq_Icc (φ : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range K, φ (k + 1) = ∑ j ∈ Finset.Icc 1 K, φ j := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (Nat.succ_pos K)]

private lemma sum_range_sub_succ (φ : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range K, (φ k - φ (k + 1)) = φ 0 - φ K := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, ih]; ring

/-- **Main constant-parameter stochastic convergence guarantee**: average expected dual gradient
norm bound over `K ≥ 1` iterations for `0 < γ`, `α ∈ (0, 1)`, and `δ < 1`. -/
theorem stochastic_avg_grad_norm_const_le
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {p q : E → ℝ} {L ρ σ α γ δ fStar : ℝ} {f : E → ℝ} {g : E → E}
    {x gStoch m dHat : ℕ → Ω → E} {x₀ : E} {K : ℕ}
    (hd : TauCeti.IsDualNormPair p q) (hρ : 0 < ρ) (hcompat : ∀ v : E, q v ≤ ρ * ‖v‖)
    (hf : IsGradientLipschitz p q L f g) (hg_cont : Continuous g)
    (horacle : IsStochasticGradientOracle μ ℱ g x gStoch σ)
    (hx0 : ∀ ω, x 0 ω = x₀) (hfStar : ∀ z, fStar ≤ f z) (hm0 : m 0 = gStoch 0)
    (hdHat_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (dHat k))
    (hm : ∀ k ω, m (k + 1) ω = (1 - α) • m k ω + α • gStoch k ω)
    (hlmo : ∀ k ω, IsInexactLMO p (m (k + 1) ω) (dHat k ω) δ)
    (hx : ∀ k ω, x (k + 1) ω = x k ω + γ • dHat k ω)
    (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1) (hδ : δ < 1) (hK : 1 ≤ K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K, ∫ ω, q (g (x k ω)) ∂μ ≤
      (1 / (1 - δ)) * ((f x₀ - fStar) / ((K : ℝ) * γ) +
        2 * ρ * σ * (1 / (α * (K : ℝ)) + Real.sqrt α) +
        L * γ * ((7 + 3 * δ) / 2 + 2 * (1 + δ) / α)) := by
  have hx_adapt := stronglyAdapted_of_inexactLMO_iterates hx0 (γ := fun _ ↦ γ) hdHat_sm hx
  obtain ⟨ω₀⟩ := nonempty_of_probMeasure μ
  have hδ0 := (hlmo 0 ω₀).nonneg; have h1δ := sub_pos.2 hδ
  have hα0 := hα.1; have h1α0 := sub_pos.2 hα.2
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  have hf_int := integrable_obj_iterates (μ := μ) hd hf hx0 (γ := fun _ ↦ γ) (δ := fun _ ↦ δ)
    hdHat_sm hlmo hx (fun _ ↦ hγ.le)
  have hg_int := integrable_dualNorm_grad_iterates (μ := μ) hd hρ.le hcompat hf hg_cont hx0
    (γ := fun _ ↦ γ) (δ := fun _ ↦ δ) hdHat_sm hlmo hx (fun _ ↦ hγ.le)
  have hm_int := integrable_dualNorm_momentum_error hd hρ.le hcompat hf hg_cont hx_adapt horacle
    hm0 (α := fun _ ↦ α) (γ := fun _ ↦ γ) (δ := fun _ ↦ δ) hm hlmo hx (fun _ ↦ hγ.le)
  have hstep_int : ∀ k : ℕ, γ * (1 - δ) * ∫ ω, q (g (x (k + 1) ω)) ∂μ ≤
      (∫ ω, f (x k ω) ∂μ - ∫ ω, f (x (k + 1) ω) ∂μ) +
        2 * γ * ((1 - α) ^ (k + 1) * (ρ * σ) + ρ * σ * Real.sqrt α + L * γ * (1 + δ) / α) +
        L * γ ^ 2 * ((7 + 3 * δ) / 2) := fun k ↦ by
    have hint : ∫ ω, γ * (1 - δ) * q (g (x (k + 1) ω)) ∂μ ≤
        ∫ ω, ((f (x k ω) - f (x (k + 1) ω)) + 2 * γ * q (m (k + 1) ω - g (x k ω)) +
          L * γ ^ 2 * ((7 + 3 * δ) / 2)) ∂μ := by
      refine integral_mono ((hg_int (k + 1)).const_mul _)
        ((((hf_int k).sub (hf_int (k + 1))).add ((hm_int k).const_mul _)).add
          (integrable_const _)) fun ω ↦ ?_
      have hsharp := hf.inexactMomentumStep_grad_norm_sharp_le hd (hlmo k ω) hγ.le hδ.le
        (x := x k ω)
      rw [← hx k ω] at hsharp
      have hquad_le : L * γ ^ 2 * ((3 + 2 * δ - δ ^ 2) / 2) ≤ L * γ ^ 2 * ((7 + 3 * δ) / 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg hf.nonneg (sq_nonneg γ))
      linarith
    rw [integral_const_mul, integral_add3_const (f₁ := fun ω ↦ f (x k ω) - f (x (k + 1) ω))
      (f₂ := fun ω ↦ 2 * γ * q (m (k + 1) ω - g (x k ω))) _
      ((hf_int k).sub (hf_int (k + 1))) ((hm_int k).const_mul _),
      integral_sub (f := fun ω ↦ f (x k ω)) (g := fun ω ↦ f (x (k + 1) ω))
        (hf_int k) (hf_int (k + 1)), integral_const_mul] at hint
    have hm_unroll := momentum_error_unrolled_const_le hd hρ hcompat hf hg_cont hx_adapt horacle
      hm0 hm hlmo hx hα hγ.le k
    have hsqrt_le : ρ * σ * Real.sqrt α / Real.sqrt (2 - α) ≤ ρ * σ * Real.sqrt α :=
      div_le_self (mul_nonneg (mul_nonneg hρ.le horacle.nonneg) (Real.sqrt_nonneg α))
        (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [hα.2]))
    nlinarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range K) ↦ hstep_int k
  rw [← Finset.mul_sum, sum_range_succ_eq_Icc (fun t ↦ ∫ ω, q (g (x t ω)) ∂μ) K] at hsum
  have hrhs_sum : ∑ k ∈ Finset.range K,
      ((∫ ω, f (x k ω) ∂μ - ∫ ω, f (x (k + 1) ω) ∂μ) +
        2 * γ * ((1 - α) ^ (k + 1) * (ρ * σ) + ρ * σ * Real.sqrt α + L * γ * (1 + δ) / α) +
        L * γ ^ 2 * ((7 + 3 * δ) / 2)) ≤
      (f x₀ - fStar) + 2 * γ * ((ρ * σ) / α + (K : ℝ) * (ρ * σ * Real.sqrt α) +
        (K : ℝ) * (L * γ * (1 + δ) / α)) + (K : ℝ) * (L * γ ^ 2 * ((7 + 3 * δ) / 2)) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_range_sub_succ, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    have hf0 : ∫ ω, f (x 0 ω) ∂μ = f x₀ := by
      rw [show (fun ω ↦ f (x 0 ω)) = fun _ ↦ f x₀ from funext fun ω ↦ congrArg f (hx0 ω),
        integral_const, probReal_univ, one_smul]
    have hfK : fStar ≤ ∫ ω, f (x K ω) ∂μ := by
      rw [show fStar = ∫ _ : Ω, fStar ∂μ by rw [integral_const, probReal_univ, one_smul]]
      exact integral_mono (integrable_const fStar) (hf_int K) fun ω ↦ hfStar (x K ω)
    have hmid : ∑ k ∈ Finset.range K,
        2 * γ * ((1 - α) ^ (k + 1) * (ρ * σ) + ρ * σ * Real.sqrt α + L * γ * (1 + δ) / α) ≤
        2 * γ * ((ρ * σ) / α + (K : ℝ) * (ρ * σ * Real.sqrt α) +
          (K : ℝ) * (L * γ * (1 + δ) / α)) := by
      rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
      have hgeom := geom_sum_le_inv_one_sub h1α0.le (by linarith : 1 - α < 1) K
      rw [show 1 - (1 - α) = α by ring] at hgeom
      have hgeom_init : ∑ k ∈ Finset.range K, (1 - α) ^ (k + 1) * (ρ * σ) ≤ (ρ * σ) / α := by
        rw [show ∑ k ∈ Finset.range K, (1 - α) ^ (k + 1) * (ρ * σ) =
            (ρ * σ) * ((1 - α) * ∑ k ∈ Finset.range K, (1 - α) ^ k) by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']; ring]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) hgeom
          (Finset.sum_nonneg fun k _ ↦ pow_nonneg h1α0.le k) zero_le_one)
          (mul_nonneg hρ.le horacle.nonneg)).trans_eq (by ring)
      linarith
    linarith
  have hcomb := hsum.trans hrhs_sum
  rw [← mul_le_mul_iff_right₀ (by positivity : 0 < (K : ℝ) * γ * (1 - δ))]
  have hlhs_id : (K : ℝ) * γ * (1 - δ) *
      ((1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K, ∫ ω, q (g (x k ω)) ∂μ) =
      γ * (1 - δ) * ∑ k ∈ Finset.Icc 1 K, ∫ ω, q (g (x k ω)) ∂μ := by field_simp [hK_pos.ne']
  have hrhs_id : (K : ℝ) * γ * (1 - δ) * ((1 / (1 - δ)) * ((f x₀ - fStar) / ((K : ℝ) * γ) +
      2 * ρ * σ * (1 / (α * (K : ℝ)) + Real.sqrt α) +
      L * γ * ((7 + 3 * δ) / 2 + 2 * (1 + δ) / α))) =
      (f x₀ - fStar) + 2 * γ * ((ρ * σ) / α + (K : ℝ) * (ρ * σ * Real.sqrt α) +
        (K : ℝ) * (L * γ * (1 + δ) / α)) + (K : ℝ) * (L * γ ^ 2 * ((7 + 3 * δ) / 2)) := by
    field_simp [hK_pos.ne', hγ.ne', h1δ.ne', hα0.ne']; ring
  rw [hlhs_id, hrhs_id]; exact hcomb

/-- **Five-term constant-parameter convergence upper bound** matching the expanded quadratic-bias
form `L * γ * (1 + δ) * (3 * (1 + δ) / 2 + 2)` used in the optimal-rate derivation. -/
theorem stochastic_avg_grad_norm_const_appendix_le
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {p q : E → ℝ} {L ρ σ α γ δ fStar : ℝ} {f : E → ℝ} {g : E → E}
    {x gStoch m dHat : ℕ → Ω → E} {x₀ : E} {K : ℕ}
    (hd : TauCeti.IsDualNormPair p q) (hρ : 0 < ρ) (hcompat : ∀ v : E, q v ≤ ρ * ‖v‖)
    (hf : IsGradientLipschitz p q L f g) (hg_cont : Continuous g)
    (horacle : IsStochasticGradientOracle μ ℱ g x gStoch σ)
    (hx0 : ∀ ω, x 0 ω = x₀) (hfStar : ∀ z, fStar ≤ f z) (hm0 : m 0 = gStoch 0)
    (hdHat_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (dHat k))
    (hm : ∀ k ω, m (k + 1) ω = (1 - α) • m k ω + α • gStoch k ω)
    (hlmo : ∀ k ω, IsInexactLMO p (m (k + 1) ω) (dHat k ω) δ)
    (hx : ∀ k ω, x (k + 1) ω = x k ω + γ • dHat k ω)
    (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1) (hδ : δ < 1) (hK : 1 ≤ K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K, ∫ ω, q (g (x k ω)) ∂μ ≤
      (1 / (1 - δ)) * ((f x₀ - fStar) / ((K : ℝ) * γ) +
        2 * ρ * σ * (1 / (α * (K : ℝ)) + Real.sqrt α) +
        L * γ * ((1 + δ) * (3 * (1 + δ) / 2 + 2) + 2 * (1 + δ) / α)) := by
  have hmain := stochastic_avg_grad_norm_const_le hd hρ hcompat hf hg_cont horacle hx0 hfStar hm0
    hdHat_sm hm hlmo hx hγ hα hδ hK
  obtain ⟨ω₀⟩ := nonempty_of_probMeasure μ; have hδ0 := (hlmo 0 ω₀).nonneg
  refine hmain.trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one (sub_pos.2 hδ).le))
  have hquad : (7 + 3 * δ) / 2 ≤ (1 + δ) * (3 * (1 + δ) / 2 + 2) := by nlinarith
  linarith [mul_le_mul_of_nonneg_left (add_le_add_right hquad (2 * (1 + δ) / α))
    (mul_nonneg hf.nonneg hγ.le)]

end ConstantParameterConvergence

/-! ### Optimal constant parameter schedules and convergence rates -/

section OptimalRate

/-- Asymptotically optimal momentum parameter `√(2 * Δ₀ * L * (1 + δ)) / (√K * ρ * σ)`
minimizing the dominant constant-parameter error terms. -/
def stochasticOptimalAlpha (Δ₀ L δ ρ σ : ℝ) (K : ℕ) : ℝ :=
  Real.sqrt (2 * Δ₀ * L * (1 + δ)) / (Real.sqrt (K : ℝ) * ρ * σ)

/-- Defining formula of `stochasticOptimalAlpha`. -/
theorem stochasticOptimalAlpha_def : stochasticOptimalAlpha = fun Δ₀ L δ ρ σ (K : ℕ) ↦
    Real.sqrt (2 * Δ₀ * L * (1 + δ)) / (Real.sqrt (K : ℝ) * ρ * σ) := by rfl

/-- `simp`-normal evaluation of `stochasticOptimalAlpha`. -/
@[simp, grind =]
theorem stochasticOptimalAlpha_apply (Δ₀ L δ ρ σ : ℝ) (K : ℕ) :
    stochasticOptimalAlpha Δ₀ L δ ρ σ K =
      Real.sqrt (2 * Δ₀ * L * (1 + δ)) / (Real.sqrt (K : ℝ) * ρ * σ) := by rfl

/-- Asymptotically optimal step size
`Δ₀ ^ (3 / 4) / (2 ^ (1 / 4) * K ^ (3 / 4) * L ^ (1 / 4) * (ρ * σ) ^ (1 / 2) * (1 + δ) ^ (1 / 4))`
minimizing the dominant constant-parameter error terms. -/
def stochasticOptimalGamma (Δ₀ L δ ρ σ : ℝ) (K : ℕ) : ℝ :=
  Δ₀ ^ (3 / 4 : ℝ) / ((2 : ℝ) ^ (1 / 4 : ℝ) * (K : ℝ) ^ (3 / 4 : ℝ) *
    L ^ (1 / 4 : ℝ) * (ρ * σ) ^ (1 / 2 : ℝ) * (1 + δ) ^ (1 / 4 : ℝ))

/-- Defining formula of `stochasticOptimalGamma`. -/
theorem stochasticOptimalGamma_def : stochasticOptimalGamma = fun Δ₀ L δ ρ σ (K : ℕ) ↦
    Δ₀ ^ (3 / 4 : ℝ) / ((2 : ℝ) ^ (1 / 4 : ℝ) * (K : ℝ) ^ (3 / 4 : ℝ) *
      L ^ (1 / 4 : ℝ) * (ρ * σ) ^ (1 / 2 : ℝ) * (1 + δ) ^ (1 / 4 : ℝ)) := by rfl

/-- `simp`-normal evaluation of `stochasticOptimalGamma`. -/
@[simp, grind =]
theorem stochasticOptimalGamma_apply (Δ₀ L δ ρ σ : ℝ) (K : ℕ) :
    stochasticOptimalGamma Δ₀ L δ ρ σ K =
      Δ₀ ^ (3 / 4 : ℝ) / ((2 : ℝ) ^ (1 / 4 : ℝ) * (K : ℝ) ^ (3 / 4 : ℝ) *
        L ^ (1 / 4 : ℝ) * (ρ * σ) ^ (1 / 2 : ℝ) * (1 + δ) ^ (1 / 4 : ℝ)) := by rfl

/-- Normalized main-text step size `(Δ₀ / K) ^ (3 / 4) / (σ ^ 2 * L * (1 + δ)) ^ (1 / 4)`. -/
def stochasticMainGamma (Δ₀ L δ σ : ℝ) (K : ℕ) : ℝ :=
  (Δ₀ / (K : ℝ)) ^ (3 / 4 : ℝ) / (σ ^ 2 * L * (1 + δ)) ^ (1 / 4 : ℝ)

/-- Defining formula of `stochasticMainGamma`. -/
theorem stochasticMainGamma_def : stochasticMainGamma = fun Δ₀ L δ σ (K : ℕ) ↦
    (Δ₀ / (K : ℝ)) ^ (3 / 4 : ℝ) / (σ ^ 2 * L * (1 + δ)) ^ (1 / 4 : ℝ) := by rfl

/-- `simp`-normal evaluation of `stochasticMainGamma`. -/
@[simp, grind =]
theorem stochasticMainGamma_apply (Δ₀ L δ σ : ℝ) (K : ℕ) :
    stochasticMainGamma Δ₀ L δ σ K =
      (Δ₀ / (K : ℝ)) ^ (3 / 4 : ℝ) / (σ ^ 2 * L * (1 + δ)) ^ (1 / 4 : ℝ) := by rfl

/-- Normalized main-text momentum parameter `√(Δ₀ * L * (1 + δ) / (K * σ ^ 2))`. -/
def stochasticMainAlpha (Δ₀ L δ σ : ℝ) (K : ℕ) : ℝ :=
  Real.sqrt (Δ₀ * L * (1 + δ) / ((K : ℝ) * σ ^ 2))

/-- Defining formula of `stochasticMainAlpha`. -/
theorem stochasticMainAlpha_def : stochasticMainAlpha = fun Δ₀ L δ σ (K : ℕ) ↦
    Real.sqrt (Δ₀ * L * (1 + δ) / ((K : ℝ) * σ ^ 2)) := by rfl

/-- `simp`-normal evaluation of `stochasticMainAlpha`. -/
@[simp, grind =]
theorem stochasticMainAlpha_apply (Δ₀ L δ σ : ℝ) (K : ℕ) :
    stochasticMainAlpha Δ₀ L δ σ K =
      Real.sqrt (Δ₀ * L * (1 + δ) / ((K : ℝ) * σ ^ 2)) := by rfl

private lemma rpow_quarter_rels {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt x = (x ^ (1 / 4 : ℝ)) ^ 2 ∧ x ^ (3 / 4 : ℝ) = (x ^ (1 / 4 : ℝ)) ^ 3 ∧
      x = (x ^ (1 / 4 : ℝ)) ^ 4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hx, Real.sqrt_eq_rpow]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

/-- Exact algebraic decomposition of the five-term convergence bound evaluated at
`stochasticOptimalGamma` and `stochasticOptimalAlpha` into its `O(K ^ (-1/4))`, `O(K ^ (-1/2))`,
and `O(K ^ (-3/4))` components. -/
theorem stochastic_optimal_appendix_bound_eq {Δ₀ L δ ρ σ : ℝ} {K : ℕ}
    (hΔ : 0 < Δ₀) (hL : 0 < L) (hρ : 0 < ρ) (hσ : 0 < σ) (hδ : δ ∈ Set.Ico 0 1) (hK : 1 ≤ K) :
    let γ := stochasticOptimalGamma Δ₀ L δ ρ σ K
    let α := stochasticOptimalAlpha Δ₀ L δ ρ σ K
    (1 / (1 - δ)) * (Δ₀ / ((K : ℝ) * γ) +
      2 * ρ * σ * (1 / (α * (K : ℝ)) + Real.sqrt α) +
      L * γ * ((1 + δ) * (3 * (1 + δ) / 2 + 2) + 2 * (1 + δ) / α)) =
    (2 : ℝ) ^ (9 / 4 : ℝ) * Δ₀ ^ (1 / 4 : ℝ) * (ρ * σ) ^ (1 / 2 : ℝ) *
        (L * (1 + δ)) ^ (1 / 4 : ℝ) / ((K : ℝ) ^ (1 / 4 : ℝ) * (1 - δ)) +
      Real.sqrt 2 * (ρ * σ) ^ 2 /
        ((K : ℝ) ^ (1 / 2 : ℝ) * (1 - δ) * Real.sqrt (Δ₀ * L * (1 + δ))) +
      (7 + 3 * δ) * L ^ (3 / 4 : ℝ) * Δ₀ ^ (3 / 4 : ℝ) * (1 + δ) ^ (3 / 4 : ℝ) /
        ((2 : ℝ) ^ (5 / 4 : ℝ) * (K : ℝ) ^ (3 / 4 : ℝ) * (1 - δ) * (ρ * σ) ^ (1 / 2 : ℝ)) := by
  intro γ α
  have h1δ_pos : 0 < 1 + δ := by linarith [hδ.1]
  have h1mδ_pos := sub_pos.2 hδ.2; have hrs_pos := mul_pos hρ hσ
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  let t := (2 : ℝ) ^ (1 / 4 : ℝ); let d := Δ₀ ^ (1 / 4 : ℝ); let k := (K : ℝ) ^ (1 / 4 : ℝ)
  let l := L ^ (1 / 4 : ℝ); let e := (1 + δ) ^ (1 / 4 : ℝ); let r := (ρ * σ) ^ (1 / 2 : ℝ)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos zero_lt_two _
  have hd_pos : 0 < d := Real.rpow_pos_of_pos hΔ _
  have hk_pos : 0 < k := Real.rpow_pos_of_pos hK_pos _
  have hl_pos : 0 < l := Real.rpow_pos_of_pos hL _
  have he_pos : 0 < e := Real.rpow_pos_of_pos h1δ_pos _
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hrs_pos _
  obtain ⟨ht2, _, ht4⟩ := rpow_quarter_rels zero_le_two
  obtain ⟨hd2, hd3, hd4⟩ := rpow_quarter_rels hΔ.le
  obtain ⟨hk2, hk3, hk4⟩ := rpow_quarter_rels hK_pos.le
  obtain ⟨hl2, hl3, hl4⟩ := rpow_quarter_rels hL.le
  obtain ⟨he2, he3, he4⟩ := rpow_quarter_rels h1δ_pos.le
  have hr2 : ρ * σ = r ^ 2 := by
    change ρ * σ = ((ρ * σ) ^ (1 / 2 : ℝ)) ^ 2
    rw [← Real.rpow_natCast, ← Real.rpow_mul hrs_pos.le]; norm_num
  have hsqrt_dle : Real.sqrt (Δ₀ * L * (1 + δ)) = d ^ 2 * l ^ 2 * e ^ 2 := by
    rw [Real.sqrt_mul (mul_nonneg hΔ.le hL.le), Real.sqrt_mul hΔ.le, hd2, hl2, he2]
  have hα_eq : α = (t * d * l * e / (k * r)) ^ 2 := by
    change Real.sqrt (2 * Δ₀ * L * (1 + δ)) / (Real.sqrt (K : ℝ) * ρ * σ) = _
    rw [show 2 * Δ₀ * L * (1 + δ) = 2 * (Δ₀ * L * (1 + δ)) by ring,
      Real.sqrt_mul zero_le_two, ht2, hsqrt_dle, hk2, mul_assoc (k ^ 2) ρ σ, hr2]
    dsimp only [t, d, k, l, e, r]; ring
  have hsqrt_α : Real.sqrt α = t * d * l * e / (k * r) := by
    rw [hα_eq, Real.sqrt_sq (by positivity)]
  have hγ_eq : γ = d ^ 3 / (t * k ^ 3 * l * r * e) := by
    change stochasticOptimalGamma Δ₀ L δ ρ σ K = _; rw [stochasticOptimalGamma_apply, hd3, hk3]
  have hlhs1 : Δ₀ / ((K : ℝ) * γ) = t * d * r * l * e / k := by
    rw [hγ_eq]; conv_lhs => rw [hd4, hk4]
    dsimp only [t, d, k, l, e, r]
    field_simp [ht_pos.ne', hd_pos.ne', hk_pos.ne', hl_pos.ne', he_pos.ne', hr_pos.ne']
  have hlhs2 : 2 * ρ * σ * (1 / (α * (K : ℝ)) + Real.sqrt α) =
      t ^ 2 * r ^ 4 / (k ^ 2 * d ^ 2 * l ^ 2 * e ^ 2) + 2 * t * d * r * l * e / k := by
    have h2rs : 2 * ρ * σ = t ^ 4 * r ^ 2 := by
      rw [mul_assoc 2 ρ σ, hr2]; conv_lhs => arg 1; rw [ht4]
    have h2t : 2 * t = t ^ 5 := by
      calc 2 * t = t ^ 4 * t := by rw [← ht4]
        _ = t ^ 5 := by ring
    rw [h2rs, h2t, hsqrt_α, hα_eq]; conv_lhs => rw [hk4]
    dsimp only [t, d, k, l, e, r]
    field_simp [ht_pos.ne', hd_pos.ne', hk_pos.ne', hl_pos.ne', he_pos.ne', hr_pos.ne']
  have hlhs3 : L * γ * ((1 + δ) * (3 * (1 + δ) / 2 + 2) + 2 * (1 + δ) / α) =
      (7 + 3 * δ) * l ^ 3 * d ^ 3 * e ^ 3 / (2 * t * k ^ 3 * r) + t * d * r * l * e / k := by
    have hbias : (1 + δ) * (3 * (1 + δ) / 2 + 2) = e ^ 4 * ((7 + 3 * δ) / 2) := by
      conv_lhs => arg 1; rw [he4]
      dsimp only [e]; ring
    have h2e : 2 * (1 + δ) = t ^ 4 * e ^ 4 := by conv_lhs => rw [ht4, he4]
    rw [hbias, h2e, hγ_eq, hα_eq]; conv_lhs => arg 1; arg 1; rw [hl4]
    dsimp only [t, d, k, l, e, r]
    field_simp [ht_pos.ne', hd_pos.ne', hk_pos.ne', hl_pos.ne', he_pos.ne', hr_pos.ne']
  have hrhs1 : (2 : ℝ) ^ (9 / 4 : ℝ) * Δ₀ ^ (1 / 4 : ℝ) * (ρ * σ) ^ (1 / 2 : ℝ) *
      (L * (1 + δ)) ^ (1 / 4 : ℝ) / ((K : ℝ) ^ (1 / 4 : ℝ) * (1 - δ)) =
      4 * t * d * r * l * e / (k * (1 - δ)) := by
    have ht9 : (2 : ℝ) ^ (9 / 4 : ℝ) = 4 * t := by
      have h9 : t ^ 9 = (2 : ℝ) ^ (9 / 4 : ℝ) := by
        dsimp only [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
      rw [← h9, show t ^ 9 = (t ^ 4) ^ 2 * t by ring]; dsimp only [t]; rw [← ht4]; ring
    rw [ht9, Real.mul_rpow hL.le h1δ_pos.le]; dsimp only [t, d, k, l, e, r]; ring
  have hrhs2 : Real.sqrt 2 * (ρ * σ) ^ 2 /
      ((K : ℝ) ^ (1 / 2 : ℝ) * (1 - δ) * Real.sqrt (Δ₀ * L * (1 + δ))) =
      t ^ 2 * r ^ 4 / (k ^ 2 * (1 - δ) * (d ^ 2 * l ^ 2 * e ^ 2)) := by
    rw [ht2, ← Real.sqrt_eq_rpow, hk2, hsqrt_dle, show (ρ * σ) ^ 2 = r ^ 4 by rw [hr2]; ring]
  have hrhs3 : (7 + 3 * δ) * L ^ (3 / 4 : ℝ) * Δ₀ ^ (3 / 4 : ℝ) * (1 + δ) ^ (3 / 4 : ℝ) /
      ((2 : ℝ) ^ (5 / 4 : ℝ) * (K : ℝ) ^ (3 / 4 : ℝ) * (1 - δ) * (ρ * σ) ^ (1 / 2 : ℝ)) =
      (7 + 3 * δ) * l ^ 3 * d ^ 3 * e ^ 3 / (2 * t * k ^ 3 * (1 - δ) * r) := by
    have ht5 : (2 : ℝ) ^ (5 / 4 : ℝ) = 2 * t := by
      have h5 : t ^ 5 = (2 : ℝ) ^ (5 / 4 : ℝ) := by
        dsimp only [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
      rw [← h5, show t ^ 5 = t ^ 4 * t by ring]; dsimp only [t]; rw [← ht4]
    rw [ht5, hl3, hd3, he3, hk3]
  rw [hlhs1, hlhs2, hlhs3, hrhs1, hrhs2, hrhs3]
  field_simp [h1mδ_pos.ne', ht_pos.ne', hd_pos.ne', hk_pos.ne', hl_pos.ne', he_pos.ne',
    hr_pos.ne']
  ring

/-- **Three-part convergence rate under `stochasticOptimalGamma` and `stochasticOptimalAlpha`**
when `2 * (f x₀ - fStar) * L * (1 + δ) < K * (ρ * σ) ^ 2`. -/
theorem stochastic_avg_grad_norm_optimal_appendix_le
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {p q : E → ℝ} {L ρ σ δ fStar : ℝ} {f : E → ℝ} {g : E → E}
    {x gStoch m dHat : ℕ → Ω → E} {x₀ : E} {K : ℕ}
    (hd : TauCeti.IsDualNormPair p q) (hρ : 0 < ρ) (hcompat : ∀ v : E, q v ≤ ρ * ‖v‖)
    (hf : IsGradientLipschitz p q L f g) (hg_cont : Continuous g)
    (horacle : IsStochasticGradientOracle μ ℱ g x gStoch σ)
    (hx0 : ∀ ω, x 0 ω = x₀) (hfStar : ∀ z, fStar ≤ f z) (hm0 : m 0 = gStoch 0)
    (hdHat_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (dHat k))
    (hΔ : 0 < f x₀ - fStar) (hL : 0 < L) (hσ : 0 < σ) (hδ : δ ∈ Set.Ico 0 1) (hK : 1 ≤ K)
    (hK_large : 2 * (f x₀ - fStar) * L * (1 + δ) < (K : ℝ) * (ρ * σ) ^ 2)
    (hm : ∀ k ω, m (k + 1) ω =
      (1 - stochasticOptimalAlpha (f x₀ - fStar) L δ ρ σ K) • m k ω +
        stochasticOptimalAlpha (f x₀ - fStar) L δ ρ σ K • gStoch k ω)
    (hlmo : ∀ k ω, IsInexactLMO p (m (k + 1) ω) (dHat k ω) δ)
    (hx : ∀ k ω, x (k + 1) ω =
      x k ω + stochasticOptimalGamma (f x₀ - fStar) L δ ρ σ K • dHat k ω) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K, ∫ ω, q (g (x k ω)) ∂μ ≤
      (2 : ℝ) ^ (9 / 4 : ℝ) * (f x₀ - fStar) ^ (1 / 4 : ℝ) * (ρ * σ) ^ (1 / 2 : ℝ) *
          (L * (1 + δ)) ^ (1 / 4 : ℝ) / ((K : ℝ) ^ (1 / 4 : ℝ) * (1 - δ)) +
        Real.sqrt 2 * (ρ * σ) ^ 2 /
          ((K : ℝ) ^ (1 / 2 : ℝ) * (1 - δ) * Real.sqrt ((f x₀ - fStar) * L * (1 + δ))) +
        (7 + 3 * δ) * L ^ (3 / 4 : ℝ) * (f x₀ - fStar) ^ (3 / 4 : ℝ) * (1 + δ) ^ (3 / 4 : ℝ) /
          ((2 : ℝ) ^ (5 / 4 : ℝ) * (K : ℝ) ^ (3 / 4 : ℝ) * (1 - δ) * (ρ * σ) ^ (1 / 2 : ℝ)) := by
  have h1δ_pos : 0 < 1 + δ := by linarith [hδ.1]
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  have hγ_pos : 0 < stochasticOptimalGamma (f x₀ - fStar) L δ ρ σ K := by
    rw [stochasticOptimalGamma_apply]; positivity
  have hα_mem : stochasticOptimalAlpha (f x₀ - fStar) L δ ρ σ K ∈ Set.Ioo 0 1 := by
    rw [stochasticOptimalAlpha_apply]; refine ⟨by positivity, (div_lt_one (by positivity)).2 ?_⟩
    have hlt_sq : 2 * (f x₀ - fStar) * L * (1 + δ) < (Real.sqrt (K : ℝ) * ρ * σ) ^ 2 := by
      rw [mul_assoc (Real.sqrt (K : ℝ)) ρ σ, mul_pow, Real.sq_sqrt hK_pos.le]; exact hK_large
    exact (Real.sqrt_lt_sqrt (by positivity) hlt_sq).trans_eq (Real.sqrt_sq (by positivity))
  exact (stochastic_avg_grad_norm_const_appendix_le hd hρ hcompat hf hg_cont horacle hx0 hfStar
    hm0 hdHat_sm hm hlmo hx hγ_pos hα_mem hδ.2 hK).trans_eq
    (stochastic_optimal_appendix_bound_eq hΔ hL hρ hσ hδ hK)

/-- **Explicit `O(K ^ (-1/4))` convergence bound** under the normalized main-text schedules
`stochasticMainGamma` and `stochasticMainAlpha` for sufficiently large horizon `K`. -/
theorem stochastic_avg_grad_norm_optimal_main_le
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {p q : E → ℝ} {L ρ σ δ fStar : ℝ} {f : E → ℝ} {g : E → E}
    {x gStoch m dHat : ℕ → Ω → E} {x₀ : E} {K : ℕ}
    (hd : TauCeti.IsDualNormPair p q) (hρ : 0 < ρ) (hcompat : ∀ v : E, q v ≤ ρ * ‖v‖)
    (hf : IsGradientLipschitz p q L f g) (hg_cont : Continuous g)
    (horacle : IsStochasticGradientOracle μ ℱ g x gStoch σ)
    (hx0 : ∀ ω, x 0 ω = x₀) (hfStar : ∀ z, fStar ≤ f z) (hm0 : m 0 = gStoch 0)
    (hdHat_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (dHat k))
    (hΔ : 0 < f x₀ - fStar) (hL : 0 < L) (hσ : 0 < σ) (hδ : δ ∈ Set.Ico 0 1) (hK : 1 ≤ K)
    (hK_large : max ((f x₀ - fStar) * L * (1 + δ) / σ ^ 2)
      ((σ ^ 2 / ((f x₀ - fStar) * L * (1 + δ))) ^ 3) < (K : ℝ))
    (hm : ∀ k ω, m (k + 1) ω =
      (1 - stochasticMainAlpha (f x₀ - fStar) L δ σ K) • m k ω +
        stochasticMainAlpha (f x₀ - fStar) L δ σ K • gStoch k ω)
    (hlmo : ∀ k ω, IsInexactLMO p (m (k + 1) ω) (dHat k ω) δ)
    (hx : ∀ k ω, x (k + 1) ω =
      x k ω + stochasticMainGamma (f x₀ - fStar) L δ σ K • dHat k ω) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K, ∫ ω, q (g (x k ω)) ∂μ ≤
      (8 + 4 * ρ) * (L * (f x₀ - fStar)) ^ (1 / 4 : ℝ) * σ ^ (1 / 2 : ℝ) *
        (1 + δ) ^ (1 / 4 : ℝ) / ((K : ℝ) ^ (1 / 4 : ℝ) * (1 - δ)) := by
  set Δ₀ := f x₀ - fStar
  have h1δ_pos : 0 < 1 + δ := by linarith [hδ.1]
  have h1mδ_pos := sub_pos.2 hδ.2
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  have hK1 : Δ₀ * L * (1 + δ) / σ ^ 2 < (K : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK_large
  have hK2 : (σ ^ 2 / (Δ₀ * L * (1 + δ))) ^ 3 < (K : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hK_large
  let d := Δ₀ ^ (1 / 4 : ℝ); let k := (K : ℝ) ^ (1 / 4 : ℝ); let l := L ^ (1 / 4 : ℝ)
  let e := (1 + δ) ^ (1 / 4 : ℝ); let s := σ ^ (1 / 2 : ℝ)
  have hd_pos : 0 < d := Real.rpow_pos_of_pos hΔ _
  have hk_pos : 0 < k := Real.rpow_pos_of_pos hK_pos _
  have hl_pos : 0 < l := Real.rpow_pos_of_pos hL _
  have he_pos : 0 < e := Real.rpow_pos_of_pos h1δ_pos _
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hσ _
  obtain ⟨_, hd3, hd4⟩ := rpow_quarter_rels hΔ.le
  obtain ⟨_, hk3, hk4⟩ := rpow_quarter_rels hK_pos.le
  obtain ⟨_, _, hl4⟩ := rpow_quarter_rels hL.le; obtain ⟨_, _, he4⟩ := rpow_quarter_rels h1δ_pos.le
  have hs2 : σ = s ^ 2 := by
    change σ = (σ ^ (1 / 2 : ℝ)) ^ 2; rw [← Real.rpow_natCast, ← Real.rpow_mul hσ.le]; norm_num
  let α := stochasticMainAlpha Δ₀ L δ σ K; let γ := stochasticMainGamma Δ₀ L δ σ K
  have hα_eq : α = (d * l * e / (k * s)) ^ 2 := by
    change Real.sqrt (Δ₀ * L * (1 + δ) / ((K : ℝ) * σ ^ 2)) = _
    have hinside : Δ₀ * L * (1 + δ) / ((K : ℝ) * σ ^ 2) = ((d * l * e / (k * s)) ^ 2) ^ 2 := by
      conv_lhs => rw [hd4, hl4, he4, hk4, hs2]
      dsimp only [d, k, l, e, s]; ring
    rw [hinside, Real.sqrt_sq (sq_nonneg _)]
  have hα_lt1 : α < 1 := by
    dsimp only [α]; rw [stochasticMainAlpha_apply]
    have hfrac_lt : Δ₀ * L * (1 + δ) / ((K : ℝ) * σ ^ 2) < 1 := by
      rw [div_lt_one (mul_pos hK_pos (pow_pos hσ 2))]; exact (div_lt_iff₀ (pow_pos hσ 2)).1 hK1
    exact (Real.sqrt_lt_sqrt (by positivity) hfrac_lt).trans_eq Real.sqrt_one
  have hα_mem : α ∈ Set.Ioo 0 1 := ⟨by rw [hα_eq]; positivity, hα_lt1⟩
  have hsqrt_α : Real.sqrt α = d * l * e / (k * s) := by rw [hα_eq, Real.sqrt_sq (by positivity)]
  have hγ_eq : γ = d ^ 3 / (k ^ 3 * s * l * e) := by
    dsimp only [γ]; rw [stochasticMainGamma_apply, Real.div_rpow hΔ.le hK_pos.le, hd3, hk3,
      Real.mul_rpow (mul_nonneg (sq_nonneg σ) hL.le) h1δ_pos.le, Real.mul_rpow (sq_nonneg σ) hL.le]
    have hs_q : (σ ^ 2) ^ (1 / 4 : ℝ) = s := by
      dsimp only [s]; rw [← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le]; norm_num
    rw [hs_q]; ring
  have hγ_pos : 0 < γ := by rw [hγ_eq]; positivity
  refine (stochastic_avg_grad_norm_const_le hd hρ hcompat hf hg_cont horacle hx0 hfStar hm0
    hdHat_sm hm hlmo hx hγ_pos hα_mem hδ.2 hK).trans ?_
  let R := l * d * s * e / k
  have htarget_eq : (8 + 4 * ρ) * (L * Δ₀) ^ (1 / 4 : ℝ) * σ ^ (1 / 2 : ℝ) *
      (1 + δ) ^ (1 / 4 : ℝ) / ((K : ℝ) ^ (1 / 4 : ℝ) * (1 - δ)) =
      (1 / (1 - δ)) * ((8 + 4 * ρ) * R) := by
    rw [Real.mul_rpow hL.le hΔ.le]; dsimp only [R, d, k, l, e, s]
    field_simp [hk_pos.ne', h1mδ_pos.ne']
  rw [htarget_eq]; refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one h1mδ_pos.le)
  have ht1 : Δ₀ / ((K : ℝ) * γ) = R := by
    rw [hγ_eq]; conv_lhs => rw [hd4, hk4]
    dsimp only [R, d, k, l, e, s]
    field_simp [hd_pos.ne', hk_pos.ne', hl_pos.ne', he_pos.ne', hs_pos.ne']
  have ht3 : 2 * ρ * σ * Real.sqrt α = 2 * ρ * R := by
    rw [hsqrt_α]; conv_lhs => rw [hs2]
    dsimp only [R, d, k, l, e, s]; field_simp [hk_pos.ne', hs_pos.ne']
  have ht5 : L * γ * (2 * (1 + δ) / α) = 2 * R := by
    rw [hγ_eq, hα_eq]; conv_lhs => rw [hl4, he4]
    dsimp only [R, d, k, l, e, s]
    field_simp [hd_pos.ne', hk_pos.ne', hl_pos.ne', he_pos.ne', hs_pos.ne']
  have ht4_le : L * γ * ((7 + 3 * δ) / 2) ≤ 5 * R := by
    have he4_ge : 1 ≤ e ^ 4 := by dsimp only [e]; rw [← he4]; linarith [hδ.1]
    have h_id : L * γ = R * (α / e ^ 4) := by
      rw [hγ_eq, hα_eq]; conv_lhs => arg 1; rw [hl4]
      dsimp only [R, d, k, l, e, s]
      field_simp [hd_pos.ne', hk_pos.ne', hl_pos.ne', he_pos.ne', hs_pos.ne']
    have hLγ_le : L * γ ≤ R := by
      rw [h_id]; exact mul_le_of_le_one_right (by positivity)
        (div_le_one_of_le₀ (hα_lt1.le.trans he4_ge) (by positivity))
    calc L * γ * ((7 + 3 * δ) / 2)
        ≤ L * γ * 5 := mul_le_mul_of_nonneg_left (by linarith [hδ.2]) (by positivity)
      _ ≤ 5 * R := by linarith
  have ht2_le : 2 * ρ * σ * (1 / (α * (K : ℝ))) ≤ 2 * ρ * R := by
    let v := s ^ 3 / (d ^ 3 * l ^ 3 * e ^ 3 * k)
    have hv4 : v ^ 4 < 1 := by
      have hv4_eq : v ^ 4 = (σ ^ 2 / (Δ₀ * L * (1 + δ))) ^ 3 / (K : ℝ) := by
        conv_rhs => rw [hd4, hl4, he4, hk4, hs2]
        dsimp only [v, d, k, l, e, s]; ring
      rw [hv4_eq, div_lt_one hK_pos]; exact hK2
    have hv_le1 : v ≤ 1 := by
      by_contra hv_gt; push Not at hv_gt; linarith [one_lt_pow₀ hv_gt (by norm_num : 4 ≠ 0)]
    have h_id : 2 * ρ * σ * (1 / (α * (K : ℝ))) = 2 * ρ * R * v := by
      rw [hα_eq]; conv_lhs => rw [hs2, hk4]
      dsimp only [R, v, d, k, l, e, s]
      field_simp [hd_pos.ne', hk_pos.ne', hl_pos.ne', he_pos.ne', hs_pos.ne']
    rw [h_id]; exact mul_le_of_le_one_right (by positivity) hv_le1
  change Δ₀ / ((K : ℝ) * γ) + 2 * ρ * σ * (1 / (α * (K : ℝ)) + Real.sqrt α) +
      L * γ * ((7 + 3 * δ) / 2 + 2 * (1 + δ) / α) ≤ (8 + 4 * ρ) * R
  linarith

end OptimalRate

end Papers.arxiv_2510_19933
