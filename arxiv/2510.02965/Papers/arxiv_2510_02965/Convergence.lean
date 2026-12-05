module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Endrit Dosti, Sergiy A. Vorobyov,
   Themistoklis Charalambous, "Estimating Sequences with Memory for Minimizing Convex Non-smooth
   Composite Functions", arXiv:2510.02965, https://arxiv.org/abs/2510.02965. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02965.Algorithm
public import Papers.arxiv_2510_02965.ElasticNet

import Mathlib.Topology.MetricSpace.Basic

/-!
# Convergence Analysis of Accelerated Composite Gradient Method and Elastic-Net Application

This module formalizes the composite convergence analysis from Section IV
(`\label{conv_analysis_t_1}`, `\label{th3}`, `\eqref{FGM_conv_eq_66_}`,
`\eqref{FGM_conv_eq_66_second_interval_}`, lines 424–485, 793–797, 924–928) and the concrete 2D
Elastic-Net (`\eqref{mse}`, Section V.A) benchmark convergence instantiation of Dosti, Vorobyov,
and Charalambous (`arXiv:2510.02965v1`) in Lean with standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.02965».compositeGradMap_energy_sub_le`,
  `Papers.«arxiv-2510.02965».compositeGradMap_initial_energy_le`,
  `Papers.«arxiv-2510.02965».smooth_initial_energy_le`,
  `Papers.«arxiv-2510.02965».norm_sub_sq_le_of_strongConvexOn_compositeObjective`:
  pre-step composite energy and distance contractivity bounds, smooth initial energy bound, and
  strong-convexity quadratic growth for composite objectives.
* `Papers.«arxiv-2510.02965».compositeObjective_sub_le_of_invariant`,
  `Papers.«arxiv-2510.02965».sfgm_sub_le_zero_memory`,
  `Papers.«arxiv-2510.02965».sfgm_exists_isMinOn_or_sub_le_zero_memory`,
  `Papers.«arxiv-2510.02965».sfgm_sub_le_zero_memory_of_etaD_one`:
  abstract invariant bound and repaired zero-memory Theorem 3 bounds.
* `Papers.«arxiv-2510.02965».sfgmMaxLip`,
  `Papers.«arxiv-2510.02965».sfgm_rate_second_interval_prestep`,
  `Papers.«arxiv-2510.02965».sfgm_dichotomy_second_interval_prestep`,
  `Papers.«arxiv-2510.02965».sfgm_rate_second_interval_smooth`,
  `Papers.«arxiv-2510.02965».sfgm_rate_pos_le_mu_prestep`,
  `Papers.«arxiv-2510.02965».sfgm_dichotomy_pos_le_mu_prestep`,
  `Papers.«arxiv-2510.02965».sfgm_rate_pos_le_mu_smooth`,
  `Papers.«arxiv-2510.02965».sfgm_rate_gamma_zero_prestep`,
  `Papers.«arxiv-2510.02965».sfgm_dichotomy_gamma_zero_prestep`,
  `Papers.«arxiv-2510.02965».sfgm_rate_gamma_zero_smooth`,
  `Papers.«arxiv-2510.02965».tendsto_sfgm_zero_memory`,
  `Papers.«arxiv-2510.02965».tendsto_sfgm_of_etaD_one`:
  accelerated rates across all three curvature initialization regimes under composite pre-step and
  smooth initializations, and asymptotic objective and iterate convergence.
* `Papers.«arxiv-2510.02965».benchmarkSfgmConfig`,
  `Papers.«arxiv-2510.02965».elasticNet_benchmark_sfgm_convergence`:
  end-to-end 2D Elastic-Net benchmark instantiation at the nonsmooth optimum `(9 / 11, 0)`.

## Source correspondence

Read against Section IV (`\label{sec: Convergence Analysis}`, lines 424–485, 793–797, 924–928)
and Section V.A (`\eqref{mse}`, lines 522–536, 594) of `SFGMCompositeObjective.tex`
(`arXiv:2510.02965v1`):

* Theorem 3 (`\label{conv_analysis_t_1}`, lines 428–435, 793–797):
  `compositeObjective_sub_le_of_invariant`, `sfgm_sub_le_zero_memory`,
  `sfgm_exists_isMinOn_or_sub_le_zero_memory`, `sfgm_sub_le_zero_memory_of_etaD_one`.
* Theorem 4 (`\label{th3}`, `\eqref{FGM_conv_eq_66_}`, `\eqref{FGM_conv_eq_66_second_interval_}`,
  lines 461–477, 924–927): `sfgmMaxLip`,
  `sfgm_rate_second_interval_prestep`, `sfgm_dichotomy_second_interval_prestep`,
  `sfgm_rate_second_interval_smooth`, `sfgm_rate_pos_le_mu_prestep`,
  `sfgm_dichotomy_pos_le_mu_prestep`, `sfgm_rate_pos_le_mu_smooth`,
  `sfgm_rate_gamma_zero_prestep`, `sfgm_dichotomy_gamma_zero_prestep`,
  `sfgm_rate_gamma_zero_smooth`, `tendsto_sfgm_zero_memory`, `tendsto_sfgm_of_etaD_one`.
* Section V.A (`\eqref{mse}`, line 594): `benchmarkSfgmConfig`,
  `elasticNet_benchmark_sfgm_convergence`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2510_02965

/-! ### 1. Pre-step composite distance/energy bounds and strong-convexity quadratic growth -/

/-- Pre-step energy and distance bound for one accepted composite gradient step: if `fHat` is
differentiable with `μ_fHat`-strong convexity, `gHat` is convex, `0 ≤ τ`, `0 < L`, and `AcceptsStep`
holds at `xInit`, then
`F(T_L(xInit)) - F(xStar) + (L / 2) ‖T_L(xInit) - xStar‖² ≤ ((L - μ_fHat) / 2) ‖xInit - xStar‖²`.
-/
theorem compositeGradMap_energy_sub_le {n : ℕ}
    {fHat gHat : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradFHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {μ_fHat τ L : ℝ}
    (hf_deriv : ∀ z, HasFDerivAt fHat (innerSL ℝ (gradFHat z)) z)
    (hf_strong : StrongConvexOn Set.univ μ_fHat fHat)
    (hg : ConvexOn ℝ Set.univ gHat) (hτ : 0 ≤ τ) (hL : 0 < L)
    {xInit : EuclideanSpace ℝ (Fin n)}
    (hAccept : AcceptsStep fHat gHat gradFHat τ L xInit)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    compositeObjective fHat gHat τ (compositeGradMap gradFHat gHat τ L xInit) -
        compositeObjective fHat gHat τ xStar +
        L / 2 * ‖compositeGradMap gradFHat gHat τ L xInit - xStar‖ ^ 2 ≤
      (L - μ_fHat) / 2 * ‖xInit - xStar‖ ^ 2 := by
  set T := compositeGradMap gradFHat gHat τ L xInit
  set r := reducedCompositeGrad gradFHat gHat τ L xInit
  have hlow := compositeObjective_ge_of_model_le hf_deriv hf_strong hg hτ hL
    ((acceptsStep_iff).1 hAccept) xStar
  have hr_eq : r = L • (xInit - T) := reducedCompositeGrad_def gradFHat gHat τ L xInit
  have hdiff : (xInit - T) - (xInit - xStar) = xStar - T := by abel
  have hsq : ‖xStar - T‖ ^ 2 =
      ‖xInit - T‖ ^ 2 - 2 * ⟪xInit - T, xInit - xStar⟫ + ‖xInit - xStar‖ ^ 2 := by
    rw [← hdiff, norm_sub_sq_real]
  have hinner : ⟪r, xStar - xInit⟫ = -L * ⟪xInit - T, xInit - xStar⟫ := by
    rw [hr_eq, show xStar - xInit = -(xInit - xStar) by abel, inner_neg_right,
      real_inner_smul_left]
    ring
  have hnorm_r : ‖r‖ ^ 2 = L ^ 2 * ‖xInit - T‖ ^ 2 := by
    rw [hr_eq, norm_smul, Real.norm_of_nonneg hL.le, mul_pow]
  have hcancel : 1 / (2 * L) * (L ^ 2 * ‖xInit - T‖ ^ 2) = L / 2 * ‖xInit - T‖ ^ 2 := by
    have hL_ne : L ≠ 0 := hL.ne'
    field_simp
  have hsq_scaled : L / 2 * ‖xStar - T‖ ^ 2 =
      L / 2 * ‖xInit - T‖ ^ 2 - L * ⟪xInit - T, xInit - xStar⟫ +
        L / 2 * ‖xInit - xStar‖ ^ 2 := by
    rw [hsq]
    ring
  rw [hinner, hnorm_r, hcancel, norm_sub_rev xStar xInit] at hlow
  rw [norm_sub_rev T xStar]
  linarith

/-- Pre-step non-expansiveness and initial energy bound with curvature term `γ₀ / 2`: when
`0 ≤ μ_fHat`, `0 ≤ γ₀`, `xStar` globally minimizes `compositeObjective fHat gHat τ`, and
`AcceptsStep` holds at `xInit` with `0 < L`, one step satisfies both
`‖T_L(xInit) - xStar‖² ≤ ‖xInit - xStar‖²` and
`F(T_L(xInit)) - F(xStar) + (γ₀ / 2) ‖T_L(xInit) - xStar‖² ≤ ((L + γ₀) / 2) ‖xInit - xStar‖²`. -/
theorem compositeGradMap_initial_energy_le {n : ℕ}
    {fHat gHat : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradFHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {μ_fHat τ L γ₀ : ℝ}
    (hf_deriv : ∀ z, HasFDerivAt fHat (innerSL ℝ (gradFHat z)) z)
    (hf_strong : StrongConvexOn Set.univ μ_fHat fHat) (hμ : 0 ≤ μ_fHat)
    (hg : ConvexOn ℝ Set.univ gHat) (hτ : 0 ≤ τ) (hL : 0 < L) (hγ₀ : 0 ≤ γ₀)
    {xInit xStar : EuclideanSpace ℝ (Fin n)}
    (hAccept : AcceptsStep fHat gHat gradFHat τ L xInit)
    (hmin : IsMinOn (compositeObjective fHat gHat τ) Set.univ xStar) :
    ‖compositeGradMap gradFHat gHat τ L xInit - xStar‖ ^ 2 ≤ ‖xInit - xStar‖ ^ 2 ∧
      compositeObjective fHat gHat τ (compositeGradMap gradFHat gHat τ L xInit) -
          compositeObjective fHat gHat τ xStar +
          γ₀ / 2 * ‖compositeGradMap gradFHat gHat τ L xInit - xStar‖ ^ 2 ≤
        (L + γ₀) / 2 * ‖xInit - xStar‖ ^ 2 := by
  have he := compositeGradMap_energy_sub_le hf_deriv hf_strong hg hτ hL hAccept xStar
  have hgap : 0 ≤ compositeObjective fHat gHat τ (compositeGradMap gradFHat gHat τ L xInit) -
      compositeObjective fHat gHat τ xStar :=
    sub_nonneg.2 (isMinOn_univ_iff.1 hmin _)
  have hμ_sq : 0 ≤ μ_fHat / 2 * ‖xInit - xStar‖ ^ 2 := by positivity
  have hdist : ‖compositeGradMap gradFHat gHat τ L xInit - xStar‖ ^ 2 ≤ ‖xInit - xStar‖ ^ 2 := by
    have hmul : L / 2 * ‖compositeGradMap gradFHat gHat τ L xInit - xStar‖ ^ 2 ≤
        L / 2 * ‖xInit - xStar‖ ^ 2 := by
      linarith
    have hL2 : 0 < L / 2 := by positivity
    exact le_of_mul_le_mul_left hmul hL2
  refine ⟨hdist, ?_⟩
  have hγ_le : γ₀ / 2 * ‖compositeGradMap gradFHat gHat τ L xInit - xStar‖ ^ 2 ≤
      γ₀ / 2 * ‖xInit - xStar‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hdist (by positivity)
  have hL_nn : 0 ≤ L / 2 * ‖compositeGradMap gradFHat gHat τ L xInit - xStar‖ ^ 2 := by positivity
  linarith

/-- Smooth initial energy bound: when `compositeObjective fHat gHat τ` itself has an
`L_init`-Lipschitz gradient and `xStar` is a global minimizer,
`F(x₀) - F(xStar) + (γ₀ / 2) ‖x₀ - xStar‖² ≤ ((L_init + γ₀) / 2) ‖x₀ - xStar‖²`. -/
theorem smooth_initial_energy_le {n : ℕ}
    {fHat gHat : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {τ L_init γ₀ : ℝ}
    (hF : TauCeti.HasLipschitzGrad L_init (compositeObjective fHat gHat τ) gradF)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (compositeObjective fHat gHat τ) Set.univ xStar)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    compositeObjective fHat gHat τ x₀ - compositeObjective fHat gHat τ xStar +
        γ₀ / 2 * ‖x₀ - xStar‖ ^ 2 ≤
      (L_init + γ₀) / 2 * ‖x₀ - xStar‖ ^ 2 := by
  have hsub := compositeObjective_sub_le_of_hasLipschitzGrad hF hmin x₀
  linarith

/-- Quadratic growth of a strongly convex composite objective around a global minimizer: when `fHat`
is `μ_fHat`-strongly convex with `0 < μ_fHat`, `gHat` is convex, `0 ≤ τ`, and `xStar` globally
minimizes `F = fHat + τ gHat`, every `x` satisfies
`‖x - xStar‖² ≤ (2 / μ_fHat) * (F(x) - F(xStar))`. -/
theorem norm_sub_sq_le_of_strongConvexOn_compositeObjective {n : ℕ}
    {fHat gHat : EuclideanSpace ℝ (Fin n) → ℝ} {μ_fHat τ : ℝ}
    (hf_strong : StrongConvexOn Set.univ μ_fHat fHat) (hμ : 0 < μ_fHat)
    (hg : ConvexOn ℝ Set.univ gHat) (hτ : 0 ≤ τ)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (compositeObjective fHat gHat τ) Set.univ xStar)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖x - xStar‖ ^ 2 ≤ 2 / μ_fHat *
      (compositeObjective fHat gHat τ x - compositeObjective fHat gHat τ xStar) := by
  have hF_strong : StrongConvexOn Set.univ (μ_fHat + τ * 0) (compositeObjective fHat gHat τ) :=
    strongConvexOn_compositeObjective hf_strong (strongConvexOn_zero.2 hg) hτ
  rw [mul_zero, add_zero] at hF_strong
  have hgrowth := hF_strong.half_mul_norm_sub_sq_le_of_isMin hmin x
  have hmul : 2 / μ_fHat * (μ_fHat / 2 * ‖x - xStar‖ ^ 2) ≤
      2 / μ_fHat * (compositeObjective fHat gHat τ x - compositeObjective fHat gHat τ xStar) :=
    mul_le_mul_of_nonneg_left hgrowth (by positivity)
  have hrew : 2 / μ_fHat * (μ_fHat / 2 * ‖x - xStar‖ ^ 2) = ‖x - xStar‖ ^ 2 := by
    have hμ_ne : μ_fHat ≠ 0 := hμ.ne'
    field_simp
  rwa [hrew] at hmul

/-! ### 2. Abstract invariant bound, counterexamples, and repaired zero-memory results -/

/-- Abstract estimating-sequence gap bound: whenever `Φ` and `estLambda α` form generalized
composite estimating sequences of `compositeObjective fHat gHat τ` on `Q` with memory `ψ`,
`xStar ∈ Q`, `Φ 0 xStar = F x₀ + (γ₀ / 2) ‖x₀ - xStar‖²`, and `F (xSeq k) ≤ Φ k xStar`, then
`F (xSeq k) - F xStar ≤ estLambda α k * (F x₀ - F xStar + γ₀ / 2 * ‖x₀ - xStar‖²) -`
`(1 - estLambda α k) * ψ k xStar`. -/
theorem compositeObjective_sub_le_of_invariant {n : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin n))} {fHat gHat : EuclideanSpace ℝ (Fin n) → ℝ}
    {τ γ₀ : ℝ} {Φ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {α : ℕ → ℝ}
    {ψ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {x₀ xStar : EuclideanSpace ℝ (Fin n)}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {k : ℕ}
    (hEst : IsGeneralizedCompositeEstimatingSeqWith Q (compositeObjective fHat gHat τ)
      Φ (estLambda α) ψ)
    (hxStar : xStar ∈ Q)
    (hΦ₀ : Φ 0 xStar = compositeObjective fHat gHat τ x₀ + γ₀ / 2 * ‖x₀ - xStar‖ ^ 2)
    (hinv : compositeObjective fHat gHat τ (xSeq k) ≤ Φ k xStar) :
    compositeObjective fHat gHat τ (xSeq k) - compositeObjective fHat gHat τ xStar ≤
      estLambda α k *
          (compositeObjective fHat gHat τ x₀ - compositeObjective fHat gHat τ xStar +
            γ₀ / 2 * ‖x₀ - xStar‖ ^ 2) -
        (1 - estLambda α k) * ψ k xStar := by
  have h2 := hEst.2.2.2 k xStar hxStar
  rw [hΦ₀] at h2
  linarith

private lemma acceptsStep_of_hasLipschitzGrad {n : ℕ}
    {fHat gHat : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradFHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L_fHat τ L : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_fHat fHat gradFHat) (hLL : L_fHat ≤ L)
    (y : EuclideanSpace ℝ (Fin n)) :
    AcceptsStep fHat gHat gradFHat τ L y :=
  (acceptsStep_iff).2 (compositeObjective_le_compositeModel hf hLL _ _)

private lemma mem_zero_psi {n : ℕ} (γ : ℕ → ℝ) (v : ℕ → EuclideanSpace ℝ (Fin n)) :
    memoryPsi (0 : ℕ → ℕ → ℝ) γ v = 0 := by
  ext k x
  rw [memoryPsi_def]
  simp

private lemma mem_zero_vec {n : ℕ} (γ : ℕ → ℝ) (v : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    memoryVec (0 : ℕ → ℕ → ℝ) γ v k = 0 := by
  rw [memoryVec_def]
  simp

private lemma mem_zero_sigma (μ_fHat : ℝ) (γ : ℕ → ℝ) (k : ℕ) :
    sigmaCurv μ_fHat (0 : ℕ → ℕ → ℝ) γ k = μ_fHat := by
  rw [sigmaCurv_def]
  simp

/-- Repaired Theorem 3 for zero memory (`β = 0`): assuming `μ_fHat ≤ sfgmAcceptedLip cfg j` for
all `j < k` (and `0 < cfg.γ₀ ∨ 0 < cfg.muFHat`), every `xStar` satisfies
`F(sfgmX cfg k) - F(xStar) ≤`
`estLambda (sfgmAlpha cfg) k * (F(x₀) - F(xStar) + γ₀ / 2 * ‖x₀ - xStar‖²)`. -/
theorem sfgm_sub_le_zero_memory {n : ℕ} {cfg : AlgorithmConfig n} {L_fHat : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_fHat cfg.fHat cfg.gradFHat)
    (hf_strong : StrongConvexOn Set.univ cfg.muFHat cfg.fHat) (hμ : 0 ≤ cfg.muFHat)
    (hg : ConvexOn ℝ Set.univ cfg.gHat) (hτ : 0 ≤ cfg.τ)
    (hL₀ : 0 < cfg.L₀) (hγ₀ : 0 ≤ cfg.γ₀) (hpos : 0 < cfg.γ₀ ∨ 0 < cfg.muFHat)
    (hηu : 1 < cfg.etaU) (hηd : 0 < cfg.etaD)
    (hβ : cfg.β = 0) (k : ℕ)
    (hμL : ∀ j < k, cfg.muFHat ≤ sfgmAcceptedLip cfg j)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    compositeObjective cfg.fHat cfg.gHat cfg.τ (sfgmX cfg k) -
        compositeObjective cfg.fHat cfg.gHat cfg.τ xStar ≤
      estLambda (sfgmAlpha cfg) k *
        (compositeObjective cfg.fHat cfg.gHat cfg.τ cfg.x₀ -
          compositeObjective cfg.fHat cfg.gHat cfg.τ xStar +
          cfg.γ₀ / 2 * ‖cfg.x₀ - xStar‖ ^ 2) := by
  have hσ_eq : ∀ g j, sigmaCurv cfg.muFHat cfg.β g j = cfg.muFHat := fun g j ↦ by
    rw [hβ]
    exact mem_zero_sigma cfg.muFHat g j
  have hvec_eq : ∀ (g : ℕ → ℝ) (v : ℕ → EuclideanSpace ℝ (Fin n)) j,
      memoryVec cfg.β g v j = 0 := fun g v j ↦ by
    rw [hβ]
    exact mem_zero_vec g v j
  have hpsi_eq : memoryPsi cfg.β (sfgmGamma cfg) (sfgmV cfg) = 0 := by
    rw [hβ]
    exact mem_zero_psi (sfgmGamma cfg) (sfgmV cfg)
  set F := compositeObjective cfg.fHat cfg.gHat cfg.τ
  set L := sfgmAcceptedLip cfg
  set γ := sfgmGamma cfg
  set α := sfgmAlpha cfg
  set y := sfgmY cfg
  set v := sfgmV cfg
  have hL_pos : ∀ j, 0 < L j := fun j ↦ sfgmAcceptedLip_pos hL₀ hηu hηd j
  have hγ_nn : ∀ j, 0 ≤ γ j := fun j ↦ by
    dsimp only [γ]
    rw [sfgmGamma_eq_scheduleGamma]
    exact scheduleGamma_nonneg hγ₀ hL_pos j
  have hγ_pos_succ : ∀ j, 0 < γ (j + 1) := fun j ↦ by
    have hα_pos : 0 < α j := by
      dsimp only [α]
      rw [sfgmAlpha_eq_stepAlpha, hσ_eq]
      rcases j with _ | j
      · rw [sfgmGamma_zero]
        exact stepAlpha_pos (hL_pos 0) hγ₀ hμ hpos
      · have hj_pos : 0 < γ (j + 1) := by
          rcases hpos with hγ0_pos | hμ_pos
          · have hrec : ∀ m, 0 < γ m := fun m ↦ by
              induction m with
              | zero => dsimp only [γ]; rw [sfgmGamma_zero]; exact hγ0_pos
              | succ m ihm =>
                dsimp only [γ]
                rw [sfgmGamma_succ_eq_stepGamma, sfgmAlpha_eq_stepAlpha, hσ_eq]
                have hαm := stepAlpha_pos (hL_pos m) ihm.le hμ (Or.inl ihm)
                have hqm := mul_stepAlpha_sq_eq_stepGamma (σ := cfg.muFHat) (hL_pos m) ihm.le
                rw [← hqm]
                exact mul_pos (hL_pos m) (sq_pos_of_pos hαm)
            exact hrec (j + 1)
          · have hα0_pos := stepAlpha_pos (hL_pos 0) hγ₀ hμ (Or.inr hμ_pos)
            have hrec : ∀ m, 0 < γ (m + 1) := fun m ↦ by
              induction m with
              | zero =>
                dsimp only [γ]
                rw [sfgmGamma_succ_eq_stepGamma, sfgmAlpha_eq_stepAlpha, hσ_eq, sfgmGamma_zero,
                  ← mul_stepAlpha_sq_eq_stepGamma (hL_pos 0) hγ₀]
                exact mul_pos (hL_pos 0) (sq_pos_of_pos hα0_pos)
              | succ m ihm =>
                dsimp only [γ]
                rw [sfgmGamma_succ_eq_stepGamma, sfgmAlpha_eq_stepAlpha, hσ_eq]
                have hαm := stepAlpha_pos (hL_pos (m + 1)) ihm.le hμ (Or.inl ihm)
                rw [← mul_stepAlpha_sq_eq_stepGamma (hL_pos (m + 1)) ihm.le]
                exact mul_pos (hL_pos (m + 1)) (sq_pos_of_pos hαm)
            exact hrec j
        exact stepAlpha_pos (hL_pos (j + 1)) (hγ_nn (j + 1)) hμ (Or.inl hj_pos)
    have hmul' : γ (j + 1) = L j * α j ^ 2 := by
      dsimp only [γ, L, α]
      rw [sfgmGamma_succ_eq_stepGamma, sfgmAlpha_eq_stepAlpha, hσ_eq,
        ← mul_stepAlpha_sq_eq_stepGamma (hL_pos j) (hγ_nn j)]
    rw [hmul']
    exact mul_pos (hL_pos j) (sq_pos_of_pos hα_pos)
  have hα_pos : ∀ j, 0 < α j := fun j ↦ by
    have hmul : L j * α j ^ 2 = γ (j + 1) := by
      dsimp only [γ, L, α]
      rw [sfgmGamma_succ_eq_stepGamma, sfgmAlpha_eq_stepAlpha, hσ_eq,
        ← mul_stepAlpha_sq_eq_stepGamma (hL_pos j) (hγ_nn j)]
    by_contra hle
    have hα_nn : 0 ≤ α j := by
      dsimp only [α]
      rw [sfgmAlpha_eq_stepAlpha, hσ_eq]
      exact stepAlpha_nonneg (hL_pos j) (hγ_nn j)
    have hα0 : α j = 0 := le_antisymm (not_lt.1 hle) hα_nn
    rw [hα0, zero_pow two_ne_zero, mul_zero] at hmul
    exact (hγ_pos_succ j).ne hmul
  let ϕStar : ℕ → ℝ := Nat.rec (F cfg.x₀) fun m acc ↦
    (1 - α m) * acc + α m * exactXi cfg.fHat cfg.gHat cfg.gradFHat cfg.τ cfg.muFHat
      (L m) (α m) (γ m) (γ (m + 1)) 0 γ v m (y m) (v (m + 1))
  let Φ₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ F cfg.x₀ + cfg.γ₀ / 2 * ‖x - cfg.x₀‖ ^ 2
  have hcanon : ∀ m x,
      estPhi Φ₀ cfg.fHat cfg.gHat cfg.gradFHat cfg.τ cfg.muFHat 0 α L y (memoryPsi 0 γ v) m x =
        canonicalPhi ϕStar γ v 0 m x :=
    estPhi_eq_canonicalPhi (Φ₀ := Φ₀) (ϕStar := ϕStar)
      (fun x ↦ by simp [Φ₀, ϕStar, v, γ]) hα_pos hγ_pos_succ
      (fun m ↦ by dsimp only [γ, α]; rw [sfgmGamma_succ_eq_stepGamma, hσ_eq, mem_zero_sigma])
      (fun m ↦ by dsimp only [v, α, γ, y, L]; rw [sfgmV_succ_eq_stepCenter, hvec_eq, mem_zero_vec])
      (fun m ↦ by simp [ϕStar])
  have hinv_le : ∀ m ≤ k, F (sfgmX cfg m) ≤ ϕStar m := by
    intro m hm
    induction m with
    | zero =>
      rw [sfgmX_zero]
      exact le_rfl
    | succ m ih =>
      have hm_lt : m < k := Nat.lt_of_succ_le hm
      have hα_le : α m ≤ 1 := by
        dsimp only [α]
        rw [sfgmAlpha_eq_stepAlpha, hσ_eq]
        exact stepAlpha_le_one (hL_pos m) (hγ_nn m) (hμL m hm_lt)
      have hmem0_sum : memoryWeightSum cfg.β γ m = 0 := by
        rw [memoryWeightSum_def]
        exact Finset.sum_eq_zero fun j _ ↦ by simp [hβ]
      have hα_eq_m : α m = stepAlpha (L m) (γ m) cfg.muFHat := by
        dsimp only [α]
        rw [sfgmAlpha_eq_stepAlpha, hσ_eq]
      have hγ_eq_m : γ (m + 1) = stepGamma (α m) (γ m) cfg.muFHat := by
        dsimp only [γ, α]
        rw [sfgmGamma_succ_eq_stepGamma, hσ_eq]
      have hy_eq_m : y m = couplingY (α m) (γ m) (γ (m + 1)) 0 (sfgmX cfg m) (v m) 0 := by
        dsimp only [y, α, γ, v]
        rw [sfgmY_eq_couplingY, hvec_eq, hmem0_sum]
      have hv_eq_m : v (m + 1) = stepCenter cfg.muFHat (α m) (γ m) (γ (m + 1)) (y m) (v m)
          (reducedCompositeGrad cfg.gradFHat cfg.gHat cfg.τ (L m) (y m)) 0 := by
        dsimp only [v, α, γ, y, L]
        rw [sfgmV_succ_eq_stepCenter, hvec_eq]
      have hstep := compositeObjective_le_step_phiStar_zero_memory
        (fHat := cfg.fHat) (gHat := cfg.gHat) (grad_fHat := cfg.gradFHat)
        (μ_fHat := cfg.muFHat) (L_k := L m) (α_k := α m) (γ_k := γ m) (γ_next := γ (m + 1))
        (ϕStar_k := ϕStar m) (τ := cfg.τ) (γ := γ) (v := v) (k := m)
        (x_k := sfgmX cfg m) (y_k := y m) (v_next := v (m + 1))
        hf.hasFDerivAt hf_strong hμ hg hτ (hL_pos m) (hγ_nn m)
        hα_eq_m (hα_pos m) hα_le hγ_eq_m hy_eq_m hv_eq_m
        ((acceptsStep_iff).1 (acceptsStep_sfgm hf hL₀ hηu hηd m))
        (ih hm_lt.le)
      rw [sfgmX_succ_eq_compositeGradMap]
      exact hstep
  have hα_icc : ∀ j < k, α j ∈ Set.Icc 0 1 := fun j hj ↦ by
    refine ⟨(hα_pos j).le, ?_⟩
    dsimp only [α]
    rw [sfgmAlpha_eq_stepAlpha, hσ_eq]
    exact stepAlpha_le_one (hL_pos j) (hγ_nn j) (hμL j hj)
  have hEst : ∀ m ≤ k,
      estPhi Φ₀ cfg.fHat cfg.gHat cfg.gradFHat cfg.τ cfg.muFHat 0 α L y (memoryPsi 0 γ v) m xStar ≤
        estLambda α m * Φ₀ xStar + (1 - estLambda α m) * F xStar := by
    intro m hm
    induction m with
    | zero =>
      rw [estPhi_zero, estLambda_zero]
      ring_nf
      exact le_rfl
    | succ m ih =>
      have hm_lt : m < k := Nat.lt_of_succ_le hm
      have hαm := hα_icc m hm_lt
      have hlow := compositeObjective_ge_of_model_le hf.hasFDerivAt hf_strong hg hτ (hL_pos m)
        ((acceptsStep_iff).1 (acceptsStep_sfgm hf hL₀ hηu hηd m)) xStar
      have hψm : memoryPsi 0 γ v m xStar = 0 := by rw [mem_zero_psi]; rfl
      have hψm1 : memoryPsi 0 γ v (m + 1) xStar = 0 := by rw [mem_zero_psi]; rfl
      have h1_sub_α : 0 ≤ 1 - α m := sub_nonneg.2 hαm.2
      have hih := mul_le_mul_of_nonneg_left (ih hm_lt.le) h1_sub_α
      have hmul_low := mul_le_mul_of_nonneg_left hlow hαm.1
      rw [estPhi_succ, estLambda_succ, hψm, hψm1]
      linarith
  have hcanon_k := hcanon k xStar
  have hphi_le_canon : ϕStar k ≤ canonicalPhi ϕStar γ v 0 k xStar := by
    rw [canonicalPhi_def, mem_zero_psi]
    have hnn : 0 ≤ γ k / 2 * ‖xStar - v k‖ ^ 2 := mul_nonneg (div_nonneg (hγ_nn k) (by norm_num))
      (sq_nonneg _)
    simp only [Pi.zero_apply, sub_zero, le_add_iff_nonneg_right]
    exact hnn
  have hcomb : F (sfgmX cfg k) ≤ estLambda α k * Φ₀ xStar + (1 - estLambda α k) * F xStar :=
    (hinv_le k le_rfl).trans (hphi_le_canon.trans (hcanon_k ▸ hEst k le_rfl))
  have hΦ₀_eq : Φ₀ xStar = F cfg.x₀ + cfg.γ₀ / 2 * ‖cfg.x₀ - xStar‖ ^ 2 := by
    simp only [Φ₀, norm_sub_rev]
  rw [hΦ₀_eq] at hcomb
  linarith

/-- Unconditional zero-memory Theorem 3 dichotomy (without assuming `μ_fHat ≤ sfgmAcceptedLip`
or `etaD = 1`): for any `etaD > 0` and any `k : ℕ`, either some earlier iterate `sfgmX cfg j`
(`j ≤ k`) is already an exact global minimizer of `F`, or the zero-memory estimating-sequence
suboptimality bound holds at `k`. -/
theorem sfgm_exists_isMinOn_or_sub_le_zero_memory {n : ℕ} {cfg : AlgorithmConfig n} {L_fHat : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_fHat cfg.fHat cfg.gradFHat)
    (hf_strong : StrongConvexOn Set.univ cfg.muFHat cfg.fHat) (hμ : 0 ≤ cfg.muFHat)
    (hg : ConvexOn ℝ Set.univ cfg.gHat) (hτ : 0 ≤ cfg.τ)
    (hL₀ : 0 < cfg.L₀) (hγ₀ : 0 ≤ cfg.γ₀) (hpos : 0 < cfg.γ₀ ∨ 0 < cfg.muFHat)
    (hηu : 1 < cfg.etaU) (hηd : 0 < cfg.etaD)
    (hβ : cfg.β = 0) (k : ℕ) (xStar : EuclideanSpace ℝ (Fin n)) :
    (∃ j ≤ k, IsMinOn (compositeObjective cfg.fHat cfg.gHat cfg.τ) Set.univ (sfgmX cfg j)) ∨
      compositeObjective cfg.fHat cfg.gHat cfg.τ (sfgmX cfg k) -
          compositeObjective cfg.fHat cfg.gHat cfg.τ xStar ≤
        estLambda (sfgmAlpha cfg) k *
          (compositeObjective cfg.fHat cfg.gHat cfg.τ cfg.x₀ -
            compositeObjective cfg.fHat cfg.gHat cfg.τ xStar +
            cfg.γ₀ / 2 * ‖cfg.x₀ - xStar‖ ^ 2) := by
  classical
  by_cases hμL : ∀ j < k, cfg.muFHat ≤ sfgmAcceptedLip cfg j
  · exact Or.inr (sfgm_sub_le_zero_memory hf hf_strong hμ hg hτ hL₀ hγ₀ hpos hηu hηd hβ k
      hμL xStar)
  · push Not at hμL
    obtain ⟨j, hj_lt, hj_lt_Lip⟩ := hμL
    rcases muFHat_le_sfgmAcceptedLip_or_isMinOn hf hf_strong hμ hg hτ hL₀ hηu hηd j with
      hge | ⟨-, hmin⟩
    · exact absurd hj_lt_Lip (not_lt.2 hge)
    · exact Or.inl ⟨j + 1, hj_lt, hmin⟩

/-- Unconditional zero-memory Theorem 3 under monotone backtracking (`cfg.etaD = 1`) and
`cfg.muFHat ≤ cfg.L₀`. -/
theorem sfgm_sub_le_zero_memory_of_etaD_one {n : ℕ} {cfg : AlgorithmConfig n} {L_fHat : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_fHat cfg.fHat cfg.gradFHat)
    (hf_strong : StrongConvexOn Set.univ cfg.muFHat cfg.fHat) (hμ : 0 ≤ cfg.muFHat)
    (hg : ConvexOn ℝ Set.univ cfg.gHat) (hτ : 0 ≤ cfg.τ)
    (hL₀ : 0 < cfg.L₀) (hγ₀ : 0 ≤ cfg.γ₀) (hpos : 0 < cfg.γ₀ ∨ 0 < cfg.muFHat)
    (hηu : 1 < cfg.etaU) (hηd : cfg.etaD = 1) (hμL₀ : cfg.muFHat ≤ cfg.L₀)
    (hβ : cfg.β = 0) (k : ℕ) (xStar : EuclideanSpace ℝ (Fin n)) :
    compositeObjective cfg.fHat cfg.gHat cfg.τ (sfgmX cfg k) -
        compositeObjective cfg.fHat cfg.gHat cfg.τ xStar ≤
      estLambda (sfgmAlpha cfg) k *
        (compositeObjective cfg.fHat cfg.gHat cfg.τ cfg.x₀ -
          compositeObjective cfg.fHat cfg.gHat cfg.τ xStar +
          cfg.γ₀ / 2 * ‖cfg.x₀ - xStar‖ ^ 2) :=
  sfgm_sub_le_zero_memory hf hf_strong hμ hg hτ hL₀ hγ₀ hpos hηu (hηd ▸ zero_lt_one) hβ k
    (fun j _ ↦ muFHat_le_sfgmAcceptedLip_of_etaD_one hL₀ hηu hηd hμL₀ j) xStar

/-! ### 3. Repaired Theorem 4 accelerated convergence rates -/

/-- Uniform backtracking Lipschitz bound `sfgmMaxLip cfg L_fHat = max (etaD * L₀) (etaU * L_fHat)`.
-/
def sfgmMaxLip {n : ℕ} (cfg : AlgorithmConfig n) (L_fHat : ℝ) : ℝ :=
  max (cfg.etaD * cfg.L₀) (cfg.etaU * L_fHat)

/-- Definitional formula for `sfgmMaxLip`. -/
theorem sfgmMaxLip_def {n : ℕ} (cfg : AlgorithmConfig n) (L_fHat : ℝ) :
    sfgmMaxLip cfg L_fHat = max (cfg.etaD * cfg.L₀) (cfg.etaU * L_fHat) := rfl

private theorem sfgmMaxLip_pos {n : ℕ} {cfg : AlgorithmConfig n} {L_fHat : ℝ}
    (hL₀ : 0 < cfg.L₀) (hηd : 0 < cfg.etaD) :
    0 < sfgmMaxLip cfg L_fHat :=
  lt_of_lt_of_le (mul_pos hηd hL₀) (by rw [sfgmMaxLip_def]; exact le_max_left _ _)

private theorem sfgm_schedule_bounds {n : ℕ} {cfg : AlgorithmConfig n} {L_fHat : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_fHat cfg.fHat cfg.gradFHat)
    (hL₀ : 0 < cfg.L₀) (hηu : 1 < cfg.etaU) (hηd : 0 < cfg.etaD) (hηd_le : cfg.etaD ≤ 1)
    (hβ : cfg.β = 0) (hμL : ∀ j, cfg.muFHat ≤ sfgmAcceptedLip cfg j) :
    (∀ j, 0 < sfgmAcceptedLip cfg j ∧ sfgmAcceptedLip cfg j ≤ sfgmMaxLip cfg L_fHat) ∧
      (∀ j, cfg.muFHat ≤
          sigmaCurv cfg.muFHat cfg.β (scheduleGamma cfg.muFHat cfg.γ₀ (sfgmAcceptedLip cfg) cfg.β)
            j ∧
        sigmaCurv cfg.muFHat cfg.β (scheduleGamma cfg.muFHat cfg.γ₀ (sfgmAcceptedLip cfg) cfg.β)
          j ≤ sfgmAcceptedLip cfg j) := by
  refine ⟨fun j ↦ ⟨sfgmAcceptedLip_pos hL₀ hηu hηd j,
    (sfgmAcceptedLip_le_max hf hL₀ hηu hηd hηd_le j).trans_eq (sfgmMaxLip_def cfg L_fHat).symm⟩,
    fun j ↦ ?_⟩
  rw [hβ, mem_zero_sigma]
  exact ⟨le_rfl, hμL j⟩

private theorem estLambda_eq_on_prefix {μ_fHat γ₀ : ℝ} {L₁ L₂ : ℕ → ℝ} {β : ℕ → ℕ → ℝ}
    (hβ : β = 0) {k : ℕ} (hEq : ∀ j < k, L₁ j = L₂ j) :
    estLambda (scheduleAlpha μ_fHat γ₀ L₁ β) k = estLambda (scheduleAlpha μ_fHat γ₀ L₂ β) k := by
  subst hβ
  have hγ_eq : ∀ j ≤ k, scheduleGamma μ_fHat γ₀ L₁ 0 j = scheduleGamma μ_fHat γ₀ L₂ 0 j := by
    intro j hj
    induction j with
    | zero => rw [scheduleGamma_zero, scheduleGamma_zero]
    | succ j ih =>
      have hj_lt : j < k := Nat.lt_of_succ_le hj
      rw [scheduleGamma_succ, scheduleGamma_succ, mem_zero_sigma, mem_zero_sigma,
        hEq j hj_lt, ih hj_lt.le]
  rw [estLambda_eq_prod, estLambda_eq_prod]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj_lt : j < k := Finset.mem_range.mp hj
  rw [scheduleAlpha_def, scheduleAlpha_def, mem_zero_sigma, mem_zero_sigma,
    hEq j hj_lt, hγ_eq j hj_lt.le]

private theorem sfgm_sub_le_prestep_mul_estLambda {n : ℕ} {cfg : AlgorithmConfig n} {L_fHat : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_fHat cfg.fHat cfg.gradFHat)
    (hf_strong : StrongConvexOn Set.univ cfg.muFHat cfg.fHat) (hμ : 0 ≤ cfg.muFHat)
    (hg : ConvexOn ℝ Set.univ cfg.gHat) (hτ : 0 ≤ cfg.τ)
    (hL₀ : 0 < cfg.L₀) (hγ₀ : 0 ≤ cfg.γ₀) (hpos : 0 < cfg.γ₀ ∨ 0 < cfg.muFHat)
    (hηu : 1 < cfg.etaU) (hηd : 0 < cfg.etaD) (hβ : cfg.β = 0)
    {L_init : ℝ} {xInit xStar : EuclideanSpace ℝ (Fin n)}
    (hx₀ : cfg.x₀ = compositeGradMap cfg.gradFHat cfg.gHat cfg.τ L_init xInit)
    (hLinit : 0 < L_init) (hLL : L_fHat ≤ L_init)
    (hmin : IsMinOn (compositeObjective cfg.fHat cfg.gHat cfg.τ) Set.univ xStar)
    {k : ℕ} (hμL : ∀ j < k, cfg.muFHat ≤ sfgmAcceptedLip cfg j) :
    compositeObjective cfg.fHat cfg.gHat cfg.τ (sfgmX cfg k) -
        compositeObjective cfg.fHat cfg.gHat cfg.τ xStar ≤
      estLambda (sfgmAlpha cfg) k * ((L_init + cfg.γ₀) / 2 * ‖xInit - xStar‖ ^ 2) := by
  have hmain := sfgm_sub_le_zero_memory hf hf_strong hμ hg hτ hL₀ hγ₀ hpos hηu hηd hβ k
    hμL xStar
  have he := (compositeGradMap_initial_energy_le hf.hasFDerivAt hf_strong hμ hg hτ hLinit hγ₀
    (acceptsStep_of_hasLipschitzGrad hf hLL xInit) hmin).2
  rw [← hx₀] at he
  have hlam_nn : 0 ≤ estLambda (sfgmAlpha cfg) k := by
    refine estLambda_nonneg fun j hj ↦ ?_
    rw [sfgmAlpha_eq_stepAlpha, hβ, mem_zero_sigma]
    have hγ_nn : 0 ≤ sfgmGamma cfg j := by
      rw [sfgmGamma_eq_scheduleGamma]
      exact scheduleGamma_nonneg hγ₀ (fun m ↦ sfgmAcceptedLip_pos hL₀ hηu hηd m) j
    exact stepAlpha_le_one (sfgmAcceptedLip_pos hL₀ hηu hηd j) hγ_nn (hμL j hj)
  exact hmain.trans (mul_le_mul_of_nonneg_left he hlam_nn)

private theorem sfgm_sub_le_smooth_mul_estLambda {n : ℕ} {cfg : AlgorithmConfig n} {L_fHat : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_fHat cfg.fHat cfg.gradFHat)
    (hf_strong : StrongConvexOn Set.univ cfg.muFHat cfg.fHat) (hμ : 0 ≤ cfg.muFHat)
    (hg : ConvexOn ℝ Set.univ cfg.gHat) (hτ : 0 ≤ cfg.τ)
    (hL₀ : 0 < cfg.L₀) (hγ₀ : 0 ≤ cfg.γ₀) (hpos : 0 < cfg.γ₀ ∨ 0 < cfg.muFHat)
    (hηu : 1 < cfg.etaU) (hηd : 0 < cfg.etaD) (hβ : cfg.β = 0)
    {L_init : ℝ} {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF_smooth : TauCeti.HasLipschitzGrad L_init (compositeObjective cfg.fHat cfg.gHat cfg.τ) gradF)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (compositeObjective cfg.fHat cfg.gHat cfg.τ) Set.univ xStar)
    {k : ℕ} (hμL : ∀ j < k, cfg.muFHat ≤ sfgmAcceptedLip cfg j) :
    compositeObjective cfg.fHat cfg.gHat cfg.τ (sfgmX cfg k) -
        compositeObjective cfg.fHat cfg.gHat cfg.τ xStar ≤
      estLambda (sfgmAlpha cfg) k * ((L_init + cfg.γ₀) / 2 * ‖cfg.x₀ - xStar‖ ^ 2) := by
  have hmain := sfgm_sub_le_zero_memory hf hf_strong hμ hg hτ hL₀ hγ₀ hpos hηu hηd hβ k
    hμL xStar
  have he := smooth_initial_energy_le hF_smooth hmin cfg.x₀ (γ₀ := cfg.γ₀)
  have hlam_nn : 0 ≤ estLambda (sfgmAlpha cfg) k := by
    refine estLambda_nonneg fun j hj ↦ ?_
    rw [sfgmAlpha_eq_stepAlpha, hβ, mem_zero_sigma]
    have hγ_nn : 0 ≤ sfgmGamma cfg j := by
      rw [sfgmGamma_eq_scheduleGamma]
      exact scheduleGamma_nonneg hγ₀ (fun m ↦ sfgmAcceptedLip_pos hL₀ hηu hηd m) j
    exact stepAlpha_le_one (sfgmAcceptedLip_pos hL₀ hηu hηd j) hγ_nn (hμL j hj)
  exact hmain.trans (mul_le_mul_of_nonneg_left he hlam_nn)

private theorem sfgm_dichotomy_prestep_of_bound {n : ℕ} {cfg : AlgorithmConfig n} {L_fHat : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_fHat cfg.fHat cfg.gradFHat)
    (hf_strong : StrongConvexOn Set.univ cfg.muFHat cfg.fHat) (hμ : 0 ≤ cfg.muFHat)
    (hg : ConvexOn ℝ Set.univ cfg.gHat) (hτ : 0 ≤ cfg.τ)
    (hL₀ : 0 < cfg.L₀) (hγ₀ : 0 ≤ cfg.γ₀) (hpos : 0 < cfg.γ₀ ∨ 0 < cfg.muFHat)
    (hηu : 1 < cfg.etaU) (hηd : 0 < cfg.etaD) (hηd_le : cfg.etaD ≤ 1)
    (hβ : cfg.β = 0) (hμMax : cfg.muFHat ≤ sfgmMaxLip cfg L_fHat)
    {L_init : ℝ} {xInit xStar : EuclideanSpace ℝ (Fin n)}
    (hx₀ : cfg.x₀ = compositeGradMap cfg.gradFHat cfg.gHat cfg.τ L_init xInit)
    (hLinit : 0 < L_init) (hLL : L_fHat ≤ L_init)
    (hmin : IsMinOn (compositeObjective cfg.fHat cfg.gHat cfg.τ) Set.univ xStar)
    {k : ℕ} {B : ℝ}
    (hB : ∀ Lseq : ℕ → ℝ,
      (∀ j, 0 < Lseq j ∧ Lseq j ≤ sfgmMaxLip cfg L_fHat) →
      (∀ j, cfg.muFHat ≤ Lseq j) →
      Lseq 0 = (if 0 < k then sfgmAcceptedLip cfg 0 else sfgmMaxLip cfg L_fHat) →
      estLambda (scheduleAlpha cfg.muFHat cfg.γ₀ Lseq cfg.β) k ≤ B) :
    (∃ j ≤ k, IsMinOn (compositeObjective cfg.fHat cfg.gHat cfg.τ) Set.univ (sfgmX cfg j)) ∨
      compositeObjective cfg.fHat cfg.gHat cfg.τ (sfgmX cfg k) -
          compositeObjective cfg.fHat cfg.gHat cfg.τ xStar ≤
        B * ((L_init + cfg.γ₀) / 2 * ‖xInit - xStar‖ ^ 2) := by
  classical
  by_cases hμL : ∀ j < k, cfg.muFHat ≤ sfgmAcceptedLip cfg j
  · right
    have hgap := sfgm_sub_le_prestep_mul_estLambda hf hf_strong hμ hg hτ hL₀ hγ₀ hpos hηu hηd hβ
      hx₀ hLinit hLL hmin hμL
    let Lrep : ℕ → ℝ := fun j ↦ if j < k then sfgmAcceptedLip cfg j else sfgmMaxLip cfg L_fHat
    have hLrep_bd : ∀ j, 0 < Lrep j ∧ Lrep j ≤ sfgmMaxLip cfg L_fHat := by
      intro j
      dsimp only [Lrep]
      split_ifs with hj
      · exact ⟨sfgmAcceptedLip_pos hL₀ hηu hηd j,
          (sfgmAcceptedLip_le_max hf hL₀ hηu hηd hηd_le j).trans_eq
            (sfgmMaxLip_def cfg L_fHat).symm⟩
      · exact ⟨sfgmMaxLip_pos hL₀ hηd, le_rfl⟩
    have hLrep_ge : ∀ j, cfg.muFHat ≤ Lrep j := by
      intro j
      dsimp only [Lrep]
      split_ifs with hj
      · exact hμL j hj
      · exact hμMax
    have hlam_eq : estLambda (sfgmAlpha cfg) k =
        estLambda (scheduleAlpha cfg.muFHat cfg.γ₀ Lrep cfg.β) k := by
      have hα_eq : ∀ j, sfgmAlpha cfg j =
          scheduleAlpha cfg.muFHat cfg.γ₀ (sfgmAcceptedLip cfg) cfg.β j :=
        fun j ↦ sfgmAlpha_eq_scheduleAlpha cfg j
      rw [estLambda_eq_prod, estLambda_eq_prod]
      have hprod1 : ∏ j ∈ Finset.range k, (1 - sfgmAlpha cfg j) =
          ∏ j ∈ Finset.range k,
            (1 - scheduleAlpha cfg.muFHat cfg.γ₀ (sfgmAcceptedLip cfg) cfg.β j) :=
        Finset.prod_congr rfl fun j _ ↦ by rw [hα_eq j]
      rw [hprod1, ← estLambda_eq_prod, ← estLambda_eq_prod]
      exact estLambda_eq_on_prefix hβ fun j hj ↦ by simp [Lrep, hj]
    have hB_le := hB Lrep hLrep_bd hLrep_ge rfl
    have he_nn : 0 ≤ (L_init + cfg.γ₀) / 2 * ‖xInit - xStar‖ ^ 2 := by positivity
    exact hgap.trans (by rw [hlam_eq]; exact mul_le_mul_of_nonneg_right hB_le he_nn)
  · push Not at hμL
    obtain ⟨j, hj_lt, hj_lt_Lip⟩ := hμL
    rcases muFHat_le_sfgmAcceptedLip_or_isMinOn hf hf_strong hμ hg hτ hL₀ hηu hηd j with
      hge | ⟨-, hminj⟩
    · exact absurd hj_lt_Lip (not_lt.2 hge)
    · exact Or.inl ⟨j + 1, hj_lt, hminj⟩

private theorem sfgmAlpha_eq_scheduleAlpha_fun {n : ℕ} (cfg : AlgorithmConfig n) :
    sfgmAlpha cfg = scheduleAlpha cfg.muFHat cfg.γ₀ (sfgmAcceptedLip cfg) cfg.β :=
  funext (sfgmAlpha_eq_scheduleAlpha cfg)

/-- Repaired Theorem 4 (second interval `γ₀ ∈ [2 μ_{\hat{f}}, 3 sfgmMaxLip + μ_{\hat{f}}]`,
composite pre-step initialization): assuming `∀ j, μ_{\hat{f}} ≤ sfgmAcceptedLip cfg j`, the
objective gap satisfies both the hyperbolic-sine and `O((k + 1)^{-2})` accelerated decay rates
with `L_max = sfgmMaxLip cfg L_fHat`. -/
theorem sfgm_rate_second_interval_prestep {n : ℕ} {cfg : AlgorithmConfig n} {L_fHat : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_fHat cfg.fHat cfg.gradFHat)
    (hf_strong : StrongConvexOn Set.univ cfg.muFHat cfg.fHat) (hμ : 0 < cfg.muFHat)
    (hg : ConvexOn ℝ Set.univ cfg.gHat) (hτ : 0 ≤ cfg.τ)
    (hL₀ : 0 < cfg.L₀)
    (hγ₀_mem : cfg.γ₀ ∈ Set.Icc (2 * cfg.muFHat) (3 * sfgmMaxLip cfg L_fHat + cfg.muFHat))
    (hηu : 1 < cfg.etaU) (hηd : 0 < cfg.etaD) (hηd_le : cfg.etaD ≤ 1) (hβ : cfg.β = 0)
    (hμL : ∀ j, cfg.muFHat ≤ sfgmAcceptedLip cfg j)
    {L_init : ℝ} {xInit xStar : EuclideanSpace ℝ (Fin n)}
    (hx₀ : cfg.x₀ = compositeGradMap cfg.gradFHat cfg.gHat cfg.τ L_init xInit)
    (hLinit : 0 < L_init) (hLL : L_fHat ≤ L_init)
    (hmin : IsMinOn (compositeObjective cfg.fHat cfg.gHat cfg.τ) Set.univ xStar) (k : ℕ) :
    compositeObjective cfg.fHat cfg.gHat cfg.τ (sfgmX cfg k) -
          compositeObjective cfg.fHat cfg.gHat cfg.τ xStar ≤
        2 * cfg.muFHat * (L_init + cfg.γ₀) * ‖xInit - xStar‖ ^ 2 /
          ((cfg.γ₀ - cfg.muFHat) *
            (Real.exp ((k + 1 : ℝ) / 2 * Real.sqrt (cfg.muFHat / sfgmMaxLip cfg L_fHat)) -
              Real.exp (-((k + 1 : ℝ) / 2 * Real.sqrt (cfg.muFHat / sfgmMaxLip cfg L_fHat)))) ^
              2) ∧
      compositeObjective cfg.fHat cfg.gHat cfg.τ (sfgmX cfg k) -
          compositeObjective cfg.fHat cfg.gHat cfg.τ xStar ≤
        2 * sfgmMaxLip cfg L_fHat * (L_init + cfg.γ₀) * ‖xInit - xStar‖ ^ 2 /
          ((cfg.γ₀ - cfg.muFHat) * (k + 1 : ℝ) ^ 2) := by
  have hγ₀_nn : 0 ≤ cfg.γ₀ := by linarith [hγ₀_mem.1]
  have hgap := sfgm_sub_le_prestep_mul_estLambda (k := k) hf hf_strong hμ.le hg hτ hL₀ hγ₀_nn
    (Or.inr hμ) hηu hηd hβ hx₀ hLinit hLL hmin (fun j _ ↦ hμL j)
  obtain ⟨hL_bd, hσ_bd⟩ := sfgm_schedule_bounds hf hL₀ hηu hηd hηd_le hβ hμL
  have hsched := estLambda_scheduleAlpha_le_of_mem_second_interval hμ hγ₀_mem hL_bd
    (fun j m ↦ by simp [hβ]) (fun m ↦ (hσ_bd m).2) k
  rw [← sfgmAlpha_eq_scheduleAlpha_fun cfg] at hsched
  have he_nn : 0 ≤ (L_init + cfg.γ₀) / 2 * ‖xInit - xStar‖ ^ 2 := by positivity
  have h1 := hgap.trans (mul_le_mul_of_nonneg_right hsched.1 he_nn)
  have h2 := hgap.trans (mul_le_mul_of_nonneg_right hsched.2 he_nn)
  have hrew1 : 4 * cfg.muFHat /
        ((cfg.γ₀ - cfg.muFHat) *
          (Real.exp ((k + 1 : ℝ) / 2 * Real.sqrt (cfg.muFHat / sfgmMaxLip cfg L_fHat)) -
            Real.exp (-((k + 1 : ℝ) / 2 * Real.sqrt (cfg.muFHat / sfgmMaxLip cfg L_fHat)))) ^ 2) *
        ((L_init + cfg.γ₀) / 2 * ‖xInit - xStar‖ ^ 2) =
      2 * cfg.muFHat * (L_init + cfg.γ₀) * ‖xInit - xStar‖ ^ 2 /
        ((cfg.γ₀ - cfg.muFHat) *
          (Real.exp ((k + 1 : ℝ) / 2 * Real.sqrt (cfg.muFHat / sfgmMaxLip cfg L_fHat)) -
            Real.exp (-((k + 1 : ℝ) / 2 * Real.sqrt (cfg.muFHat / sfgmMaxLip cfg L_fHat)))) ^
            2) := by
    ring
  have hrew2 : 4 * sfgmMaxLip cfg L_fHat / ((cfg.γ₀ - cfg.muFHat) * (k + 1 : ℝ) ^ 2) *
        ((L_init + cfg.γ₀) / 2 * ‖xInit - xStar‖ ^ 2) =
      2 * sfgmMaxLip cfg L_fHat * (L_init + cfg.γ₀) * ‖xInit - xStar‖ ^ 2 /
        ((cfg.γ₀ - cfg.muFHat) * (k + 1 : ℝ) ^ 2) := by
    ring
  exact ⟨h1.trans_eq hrew1, h2.trans_eq hrew2⟩

/-- Unconditional Theorem 4 dichotomy for `γ₀ ∈ [2 μ_{\hat{f}}, 3 sfgmMaxLip + μ_{\hat{f}}]` and
composite pre-step initialization: without assuming `etaD = 1` or `μ_{\hat{f}} ≤ L_{j+1}`, at any
`k : ℕ` either some earlier iterate `sfgmX cfg j` (`j ≤ k`) globally minimizes `F` or both
accelerated bounds hold at `k`. -/
theorem sfgm_dichotomy_second_interval_prestep {n : ℕ} {cfg : AlgorithmConfig n} {L_fHat : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_fHat cfg.fHat cfg.gradFHat)
    (hf_strong : StrongConvexOn Set.univ cfg.muFHat cfg.fHat) (hμ : 0 < cfg.muFHat)
    (hg : ConvexOn ℝ Set.univ cfg.gHat) (hτ : 0 ≤ cfg.τ)
    (hL₀ : 0 < cfg.L₀)
    (hγ₀_mem : cfg.γ₀ ∈ Set.Icc (2 * cfg.muFHat) (3 * sfgmMaxLip cfg L_fHat + cfg.muFHat))
    (hηu : 1 < cfg.etaU) (hηd : 0 < cfg.etaD) (hηd_le : cfg.etaD ≤ 1) (hβ : cfg.β = 0)
    (hμMax : cfg.muFHat ≤ sfgmMaxLip cfg L_fHat)
    {L_init : ℝ} {xInit xStar : EuclideanSpace ℝ (Fin n)}
    (hx₀ : cfg.x₀ = compositeGradMap cfg.gradFHat cfg.gHat cfg.τ L_init xInit)
    (hLinit : 0 < L_init) (hLL : L_fHat ≤ L_init)
    (hmin : IsMinOn (compositeObjective cfg.fHat cfg.gHat cfg.τ) Set.univ xStar) (k : ℕ) :
    (∃ j ≤ k, IsMinOn (compositeObjective cfg.fHat cfg.gHat cfg.τ) Set.univ (sfgmX cfg j)) ∨
      (compositeObjective cfg.fHat cfg.gHat cfg.τ (sfgmX cfg k) -
          compositeObjective cfg.fHat cfg.gHat cfg.τ xStar ≤
        2 * cfg.muFHat * (L_init + cfg.γ₀) * ‖xInit - xStar‖ ^ 2 /
          ((cfg.γ₀ - cfg.muFHat) *
            (Real.exp ((k + 1 : ℝ) / 2 * Real.sqrt (cfg.muFHat / sfgmMaxLip cfg L_fHat)) -
              Real.exp (-((k + 1 : ℝ) / 2 * Real.sqrt (cfg.muFHat / sfgmMaxLip cfg L_fHat)))) ^
              2) ∧
      compositeObjective cfg.fHat cfg.gHat cfg.τ (sfgmX cfg k) -
          compositeObjective cfg.fHat cfg.gHat cfg.τ xStar ≤
        2 * sfgmMaxLip cfg L_fHat * (L_init + cfg.γ₀) * ‖xInit - xStar‖ ^ 2 /
          ((cfg.γ₀ - cfg.muFHat) * (k + 1 : ℝ) ^ 2)) := by
  have hγ₀_nn : 0 ≤ cfg.γ₀ := by linarith [hγ₀_mem.1]
  have hd := sfgm_dichotomy_prestep_of_bound hf hf_strong hμ.le hg hτ hL₀ hγ₀_nn (Or.inr hμ)
    hηu hηd hηd_le hβ hμMax hx₀ hLinit hLL hmin (k := k)
    (B := 4 * cfg.muFHat / ((cfg.γ₀ - cfg.muFHat) *
      (Real.exp ((k + 1 : ℝ) / 2 * Real.sqrt (cfg.muFHat / sfgmMaxLip cfg L_fHat)) -
        Real.exp (-((k + 1 : ℝ) / 2 * Real.sqrt (cfg.muFHat / sfgmMaxLip cfg L_fHat)))) ^ 2))
    (fun Lseq hLseq hμSeq _ ↦ by
      have hσ_le : ∀ m, sigmaCurv cfg.muFHat cfg.β
          (scheduleGamma cfg.muFHat cfg.γ₀ Lseq cfg.β) m ≤ Lseq m := fun m ↦ by
        rw [hβ, mem_zero_sigma]; exact hμSeq m
      exact (estLambda_scheduleAlpha_le_of_mem_second_interval hμ hγ₀_mem hLseq
        (fun _ _ ↦ by simp [hβ]) hσ_le k).1)
  rcases hd with hhit | hrate
  · exact Or.inl hhit
  · right
    have hσ_dummy : ∀ m, sigmaCurv cfg.muFHat cfg.β
        (scheduleGamma cfg.muFHat cfg.γ₀ (fun _ ↦ sfgmMaxLip cfg L_fHat) cfg.β) m ≤
        sfgmMaxLip cfg L_fHat := fun m ↦ by
      rw [hβ, mem_zero_sigma]; exact hμMax
    have hIoc : cfg.γ₀ ∈ Set.Ioc cfg.muFHat (3 * sfgmMaxLip cfg L_fHat + cfg.muFHat) :=
      ⟨by linarith [hγ₀_mem.1], hγ₀_mem.2⟩
    have hcomp := (estLambda_le_inv_sq_of_gt_mu (scheduleGamma_zero cfg.muFHat cfg.γ₀ _ cfg.β)
      (fun j ↦ scheduleAlpha_def cfg.muFHat cfg.γ₀ _ cfg.β j)
      (fun j ↦ scheduleGamma_succ_eq_stepGamma_scheduleAlpha cfg.muFHat cfg.γ₀ _ cfg.β j)
      hμ hIoc (fun _ ↦ ⟨sfgmMaxLip_pos hL₀ hηd, le_rfl⟩)
      (fun m ↦ ⟨by rw [hβ, mem_zero_sigma], hσ_dummy m⟩) k).1
    have he_nn : 0 ≤ (L_init + cfg.γ₀) / 2 * ‖xInit - xStar‖ ^ 2 := by positivity
    have hrew1 : 4 * cfg.muFHat / ((cfg.γ₀ - cfg.muFHat) *
          (Real.exp ((k + 1 : ℝ) / 2 * Real.sqrt (cfg.muFHat / sfgmMaxLip cfg L_fHat)) -
            Real.exp (-((k + 1 : ℝ) / 2 * Real.sqrt (cfg.muFHat / sfgmMaxLip cfg L_fHat)))) ^ 2) *
          ((L_init + cfg.γ₀) / 2 * ‖xInit - xStar‖ ^ 2) =
        2 * cfg.muFHat * (L_init + cfg.γ₀) * ‖xInit - xStar‖ ^ 2 /
          ((cfg.γ₀ - cfg.muFHat) *
            (Real.exp ((k + 1 : ℝ) / 2 * Real.sqrt (cfg.muFHat / sfgmMaxLip cfg L_fHat)) -
              Real.exp (-((k + 1 : ℝ) / 2 * Real.sqrt (cfg.muFHat / sfgmMaxLip cfg L_fHat)))) ^
              2) := by
      ring
    have hrew2 : 4 * sfgmMaxLip cfg L_fHat / ((cfg.γ₀ - cfg.muFHat) * (k + 1 : ℝ) ^ 2) *
          ((L_init + cfg.γ₀) / 2 * ‖xInit - xStar‖ ^ 2) =
        2 * sfgmMaxLip cfg L_fHat * (L_init + cfg.γ₀) * ‖xInit - xStar‖ ^ 2 /
          ((cfg.γ₀ - cfg.muFHat) * (k + 1 : ℝ) ^ 2) := by
      ring
    exact ⟨hrate.trans_eq hrew1,
      (hrate.trans (mul_le_mul_of_nonneg_right hcomp he_nn)).trans_eq hrew2⟩

/-- Repaired Theorem 4 (second interval `γ₀ ∈ [2 μ_{\hat{f}}, 3 sfgmMaxLip + μ_{\hat{f}}]`,
smooth composite objective `F`). -/
theorem sfgm_rate_second_interval_smooth {n : ℕ} {cfg : AlgorithmConfig n} {L_fHat : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_fHat cfg.fHat cfg.gradFHat)
    (hf_strong : StrongConvexOn Set.univ cfg.muFHat cfg.fHat) (hμ : 0 < cfg.muFHat)
    (hg : ConvexOn ℝ Set.univ cfg.gHat) (hτ : 0 ≤ cfg.τ)
    (hL₀ : 0 < cfg.L₀)
    (hγ₀_mem : cfg.γ₀ ∈ Set.Icc (2 * cfg.muFHat) (3 * sfgmMaxLip cfg L_fHat + cfg.muFHat))
    (hηu : 1 < cfg.etaU) (hηd : 0 < cfg.etaD) (hηd_le : cfg.etaD ≤ 1) (hβ : cfg.β = 0)
    (hμL : ∀ j, cfg.muFHat ≤ sfgmAcceptedLip cfg j)
    {L_init : ℝ} {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF_smooth : TauCeti.HasLipschitzGrad L_init (compositeObjective cfg.fHat cfg.gHat cfg.τ) gradF)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (compositeObjective cfg.fHat cfg.gHat cfg.τ) Set.univ xStar) (k : ℕ) :
    compositeObjective cfg.fHat cfg.gHat cfg.τ (sfgmX cfg k) -
          compositeObjective cfg.fHat cfg.gHat cfg.τ xStar ≤
        2 * cfg.muFHat * (L_init + cfg.γ₀) * ‖cfg.x₀ - xStar‖ ^ 2 /
          ((cfg.γ₀ - cfg.muFHat) *
            (Real.exp ((k + 1 : ℝ) / 2 * Real.sqrt (cfg.muFHat / sfgmMaxLip cfg L_fHat)) -
              Real.exp (-((k + 1 : ℝ) / 2 * Real.sqrt (cfg.muFHat / sfgmMaxLip cfg L_fHat)))) ^
              2) ∧
      compositeObjective cfg.fHat cfg.gHat cfg.τ (sfgmX cfg k) -
          compositeObjective cfg.fHat cfg.gHat cfg.τ xStar ≤
        2 * sfgmMaxLip cfg L_fHat * (L_init + cfg.γ₀) * ‖cfg.x₀ - xStar‖ ^ 2 /
          ((cfg.γ₀ - cfg.muFHat) * (k + 1 : ℝ) ^ 2) := by
  have hγ₀_nn : 0 ≤ cfg.γ₀ := by linarith [hγ₀_mem.1]
  have hgap := sfgm_sub_le_smooth_mul_estLambda (k := k) hf hf_strong hμ.le hg hτ hL₀ hγ₀_nn
    (Or.inr hμ) hηu hηd hβ hF_smooth hmin (fun j _ ↦ hμL j)
  obtain ⟨hL_bd, hσ_bd⟩ := sfgm_schedule_bounds hf hL₀ hηu hηd hηd_le hβ hμL
  have hsched := estLambda_scheduleAlpha_le_of_mem_second_interval hμ hγ₀_mem hL_bd
    (fun j m ↦ by simp [hβ]) (fun m ↦ (hσ_bd m).2) k
  rw [← sfgmAlpha_eq_scheduleAlpha_fun cfg] at hsched
  have hLinit_nn : 0 ≤ L_init := hF_smooth.nonneg
  have he_nn : 0 ≤ (L_init + cfg.γ₀) / 2 * ‖cfg.x₀ - xStar‖ ^ 2 := by positivity
  have h1 := hgap.trans (mul_le_mul_of_nonneg_right hsched.1 he_nn)
  have h2 := hgap.trans (mul_le_mul_of_nonneg_right hsched.2 he_nn)
  have hrew1 : 4 * cfg.muFHat /
        ((cfg.γ₀ - cfg.muFHat) *
          (Real.exp ((k + 1 : ℝ) / 2 * Real.sqrt (cfg.muFHat / sfgmMaxLip cfg L_fHat)) -
            Real.exp (-((k + 1 : ℝ) / 2 * Real.sqrt (cfg.muFHat / sfgmMaxLip cfg L_fHat)))) ^ 2) *
        ((L_init + cfg.γ₀) / 2 * ‖cfg.x₀ - xStar‖ ^ 2) =
      2 * cfg.muFHat * (L_init + cfg.γ₀) * ‖cfg.x₀ - xStar‖ ^ 2 /
        ((cfg.γ₀ - cfg.muFHat) *
          (Real.exp ((k + 1 : ℝ) / 2 * Real.sqrt (cfg.muFHat / sfgmMaxLip cfg L_fHat)) -
            Real.exp (-((k + 1 : ℝ) / 2 * Real.sqrt (cfg.muFHat / sfgmMaxLip cfg L_fHat)))) ^
            2) := by
    ring
  have hrew2 : 4 * sfgmMaxLip cfg L_fHat / ((cfg.γ₀ - cfg.muFHat) * (k + 1 : ℝ) ^ 2) *
        ((L_init + cfg.γ₀) / 2 * ‖cfg.x₀ - xStar‖ ^ 2) =
      2 * sfgmMaxLip cfg L_fHat * (L_init + cfg.γ₀) * ‖cfg.x₀ - xStar‖ ^ 2 /
        ((cfg.γ₀ - cfg.muFHat) * (k + 1 : ℝ) ^ 2) := by
    ring
  exact ⟨h1.trans_eq hrew1, h2.trans_eq hrew2⟩

/-- Repaired Theorem 4 (first interval `0 < γ₀ ≤ μ_{\hat{f}}`, composite pre-step initialization):
both geometric `(1 - √(γ₀ / L_max))^k` and `O((k + 1)^{-2})` decay bounds hold. -/
theorem sfgm_rate_pos_le_mu_prestep {n : ℕ} {cfg : AlgorithmConfig n} {L_fHat : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_fHat cfg.fHat cfg.gradFHat)
    (hf_strong : StrongConvexOn Set.univ cfg.muFHat cfg.fHat)
    (hg : ConvexOn ℝ Set.univ cfg.gHat) (hτ : 0 ≤ cfg.τ)
    (hL₀ : 0 < cfg.L₀) (hγ₀_pos : 0 < cfg.γ₀) (hγ₀_le : cfg.γ₀ ≤ cfg.muFHat)
    (hηu : 1 < cfg.etaU) (hηd : 0 < cfg.etaD) (hηd_le : cfg.etaD ≤ 1) (hβ : cfg.β = 0)
    (hμL : ∀ j, cfg.muFHat ≤ sfgmAcceptedLip cfg j)
    {L_init : ℝ} {xInit xStar : EuclideanSpace ℝ (Fin n)}
    (hx₀ : cfg.x₀ = compositeGradMap cfg.gradFHat cfg.gHat cfg.τ L_init xInit)
    (hLinit : 0 < L_init) (hLL : L_fHat ≤ L_init)
    (hmin : IsMinOn (compositeObjective cfg.fHat cfg.gHat cfg.τ) Set.univ xStar) (k : ℕ) :
    compositeObjective cfg.fHat cfg.gHat cfg.τ (sfgmX cfg k) -
          compositeObjective cfg.fHat cfg.gHat cfg.τ xStar ≤
        (1 - Real.sqrt (cfg.γ₀ / sfgmMaxLip cfg L_fHat)) ^ k *
          ((L_init + cfg.γ₀) / 2 * ‖xInit - xStar‖ ^ 2) ∧
      compositeObjective cfg.fHat cfg.gHat cfg.τ (sfgmX cfg k) -
          compositeObjective cfg.fHat cfg.gHat cfg.τ xStar ≤
        2 * sfgmMaxLip cfg L_fHat * (L_init + cfg.γ₀) * ‖xInit - xStar‖ ^ 2 /
          (cfg.γ₀ * (k + 1 : ℝ) ^ 2) := by
  have hμ_nn : 0 ≤ cfg.muFHat := hγ₀_pos.le.trans hγ₀_le
  have hgap := sfgm_sub_le_prestep_mul_estLambda (k := k) hf hf_strong hμ_nn hg hτ hL₀ hγ₀_pos.le
    (Or.inl hγ₀_pos) hηu hηd hβ hx₀ hLinit hLL hmin (fun j _ ↦ hμL j)
  obtain ⟨hL_bd, hσ_bd⟩ := sfgm_schedule_bounds hf hL₀ hηu hηd hηd_le hβ hμL
  have hsched := estLambda_scheduleAlpha_le_of_pos_le_mu hγ₀_pos hγ₀_le hL_bd
    (fun j m ↦ by simp [hβ]) (fun m ↦ (hσ_bd m).2) k
  rw [← sfgmAlpha_eq_scheduleAlpha_fun cfg] at hsched
  have he_nn : 0 ≤ (L_init + cfg.γ₀) / 2 * ‖xInit - xStar‖ ^ 2 := by positivity
  have h1 := hgap.trans (mul_le_mul_of_nonneg_right hsched.2.1 he_nn)
  have h2 := hgap.trans (mul_le_mul_of_nonneg_right hsched.2.2.2 he_nn)
  have hrew : 4 * sfgmMaxLip cfg L_fHat / (cfg.γ₀ * (k + 1 : ℝ) ^ 2) *
        ((L_init + cfg.γ₀) / 2 * ‖xInit - xStar‖ ^ 2) =
      2 * sfgmMaxLip cfg L_fHat * (L_init + cfg.γ₀) * ‖xInit - xStar‖ ^ 2 /
        (cfg.γ₀ * (k + 1 : ℝ) ^ 2) := by
    ring
  exact ⟨h1, h2.trans_eq hrew⟩

/-- Unconditional Theorem 4 dichotomy for `0 < γ₀ ≤ μ_{\hat{f}}` and composite pre-step
initialization. -/
theorem sfgm_dichotomy_pos_le_mu_prestep {n : ℕ} {cfg : AlgorithmConfig n} {L_fHat : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_fHat cfg.fHat cfg.gradFHat)
    (hf_strong : StrongConvexOn Set.univ cfg.muFHat cfg.fHat)
    (hg : ConvexOn ℝ Set.univ cfg.gHat) (hτ : 0 ≤ cfg.τ)
    (hL₀ : 0 < cfg.L₀) (hγ₀_pos : 0 < cfg.γ₀) (hγ₀_le : cfg.γ₀ ≤ cfg.muFHat)
    (hηu : 1 < cfg.etaU) (hηd : 0 < cfg.etaD) (hηd_le : cfg.etaD ≤ 1) (hβ : cfg.β = 0)
    (hμMax : cfg.muFHat ≤ sfgmMaxLip cfg L_fHat)
    {L_init : ℝ} {xInit xStar : EuclideanSpace ℝ (Fin n)}
    (hx₀ : cfg.x₀ = compositeGradMap cfg.gradFHat cfg.gHat cfg.τ L_init xInit)
    (hLinit : 0 < L_init) (hLL : L_fHat ≤ L_init)
    (hmin : IsMinOn (compositeObjective cfg.fHat cfg.gHat cfg.τ) Set.univ xStar) (k : ℕ) :
    (∃ j ≤ k, IsMinOn (compositeObjective cfg.fHat cfg.gHat cfg.τ) Set.univ (sfgmX cfg j)) ∨
      (compositeObjective cfg.fHat cfg.gHat cfg.τ (sfgmX cfg k) -
          compositeObjective cfg.fHat cfg.gHat cfg.τ xStar ≤
        (1 - Real.sqrt (cfg.γ₀ / sfgmMaxLip cfg L_fHat)) ^ k *
          ((L_init + cfg.γ₀) / 2 * ‖xInit - xStar‖ ^ 2) ∧
      compositeObjective cfg.fHat cfg.gHat cfg.τ (sfgmX cfg k) -
          compositeObjective cfg.fHat cfg.gHat cfg.τ xStar ≤
        2 * sfgmMaxLip cfg L_fHat * (L_init + cfg.γ₀) * ‖xInit - xStar‖ ^ 2 /
          (cfg.γ₀ * (k + 1 : ℝ) ^ 2)) := by
  have hμ_nn : 0 ≤ cfg.muFHat := hγ₀_pos.le.trans hγ₀_le
  have hd := sfgm_dichotomy_prestep_of_bound hf hf_strong hμ_nn hg hτ hL₀ hγ₀_pos.le
    (Or.inl hγ₀_pos) hηu hηd hηd_le hβ hμMax hx₀ hLinit hLL hmin (k := k)
    (B := (1 - Real.sqrt (cfg.γ₀ / sfgmMaxLip cfg L_fHat)) ^ k)
    (fun Lseq hLseq hμSeq _ ↦ by
      have hσ_le : ∀ m, sigmaCurv cfg.muFHat cfg.β
          (scheduleGamma cfg.muFHat cfg.γ₀ Lseq cfg.β) m ≤ Lseq m := fun m ↦ by
        rw [hβ, mem_zero_sigma]; exact hμSeq m
      exact (estLambda_scheduleAlpha_le_of_pos_le_mu hγ₀_pos hγ₀_le hLseq
        (fun _ _ ↦ by simp [hβ]) hσ_le k).2.1)
  have hd2 := sfgm_dichotomy_prestep_of_bound hf hf_strong hμ_nn hg hτ hL₀ hγ₀_pos.le
    (Or.inl hγ₀_pos) hηu hηd hηd_le hβ hμMax hx₀ hLinit hLL hmin (k := k)
    (B := 4 * sfgmMaxLip cfg L_fHat / (cfg.γ₀ * (k + 1 : ℝ) ^ 2))
    (fun Lseq hLseq hμSeq _ ↦ by
      have hσ_le : ∀ m, sigmaCurv cfg.muFHat cfg.β
          (scheduleGamma cfg.muFHat cfg.γ₀ Lseq cfg.β) m ≤ Lseq m := fun m ↦ by
        rw [hβ, mem_zero_sigma]; exact hμSeq m
      exact (estLambda_scheduleAlpha_le_of_pos_le_mu hγ₀_pos hγ₀_le hLseq
        (fun _ _ ↦ by simp [hβ]) hσ_le k).2.2.2)
  rcases hd with hhit | hrate1
  · exact Or.inl hhit
  · rcases hd2 with hhit | hrate2
    · exact Or.inl hhit
    · right
      have hrew : 4 * sfgmMaxLip cfg L_fHat / (cfg.γ₀ * (k + 1 : ℝ) ^ 2) *
            ((L_init + cfg.γ₀) / 2 * ‖xInit - xStar‖ ^ 2) =
          2 * sfgmMaxLip cfg L_fHat * (L_init + cfg.γ₀) * ‖xInit - xStar‖ ^ 2 /
            (cfg.γ₀ * (k + 1 : ℝ) ^ 2) := by
        ring
      exact ⟨hrate1, hrate2.trans_eq hrew⟩

/-- Repaired Theorem 4 (first interval `0 < γ₀ ≤ μ_{\hat{f}}`, smooth composite objective `F`). -/
theorem sfgm_rate_pos_le_mu_smooth {n : ℕ} {cfg : AlgorithmConfig n} {L_fHat : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_fHat cfg.fHat cfg.gradFHat)
    (hf_strong : StrongConvexOn Set.univ cfg.muFHat cfg.fHat)
    (hg : ConvexOn ℝ Set.univ cfg.gHat) (hτ : 0 ≤ cfg.τ)
    (hL₀ : 0 < cfg.L₀) (hγ₀_pos : 0 < cfg.γ₀) (hγ₀_le : cfg.γ₀ ≤ cfg.muFHat)
    (hηu : 1 < cfg.etaU) (hηd : 0 < cfg.etaD) (hηd_le : cfg.etaD ≤ 1) (hβ : cfg.β = 0)
    (hμL : ∀ j, cfg.muFHat ≤ sfgmAcceptedLip cfg j)
    {L_init : ℝ} {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF_smooth : TauCeti.HasLipschitzGrad L_init (compositeObjective cfg.fHat cfg.gHat cfg.τ) gradF)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (compositeObjective cfg.fHat cfg.gHat cfg.τ) Set.univ xStar) (k : ℕ) :
    compositeObjective cfg.fHat cfg.gHat cfg.τ (sfgmX cfg k) -
          compositeObjective cfg.fHat cfg.gHat cfg.τ xStar ≤
        (1 - Real.sqrt (cfg.γ₀ / sfgmMaxLip cfg L_fHat)) ^ k *
          ((L_init + cfg.γ₀) / 2 * ‖cfg.x₀ - xStar‖ ^ 2) ∧
      compositeObjective cfg.fHat cfg.gHat cfg.τ (sfgmX cfg k) -
          compositeObjective cfg.fHat cfg.gHat cfg.τ xStar ≤
        2 * sfgmMaxLip cfg L_fHat * (L_init + cfg.γ₀) * ‖cfg.x₀ - xStar‖ ^ 2 /
          (cfg.γ₀ * (k + 1 : ℝ) ^ 2) := by
  have hμ_nn : 0 ≤ cfg.muFHat := hγ₀_pos.le.trans hγ₀_le
  have hgap := sfgm_sub_le_smooth_mul_estLambda (k := k) hf hf_strong hμ_nn hg hτ hL₀ hγ₀_pos.le
    (Or.inl hγ₀_pos) hηu hηd hβ hF_smooth hmin (fun j _ ↦ hμL j)
  obtain ⟨hL_bd, hσ_bd⟩ := sfgm_schedule_bounds hf hL₀ hηu hηd hηd_le hβ hμL
  have hsched := estLambda_scheduleAlpha_le_of_pos_le_mu hγ₀_pos hγ₀_le hL_bd
    (fun j m ↦ by simp [hβ]) (fun m ↦ (hσ_bd m).2) k
  rw [← sfgmAlpha_eq_scheduleAlpha_fun cfg] at hsched
  have hLinit_nn : 0 ≤ L_init := hF_smooth.nonneg
  have he_nn : 0 ≤ (L_init + cfg.γ₀) / 2 * ‖cfg.x₀ - xStar‖ ^ 2 := by positivity
  have h1 := hgap.trans (mul_le_mul_of_nonneg_right hsched.2.1 he_nn)
  have h2 := hgap.trans (mul_le_mul_of_nonneg_right hsched.2.2.2 he_nn)
  have hrew : 4 * sfgmMaxLip cfg L_fHat / (cfg.γ₀ * (k + 1 : ℝ) ^ 2) *
        ((L_init + cfg.γ₀) / 2 * ‖cfg.x₀ - xStar‖ ^ 2) =
      2 * sfgmMaxLip cfg L_fHat * (L_init + cfg.γ₀) * ‖cfg.x₀ - xStar‖ ^ 2 /
        (cfg.γ₀ * (k + 1 : ℝ) ^ 2) := by
    ring
  exact ⟨h1, h2.trans_eq hrew⟩

/-- Repaired Theorem 4 (`γ₀ = 0`, `0 < μ_{\hat{f}}`, composite pre-step initialization): for all
`k ≥ 1`, both the geometric and `O(k^{-2})` decay bounds hold. -/
theorem sfgm_rate_gamma_zero_prestep {n : ℕ} {cfg : AlgorithmConfig n} {L_fHat : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_fHat cfg.fHat cfg.gradFHat)
    (hf_strong : StrongConvexOn Set.univ cfg.muFHat cfg.fHat) (hμ : 0 < cfg.muFHat)
    (hg : ConvexOn ℝ Set.univ cfg.gHat) (hτ : 0 ≤ cfg.τ)
    (hL₀ : 0 < cfg.L₀) (hγ₀ : cfg.γ₀ = 0)
    (hηu : 1 < cfg.etaU) (hηd : 0 < cfg.etaD) (hηd_le : cfg.etaD ≤ 1) (hβ : cfg.β = 0)
    (hμL : ∀ j, cfg.muFHat ≤ sfgmAcceptedLip cfg j)
    {L_init : ℝ} {xInit xStar : EuclideanSpace ℝ (Fin n)}
    (hx₀ : cfg.x₀ = compositeGradMap cfg.gradFHat cfg.gHat cfg.τ L_init xInit)
    (hLinit : 0 < L_init) (hLL : L_fHat ≤ L_init)
    (hmin : IsMinOn (compositeObjective cfg.fHat cfg.gHat cfg.τ) Set.univ xStar)
    {k : ℕ} (hk : 1 ≤ k) :
    compositeObjective cfg.fHat cfg.gHat cfg.τ (sfgmX cfg k) -
          compositeObjective cfg.fHat cfg.gHat cfg.τ xStar ≤
        (1 - cfg.muFHat / sfgmAcceptedLip cfg 0) *
          (1 - cfg.muFHat / Real.sqrt (sfgmAcceptedLip cfg 0 * sfgmMaxLip cfg L_fHat)) ^ (k - 1) *
          (L_init / 2 * ‖xInit - xStar‖ ^ 2) ∧
      compositeObjective cfg.fHat cfg.gHat cfg.τ (sfgmX cfg k) -
          compositeObjective cfg.fHat cfg.gHat cfg.τ xStar ≤
        2 * sfgmAcceptedLip cfg 0 * sfgmMaxLip cfg L_fHat * L_init * ‖xInit - xStar‖ ^ 2 /
          (cfg.muFHat ^ 2 * (k : ℝ) ^ 2) := by
  have hgap := sfgm_sub_le_prestep_mul_estLambda (k := k) hf hf_strong hμ.le hg hτ hL₀
    (by rw [hγ₀]) (Or.inr hμ) hηu hηd hβ hx₀ hLinit hLL hmin (fun j _ ↦ hμL j)
  obtain ⟨hL_bd, hσ_bd⟩ := sfgm_schedule_bounds hf hL₀ hηu hηd hηd_le hβ hμL
  have hsched := (estLambda_scheduleAlpha_le_of_gamma_zero (β := cfg.β) hμ hL_bd
    (fun _ _ ↦ by rw [hβ]; rfl)
    (fun m ↦ by
      have hm := (hσ_bd m).2
      rwa [hγ₀] at hm)).2.2 k hk
  have hα_zero : scheduleAlpha cfg.muFHat 0 (sfgmAcceptedLip cfg) cfg.β = sfgmAlpha cfg := by
    have hf1 := sfgmAlpha_eq_scheduleAlpha_fun cfg
    rw [hγ₀] at hf1
    exact hf1.symm
  rw [hα_zero] at hsched
  rw [hγ₀] at hgap
  have he_nn : 0 ≤ (L_init + 0) / 2 * ‖xInit - xStar‖ ^ 2 := by positivity
  have h1 := hgap.trans (mul_le_mul_of_nonneg_right hsched.1 he_nn)
  have h2 := hgap.trans (mul_le_mul_of_nonneg_right hsched.2 he_nn)
  have hrew1 : (1 - cfg.muFHat / sfgmAcceptedLip cfg 0) *
        (1 - cfg.muFHat / Real.sqrt (sfgmAcceptedLip cfg 0 * sfgmMaxLip cfg L_fHat)) ^ (k - 1) *
        ((L_init + 0) / 2 * ‖xInit - xStar‖ ^ 2) =
      (1 - cfg.muFHat / sfgmAcceptedLip cfg 0) *
        (1 - cfg.muFHat / Real.sqrt (sfgmAcceptedLip cfg 0 * sfgmMaxLip cfg L_fHat)) ^ (k - 1) *
        (L_init / 2 * ‖xInit - xStar‖ ^ 2) := by
    ring
  have hrew2 : 4 * sfgmAcceptedLip cfg 0 * sfgmMaxLip cfg L_fHat / (cfg.muFHat ^ 2 * (k : ℝ) ^ 2) *
        ((L_init + 0) / 2 * ‖xInit - xStar‖ ^ 2) =
      2 * sfgmAcceptedLip cfg 0 * sfgmMaxLip cfg L_fHat * L_init * ‖xInit - xStar‖ ^ 2 /
        (cfg.muFHat ^ 2 * (k : ℝ) ^ 2) := by
    ring
  exact ⟨h1.trans_eq hrew1, h2.trans_eq hrew2⟩

/-- Unconditional Theorem 4 dichotomy for `γ₀ = 0`, `0 < μ_{\hat{f}}`, and composite pre-step
initialization. -/
theorem sfgm_dichotomy_gamma_zero_prestep {n : ℕ} {cfg : AlgorithmConfig n} {L_fHat : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_fHat cfg.fHat cfg.gradFHat)
    (hf_strong : StrongConvexOn Set.univ cfg.muFHat cfg.fHat) (hμ : 0 < cfg.muFHat)
    (hg : ConvexOn ℝ Set.univ cfg.gHat) (hτ : 0 ≤ cfg.τ)
    (hL₀ : 0 < cfg.L₀) (hγ₀ : cfg.γ₀ = 0)
    (hηu : 1 < cfg.etaU) (hηd : 0 < cfg.etaD) (hηd_le : cfg.etaD ≤ 1) (hβ : cfg.β = 0)
    (hμMax : cfg.muFHat ≤ sfgmMaxLip cfg L_fHat)
    {L_init : ℝ} {xInit xStar : EuclideanSpace ℝ (Fin n)}
    (hx₀ : cfg.x₀ = compositeGradMap cfg.gradFHat cfg.gHat cfg.τ L_init xInit)
    (hLinit : 0 < L_init) (hLL : L_fHat ≤ L_init)
    (hmin : IsMinOn (compositeObjective cfg.fHat cfg.gHat cfg.τ) Set.univ xStar)
    {k : ℕ} (hk : 1 ≤ k) :
    (∃ j ≤ k, IsMinOn (compositeObjective cfg.fHat cfg.gHat cfg.τ) Set.univ (sfgmX cfg j)) ∨
      (compositeObjective cfg.fHat cfg.gHat cfg.τ (sfgmX cfg k) -
          compositeObjective cfg.fHat cfg.gHat cfg.τ xStar ≤
        (1 - cfg.muFHat / sfgmAcceptedLip cfg 0) *
          (1 - cfg.muFHat / Real.sqrt (sfgmAcceptedLip cfg 0 * sfgmMaxLip cfg L_fHat)) ^ (k - 1) *
          (L_init / 2 * ‖xInit - xStar‖ ^ 2) ∧
      compositeObjective cfg.fHat cfg.gHat cfg.τ (sfgmX cfg k) -
          compositeObjective cfg.fHat cfg.gHat cfg.τ xStar ≤
        2 * sfgmAcceptedLip cfg 0 * sfgmMaxLip cfg L_fHat * L_init * ‖xInit - xStar‖ ^ 2 /
          (cfg.muFHat ^ 2 * (k : ℝ) ^ 2)) := by
  have hk_pos : 0 < k := hk
  have hd := sfgm_dichotomy_prestep_of_bound hf hf_strong hμ.le hg hτ hL₀
    (by rw [hγ₀]) (Or.inr hμ) hηu hηd hηd_le hβ hμMax hx₀ hLinit hLL hmin (k := k)
    (B := (1 - cfg.muFHat / sfgmAcceptedLip cfg 0) *
      (1 - cfg.muFHat / Real.sqrt (sfgmAcceptedLip cfg 0 * sfgmMaxLip cfg L_fHat)) ^ (k - 1))
    (fun Lseq hLseq hμSeq hL0 ↦ by
      have hL0_eq : Lseq 0 = sfgmAcceptedLip cfg 0 := by
        simpa [hk_pos] using hL0
      have hσ_le : ∀ m, sigmaCurv cfg.muFHat cfg.β
          (scheduleGamma cfg.muFHat 0 Lseq cfg.β) m ≤ Lseq m := fun m ↦ by
        rw [hβ, mem_zero_sigma]; exact hμSeq m
      have hsc := (estLambda_scheduleAlpha_le_of_gamma_zero hμ hLseq (fun _ _ ↦ by simp [hβ])
        hσ_le).2.2 k hk
      rw [hγ₀]
      simpa [hL0_eq] using hsc.1)
  have hd2 := sfgm_dichotomy_prestep_of_bound hf hf_strong hμ.le hg hτ hL₀
    (by rw [hγ₀]) (Or.inr hμ) hηu hηd hηd_le hβ hμMax hx₀ hLinit hLL hmin (k := k)
    (B := 4 * sfgmAcceptedLip cfg 0 * sfgmMaxLip cfg L_fHat / (cfg.muFHat ^ 2 * (k : ℝ) ^ 2))
    (fun Lseq hLseq hμSeq hL0 ↦ by
      have hL0_eq : Lseq 0 = sfgmAcceptedLip cfg 0 := by
        simpa [hk_pos] using hL0
      have hσ_le : ∀ m, sigmaCurv cfg.muFHat cfg.β
          (scheduleGamma cfg.muFHat 0 Lseq cfg.β) m ≤ Lseq m := fun m ↦ by
        rw [hβ, mem_zero_sigma]; exact hμSeq m
      have hsc := (estLambda_scheduleAlpha_le_of_gamma_zero hμ hLseq (fun _ _ ↦ by simp [hβ])
        hσ_le).2.2 k hk
      rw [hγ₀]
      simpa [hL0_eq] using hsc.2)
  rcases hd with hhit | hrate1
  · exact Or.inl hhit
  · rcases hd2 with hhit | hrate2
    · exact Or.inl hhit
    · right
      rw [hγ₀] at hrate1 hrate2
      have hrew1 : (1 - cfg.muFHat / sfgmAcceptedLip cfg 0) *
            (1 - cfg.muFHat / Real.sqrt (sfgmAcceptedLip cfg 0 * sfgmMaxLip cfg L_fHat)) ^ (k - 1) *
            ((L_init + 0) / 2 * ‖xInit - xStar‖ ^ 2) =
          (1 - cfg.muFHat / sfgmAcceptedLip cfg 0) *
            (1 - cfg.muFHat / Real.sqrt (sfgmAcceptedLip cfg 0 * sfgmMaxLip cfg L_fHat)) ^ (k - 1) *
            (L_init / 2 * ‖xInit - xStar‖ ^ 2) := by
        ring
      have hrew2 : 4 * sfgmAcceptedLip cfg 0 * sfgmMaxLip cfg L_fHat /
            (cfg.muFHat ^ 2 * (k : ℝ) ^ 2) *
            ((L_init + 0) / 2 * ‖xInit - xStar‖ ^ 2) =
          2 * sfgmAcceptedLip cfg 0 * sfgmMaxLip cfg L_fHat * L_init * ‖xInit - xStar‖ ^ 2 /
            (cfg.muFHat ^ 2 * (k : ℝ) ^ 2) := by
        ring
      exact ⟨hrate1.trans_eq hrew1, hrate2.trans_eq hrew2⟩

/-- Repaired Theorem 4 (`γ₀ = 0`, `0 < μ_{\hat{f}}`, smooth composite objective `F`). -/
theorem sfgm_rate_gamma_zero_smooth {n : ℕ} {cfg : AlgorithmConfig n} {L_fHat : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_fHat cfg.fHat cfg.gradFHat)
    (hf_strong : StrongConvexOn Set.univ cfg.muFHat cfg.fHat) (hμ : 0 < cfg.muFHat)
    (hg : ConvexOn ℝ Set.univ cfg.gHat) (hτ : 0 ≤ cfg.τ)
    (hL₀ : 0 < cfg.L₀) (hγ₀ : cfg.γ₀ = 0)
    (hηu : 1 < cfg.etaU) (hηd : 0 < cfg.etaD) (hηd_le : cfg.etaD ≤ 1) (hβ : cfg.β = 0)
    (hμL : ∀ j, cfg.muFHat ≤ sfgmAcceptedLip cfg j)
    {L_init : ℝ} {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF_smooth : TauCeti.HasLipschitzGrad L_init (compositeObjective cfg.fHat cfg.gHat cfg.τ) gradF)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (compositeObjective cfg.fHat cfg.gHat cfg.τ) Set.univ xStar)
    {k : ℕ} (hk : 1 ≤ k) :
    compositeObjective cfg.fHat cfg.gHat cfg.τ (sfgmX cfg k) -
          compositeObjective cfg.fHat cfg.gHat cfg.τ xStar ≤
        (1 - cfg.muFHat / sfgmAcceptedLip cfg 0) *
          (1 - cfg.muFHat / Real.sqrt (sfgmAcceptedLip cfg 0 * sfgmMaxLip cfg L_fHat)) ^ (k - 1) *
          (L_init / 2 * ‖cfg.x₀ - xStar‖ ^ 2) ∧
      compositeObjective cfg.fHat cfg.gHat cfg.τ (sfgmX cfg k) -
          compositeObjective cfg.fHat cfg.gHat cfg.τ xStar ≤
        2 * sfgmAcceptedLip cfg 0 * sfgmMaxLip cfg L_fHat * L_init * ‖cfg.x₀ - xStar‖ ^ 2 /
          (cfg.muFHat ^ 2 * (k : ℝ) ^ 2) := by
  have hgap := sfgm_sub_le_smooth_mul_estLambda (k := k) hf hf_strong hμ.le hg hτ hL₀
    (by rw [hγ₀]) (Or.inr hμ) hηu hηd hβ hF_smooth hmin (fun j _ ↦ hμL j)
  obtain ⟨hL_bd, hσ_bd⟩ := sfgm_schedule_bounds hf hL₀ hηu hηd hηd_le hβ hμL
  have hsched := (estLambda_scheduleAlpha_le_of_gamma_zero (β := cfg.β) hμ hL_bd
    (fun _ _ ↦ by rw [hβ]; rfl)
    (fun m ↦ by
      have hm := (hσ_bd m).2
      rwa [hγ₀] at hm)).2.2 k hk
  have hα_zero : scheduleAlpha cfg.muFHat 0 (sfgmAcceptedLip cfg) cfg.β = sfgmAlpha cfg := by
    have hf1 := sfgmAlpha_eq_scheduleAlpha_fun cfg
    rw [hγ₀] at hf1
    exact hf1.symm
  rw [hα_zero] at hsched
  rw [hγ₀] at hgap
  have hLinit_nn : 0 ≤ L_init := hF_smooth.nonneg
  have he_nn : 0 ≤ (L_init + 0) / 2 * ‖cfg.x₀ - xStar‖ ^ 2 := by positivity
  have h1 := hgap.trans (mul_le_mul_of_nonneg_right hsched.1 he_nn)
  have h2 := hgap.trans (mul_le_mul_of_nonneg_right hsched.2 he_nn)
  have hrew1 : (1 - cfg.muFHat / sfgmAcceptedLip cfg 0) *
        (1 - cfg.muFHat / Real.sqrt (sfgmAcceptedLip cfg 0 * sfgmMaxLip cfg L_fHat)) ^ (k - 1) *
        ((L_init + 0) / 2 * ‖cfg.x₀ - xStar‖ ^ 2) =
      (1 - cfg.muFHat / sfgmAcceptedLip cfg 0) *
        (1 - cfg.muFHat / Real.sqrt (sfgmAcceptedLip cfg 0 * sfgmMaxLip cfg L_fHat)) ^ (k - 1) *
        (L_init / 2 * ‖cfg.x₀ - xStar‖ ^ 2) := by
    ring
  have hrew2 : 4 * sfgmAcceptedLip cfg 0 * sfgmMaxLip cfg L_fHat / (cfg.muFHat ^ 2 * (k : ℝ) ^ 2) *
        ((L_init + 0) / 2 * ‖cfg.x₀ - xStar‖ ^ 2) =
      2 * sfgmAcceptedLip cfg 0 * sfgmMaxLip cfg L_fHat * L_init * ‖cfg.x₀ - xStar‖ ^ 2 /
        (cfg.muFHat ^ 2 * (k : ℝ) ^ 2) := by
    ring
  exact ⟨h1.trans_eq hrew1, h2.trans_eq hrew2⟩

private theorem tendsto_const_div_nat_add_one_sq (C : ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ C / ((k : ℝ) + 1) ^ 2) Filter.atTop (nhds 0) := by
  have h0 : Filter.Tendsto (fun k : ℕ ↦ C / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h0' : Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hmul := h0.mul h0'
  rw [mul_zero] at hmul
  refine hmul.congr fun k ↦ ?_
  have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private theorem tendsto_estLambda_zero_of_strong {n : ℕ} {cfg : AlgorithmConfig n} {L_fHat : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_fHat cfg.fHat cfg.gradFHat)
    (hμ : 0 < cfg.muFHat) (hL₀ : 0 < cfg.L₀)
    (hγ₀_reg : cfg.γ₀ = 0 ∨ cfg.γ₀ ∈ Set.Ioc 0 cfg.muFHat ∨
      cfg.γ₀ ∈ Set.Icc (2 * cfg.muFHat) (3 * sfgmMaxLip cfg L_fHat + cfg.muFHat))
    (hηu : 1 < cfg.etaU) (hηd : 0 < cfg.etaD) (hηd_le : cfg.etaD ≤ 1) (hβ : cfg.β = 0)
    (hμL : ∀ j, cfg.muFHat ≤ sfgmAcceptedLip cfg j) :
    Filter.Tendsto (estLambda (sfgmAlpha cfg)) Filter.atTop (nhds 0) := by
  have hγ₀_nn : 0 ≤ cfg.γ₀ := by
    rcases hγ₀_reg with h0 | hmem | hmem
    · exact h0.ge
    · exact hmem.1.le
    · linarith [hmem.1]
  have hlam_nn : ∀ k, 0 ≤ estLambda (sfgmAlpha cfg) k := fun k ↦ by
    refine estLambda_nonneg fun j _ ↦ ?_
    rw [sfgmAlpha_eq_stepAlpha, hβ, mem_zero_sigma]
    have hγ_nn : 0 ≤ sfgmGamma cfg j := by
      rw [sfgmGamma_eq_scheduleGamma]
      exact scheduleGamma_nonneg hγ₀_nn (fun m ↦ sfgmAcceptedLip_pos hL₀ hηu hηd m) j
    exact stepAlpha_le_one (sfgmAcceptedLip_pos hL₀ hηu hηd j) hγ_nn (hμL j)
  obtain ⟨hL_bd, hσ_bd⟩ := sfgm_schedule_bounds hf hL₀ hηu hηd hηd_le hβ hμL
  rcases hγ₀_reg with h0 | h1 | h2
  · have hsc := (estLambda_scheduleAlpha_le_of_gamma_zero (β := cfg.β) hμ hL_bd
    (fun _ _ ↦ by rw [hβ]; rfl)
      (fun m ↦ by
        have hm := (hσ_bd m).2
        rwa [h0] at hm)).2.2
    have hα_zero : scheduleAlpha cfg.muFHat 0 (sfgmAcceptedLip cfg) cfg.β = sfgmAlpha cfg := by
      have hf1 := sfgmAlpha_eq_scheduleAlpha_fun cfg
      rw [h0] at hf1
      exact hf1.symm
    have hupper : ∀ k ≥ 1, estLambda (sfgmAlpha cfg) k ≤
        (4 * sfgmAcceptedLip cfg 0 * sfgmMaxLip cfg L_fHat / cfg.muFHat ^ 2) / (k : ℝ) ^ 2 := by
      intro k hk
      have hk1 := (hsc k hk).2
      rw [hα_zero] at hk1
      exact hk1.trans_eq (by ring)
    have hlim : Filter.Tendsto (fun k : ℕ ↦
        (4 * sfgmAcceptedLip cfg 0 * sfgmMaxLip cfg L_fHat / cfg.muFHat ^ 2) / (k : ℝ) ^ 2)
        Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (tendsto_const_div_nat_add_one_sq
        (4 * sfgmAcceptedLip cfg 0 * sfgmMaxLip cfg L_fHat / cfg.muFHat ^ 2)) ε hε
      refine ⟨N + 1, fun k hk ↦ ?_⟩
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      have hm := hN m (by omega)
      simpa [Nat.cast_add, Nat.cast_one] using hm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall hlam_nn) (Filter.eventually_atTop.2 ⟨1, hupper⟩)
  · have hupper : ∀ k, estLambda (sfgmAlpha cfg) k ≤
        (4 * sfgmMaxLip cfg L_fHat / cfg.γ₀) / ((k : ℝ) + 1) ^ 2 := by
      intro k
      have hk := (estLambda_scheduleAlpha_le_of_pos_le_mu h1.1 h1.2 hL_bd
        (fun _ _ ↦ by simp [hβ]) (fun m ↦ (hσ_bd m).2) k).2.2.2
      rw [← sfgmAlpha_eq_scheduleAlpha_fun cfg] at hk
      refine hk.trans_eq ?_
      have hγ_ne : cfg.γ₀ ≠ 0 := h1.1.ne'
      have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    exact squeeze_zero hlam_nn hupper
      (tendsto_const_div_nat_add_one_sq (4 * sfgmMaxLip cfg L_fHat / cfg.γ₀))
  · have hupper : ∀ k, estLambda (sfgmAlpha cfg) k ≤
        (4 * sfgmMaxLip cfg L_fHat / (cfg.γ₀ - cfg.muFHat)) / ((k : ℝ) + 1) ^ 2 := by
      intro k
      have hk := (estLambda_scheduleAlpha_le_of_mem_second_interval hμ h2 hL_bd
        (fun _ _ ↦ by simp [hβ]) (fun m ↦ (hσ_bd m).2) k).2
      rw [← sfgmAlpha_eq_scheduleAlpha_fun cfg] at hk
      refine hk.trans_eq ?_
      have hgm_ne : cfg.γ₀ - cfg.muFHat ≠ 0 := by linarith [h2.1]
      have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    exact squeeze_zero hlam_nn hupper
      (tendsto_const_div_nat_add_one_sq (4 * sfgmMaxLip cfg L_fHat / (cfg.γ₀ - cfg.muFHat)))

/-- Asymptotic convergence of zero-memory SFGM in both objective value and Euclidean iterate
distance to the unique minimizer `xStar`, valid across all three curvature initialization regimes
whenever `∀ j, μ_{\hat{f}} ≤ sfgmAcceptedLip cfg j`. -/
theorem tendsto_sfgm_zero_memory {n : ℕ} {cfg : AlgorithmConfig n} {L_fHat : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_fHat cfg.fHat cfg.gradFHat)
    (hf_strong : StrongConvexOn Set.univ cfg.muFHat cfg.fHat) (hμ : 0 < cfg.muFHat)
    (hg : ConvexOn ℝ Set.univ cfg.gHat) (hτ : 0 ≤ cfg.τ) (hL₀ : 0 < cfg.L₀)
    (hγ₀_reg : cfg.γ₀ = 0 ∨ cfg.γ₀ ∈ Set.Ioc 0 cfg.muFHat ∨
      cfg.γ₀ ∈ Set.Icc (2 * cfg.muFHat) (3 * sfgmMaxLip cfg L_fHat + cfg.muFHat))
    (hηu : 1 < cfg.etaU) (hηd : 0 < cfg.etaD) (hηd_le : cfg.etaD ≤ 1) (hβ : cfg.β = 0)
    (hμL : ∀ j, cfg.muFHat ≤ sfgmAcceptedLip cfg j)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (compositeObjective cfg.fHat cfg.gHat cfg.τ) Set.univ xStar) :
    Filter.Tendsto (fun k ↦ compositeObjective cfg.fHat cfg.gHat cfg.τ (sfgmX cfg k))
        Filter.atTop (nhds (compositeObjective cfg.fHat cfg.gHat cfg.τ xStar)) ∧
      Filter.Tendsto (sfgmX cfg) Filter.atTop (nhds xStar) := by
  have hγ₀_nn : 0 ≤ cfg.γ₀ := by
    rcases hγ₀_reg with h0 | hmem | hmem
    · exact h0.ge
    · exact hmem.1.le
    · linarith [hmem.1]
  have hlam0 := tendsto_estLambda_zero_of_strong hf hμ hL₀ hγ₀_reg hηu hηd hηd_le hβ hμL
  set C₀ := compositeObjective cfg.fHat cfg.gHat cfg.τ cfg.x₀ -
    compositeObjective cfg.fHat cfg.gHat cfg.τ xStar + cfg.γ₀ / 2 * ‖cfg.x₀ - xStar‖ ^ 2
  have hF_lim : Filter.Tendsto (fun k ↦ compositeObjective cfg.fHat cfg.gHat cfg.τ (sfgmX cfg k))
      Filter.atTop (nhds (compositeObjective cfg.fHat cfg.gHat cfg.τ xStar)) := by
    have hgap0 : Filter.Tendsto (fun k ↦
        compositeObjective cfg.fHat cfg.gHat cfg.τ (sfgmX cfg k) -
          compositeObjective cfg.fHat cfg.gHat cfg.τ xStar) Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun k ↦ sub_nonneg.2 (isMinOn_univ_iff.1 hmin _))
        (fun k ↦ sfgm_sub_le_zero_memory hf hf_strong hμ.le hg hτ hL₀ hγ₀_nn (Or.inr hμ) hηu hηd
          hβ k (fun j _ ↦ hμL j) xStar) ?_
      simpa using hlam0.mul_const C₀
    simpa using hgap0.add_const (compositeObjective cfg.fHat cfg.gHat cfg.τ xStar)
  refine ⟨hF_lim, ?_⟩
  have hdist0 : Filter.Tendsto (fun k ↦ dist (sfgmX cfg k) xStar) Filter.atTop (nhds 0) := by
    have hsq0 : Filter.Tendsto (fun k ↦ ‖sfgmX cfg k - xStar‖ ^ 2) Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun k ↦ sq_nonneg _)
        (fun k ↦ norm_sub_sq_le_of_strongConvexOn_compositeObjective hf_strong hμ hg hτ hmin _) ?_
      have hgap0 : Filter.Tendsto (fun k ↦
          compositeObjective cfg.fHat cfg.gHat cfg.τ (sfgmX cfg k) -
            compositeObjective cfg.fHat cfg.gHat cfg.τ xStar) Filter.atTop (nhds 0) := by
        simpa using hF_lim.sub_const (compositeObjective cfg.fHat cfg.gHat cfg.τ xStar)
      simpa using (tendsto_const_nhds (x := 2 / cfg.muFHat)).mul hgap0
    have hnorm0 : Filter.Tendsto (fun k ↦ ‖sfgmX cfg k - xStar‖) Filter.atTop (nhds 0) := by
      simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq0.sqrt
    simpa [dist_eq_norm] using hnorm0
  exact tendsto_iff_dist_tendsto_zero.2 hdist0

/-- Asymptotic convergence under monotone backtracking (`cfg.etaD = 1`) and `cfg.muFHat ≤ cfg.L₀`.
-/
theorem tendsto_sfgm_of_etaD_one {n : ℕ} {cfg : AlgorithmConfig n} {L_fHat : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_fHat cfg.fHat cfg.gradFHat)
    (hf_strong : StrongConvexOn Set.univ cfg.muFHat cfg.fHat) (hμ : 0 < cfg.muFHat)
    (hg : ConvexOn ℝ Set.univ cfg.gHat) (hτ : 0 ≤ cfg.τ)
    (hL₀ : 0 < cfg.L₀) (hμL₀ : cfg.muFHat ≤ cfg.L₀)
    (hγ₀_reg : cfg.γ₀ = 0 ∨ cfg.γ₀ ∈ Set.Ioc 0 cfg.muFHat ∨
      cfg.γ₀ ∈ Set.Icc (2 * cfg.muFHat) (3 * sfgmMaxLip cfg L_fHat + cfg.muFHat))
    (hηu : 1 < cfg.etaU) (hηd : cfg.etaD = 1) (hβ : cfg.β = 0)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (compositeObjective cfg.fHat cfg.gHat cfg.τ) Set.univ xStar) :
    Filter.Tendsto (fun k ↦ compositeObjective cfg.fHat cfg.gHat cfg.τ (sfgmX cfg k))
        Filter.atTop (nhds (compositeObjective cfg.fHat cfg.gHat cfg.τ xStar)) ∧
      Filter.Tendsto (sfgmX cfg) Filter.atTop (nhds xStar) :=
  tendsto_sfgm_zero_memory hf hf_strong hμ hg hτ hL₀ hγ₀_reg hηu (hηd ▸ zero_lt_one)
    hηd.le hβ (muFHat_le_sfgmAcceptedLip_of_etaD_one hL₀ hηu hηd hμL₀) hmin

/-! ### 4. End-to-end 2D nonsmooth Elastic-Net benchmark convergence (Section V.A) -/

/-- Concrete `AlgorithmConfig 2` for the 2D diagonal Elastic-Net benchmark with `τ₁ = τ₂ = 1 / 10`,
pre-stepped initialization from `xInit = (2, 2)`, `L_init = 2`, `L₀ = 2`, `muFHat = 1 / 10`,
`γ₀ = 3 / 10`, `etaU = 2`, parameter `etaD`, and zero memory (`β = 0`). -/
def benchmarkSfgmConfig (etaD : ℝ) : AlgorithmConfig 2 :=
  { fHat := elasticNetSmooth benchmarkA benchmarkB (1 / 10)
    gHat := l1Regularizer 2
    gradFHat := elasticNetGrad benchmarkA benchmarkB (1 / 10)
    τ := 1 / 10
    x₀ := compositeGradMap (elasticNetGrad benchmarkA benchmarkB (1 / 10)) (l1Regularizer 2)
      (1 / 10) 2 (WithLp.toLp 2 ![2, 2])
    L₀ := 2
    muFHat := 1 / 10
    γ₀ := 3 / 10
    etaU := 2
    etaD := etaD
    β := 0 }

/-- Smooth component `fHat` of `benchmarkSfgmConfig`. -/
@[simp] theorem benchmarkSfgmConfig_fHat (etaD : ℝ) :
    (benchmarkSfgmConfig etaD).fHat = elasticNetSmooth benchmarkA benchmarkB (1 / 10) := rfl

/-- Nonsmooth component `gHat` of `benchmarkSfgmConfig`. -/
@[simp] theorem benchmarkSfgmConfig_gHat (etaD : ℝ) :
    (benchmarkSfgmConfig etaD).gHat = l1Regularizer 2 := rfl

/-- Gradient field `gradFHat` of `benchmarkSfgmConfig`. -/
@[simp] theorem benchmarkSfgmConfig_gradFHat (etaD : ℝ) :
    (benchmarkSfgmConfig etaD).gradFHat = elasticNetGrad benchmarkA benchmarkB (1 / 10) := rfl

/-- Regularization weight `τ` of `benchmarkSfgmConfig`. -/
@[simp] theorem benchmarkSfgmConfig_tau (etaD : ℝ) :
    (benchmarkSfgmConfig etaD).τ = 1 / 10 := rfl

/-- Initial Lipschitz estimate `L₀` of `benchmarkSfgmConfig`. -/
@[simp] theorem benchmarkSfgmConfig_L0 (etaD : ℝ) :
    (benchmarkSfgmConfig etaD).L₀ = 2 := rfl

/-- Strong convexity parameter `muFHat` of `benchmarkSfgmConfig`. -/
@[simp] theorem benchmarkSfgmConfig_muFHat (etaD : ℝ) :
    (benchmarkSfgmConfig etaD).muFHat = 1 / 10 := rfl

/-- Initial curvature parameter `γ₀` of `benchmarkSfgmConfig`. -/
@[simp] theorem benchmarkSfgmConfig_gamma0 (etaD : ℝ) :
    (benchmarkSfgmConfig etaD).γ₀ = 3 / 10 := rfl

/-- Line-search expansion factor `etaU` of `benchmarkSfgmConfig`. -/
@[simp] theorem benchmarkSfgmConfig_etaU (etaD : ℝ) :
    (benchmarkSfgmConfig etaD).etaU = 2 := rfl

/-- Line-search contraction factor `etaD` of `benchmarkSfgmConfig`. -/
@[simp] theorem benchmarkSfgmConfig_etaD (etaD : ℝ) :
    (benchmarkSfgmConfig etaD).etaD = etaD := rfl

/-- Memory weight table `β` of `benchmarkSfgmConfig`. -/
@[simp] theorem benchmarkSfgmConfig_beta (etaD : ℝ) :
    (benchmarkSfgmConfig etaD).β = 0 := rfl

/-- End-to-end intended-domain convergence theorem on the nonsmooth 2D Elastic-Net benchmark
problem: at the unique sparse minimizer `benchmarkOpt = (9 / 11, 0)` (an active $\ell_1$ kink
where the composite objective fails to be Fréchet differentiable), both monotone backtracking
(`etaD = 1`) and non-monotone backtracking (`etaD = 9 / 10`) satisfy the explicit hyperbolic-sine
accelerated rate with `sfgmMaxLip cfg (11 / 10) = 11 / 5` (up to exact finite-step hit when
`etaD = 9 / 10`), and monotone backtracking converges in iterates to `benchmarkOpt`. -/
theorem elasticNet_benchmark_sfgm_convergence :
    let F := elasticNetObjective benchmarkA benchmarkB (1 / 10) (1 / 10)
    let xInit : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
    let cfg := benchmarkSfgmConfig 1
    let cfg9 := benchmarkSfgmConfig (9 / 10)
    ¬ DifferentiableAt ℝ F benchmarkOpt ∧
      IsMinOn F Set.univ benchmarkOpt ∧
      sfgmMaxLip cfg (11 / 10) = 11 / 5 ∧
      sfgmMaxLip cfg9 (11 / 10) = 11 / 5 ∧
      (∀ k : ℕ,
        F (sfgmX cfg k) - F benchmarkOpt ≤
          2 * (1 / 10) * (2 + 3 / 10) * ‖xInit - benchmarkOpt‖ ^ 2 /
            ((3 / 10 - 1 / 10) *
              (Real.exp ((k + 1 : ℝ) / 2 * Real.sqrt ((1 / 10) / (11 / 5))) -
                Real.exp (-((k + 1 : ℝ) / 2 * Real.sqrt ((1 / 10) / (11 / 5))))) ^ 2)) ∧
      Filter.Tendsto (sfgmX cfg) Filter.atTop (nhds benchmarkOpt) ∧
      ∀ k : ℕ,
        (∃ j ≤ k, sfgmX cfg9 j = benchmarkOpt) ∨
          F (sfgmX cfg9 k) - F benchmarkOpt ≤
            2 * (1 / 10) * (2 + 3 / 10) * ‖xInit - benchmarkOpt‖ ^ 2 /
              ((3 / 10 - 1 / 10) *
                (Real.exp ((k + 1 : ℝ) / 2 * Real.sqrt ((1 / 10) / (11 / 5))) -
                  Real.exp (-((k + 1 : ℝ) / 2 * Real.sqrt ((1 / 10) / (11 / 5))))) ^ 2) := by
  dsimp only
  set F := elasticNetObjective benchmarkA benchmarkB (1 / 10) (1 / 10)
  set xInit : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
  set cfg := benchmarkSfgmConfig 1
  set cfg9 := benchmarkSfgmConfig (9 / 10)
  have hsmooth : TauCeti.HasLipschitzGrad (11 / 10) cfg.fHat cfg.gradFHat :=
    hasLipschitzGrad_benchmarkSmooth_spectral
  have hstrong : StrongConvexOn Set.univ cfg.muFHat cfg.fHat :=
    strongConvexOn_benchmarkSmooth
  have hg : ConvexOn ℝ Set.univ cfg.gHat := convexOn_l1Regularizer 2
  have hF_eq : compositeObjective cfg.fHat cfg.gHat cfg.τ = F := rfl
  have hmin : IsMinOn (compositeObjective cfg.fHat cfg.gHat cfg.τ) Set.univ benchmarkOpt :=
    isMinOn_benchmarkOpt
  have hmax1 : sfgmMaxLip cfg (11 / 10) = 11 / 5 := by
    rw [sfgmMaxLip_def]
    norm_num [cfg, benchmarkSfgmConfig]
  have hmax9 : sfgmMaxLip cfg9 (11 / 10) = 11 / 5 := by
    rw [sfgmMaxLip_def]
    norm_num [cfg9, benchmarkSfgmConfig]
  have hγ₀_mem1 :
      cfg.γ₀ ∈ Set.Icc (2 * cfg.muFHat) (3 * sfgmMaxLip cfg (11 / 10) + cfg.muFHat) := by
    rw [hmax1]
    norm_num [cfg, benchmarkSfgmConfig]
  have hγ₀_mem9 :
      cfg9.γ₀ ∈ Set.Icc (2 * cfg9.muFHat) (3 * sfgmMaxLip cfg9 (11 / 10) + cfg9.muFHat) := by
    rw [hmax9]
    norm_num [cfg9, benchmarkSfgmConfig]
  have hrate1 : ∀ k : ℕ,
      F (sfgmX cfg k) - F benchmarkOpt ≤
        2 * (1 / 10) * (2 + 3 / 10) * ‖xInit - benchmarkOpt‖ ^ 2 /
          ((3 / 10 - 1 / 10) *
            (Real.exp ((k + 1 : ℝ) / 2 * Real.sqrt ((1 / 10) / (11 / 5))) -
              Real.exp (-((k + 1 : ℝ) / 2 * Real.sqrt ((1 / 10) / (11 / 5))))) ^ 2) := by
    intro k
    have hr := (sfgm_rate_second_interval_prestep (L_fHat := 11 / 10) hsmooth hstrong
      (by norm_num [cfg, benchmarkSfgmConfig]) hg (by norm_num [cfg, benchmarkSfgmConfig])
      (by norm_num [cfg, benchmarkSfgmConfig]) hγ₀_mem1
      (by norm_num [cfg, benchmarkSfgmConfig]) zero_lt_one le_rfl rfl
      (muFHat_le_sfgmAcceptedLip_of_etaD_one (by norm_num [cfg, benchmarkSfgmConfig])
        (by norm_num [cfg, benchmarkSfgmConfig]) rfl (by norm_num [cfg, benchmarkSfgmConfig]))
      (L_init := 2) (xInit := xInit) rfl (by norm_num) (by norm_num) hmin k).1
    rw [hF_eq, hmax1] at hr
    simpa [cfg, benchmarkSfgmConfig] using hr
  have hlim1 : Filter.Tendsto (sfgmX cfg) Filter.atTop (nhds benchmarkOpt) :=
    (tendsto_sfgm_of_etaD_one (L_fHat := 11 / 10) hsmooth hstrong
      (by norm_num [cfg, benchmarkSfgmConfig]) hg (by norm_num [cfg, benchmarkSfgmConfig])
      (by norm_num [cfg, benchmarkSfgmConfig]) (by norm_num [cfg, benchmarkSfgmConfig])
      (Or.inr (Or.inr hγ₀_mem1)) (by norm_num [cfg, benchmarkSfgmConfig]) rfl rfl hmin).2
  have hF9_eq : compositeObjective cfg9.fHat cfg9.gHat cfg9.τ = F := rfl
  have hmin9 : IsMinOn (compositeObjective cfg9.fHat cfg9.gHat cfg9.τ) Set.univ benchmarkOpt :=
    isMinOn_benchmarkOpt
  have hrate9 : ∀ k : ℕ,
      (∃ j ≤ k, sfgmX cfg9 j = benchmarkOpt) ∨
        F (sfgmX cfg9 k) - F benchmarkOpt ≤
          2 * (1 / 10) * (2 + 3 / 10) * ‖xInit - benchmarkOpt‖ ^ 2 /
            ((3 / 10 - 1 / 10) *
              (Real.exp ((k + 1 : ℝ) / 2 * Real.sqrt ((1 / 10) / (11 / 5))) -
                Real.exp (-((k + 1 : ℝ) / 2 * Real.sqrt ((1 / 10) / (11 / 5))))) ^ 2) := by
    intro k
    have hd := sfgm_dichotomy_second_interval_prestep (cfg := cfg9) (L_fHat := 11 / 10)
      hsmooth hstrong (by norm_num [cfg9, benchmarkSfgmConfig]) hg
      (by norm_num [cfg9, benchmarkSfgmConfig]) (by norm_num [cfg9, benchmarkSfgmConfig]) hγ₀_mem9
      (by norm_num [cfg9, benchmarkSfgmConfig]) (by norm_num [cfg9, benchmarkSfgmConfig])
      (by norm_num [cfg9, benchmarkSfgmConfig]) rfl
      (by rw [hmax9]; norm_num [cfg9, benchmarkSfgmConfig])
      (L_init := 2) (xInit := xInit) rfl (by norm_num) (by norm_num) hmin9 k
    rcases hd with ⟨j, hj, hminj⟩ | hbd
    · rw [hF9_eq] at hminj
      exact Or.inl ⟨j, hj, eq_benchmarkOpt_of_isMinOn hminj⟩
    · right
      rw [hF9_eq, hmax9] at hbd
      simpa [cfg9, benchmarkSfgmConfig] using hbd.1
  exact ⟨not_differentiableAt_benchmarkObjective_opt, isMinOn_benchmarkOpt, hmax1, hmax9,
    hrate1, hlim1, hrate9⟩

end Papers.arxiv_2510_02965

end
