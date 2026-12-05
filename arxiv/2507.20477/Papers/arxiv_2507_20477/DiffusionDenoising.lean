module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maojun Zhang, Guangxu Zhu, Xiaoming Chen,
   Kaibin Huang, Zhaoyang Zhang, "Rethinking Multi-User Communication in Semantic Domain:
   Enhanced OMDMA by Shuffle-Based Orthogonalization and Diffusion Denoising", arXiv:2507.20477
   (v1), https://arxiv.org/abs/2507.20477. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20477.GaussianInterference

import PaperLib.Probability.Distributions.GaussianSum
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# DDIM Diffusion Denoising, MSE Optimality, and Step-Matching Alignment

This module formalizes the forward diffusion perturbation process, conditional transition
consistency, deterministic denoising diffusion implicit model (DDIM) reverse update and its
distributional alignment, mean-squared error (MSE) denoiser training objective and $L^2$
orthogonality optimality, SINR-based power normalization and initial-step matching, and the
iterative multi-step denoising algorithm of `arXiv:2507.20477v1` (`SGDJSCC_arxiv.tex`,
Section III-B.1–3 and Algorithm 1, lines 322–376), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2507.20477».ddimForwardState`,
  `Papers.«arxiv-2507.20477».hasLaw_ddimForwardState`,
  `Papers.«arxiv-2507.20477».ddim_transition_variance_eq`, and
  `Papers.«arxiv-2507.20477».hasLaw_ddim_transition`: forward diffusion state
  $\mathbf{x}_t = \sqrt{1 - \bar{\beta}_t} \mathbf{x}_0 + \sqrt{\bar{\beta}_t} \mathbf{n}$, its
  Gaussian law, transition variance conservation, and marginal consistency across steps $s \le t$.
- `Papers.«arxiv-2507.20477».ddimReverseStep`, `Papers.«arxiv-2507.20477».ddimAlgReverseStep`,
  `Papers.«arxiv-2507.20477».ddimAlgReverseStep_eq_ddimReverseStep`,
  `Papers.«arxiv-2507.20477».ddimReverseStep_exact`,
  `Papers.«arxiv-2507.20477».hasLaw_ddimReverseStep_noise_term`, and
  `Papers.«arxiv-2507.20477».hasLaw_ddimReverseStep`: deterministic DDIM reverse update, algebraic
  equivalence with the grouped algorithmic update, exact state recovery, and Gaussian alignment of
  the scaled residual noise term and reconstructed reverse state $\mathbf{x}_s$.
- `Papers.«arxiv-2507.20477».ddimDenoisingMse`,
  `Papers.«arxiv-2507.20477».ddimScheduleDenoisingMse`,
  `Papers.«arxiv-2507.20477».ddimDenoisingMse_pythagorean`, and
  `Papers.«arxiv-2507.20477».ddimDenoisingMse_ge_of_inner_eq_zero`: per-variance and
  schedule-averaged MSE denoising objectives with the $L^2$ Pythagorean decomposition and lower
  bound around an $L^2$-orthogonal predictor.
- `Papers.«arxiv-2507.20477».normalizedReceivedFeature`,
  `Papers.«arxiv-2507.20477».normalized_received_feature`,
  `Papers.«arxiv-2507.20477».normalized_recoveredFeature_eq_ddimForwardState`,
  `Papers.«arxiv-2507.20477».stepMatchingGap`,
  `Papers.«arxiv-2507.20477».stepMatchingGap_eq_zero_iff`,
  `Papers.«arxiv-2507.20477».exists_min_stepMatchingGap`,
  `Papers.«arxiv-2507.20477».ddimAlgReverseChain`,
  `Papers.«arxiv-2507.20477».ddimAlgReverseChain_exact`, and
  `Papers.«arxiv-2507.20477».recoveredFeature_ddimAlgReverseChain_exact`: power-normalized bridge
  from `recoveredFeature` to `ddimForwardState`, initial-timestep schedule matching, and
  multi-step trajectory tracking and clean-feature recovery.

## Source correspondence

- Section III-B.1 (`SGDJSCC_arxiv.tex`, `\label{eq: forward process}`, lines 324–332):
  `ddimForwardState`, `hasLaw_ddimForwardState`, `ddim_transition_variance_eq`,
  `hasLaw_ddim_transition`.
- Section III-B.2 (`SGDJSCC_arxiv.tex`, `\label{eq: reverse process}` and
  `\label{eq: training objective}`, lines 333–346): `ddimReverseStep`, `ddimReverseStep_exact`,
  `hasLaw_ddimReverseStep_noise_term`, `hasLaw_ddimReverseStep`, `ddimDenoisingMse`,
  `ddimDenoisingMse_nonneg`, `ddimDenoisingMse_zero_at_id`, `ddimDenoisingMse_pythagorean`,
  `ddimDenoisingMse_ge_of_inner_eq_zero`, `ddimScheduleDenoisingMse`,
  `ddimScheduleDenoisingMse_ge_of_forall`.
- Section III-B.3 and Algorithm 1 (`SGDJSCC_arxiv.tex`, `\label{eq: step matching}` and
  `\label{algo:sampling algorithm for diffusion}`, lines 347–376): `normalizedReceivedFeature`,
  `normalized_received_feature`, `normalized_recoveredFeature_eq_ddimForwardState`,
  `stepMatchingGap`, `stepMatchingGap_eq_zero_iff`, `exists_min_stepMatchingGap`,
  `ddimAlgReverseStep`, `ddimAlgReverseStep_eq_ddimReverseStep`, `ddimAlgReverseChain`,
  `ddimAlgReverseChain_eq_ddimForwardState`, `ddimAlgReverseChain_exact`,
  `recoveredFeature_ddimAlgReverseChain_exact`.
-/

public section

namespace Papers.arxiv_2507_20477

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators InnerProductSpace Matrix

/-! ### Forward Diffusion State and Conditional Transition Consistency -/

/-- Noisy forward diffusion state $\mathbf{x}_t = \sqrt{1 - \bar{\beta}} \mathbf{x}_0 +
\sqrt{\bar{\beta}} \mathbf{n}$ at cumulative noise variance $\bar{\beta}$. -/
noncomputable def ddimForwardState {N : ℕ} (βbar : ℝ)
    (x₀ n : EuclideanSpace ℝ (Fin N ⊕ Fin N)) : EuclideanSpace ℝ (Fin N ⊕ Fin N) :=
  Real.sqrt (1 - βbar) • x₀ + Real.sqrt βbar • n

theorem ddimForwardState_def {N : ℕ} (βbar : ℝ) (x₀ n : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    ddimForwardState βbar x₀ n = Real.sqrt (1 - βbar) • x₀ + Real.sqrt βbar • n := by rfl

@[simp] theorem ddimForwardState_zero {N : ℕ} (x₀ n : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    ddimForwardState 0 x₀ n = x₀ := by simp [ddimForwardState_def]

@[simp] theorem ddimForwardState_one {N : ℕ} (x₀ n : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    ddimForwardState 1 x₀ n = n := by simp [ddimForwardState_def]

private lemma hasLaw_smul_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    (c : ℝ) {X : Ω → EuclideanSpace ℝ (Fin N ⊕ Fin N)}
    (hX : HasLaw X (multivariateGaussian 0 1) P) : HasLaw (fun ω ↦ c • X ω)
      (multivariateGaussian 0 ((c ^ 2) • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ))) P := by
  have hmap := map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin N ⊕ Fin N)) Matrix.PosSemidef.one 0 c
  simp only [zero_add, smul_zero] at hmap
  exact (HasLaw.mk (by fun_prop : Measurable fun z : EuclideanSpace ℝ (Fin N ⊕ Fin N) ↦
    c • z).aemeasurable hmap).comp hX

/-- For clean feature $\mathbf{x}_0$, variance $0 \le \bar{\beta}$, and standard Gaussian noise
$\mathbf{n} \sim \mathcal{N}(\mathbf{0}, \mathbf{I}_{2N})$, `ddimForwardState` has law
$\mathcal{N}(\sqrt{1 - \bar{\beta}} \mathbf{x}_0, \bar{\beta} \mathbf{I}_{2N})$. -/
theorem hasLaw_ddimForwardState {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {βbar : ℝ} (hβ : 0 ≤ βbar) (x₀ : EuclideanSpace ℝ (Fin N ⊕ Fin N))
    {n : Ω → EuclideanSpace ℝ (Fin N ⊕ Fin N)} (hn : HasLaw n (multivariateGaussian 0 1) P) :
    HasLaw (fun ω ↦ ddimForwardState βbar x₀ (n ω))
      (multivariateGaussian (Real.sqrt (1 - βbar) • x₀) (βbar • 1)) P := by
  have hmap := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin N ⊕ Fin N))
    Matrix.PosSemidef.one (Real.sqrt (1 - βbar) • x₀) (Real.sqrt βbar)
  simp only [smul_zero, add_zero, Real.sq_sqrt hβ] at hmap
  exact (HasLaw.mk (by fun_prop : Measurable fun z : EuclideanSpace ℝ (Fin N ⊕ Fin N) ↦
    Real.sqrt (1 - βbar) • x₀ + Real.sqrt βbar • z).aemeasurable hmap).comp hn

/-- Forward-transition variance identities and nonnegativity for $\bar{\beta}_s < 1$ and
$\bar{\beta}_s \le \bar{\beta}_t$. -/
theorem ddim_transition_variance_eq {β_s β_t : ℝ} (hβs : β_s < 1) (hβ : β_s ≤ β_t) :
    (1 - β_t) / (1 - β_s) + (β_t - β_s * ((1 - β_t) / (1 - β_s))) = 1 ∧
      (1 - β_t) / (1 - β_s) * (1 - β_s) = 1 - β_t ∧
      (1 - β_t) / (1 - β_s) * β_s + (β_t - β_s * ((1 - β_t) / (1 - β_s))) = β_t ∧
      0 ≤ β_t - β_s * ((1 - β_t) / (1 - β_s)) := by
  have hden_pos : 0 < 1 - β_s := sub_pos.mpr hβs
  have hden_ne : 1 - β_s ≠ 0 := hden_pos.ne'
  refine ⟨by field_simp [hden_ne]; ring, div_mul_cancel₀ _ hden_ne, by ring, ?_⟩
  rw [show β_t - β_s * ((1 - β_t) / (1 - β_s)) = (β_t - β_s) / (1 - β_s) by
    field_simp [hden_ne]; ring]
  exact div_nonneg (sub_nonneg.mpr hβ) hden_pos.le

/-- Marginal consistency of the conditional forward transition: for $0 \le \bar{\beta}_s \le
\bar{\beta}_t \le 1$ with $\bar{\beta}_s < 1$ and independent $\mathbf{n}_1, \mathbf{n}_2 \sim
\mathcal{N}(\mathbf{0}, \mathbf{I}_{2N})$, evolving `ddimForwardState β_s x₀ (n₁ ω)` by the
transition step yields law $\mathcal{N}(\sqrt{1 - \bar{\beta}_t} \mathbf{x}_0,
\bar{\beta}_t \mathbf{I}_{2N})$. -/
theorem hasLaw_ddim_transition {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {β_s β_t : ℝ} (hβs0 : 0 ≤ β_s) (hβs1 : β_s < 1) (hβst : β_s ≤ β_t) (hβt1 : β_t ≤ 1)
    (x₀ : EuclideanSpace ℝ (Fin N ⊕ Fin N)) {n₁ n₂ : Ω → EuclideanSpace ℝ (Fin N ⊕ Fin N)}
    (hind : IndepFun n₁ n₂ P) (hn₁ : HasLaw n₁ (multivariateGaussian 0 1) P)
    (hn₂ : HasLaw n₂ (multivariateGaussian 0 1) P) :
    HasLaw (fun ω ↦ Real.sqrt ((1 - β_t) / (1 - β_s)) • ddimForwardState β_s x₀ (n₁ ω) +
        Real.sqrt (β_t - β_s * ((1 - β_t) / (1 - β_s))) • n₂ ω)
      (multivariateGaussian (Real.sqrt (1 - β_t) • x₀) (β_t • 1)) P := by
  obtain ⟨_, hsig, hvar, hinc_nonneg⟩ := ddim_transition_variance_eq hβs1 hβst
  have hratio_nonneg : 0 ≤ (1 - β_t) / (1 - β_s) :=
    div_nonneg (sub_nonneg.mpr hβt1) (sub_pos.mpr hβs1).le
  let a : ℝ := Real.sqrt ((1 - β_t) / (1 - β_s)) * Real.sqrt β_s
  let b : ℝ := Real.sqrt (β_t - β_s * ((1 - β_t) / (1 - β_s)))
  have hind_ab : IndepFun (fun ω ↦ a • n₁ ω) (fun ω ↦ b • n₂ ω) P :=
    hind.comp (φ := fun x ↦ a • x) (ψ := fun x ↦ b • x) (by fun_prop) (by fun_prop)
  have hsum_noise := hind_ab.hasLaw_add_multivariateGaussian_zero
    (hasLaw_smul_stdGaussian a hn₁) (hasLaw_smul_stdGaussian b hn₂)
    (Matrix.PosSemidef.one.smul (sq_nonneg a)) (Matrix.PosSemidef.one.smul (sq_nonneg b))
  have hab_sq : a ^ 2 + b ^ 2 = β_t := by
    dsimp only [a, b]
    rw [mul_pow, Real.sq_sqrt hratio_nonneg, Real.sq_sqrt hβs0, Real.sq_sqrt hinc_nonneg, hvar]
  rw [← add_smul, hab_sq] at hsum_noise
  have hshift := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin N ⊕ Fin N))
    (Matrix.PosSemidef.one.smul (hβs0.trans hβst)) (Real.sqrt (1 - β_t) • x₀) 1
  simp only [one_smul, add_zero, one_pow] at hshift
  have hlaw := (HasLaw.mk (by fun_prop : Measurable fun z : EuclideanSpace ℝ (Fin N ⊕ Fin N) ↦
    Real.sqrt (1 - β_t) • x₀ + z).aemeasurable hshift).comp hsum_noise
  have hsig_sqrt :
      Real.sqrt ((1 - β_t) / (1 - β_s)) * Real.sqrt (1 - β_s) = Real.sqrt (1 - β_t) := by
    rw [← Real.sqrt_mul hratio_nonneg, hsig]
  refine hlaw.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Function.comp_apply, Pi.add_apply, a, b]
  rw [ddimForwardState_def, smul_add, smul_smul, smul_smul, hsig_sqrt, add_assoc]

/-! ### Deterministic DDIM Reverse Process and Distributional Alignment -/

/-- Deterministic DDIM reverse-process update reconstructing $\mathbf{x}_s$ from clean feature
estimate $\mathbf{x}_0$ and noisier state $\mathbf{x}_t$. -/
noncomputable def ddimReverseStep {N : ℕ} (β_s β_t : ℝ)
    (x₀ x_t : EuclideanSpace ℝ (Fin N ⊕ Fin N)) : EuclideanSpace ℝ (Fin N ⊕ Fin N) :=
  Real.sqrt (1 - β_s) • x₀ + (Real.sqrt β_s / Real.sqrt β_t) • (x_t - Real.sqrt (1 - β_t) • x₀)

theorem ddimReverseStep_def {N : ℕ} (β_s β_t : ℝ) (x₀ x_t : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    ddimReverseStep β_s β_t x₀ x_t = Real.sqrt (1 - β_s) • x₀ +
      (Real.sqrt β_s / Real.sqrt β_t) • (x_t - Real.sqrt (1 - β_t) • x₀) := by rfl

/-- Rearranged affine DDIM denoising step grouping coefficients on $\mathbf{x}_t$ and the denoiser
prediction $\hat{\mathbf{x}}_0$. -/
noncomputable def ddimAlgReverseStep {N : ℕ} (β_s β_t : ℝ)
    (x₀_hat x_t : EuclideanSpace ℝ (Fin N ⊕ Fin N)) : EuclideanSpace ℝ (Fin N ⊕ Fin N) :=
  Real.sqrt (β_s / β_t) • x_t + (Real.sqrt (1 - β_s) - Real.sqrt (β_s * (1 - β_t) / β_t)) • x₀_hat

theorem ddimAlgReverseStep_def {N : ℕ} (β_s β_t : ℝ)
    (x₀_hat x_t : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    ddimAlgReverseStep β_s β_t x₀_hat x_t = Real.sqrt (β_s / β_t) • x_t +
      (Real.sqrt (1 - β_s) - Real.sqrt (β_s * (1 - β_t) / β_t)) • x₀_hat := by rfl

/-- Algebraic equivalence between `ddimAlgReverseStep` and `ddimReverseStep` for
$0 \le \bar{\beta}_s$ and $0 < \bar{\beta}_t$. -/
theorem ddimAlgReverseStep_eq_ddimReverseStep {N : ℕ} {β_s β_t : ℝ}
    (hβs : 0 ≤ β_s) (hβt : 0 < β_t) (x₀ x_t : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    ddimAlgReverseStep β_s β_t x₀ x_t = ddimReverseStep β_s β_t x₀ x_t := by
  have hdiv : Real.sqrt (β_s / β_t) = Real.sqrt β_s / Real.sqrt β_t := Real.sqrt_div hβs β_t
  have hprod : Real.sqrt (β_s * (1 - β_t) / β_t) =
      Real.sqrt β_s / Real.sqrt β_t * Real.sqrt (1 - β_t) := by
    by_cases h1 : 0 ≤ 1 - β_t
    · rw [Real.sqrt_div (mul_nonneg hβs h1) β_t, Real.sqrt_mul hβs (1 - β_t), mul_div_right_comm]
    · push Not at h1
      rw [Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hβs h1.le) hβt.le), Real.sqrt_eq_zero_of_nonpos h1.le,
        mul_zero]
  rw [ddimAlgReverseStep_def, ddimReverseStep_def, hdiv, hprod]; ext idx
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Exact deterministic inversion of `ddimForwardState` for $0 < \bar{\beta}_t$. -/
theorem ddimReverseStep_exact {N : ℕ} {β_s β_t : ℝ} (hβt : 0 < β_t)
    (x₀ n : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    ddimReverseStep β_s β_t x₀ (ddimForwardState β_t x₀ n) = ddimForwardState β_s x₀ n := by
  rw [ddimReverseStep_def, ddimForwardState_def, ddimForwardState_def, add_sub_cancel_left,
    smul_smul, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hβt).ne']

/-- When $0 \le \bar{\beta}_s$, $0 < \bar{\beta}_t$, and $\mathbf{n} \sim \mathcal{N}(\mathbf{0},
\mathbf{I}_{2N})$, the scaled residual term $\frac{\sqrt{\bar{\beta}_s}}{\sqrt{\bar{\beta}_t}}
(\mathbf{x}_t - \sqrt{1 - \bar{\beta}_t} \mathbf{x}_0)$ in `ddimReverseStep` has law
$\mathcal{N}(\mathbf{0}, \bar{\beta}_s \mathbf{I}_{2N})$. -/
theorem hasLaw_ddimReverseStep_noise_term {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {β_s β_t : ℝ} (hβs : 0 ≤ β_s) (hβt : 0 < β_t) (x₀ : EuclideanSpace ℝ (Fin N ⊕ Fin N))
    {n : Ω → EuclideanSpace ℝ (Fin N ⊕ Fin N)} (hn : HasLaw n (multivariateGaussian 0 1) P) :
    HasLaw (fun ω ↦ (Real.sqrt β_s / Real.sqrt β_t) •
        (ddimForwardState β_t x₀ (n ω) - Real.sqrt (1 - β_t) • x₀))
      (multivariateGaussian 0 (β_s • 1)) P := by
  have hscaled := hasLaw_smul_stdGaussian (Real.sqrt β_s) hn
  rw [Real.sq_sqrt hβs] at hscaled
  refine hscaled.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [ddimForwardState_def, add_sub_cancel_left, smul_smul,
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr hβt).ne']

/-- Distributional alignment of the deterministic DDIM reverse step with the forward marginal:
for $0 \le \bar{\beta}_s$, $0 < \bar{\beta}_t$, and $\mathbf{n} \sim \mathcal{N}(\mathbf{0},
\mathbf{I}_{2N})$, `ddimReverseStep β_s β_t x₀ (ddimForwardState β_t x₀ (n ω))` has law
$\mathcal{N}(\sqrt{1 - \bar{\beta}_s} \mathbf{x}_0, \bar{\beta}_s \mathbf{I}_{2N})$. -/
theorem hasLaw_ddimReverseStep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {β_s β_t : ℝ} (hβs : 0 ≤ β_s) (hβt : 0 < β_t) (x₀ : EuclideanSpace ℝ (Fin N ⊕ Fin N))
    {n : Ω → EuclideanSpace ℝ (Fin N ⊕ Fin N)} (hn : HasLaw n (multivariateGaussian 0 1) P) :
    HasLaw (fun ω ↦ ddimReverseStep β_s β_t x₀ (ddimForwardState β_t x₀ (n ω)))
      (multivariateGaussian (Real.sqrt (1 - β_s) • x₀) (β_s • 1)) P := by
  refine (hasLaw_ddimForwardState hβs x₀ hn).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only; rw [ddimReverseStep_exact hβt]

/-! ### Mean-Squared Error Denoising Objective and $L^2$ Orthogonality Optimality -/

/-- Mean-squared reconstruction error $\mathbb{E}[\|\boldsymbol{\epsilon}_{\boldsymbol{\Omega}}
(\sqrt{1 - \bar{\beta}} \mathbf{X}_0 + \sqrt{\bar{\beta}} \mathbf{N}, \bar{\beta}) -
\mathbf{X}_0\|_2^2]$ of a noise-level-conditioned denoiser at cumulative variance $\bar{\beta}$. -/
noncomputable def ddimDenoisingMse {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {N : ℕ}
    (βbar : ℝ) (X₀ N_noise : Ω → EuclideanSpace ℝ (Fin N ⊕ Fin N))
    (denoiser : EuclideanSpace ℝ (Fin N ⊕ Fin N) → ℝ → EuclideanSpace ℝ (Fin N ⊕ Fin N)) : ℝ :=
  ∫ ω, ‖denoiser (ddimForwardState βbar (X₀ ω) (N_noise ω)) βbar - X₀ ω‖ ^ 2 ∂P

theorem ddimDenoisingMse_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {N : ℕ}
    (βbar : ℝ) (X₀ N_noise : Ω → EuclideanSpace ℝ (Fin N ⊕ Fin N))
    (denoiser : EuclideanSpace ℝ (Fin N ⊕ Fin N) → ℝ → EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    ddimDenoisingMse P βbar X₀ N_noise denoiser =
      ∫ ω, ‖denoiser (ddimForwardState βbar (X₀ ω) (N_noise ω)) βbar - X₀ ω‖ ^ 2 ∂P := by rfl

/-- Nonnegativity of the DDIM denoising mean-squared error. -/
theorem ddimDenoisingMse_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {N : ℕ}
    (βbar : ℝ) (X₀ N_noise : Ω → EuclideanSpace ℝ (Fin N ⊕ Fin N))
    (denoiser : EuclideanSpace ℝ (Fin N ⊕ Fin N) → ℝ → EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    0 ≤ ddimDenoisingMse P βbar X₀ N_noise denoiser :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- At zero noise variance $\bar{\beta} = 0$, the identity denoiser achieves exact zero MSE. -/
@[simp] theorem ddimDenoisingMse_zero_at_id {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {N : ℕ}
    (X₀ N_noise : Ω → EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    ddimDenoisingMse P 0 X₀ N_noise (fun x _ ↦ x) = 0 := by simp [ddimDenoisingMse_def]

/-- Exact $L^2$ Pythagorean decomposition of `ddimDenoisingMse` around any square-integrable
predictor `m_hat` whose residual `X₀ - m_hat` is $L^2$-orthogonal to `denoiser (...) - m_hat`. -/
theorem ddimDenoisingMse_pythagorean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    (βbar : ℝ) (X₀ N_noise m_hat : Ω → EuclideanSpace ℝ (Fin N ⊕ Fin N))
    (denoiser : EuclideanSpace ℝ (Fin N ⊕ Fin N) → ℝ → EuclideanSpace ℝ (Fin N ⊕ Fin N))
    (hX₀ : MemLp X₀ 2 P) (hm : MemLp m_hat 2 P)
    (hpred : MemLp (fun ω ↦ denoiser (ddimForwardState βbar (X₀ ω) (N_noise ω)) βbar) 2 P)
    (horth : ∫ ω, inner ℝ (X₀ ω - m_hat ω)
      (denoiser (ddimForwardState βbar (X₀ ω) (N_noise ω)) βbar - m_hat ω) ∂P = 0) :
    ddimDenoisingMse P βbar X₀ N_noise denoiser =
      (∫ ω, ‖m_hat ω - X₀ ω‖ ^ 2 ∂P) +
        ∫ ω, ‖denoiser (ddimForwardState βbar (X₀ ω) (N_noise ω)) βbar - m_hat ω‖ ^ 2 ∂P := by
  let u : Ω → EuclideanSpace ℝ (Fin N ⊕ Fin N) :=
    fun ω ↦ denoiser (ddimForwardState βbar (X₀ ω) (N_noise ω)) βbar - m_hat ω
  let v : Ω → EuclideanSpace ℝ (Fin N ⊕ Fin N) := fun ω ↦ m_hat ω - X₀ ω
  have hu_int : Integrable (fun ω ↦ ‖u ω‖ ^ 2) P := (hpred.sub hm).norm.integrable_sq
  have hv_int : Integrable (fun ω ↦ ‖v ω‖ ^ 2) P := (hm.sub hX₀).norm.integrable_sq
  have huv_int : Integrable (fun ω ↦ ‖u ω + v ω‖ ^ 2) P :=
    ((hpred.sub hm).add (hm.sub hX₀)).norm.integrable_sq
  have h12_int : Integrable (fun ω ↦ ‖u ω + v ω‖ ^ 2 - ‖u ω‖ ^ 2) P := huv_int.sub hu_int
  have hpol : (fun ω ↦ ‖u ω + v ω‖ ^ 2 - ‖u ω‖ ^ 2 - ‖v ω‖ ^ 2) =
      fun ω ↦ -2 * inner ℝ (X₀ ω - m_hat ω) (u ω) := by
    funext ω
    have hsq := norm_add_sq_real (u ω) (v ω)
    have hinn : inner ℝ (u ω) (v ω) = -inner ℝ (X₀ ω - m_hat ω) (u ω) := by
      rw [real_inner_comm, show v ω = -(X₀ ω - m_hat ω) by dsimp only [v]; abel, inner_neg_left]
    linarith
  have hint_sub : ∫ ω, (‖u ω + v ω‖ ^ 2 - ‖u ω‖ ^ 2 - ‖v ω‖ ^ 2) ∂P =
      (∫ ω, ‖u ω + v ω‖ ^ 2 ∂P) - (∫ ω, ‖u ω‖ ^ 2 ∂P) - ∫ ω, ‖v ω‖ ^ 2 ∂P := by
    rw [integral_sub h12_int hv_int, integral_sub huv_int hu_int]
  have hint_zero : ∫ ω, (‖u ω + v ω‖ ^ 2 - ‖u ω‖ ^ 2 - ‖v ω‖ ^ 2) ∂P = 0 := by
    rw [hpol, integral_const_mul, horth, mul_zero]
  have htot : ddimDenoisingMse P βbar X₀ N_noise denoiser = ∫ ω, ‖u ω + v ω‖ ^ 2 ∂P := by
    rw [ddimDenoisingMse_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [u, v]; rw [sub_add_sub_cancel])
  linarith

/-- Any square-integrable predictor `m_hat` whose residual `X₀ - m_hat` is $L^2$-orthogonal to
`denoiser (...) - m_hat` achieves MSE at most `ddimDenoisingMse P βbar X₀ N_noise denoiser`. -/
theorem ddimDenoisingMse_ge_of_inner_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (βbar : ℝ) (X₀ N_noise m_hat : Ω → EuclideanSpace ℝ (Fin N ⊕ Fin N))
    (denoiser : EuclideanSpace ℝ (Fin N ⊕ Fin N) → ℝ → EuclideanSpace ℝ (Fin N ⊕ Fin N))
    (hX₀ : MemLp X₀ 2 P) (hm : MemLp m_hat 2 P)
    (hpred : MemLp (fun ω ↦ denoiser (ddimForwardState βbar (X₀ ω) (N_noise ω)) βbar) 2 P)
    (horth : ∫ ω, inner ℝ (X₀ ω - m_hat ω)
      (denoiser (ddimForwardState βbar (X₀ ω) (N_noise ω)) βbar - m_hat ω) ∂P = 0) :
    (∫ ω, ‖m_hat ω - X₀ ω‖ ^ 2 ∂P) ≤ ddimDenoisingMse P βbar X₀ N_noise denoiser := by
  rw [ddimDenoisingMse_pythagorean βbar X₀ N_noise m_hat denoiser hX₀ hm hpred horth]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Schedule-averaged DDIM training objective integrating `ddimDenoisingMse` over a timestep
measure $\nu$. -/
noncomputable def ddimScheduleDenoisingMse {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) (ν : Measure T) {N : ℕ} (βbar : T → ℝ)
    (X₀ N_noise : Ω → EuclideanSpace ℝ (Fin N ⊕ Fin N))
    (denoiser : EuclideanSpace ℝ (Fin N ⊕ Fin N) → ℝ → EuclideanSpace ℝ (Fin N ⊕ Fin N)) : ℝ :=
  ∫ t, ddimDenoisingMse P (βbar t) X₀ N_noise denoiser ∂ν

theorem ddimScheduleDenoisingMse_def {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) (ν : Measure T) {N : ℕ} (βbar : T → ℝ)
    (X₀ N_noise : Ω → EuclideanSpace ℝ (Fin N ⊕ Fin N))
    (denoiser : EuclideanSpace ℝ (Fin N ⊕ Fin N) → ℝ → EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    ddimScheduleDenoisingMse P ν βbar X₀ N_noise denoiser =
      ∫ t, ddimDenoisingMse P (βbar t) X₀ N_noise denoiser ∂ν := by rfl

/-- Pointwise dominance across the variance schedule lifts to `ddimScheduleDenoisingMse`. -/
theorem ddimScheduleDenoisingMse_ge_of_forall {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) (ν : Measure T) {N : ℕ} (βbar : T → ℝ)
    (X₀ N_noise : Ω → EuclideanSpace ℝ (Fin N ⊕ Fin N))
    (d_opt d : EuclideanSpace ℝ (Fin N ⊕ Fin N) → ℝ → EuclideanSpace ℝ (Fin N ⊕ Fin N))
    (hint_opt : Integrable (fun t ↦ ddimDenoisingMse P (βbar t) X₀ N_noise d_opt) ν)
    (hint : Integrable (fun t ↦ ddimDenoisingMse P (βbar t) X₀ N_noise d) ν)
    (hle : ∀ t, ddimDenoisingMse P (βbar t) X₀ N_noise d_opt ≤
      ddimDenoisingMse P (βbar t) X₀ N_noise d) :
    ddimScheduleDenoisingMse P ν βbar X₀ N_noise d_opt ≤
      ddimScheduleDenoisingMse P ν βbar X₀ N_noise d :=
  integral_mono hint_opt hint hle

/-! ### Power Normalization, Step Matching, and Multi-Step Denoising Chain -/

/-- Power-normalized received latent feature $\frac{1}{\sqrt{\alpha_k^2 + \tau_k^2}}
\hat{\mathbf{f}}_k$ prepared as the initial state of DDIM denoising. -/
noncomputable def normalizedReceivedFeature {N : ℕ} (α_k τ_k : ℝ)
    (f_hat : EuclideanSpace ℝ (Fin N ⊕ Fin N)) : EuclideanSpace ℝ (Fin N ⊕ Fin N) :=
  (Real.sqrt (α_k ^ 2 + τ_k ^ 2))⁻¹ • f_hat

theorem normalizedReceivedFeature_def {N : ℕ} (α_k τ_k : ℝ)
    (f_hat : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    normalizedReceivedFeature α_k τ_k f_hat = (Real.sqrt (α_k ^ 2 + τ_k ^ 2))⁻¹ • f_hat := by rfl

/-- Power-normalizing $\alpha_k \mathbf{f}_k + \tau_k \mathbf{n}_r$ for $\alpha_k, \tau_k \ge 0$
with $0 < \alpha_k^2 + \tau_k^2$ produces `ddimForwardState (τ_k ^ 2 / (α_k ^ 2 + τ_k ^ 2)) f_k
n_r`. -/
theorem normalized_received_feature {N : ℕ} {α_k τ_k : ℝ}
    (hα : 0 ≤ α_k) (hτ : 0 ≤ τ_k) (hpos : 0 < α_k ^ 2 + τ_k ^ 2)
    (f_k n_r : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    normalizedReceivedFeature α_k τ_k (α_k • f_k + τ_k • n_r) =
      ddimForwardState (τ_k ^ 2 / (α_k ^ 2 + τ_k ^ 2)) f_k n_r := by
  have hsub : 1 - τ_k ^ 2 / (α_k ^ 2 + τ_k ^ 2) = α_k ^ 2 / (α_k ^ 2 + τ_k ^ 2) := by
    field_simp [hpos.ne']; ring
  have hcoeff1 : Real.sqrt (1 - τ_k ^ 2 / (α_k ^ 2 + τ_k ^ 2)) =
      (Real.sqrt (α_k ^ 2 + τ_k ^ 2))⁻¹ * α_k := by
    rw [hsub, Real.sqrt_div (sq_nonneg α_k), Real.sqrt_sq hα, div_eq_inv_mul]
  have hcoeff2 : Real.sqrt (τ_k ^ 2 / (α_k ^ 2 + τ_k ^ 2)) =
      (Real.sqrt (α_k ^ 2 + τ_k ^ 2))⁻¹ * τ_k := by
    rw [Real.sqrt_div (sq_nonneg τ_k), Real.sqrt_sq hτ, div_eq_inv_mul]
  rw [normalizedReceivedFeature_def, ddimForwardState_def, smul_add, smul_smul, smul_smul,
    hcoeff1, hcoeff2]

/-- End-to-end channel-to-diffusion alignment: under the hypotheses of
`received_latent_feature_lemma`, power-normalizing user $k$'s `recoveredFeature` expresses it
pointwise as `ddimForwardState (τ_k ^ 2 / (α_k ^ 2 + τ_k ^ 2)) (f k ω) (n_r ω)` with effective
variance in $(0, 1]$ and `HasLaw n_r (multivariateGaussian 0 1) P`. -/
theorem normalized_recoveredFeature_eq_ddimForwardState
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K Nt N : ℕ} (σ : Fin K → Equiv.Perm (Fin N ⊕ Fin N))
    (h v : Fin K → EuclideanSpace ℂ (Fin Nt)) (σ_noise : ℝ) (noise : Ω → Fin N → ℂ) (k : Fin K)
    (f : Fin K → Ω → EuclideanSpace ℝ (Fin N ⊕ Fin N)) (hτ : 0 < interferencePower h v σ_noise k)
    (hindep : iIndepFun (β := fun o : Option { m : Fin K // m ≠ k } ↦
        Option.rec (Fin N → ℂ) (fun _ ↦ EuclideanSpace ℝ (Fin N ⊕ Fin N)) o)
      (m := fun o ↦ Option.rec inferInstance (fun _ ↦ inferInstance) o)
      (fun o ↦ Option.rec noise (fun m ↦ f m.1) o) P)
    (h_cross : ∀ m, m ≠ k →
      HasLaw (fun ω ↦ symbolUnmap (σ k) (symbolMap (σ m) (f m ω))) (multivariateGaussian 0 1) P)
    (h_noise : HasLaw noise (properComplexGaussianMeasure 0 ((2 : ℂ) • 1)) P) :
    let α_k : ℝ := signalGain (h k) (v k)
    let τ_k : ℝ := interferencePower h v σ_noise k
    let n_r : Ω → EuclideanSpace ℝ (Fin N ⊕ Fin N) := fun ω ↦
      τ_k⁻¹ • (recoveredFeature σ h v σ_noise (noise ω) k (fun m ↦ f m ω) - α_k • f k ω)
    HasLaw n_r (multivariateGaussian 0 1) P ∧
      (0 < τ_k ^ 2 / (α_k ^ 2 + τ_k ^ 2) ∧ τ_k ^ 2 / (α_k ^ 2 + τ_k ^ 2) ≤ 1) ∧
      ∀ ω, normalizedReceivedFeature α_k τ_k
          (recoveredFeature σ h v σ_noise (noise ω) k (fun m ↦ f m ω)) =
        ddimForwardState (τ_k ^ 2 / (α_k ^ 2 + τ_k ^ 2)) (f k ω) (n_r ω) := by
  intro α_k τ_k n_r
  obtain ⟨hn_law, hdecomp⟩ :=
    received_latent_feature_lemma σ h v σ_noise noise k f hτ hindep h_cross h_noise
  have hpos : 0 < α_k ^ 2 + τ_k ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg α_k) (sq_pos_of_pos hτ)
  refine ⟨hn_law, ⟨div_pos (sq_pos_of_pos hτ) hpos,
    (div_le_one hpos).mpr (le_add_of_nonneg_left (sq_nonneg α_k))⟩, fun ω ↦ ?_⟩
  rw [hdecomp ω]
  exact normalized_received_feature (signalGain_nonneg _ _) hτ.le hpos (f k ω) (n_r ω)

/-- Absolute noise-scale mismatch $\left| \frac{\tau_k}{\sqrt{\alpha_k^2 + \tau_k^2}} -
\sqrt{\bar{\beta}_t} \right|$ minimized during DDIM initial-step matching. -/
noncomputable def stepMatchingGap (α_k τ_k βbar_t : ℝ) : ℝ :=
  |τ_k / Real.sqrt (α_k ^ 2 + τ_k ^ 2) - Real.sqrt βbar_t|

theorem stepMatchingGap_def (α_k τ_k βbar_t : ℝ) : stepMatchingGap α_k τ_k βbar_t =
    |τ_k / Real.sqrt (α_k ^ 2 + τ_k ^ 2) - Real.sqrt βbar_t| := by rfl

@[simp] theorem stepMatchingGap_nonneg (α_k τ_k βbar_t : ℝ) :
    0 ≤ stepMatchingGap α_k τ_k βbar_t := abs_nonneg _

/-- The step-matching mismatch vanishes iff $\bar{\beta}_t = \frac{\tau_k^2}{\alpha_k^2 +
\tau_k^2}$. -/
theorem stepMatchingGap_eq_zero_iff {α_k τ_k βbar_t : ℝ}
    (hτ : 0 ≤ τ_k) (hβ : 0 ≤ βbar_t) (hpos : 0 < α_k ^ 2 + τ_k ^ 2) :
    stepMatchingGap α_k τ_k βbar_t = 0 ↔ βbar_t = τ_k ^ 2 / (α_k ^ 2 + τ_k ^ 2) := by
  rw [stepMatchingGap_def, abs_eq_zero, sub_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsq := congrArg (· ^ 2) h.symm
    rwa [Real.sq_sqrt hβ, div_pow, Real.sq_sqrt hpos.le] at hsq
  · subst h; rw [Real.sqrt_div (sq_nonneg τ_k), Real.sqrt_sq hτ]

/-- Every nonempty finite diffusion schedule admits an initial timestep minimizing
`stepMatchingGap`. -/
theorem exists_min_stepMatchingGap {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (α_k τ_k : ℝ) (βbar : ι → ℝ) :
    ∃ t_start ∈ s, ∀ t ∈ s,
      stepMatchingGap α_k τ_k (βbar t_start) ≤ stepMatchingGap α_k τ_k (βbar t) :=
  s.exists_min_image (fun t ↦ stepMatchingGap α_k τ_k (βbar t)) hs

/-- Multi-step iterative DDIM denoising trajectory stepping from current variance `β_curr` and
state `x` through target variances `βs` using `ddimAlgReverseStep` and `denoiser`. -/
noncomputable def ddimAlgReverseChain {N : ℕ}
    (denoiser : EuclideanSpace ℝ (Fin N ⊕ Fin N) → ℝ → EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    List ℝ → ℝ → EuclideanSpace ℝ (Fin N ⊕ Fin N) → EuclideanSpace ℝ (Fin N ⊕ Fin N)
  | [], _, x => x
  | β_next :: rest, β_curr, x =>
      ddimAlgReverseChain denoiser rest β_next
        (ddimAlgReverseStep β_next β_curr (denoiser x β_curr) x)

@[simp] theorem ddimAlgReverseChain_nil {N : ℕ}
    (denoiser : EuclideanSpace ℝ (Fin N ⊕ Fin N) → ℝ → EuclideanSpace ℝ (Fin N ⊕ Fin N))
    (β_curr : ℝ) (x : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    ddimAlgReverseChain denoiser [] β_curr x = x := by rfl

@[simp] theorem ddimAlgReverseChain_cons {N : ℕ}
    (denoiser : EuclideanSpace ℝ (Fin N ⊕ Fin N) → ℝ → EuclideanSpace ℝ (Fin N ⊕ Fin N))
    (β_next : ℝ) (rest : List ℝ) (β_curr : ℝ) (x : EuclideanSpace ℝ (Fin N ⊕ Fin N)) :
    ddimAlgReverseChain denoiser (β_next :: rest) β_curr x =
      ddimAlgReverseChain denoiser rest β_next
        (ddimAlgReverseStep β_next β_curr (denoiser x β_curr) x) := by rfl

/-- Along any sequence of positive intermediate variances `β_start :: βs` followed by a
nonnegative target variance `β_end`, if `denoiser` predicts `x₀` at each visited state,
`ddimAlgReverseChain` transports `ddimForwardState β_start x₀ n` to
`ddimForwardState β_end x₀ n`. -/
theorem ddimAlgReverseChain_eq_ddimForwardState {N : ℕ}
    (denoiser : EuclideanSpace ℝ (Fin N ⊕ Fin N) → ℝ → EuclideanSpace ℝ (Fin N ⊕ Fin N))
    (βs : List ℝ) {β_start β_end : ℝ} (hβ_end : 0 ≤ β_end)
    (x₀ n : EuclideanSpace ℝ (Fin N ⊕ Fin N)) (hpos : ∀ β ∈ β_start :: βs, 0 < β)
    (hpred : ∀ β ∈ β_start :: βs, denoiser (ddimForwardState β x₀ n) β = x₀) :
    ddimAlgReverseChain denoiser (βs ++ [β_end]) β_start (ddimForwardState β_start x₀ n) =
      ddimForwardState β_end x₀ n := by
  induction βs generalizing β_start with
  | nil =>
      have hβ0 : 0 < β_start := hpos β_start List.mem_cons_self
      simp only [List.nil_append, ddimAlgReverseChain_cons, ddimAlgReverseChain_nil,
        hpred β_start List.mem_cons_self, ddimAlgReverseStep_eq_ddimReverseStep hβ_end hβ0,
        ddimReverseStep_exact hβ0]
  | cons β₁ rest ih =>
      have hβ0 : 0 < β_start := hpos β_start List.mem_cons_self
      have hβ1 : 0 < β₁ := hpos β₁ (List.mem_cons_of_mem _ List.mem_cons_self)
      simp only [List.cons_append, ddimAlgReverseChain_cons, hpred β_start List.mem_cons_self,
        ddimAlgReverseStep_eq_ddimReverseStep hβ1.le hβ0, ddimReverseStep_exact hβ0]
      exact ih (fun β hβ ↦ hpos β (List.mem_cons_of_mem _ hβ))
        (fun β hβ ↦ hpred β (List.mem_cons_of_mem _ hβ))

/-- Multi-step clean-feature recovery: when every variance in `β_start :: βs` is strictly positive
and `denoiser` outputs `x₀` along the trajectory, iterating `ddimAlgReverseChain` down to final
variance `0` (`βs ++ [0]`) exactly recovers `x₀`. -/
theorem ddimAlgReverseChain_exact {N : ℕ}
    (denoiser : EuclideanSpace ℝ (Fin N ⊕ Fin N) → ℝ → EuclideanSpace ℝ (Fin N ⊕ Fin N))
    (βs : List ℝ) {β_start : ℝ} (x₀ n : EuclideanSpace ℝ (Fin N ⊕ Fin N))
    (hpos : ∀ β ∈ β_start :: βs, 0 < β)
    (hpred : ∀ β ∈ β_start :: βs, denoiser (ddimForwardState β x₀ n) β = x₀) :
    ddimAlgReverseChain denoiser (βs ++ [0]) β_start (ddimForwardState β_start x₀ n) = x₀ := by
  rw [ddimAlgReverseChain_eq_ddimForwardState denoiser βs le_rfl x₀ n hpos hpred,
    ddimForwardState_zero]

/-- End-to-end denoising recovery from `recoveredFeature`: starting `ddimAlgReverseChain` at the
power-normalized `recoveredFeature` with matched initial variance
`β_start = τ_k ^ 2 / (α_k ^ 2 + τ_k ^ 2)` recovers `f k` whenever `denoiser` recovers `f k` along
the forward-noise trajectory. -/
theorem recoveredFeature_ddimAlgReverseChain_exact {K Nt N : ℕ}
    (σ : Fin K → Equiv.Perm (Fin N ⊕ Fin N)) (h v : Fin K → EuclideanSpace ℂ (Fin Nt))
    (σ_noise : ℝ) (noise : Fin N → ℂ) (k : Fin K) (f : Fin K → EuclideanSpace ℝ (Fin N ⊕ Fin N))
    (denoiser : EuclideanSpace ℝ (Fin N ⊕ Fin N) → ℝ → EuclideanSpace ℝ (Fin N ⊕ Fin N))
    (βs : List ℝ) (hτ : 0 < interferencePower h v σ_noise k) (hβs_pos : ∀ β ∈ βs, 0 < β)
    (hpred : ∀ β ∈ (interferencePower h v σ_noise k ^ 2 /
        (signalGain (h k) (v k) ^ 2 + interferencePower h v σ_noise k ^ 2)) :: βs,
      denoiser (ddimForwardState β (f k) ((interferencePower h v σ_noise k)⁻¹ •
        (recoveredFeature σ h v σ_noise noise k f - signalGain (h k) (v k) • f k))) β = f k) :
    ddimAlgReverseChain denoiser (βs ++ [0])
        (interferencePower h v σ_noise k ^ 2 /
          (signalGain (h k) (v k) ^ 2 + interferencePower h v σ_noise k ^ 2))
        (normalizedReceivedFeature (signalGain (h k) (v k)) (interferencePower h v σ_noise k)
          (recoveredFeature σ h v σ_noise noise k f)) = f k := by
  let α_k : ℝ := signalGain (h k) (v k)
  let τ_k : ℝ := interferencePower h v σ_noise k
  let n_r : EuclideanSpace ℝ (Fin N ⊕ Fin N) :=
    τ_k⁻¹ • (recoveredFeature σ h v σ_noise noise k f - α_k • f k)
  have hrec : recoveredFeature σ h v σ_noise noise k f = α_k • f k + τ_k • n_r := by
    dsimp only [n_r]
    rw [smul_smul, mul_inv_cancel₀ hτ.ne', one_smul, add_sub_cancel]
  have hpos : 0 < α_k ^ 2 + τ_k ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg α_k) (sq_pos_of_pos hτ)
  have hβ_pos : 0 < τ_k ^ 2 / (α_k ^ 2 + τ_k ^ 2) := div_pos (sq_pos_of_pos hτ) hpos
  rw [hrec, normalized_received_feature (signalGain_nonneg _ _) hτ.le hpos (f k) n_r]
  refine ddimAlgReverseChain_exact denoiser βs (f k) n_r ?_ hpred
  intro β hβ
  rcases List.mem_cons.mp hβ with rfl | hmem
  · exact hβ_pos
  · exact hβs_pos β hmem

end Papers.arxiv_2507_20477
