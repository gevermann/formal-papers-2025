module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Knaup, Jovin D'sa, Behdad Chalaki,
   Hossein Nourkhiz Mahjoub, Ehsan Moradi-Pari, Panagiotis Tsiotras, "Dual Control for
   Interactive Autonomous Merging with Model Predictive Diffusion", arXiv:2502.09918 (v1),
   https://arxiv.org/abs/2502.09918. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Salicru
public import PaperLib.Probability.Kernel.TransitionDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Posterior

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bayesian Filtering and Predictive Belief Tower Property

This module formalizes online Bayesian filtering (Section II) and the exact predictive posterior
marginalization tower identity (Section III.A) of Knaup et al., `arXiv:2502.09918v1`, on canonical
`Mathlib.MeasureTheory`, `Mathlib.Probability`, and `PaperLib` carriers.

## Main declarations

* `Papers.«arxiv-2502.09918».IsControlledMarkovDensity`: controlled Markov transition densities
  built from `InformationTheory.IsProbDensity` and connected to
  `ProbabilityTheory.IsMarkovTransitionDensity`.
* `Papers.«arxiv-2502.09918».horizonCost`, `Papers.«arxiv-2502.09918».batchPosterior`,
  `Papers.«arxiv-2502.09918».recursivePosterior`: finite-horizon cost and batch/recursive Bayesian
  posterior densities.
* `Papers.«arxiv-2502.09918».batchPosterior_succ`,
  `Papers.«arxiv-2502.09918».recursivePosterior_eq_batchPosterior`: recursive Bayesian update
  equivalence (`lem:recursive_bayesian`).
* `Papers.«arxiv-2502.09918».posterior_condIndep_control`: kernel-level invariance of Bayesian
  posterior under causal controls generated conditionally independent of parameters given history.
* `Papers.«arxiv-2502.09918».expectedFuturePosterior_eq_prior`: exact tower property for future
  posteriors (`eq:expected_belief`), proving collapse to `b_t`.
* `Papers.«arxiv-2502.09918».predictiveFactor`: unnormalized predictive update factor appearing in
  `thm:predictive_belief` (`eq:bayesian_predictive`).

## Source correspondence

* `main.tex:252` (`eq:horizon_cost`): `horizonCost`.
* `main.tex:275-304` (`lem:recursive_bayesian`, `eq:bayesian_estimation`, `eq:bayesian_recursive`):
  `batchPosterior`, `recursivePosterior`, `batchPosterior_succ`,
  `recursivePosterior_eq_batchPosterior`, `posterior_condIndep_control`.
* `main.tex:345-358` (`eq:bayesian_approx`, `eq:bayesian_predictive`): `predictiveFactor`.
* `main.tex:386-395` (`cor:expected_belief`, `eq:expected_belief`):
  `predictiveMarginal`, `futurePosterior`, `expectedFuturePosterior`,
  `expectedFuturePosterior_eq_prior`.
-/

public section

namespace Papers.arxiv_2502_09918

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

section DensitiesAndHorizon

variable {Θ X U : Type*}

/-- A controlled Markov transition density `f x u θ x'` gives a normalized
`InformationTheory.IsProbDensity` wrt `ν` with pointwise nonnegative values for every state `x`,
control `u`, and parameter `θ`. -/
def IsControlledMarkovDensity [MeasurableSpace X] (ν : Measure X)
    (f : X → U → Θ → X → ℝ) : Prop :=
  (∀ x u θ, InformationTheory.IsProbDensity ν (f x u θ)) ∧
    (∀ x u θ x', 0 ≤ f x u θ x')

@[simp]
lemma isControlledMarkovDensity_iff [MeasurableSpace X] (ν : Measure X)
    (f : X → U → Θ → X → ℝ) :
    IsControlledMarkovDensity ν f ↔
      (∀ x u θ, InformationTheory.IsProbDensity ν (f x u θ)) ∧
        (∀ x u θ x', 0 ≤ f x u θ x') :=
  (Iff.rfl)

lemma IsControlledMarkovDensity.isProbDensity [MeasurableSpace X] {ν : Measure X}
    {f : X → U → Θ → X → ℝ} (hf : IsControlledMarkovDensity ν f) (x : X) (u : U) (θ : Θ) :
    InformationTheory.IsProbDensity ν (f x u θ) :=
  hf.1 x u θ

lemma IsControlledMarkovDensity.nonneg [MeasurableSpace X] {ν : Measure X}
    {f : X → U → Θ → X → ℝ} (hf : IsControlledMarkovDensity ν f)
    (x : X) (u : U) (θ : Θ) (x' : X) :
    0 ≤ f x u θ x' :=
  hf.2 x u θ x'

/-- Bridge to canonical `ProbabilityTheory.IsMarkovTransitionDensity` for fixed control `u` and
parameter `θ` whenever `(x, x') ↦ f x u θ x'` is jointly measurable. -/
theorem IsControlledMarkovDensity.toTransitionDensity [MeasurableSpace X] {ν : Measure X}
    {f : X → U → Θ → X → ℝ} (hf : IsControlledMarkovDensity ν f)
    (hf_meas : ∀ u θ, Measurable (fun p : X × X => f p.1 u θ p.2))
    (u : U) (θ : Θ) :
    ProbabilityTheory.IsMarkovTransitionDensity ν (fun x' x => f x u θ x') := by
  refine (ProbabilityTheory.isMarkovTransitionDensity_iff).mpr ⟨?_, ?_, ?_, ?_⟩
  · exact (hf_meas u θ).comp measurable_swap
  · intro x' x; exact hf.nonneg x u θ x'
  · intro x; exact (hf.isProbDensity x u θ).integrable
  · intro x; exact (hf.isProbDensity x u θ).integral_eq_one

/-- Finite-horizon receding cost `J(x_{t:t+N}, u_{t:t+N-1})` from terminal cost `ϕ` and stage
costs `ℓ_k`. -/
def horizonCost (ϕ : X → ℝ) (ℓ : ℕ → X → U → ℝ) (t N : ℕ)
    (x : ℕ → X) (u : ℕ → U) : ℝ :=
  ϕ (x (t + N)) + ∑ k ∈ Finset.Ico t (t + N), ℓ k (x k) (u k)

lemma horizonCost_def (ϕ : X → ℝ) (ℓ : ℕ → X → U → ℝ) (t N : ℕ)
    (x : ℕ → X) (u : ℕ → U) :
    horizonCost ϕ ℓ t N x u =
      ϕ (x (t + N)) + ∑ k ∈ Finset.Ico t (t + N), ℓ k (x k) (u k) :=
  (rfl)

end DensitiesAndHorizon

section RecursiveBayes

variable {Θ X U : Type*}

/-- Joint transition likelihood across steps `0, ..., t` along state trajectory `x` and
control sequence `u`. -/
def historyLikelihood (f : X → U → Θ → X → ℝ) (t : ℕ)
    (x : ℕ → X) (u : ℕ → U) (θ : Θ) : ℝ :=
  ∏ s ∈ Finset.range (t + 1), f (x s) (u s) θ (x (s + 1))

lemma historyLikelihood_def (f : X → U → Θ → X → ℝ) (t : ℕ)
    (x : ℕ → X) (u : ℕ → U) (θ : Θ) :
    historyLikelihood f t x u θ =
      ∏ s ∈ Finset.range (t + 1), f (x s) (u s) θ (x (s + 1)) :=
  (rfl)

@[simp]
lemma historyLikelihood_zero (f : X → U → Θ → X → ℝ) (x : ℕ → X) (u : ℕ → U) (θ : Θ) :
    historyLikelihood f 0 x u θ = f (x 0) (u 0) θ (x 1) := by
  simp [historyLikelihood_def]

@[simp]
lemma historyLikelihood_succ (f : X → U → Θ → X → ℝ) (t : ℕ) (x : ℕ → X) (u : ℕ → U) (θ : Θ) :
    historyLikelihood f (t + 1) x u θ =
      historyLikelihood f t x u θ * f (x (t + 1)) (u (t + 1)) θ (x (t + 2)) := by
  simp [historyLikelihood_def, Finset.prod_range_succ]

/-- Unnormalized posterior density `b₀(θ) * ∏_{s < t} f(x_{s+1} | x_s, u_s, θ)` after `t`
observed state transitions (`b_0` at `t = 0`, `b_{t+1}` conditioned on `ξ_{0:t}, x_{t+1}`). -/
def batchUnnormPosterior (b₀ : Θ → ℝ) (f : X → U → Θ → X → ℝ) :
    ℕ → (ℕ → X) → (ℕ → U) → Θ → ℝ
  | 0, _, _, θ => b₀ θ
  | t + 1, x, u, θ => b₀ θ * historyLikelihood f t x u θ

lemma batchUnnormPosterior_zero (b₀ : Θ → ℝ) (f : X → U → Θ → X → ℝ)
    (x : ℕ → X) (u : ℕ → U) (θ : Θ) :
    batchUnnormPosterior b₀ f 0 x u θ = b₀ θ :=
  (rfl)

lemma batchUnnormPosterior_succ (b₀ : Θ → ℝ) (f : X → U → Θ → X → ℝ)
    (t : ℕ) (x : ℕ → X) (u : ℕ → U) (θ : Θ) :
    batchUnnormPosterior b₀ f (t + 1) x u θ =
      batchUnnormPosterior b₀ f t x u θ * f (x t) (u t) θ (x (t + 1)) := by
  cases t with
  | zero => simp [batchUnnormPosterior]
  | succ t => simp [batchUnnormPosterior, mul_assoc]

lemma batchUnnormPosterior_add_one (b₀ : Θ → ℝ) (f : X → U → Θ → X → ℝ)
    (t : ℕ) (x : ℕ → X) (u : ℕ → U) (θ : Θ) :
    batchUnnormPosterior b₀ f (t + 1) x u θ = b₀ θ * historyLikelihood f t x u θ :=
  (rfl)

/-- Normalized batch Bayesian posterior density `b_t(θ)` wrt prior measure `μ`. -/
noncomputable def batchPosterior [MeasurableSpace Θ] (μ : Measure Θ) (b₀ : Θ → ℝ)
    (f : X → U → Θ → X → ℝ) (t : ℕ) (x : ℕ → X) (u : ℕ → U) (θ : Θ) : ℝ :=
  batchUnnormPosterior b₀ f t x u θ / ∫ ϑ, batchUnnormPosterior b₀ f t x u ϑ ∂μ

lemma batchPosterior_def [MeasurableSpace Θ] (μ : Measure Θ) (b₀ : Θ → ℝ)
    (f : X → U → Θ → X → ℝ) (t : ℕ) (x : ℕ → X) (u : ℕ → U) (θ : Θ) :
    batchPosterior μ b₀ f t x u θ =
      batchUnnormPosterior b₀ f t x u θ / ∫ ϑ, batchUnnormPosterior b₀ f t x u ϑ ∂μ :=
  (rfl)

/-- Single-step normalized Bayesian posterior update `b'(θ) ∝ b(θ) f(x_next | x_curr, u_curr, θ)`.
-/
noncomputable def bayesUpdateStep [MeasurableSpace Θ] (μ : Measure Θ)
    (f : X → U → Θ → X → ℝ) (b : Θ → ℝ) (x_curr : X) (u_curr : U) (x_next : X)
    (θ : Θ) : ℝ :=
  (b θ * f x_curr u_curr θ x_next) / ∫ ϑ, b ϑ * f x_curr u_curr ϑ x_next ∂μ

lemma bayesUpdateStep_def [MeasurableSpace Θ] (μ : Measure Θ) (f : X → U → Θ → X → ℝ)
    (b : Θ → ℝ) (x_curr : X) (u_curr : U) (x_next : X) (θ : Θ) :
    bayesUpdateStep μ f b x_curr u_curr x_next θ =
      (b θ * f x_curr u_curr θ x_next) / ∫ ϑ, b ϑ * f x_curr u_curr ϑ x_next ∂μ :=
  (rfl)

/-- Recursive Bayesian posterior density defined iteratively by `bayesUpdateStep`. -/
noncomputable def recursivePosterior [MeasurableSpace Θ] (μ : Measure Θ) (b₀ : Θ → ℝ)
    (f : X → U → Θ → X → ℝ) : ℕ → (ℕ → X) → (ℕ → U) → Θ → ℝ
  | 0, _, _, θ => b₀ θ
  | t + 1, x, u, θ =>
      bayesUpdateStep μ f (recursivePosterior μ b₀ f t x u) (x t) (u t) (x (t + 1)) θ

@[simp]
lemma recursivePosterior_zero [MeasurableSpace Θ] (μ : Measure Θ) (b₀ : Θ → ℝ)
    (f : X → U → Θ → X → ℝ) (x : ℕ → X) (u : ℕ → U) (θ : Θ) :
    recursivePosterior μ b₀ f 0 x u θ = b₀ θ :=
  (rfl)

@[simp]
lemma recursivePosterior_succ [MeasurableSpace Θ] (μ : Measure Θ) (b₀ : Θ → ℝ)
    (f : X → U → Θ → X → ℝ) (t : ℕ) (x : ℕ → X) (u : ℕ → U) (θ : Θ) :
    recursivePosterior μ b₀ f (t + 1) x u θ =
      bayesUpdateStep μ f (recursivePosterior μ b₀ f t x u) (x t) (u t) (x (t + 1)) θ :=
  (rfl)

/-- One-step recursion for the normalized batch Bayesian posterior (`lem:recursive_bayesian`,
`eq:bayesian_recursive`): dividing out the step-`t` marginal constant shows
`b_{t+1}(θ) = bayesUpdateStep μ f b_t (x t) (u t) (x (t+1)) θ`. -/
theorem batchPosterior_succ [MeasurableSpace Θ] (μ : Measure Θ) (b₀ : Θ → ℝ)
    (f : X → U → Θ → X → ℝ) (t : ℕ) (x : ℕ → X) (u : ℕ → U)
    (hz_t : ∫ ϑ, batchUnnormPosterior b₀ f t x u ϑ ∂μ ≠ 0)
    (hz_succ : ∫ ϑ, batchUnnormPosterior b₀ f (t + 1) x u ϑ ∂μ ≠ 0) (θ : Θ) :
    batchPosterior μ b₀ f (t + 1) x u θ =
      bayesUpdateStep μ f (batchPosterior μ b₀ f t x u) (x t) (u t) (x (t + 1)) θ := by
  have hden :
      ∫ ϑ, batchPosterior μ b₀ f t x u ϑ * f (x t) (u t) ϑ (x (t + 1)) ∂μ =
        (∫ ϑ, batchUnnormPosterior b₀ f (t + 1) x u ϑ ∂μ) /
          (∫ ϑ, batchUnnormPosterior b₀ f t x u ϑ ∂μ) := by
    have hfun :
        (fun ϑ => batchPosterior μ b₀ f t x u ϑ * f (x t) (u t) ϑ (x (t + 1))) =
          fun ϑ =>
            (∫ ϑ', batchUnnormPosterior b₀ f t x u ϑ' ∂μ)⁻¹ *
              batchUnnormPosterior b₀ f (t + 1) x u ϑ := by
      ext ϑ
      rw [batchPosterior_def, batchUnnormPosterior_succ]
      ring
    rw [hfun, integral_const_mul, div_eq_inv_mul]
  rw [batchPosterior_def, bayesUpdateStep_def, hden, batchPosterior_def,
    batchUnnormPosterior_succ]
  field_simp [hz_t, hz_succ]

/-- Full equivalence between recursive and batch Bayesian posteriors at every step `t`, assuming
nonvanishing marginal normalizations at steps `0..t`. -/
theorem recursivePosterior_eq_batchPosterior [MeasurableSpace Θ] (μ : Measure Θ) (b₀ : Θ → ℝ)
    (f : X → U → Θ → X → ℝ) (hb₀ : ∫ ϑ, b₀ ϑ ∂μ = 1) (t : ℕ) (x : ℕ → X) (u : ℕ → U)
    (hz : ∀ s ≤ t, ∫ ϑ, batchUnnormPosterior b₀ f s x u ϑ ∂μ ≠ 0) (θ : Θ) :
    recursivePosterior μ b₀ f t x u θ = batchPosterior μ b₀ f t x u θ := by
  induction t generalizing θ with
  | zero =>
    simp [recursivePosterior_zero, batchPosterior_def, batchUnnormPosterior_zero, hb₀]
  | succ t ih =>
    have ih_fun : recursivePosterior μ b₀ f t x u = batchPosterior μ b₀ f t x u :=
      funext fun ϑ => ih (fun s hs => hz s (Nat.le_succ_of_le hs)) ϑ
    rw [recursivePosterior_succ, ih_fun]
    exact (batchPosterior_succ μ b₀ f t x u
      (hz t (Nat.le_succ t)) (hz (t + 1) le_rfl) θ).symm

/-- Kernel-level Bayesian invariance under causal controls: if observation history `Y` has
observation kernel `κ : Kernel Θ 𝓨` and control `U` is generated causally from history via
`κ_ctrl : Kernel 𝓨 𝓤` (conditionally independent of `Θ` given `Y`), then the joint posterior
`((Kernel.id ×ₖ κ_ctrl) ∘ₖ κ)†μ` given `(y, u)` equals the history-only posterior `(κ†μ) y`
almost everywhere. -/
theorem posterior_condIndep_control {𝓨 𝓤 : Type*}
    [MeasurableSpace Θ] [MeasurableSpace 𝓨] [MeasurableSpace 𝓤]
    [StandardBorelSpace Θ] [Nonempty Θ]
    (μ : Measure Θ) [IsFiniteMeasure μ] (κ : Kernel Θ 𝓨) [IsMarkovKernel κ]
    (κ_ctrl : Kernel 𝓨 𝓤) [IsMarkovKernel κ_ctrl] :
    ((Kernel.id ×ₖ κ_ctrl) ∘ₖ κ)†μ =ᵐ[(Kernel.id ×ₖ κ_ctrl) ∘ₘ κ ∘ₘ μ]
      Kernel.prodMkRight 𝓤 (κ†μ) := by
  rw [Measure.comp_assoc (η := Kernel.id ×ₖ κ_ctrl) (κ := κ) (μ := μ)]
  refine (ae_eq_posterior_of_compProd_eq (κ := (Kernel.id ×ₖ κ_ctrl) ∘ₖ κ)
    (η := Kernel.prodMkRight 𝓤 (κ†μ)) ?_).symm
  rw [← Measure.comp_assoc]
  refine Measure.ext_prod fun {s t} hs ht => ?_
  rw [Measure.compProd_apply_prod hs ht]
  rw [Measure.map_apply measurable_swap (hs.prod ht), Set.preimage_swap_prod]
  rw [Measure.compProd_apply_prod ht hs]
  have hlhs :
      ∫⁻ p in s, (Kernel.prodMkRight 𝓤 (κ†μ)) p t ∂((Kernel.id ×ₖ κ_ctrl) ∘ₘ (κ ∘ₘ μ)) =
        ∫⁻ y, κ_ctrl y (Prod.mk y ⁻¹' s) * (κ†μ) y t ∂(κ ∘ₘ μ) := by
    rw [← lintegral_indicator hs]
    change ∫⁻ p, s.indicator (fun p => (Kernel.prodMkRight 𝓤 (κ†μ)) p t) p
        ∂((κ ∘ₘ μ).bind (Kernel.id ×ₖ κ_ctrl)) = _
    rw [Measure.lintegral_bind (Kernel.aemeasurable _)
      ((Kernel.measurable_coe _ ht).indicator hs).aemeasurable]
    refine lintegral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [Kernel.lintegral_id_prod]
    · have hfun :
          (fun u => s.indicator (fun a => ((Kernel.prodMkRight 𝓤 (κ†μ)) a) t) (y, u)) =
            (Prod.mk y ⁻¹' s).indicator (fun _ => (κ†μ) y t) := by
        ext u
        by_cases hu : (y, u) ∈ s
        · simp [hu]
        · simp [hu]
      rw [hfun, lintegral_indicator (measurable_prodMk_left hs), setLIntegral_const,
        mul_comm]
    · exact (Kernel.measurable_coe _ ht).indicator hs
  have hrhs :
      ∫⁻ θ in t, ((Kernel.id ×ₖ κ_ctrl) ∘ₖ κ) θ s ∂μ =
        ∫⁻ y, κ_ctrl y (Prod.mk y ⁻¹' s) * (κ†μ) y t ∂(κ ∘ₘ μ) := by
    classical
    have hcomp_s :
        ∀ θ, ((Kernel.id ×ₖ κ_ctrl) ∘ₖ κ) θ s = ∫⁻ y, κ_ctrl y (Prod.mk y ⁻¹' s) ∂κ θ := by
      intro θ
      rw [Kernel.comp_apply' _ _ _ hs]
      refine lintegral_congr_ae (ae_of_all _ fun y => Kernel.id_prod_apply' κ_ctrl y hs)
    simp_rw [hcomp_s]
    have hmeas_eq : (fun y : 𝓨 => κ_ctrl y (Prod.mk y ⁻¹' s)) =
        fun y => (Kernel.id ×ₖ κ_ctrl) y s := by
      ext y
      exact (Kernel.id_prod_apply' κ_ctrl y hs).symm
    have hmeas : Measurable fun y : 𝓨 => κ_ctrl y (Prod.mk y ⁻¹' s) := by
      rw [hmeas_eq]
      exact Kernel.measurable_coe _ hs
    have h_inner :
        ∫⁻ θ in t, ∫⁻ y, κ_ctrl y (Prod.mk y ⁻¹' s) ∂κ θ ∂μ =
          ∫⁻ p : Θ × 𝓨,
            (if p.1 ∈ t then κ_ctrl p.2 (Prod.mk p.2 ⁻¹' s) else 0) ∂(μ ⊗ₘ κ) := by
      rw [← lintegral_indicator ht, Measure.lintegral_compProd]
      · refine lintegral_congr_ae (ae_of_all _ fun θ => ?_)
        by_cases hθ : θ ∈ t <;> simp [hθ]
      · exact Measurable.ite (measurable_fst ht) (hmeas.comp measurable_snd) measurable_const
    rw [h_inner]
    have hswap :
        ∫⁻ p : Θ × 𝓨, (if p.1 ∈ t then κ_ctrl p.2 (Prod.mk p.2 ⁻¹' s) else 0) ∂(μ ⊗ₘ κ) =
          ∫⁻ q : 𝓨 × Θ, (if q.2 ∈ t then κ_ctrl q.1 (Prod.mk q.1 ⁻¹' s) else 0)
            ∂((μ ⊗ₘ κ).map Prod.swap) := by
      rw [lintegral_map _ measurable_swap]
      · rfl
      · exact Measurable.ite (measurable_snd ht) (hmeas.comp measurable_fst) measurable_const
    rw [hswap, ← compProd_posterior_eq_map_swap, Measure.lintegral_compProd]
    · refine lintegral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      have hfun :
          (fun θ : Θ => if θ ∈ t then κ_ctrl y (Prod.mk y ⁻¹' s) else 0) =
            t.indicator (fun _ => κ_ctrl y (Prod.mk y ⁻¹' s)) := by
        ext θ
        simp [Set.indicator_apply]
      rw [hfun, lintegral_indicator ht, setLIntegral_const]
    · exact Measurable.ite (measurable_snd ht) (hmeas.comp measurable_fst) measurable_const
  rw [hlhs, hrhs]

end RecursiveBayes

section PredictiveTower

variable {Θ X U : Type*}

/-- Multi-step future path transition density `∏_{ℓ=t}^{t+n} f(x_{ℓ+1} | x_ℓ, u_ℓ, θ)` over
`n + 1` future state realizations `y : Fin (n + 1) → X` starting from `x_init` at time `t`. -/
def pathDensity (f : X → U → Θ → X → ℝ) (x_init : X) (u : ℕ → U) (t : ℕ) :
    (n : ℕ) → Θ → (Fin (n + 1) → X) → ℝ
  | 0, θ, y => f x_init (u t) θ (y 0)
  | n + 1, θ, y =>
      pathDensity f x_init u t n θ (fun j => y j.castSucc) *
        f (y (Fin.last n).castSucc) (u (t + n + 1)) θ (y (Fin.last (n + 1)))

lemma pathDensity_zero (f : X → U → Θ → X → ℝ) (x_init : X) (u : ℕ → U) (t : ℕ)
    (θ : Θ) (y : Fin 1 → X) :
    pathDensity f x_init u t 0 θ y = f x_init (u t) θ (y 0) :=
  (rfl)

lemma pathDensity_succ (f : X → U → Θ → X → ℝ) (x_init : X) (u : ℕ → U) (t n : ℕ)
    (θ : Θ) (y : Fin (n + 2) → X) :
    pathDensity f x_init u t (n + 1) θ y =
      pathDensity f x_init u t n θ (fun j => y j.castSucc) *
        f (y (Fin.last n).castSucc) (u (t + n + 1)) θ (y (Fin.last (n + 1))) :=
  (rfl)

private lemma pathDensity_nonneg [MeasurableSpace X] {ν : Measure X}
    {f : X → U → Θ → X → ℝ} (hf : IsControlledMarkovDensity ν f)
    (x_init : X) (u : ℕ → U) (t n : ℕ) (θ : Θ) (y : Fin (n + 1) → X) :
    0 ≤ pathDensity f x_init u t n θ y := by
  induction n with
  | zero => exact hf.nonneg x_init (u t) θ (y 0)
  | succ n ih =>
    rw [pathDensity_succ]
    exact mul_nonneg (ih _) (hf.nonneg _ _ _ _)

private lemma measurable_pathDensity [MeasurableSpace X] {f : X → U → Θ → X → ℝ}
    (hf_meas : ∀ u θ, Measurable (fun p : X × X => f p.1 u θ p.2))
    (x_init : X) (u : ℕ → U) (t n : ℕ) (θ : Θ) :
    Measurable (pathDensity f x_init u t n θ) := by
  induction n with
  | zero =>
    change Measurable fun y : Fin 1 → X => f x_init (u t) θ (y 0)
    have hf_init : Measurable (f x_init (u t) θ) :=
      (hf_meas (u t) θ).comp (measurable_const.prodMk measurable_id)
    exact hf_init.comp (measurable_pi_apply 0)
  | succ n ih =>
    have h1 : Measurable fun y : Fin (n + 2) → X =>
        pathDensity f x_init u t n θ (fun j => y j.castSucc) :=
      ih.comp (measurable_pi_iff.mpr fun j => measurable_pi_apply j.castSucc)
    have hpair : Measurable fun y : Fin (n + 2) → X =>
        (y (Fin.last n).castSucc, y (Fin.last (n + 1))) :=
      (measurable_pi_apply (Fin.last n).castSucc).prodMk (measurable_pi_apply (Fin.last (n + 1)))
    have h2 : Measurable fun y : Fin (n + 2) → X =>
        f (y (Fin.last n).castSucc) (u (t + n + 1)) θ (y (Fin.last (n + 1))) :=
      (hf_meas (u (t + n + 1)) θ).comp hpair
    change Measurable fun y : Fin (n + 2) → X =>
      pathDensity f x_init u t n θ (fun j => y j.castSucc) *
        f (y (Fin.last n).castSucc) (u (t + n + 1)) θ (y (Fin.last (n + 1)))
    exact h1.mul h2

private lemma lintegral_pathDensity_eq_one [MeasurableSpace X] (ν : Measure X) [SigmaFinite ν]
    {f : X → U → Θ → X → ℝ} (hf : IsControlledMarkovDensity ν f)
    (hf_meas : ∀ u θ, Measurable (fun p : X × X => f p.1 u θ p.2))
    (x_init : X) (u : ℕ → U) (t : ℕ) (θ : Θ) :
    ∀ m : ℕ,
      ∫⁻ y : Fin (m + 1) → X, ENNReal.ofReal (pathDensity f x_init u t m θ y)
        ∂(Measure.pi fun _ : Fin (m + 1) => ν) = 1
  | 0 => by
    have hmp := measurePreserving_funUnique ν (Fin 1)
    let e := MeasurableEquiv.funUnique (Fin 1) X
    have hcomp := hmp.lintegral_comp_emb e.measurableEmbedding
      (fun x => ENNReal.ofReal (f x_init (u t) θ x))
    have hrew :
        ∫⁻ y : Fin 1 → X, ENNReal.ofReal (pathDensity f x_init u t 0 θ y)
            ∂(Measure.pi fun _ : Fin 1 => ν) =
          ∫⁻ y : Fin 1 → X, ENNReal.ofReal (f x_init (u t) θ (e y))
            ∂(Measure.pi fun _ : Fin 1 => ν) := by
      refine lintegral_congr_ae (ae_of_all _ fun y => ?_)
      change ENNReal.ofReal (f x_init (u t) θ (y 0)) =
        ENNReal.ofReal (f x_init (u t) θ (y default))
      rw [Subsingleton.elim (0 : Fin 1) default]
    refine hrew.trans (hcomp.trans ?_)
    have hprob := hf.isProbDensity x_init (u t) θ
    rw [← ofReal_integral_eq_lintegral_ofReal hprob.integrable
      (ae_of_all _ (hf.nonneg x_init (u t) θ)), hprob.integral_eq_one, ENNReal.ofReal_one]
  | m + 1 => by
    have ih := lintegral_pathDensity_eq_one ν hf hf_meas x_init u t θ m
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) => ν) (Fin.last (m + 1))
    have hsymm := hmp.symm
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ => X) (Fin.last (m + 1))).symm
    have hcomp := hsymm.lintegral_comp_emb e.measurableEmbedding
      (fun y => ENNReal.ofReal (pathDensity f x_init u t (m + 1) θ y))
    rw [← hcomp]
    have h_eq :
        (fun p : X × (Fin (m + 1) → X) =>
            ENNReal.ofReal (pathDensity f x_init u t (m + 1) θ (e p))) =
          fun p : X × (Fin (m + 1) → X) =>
            ENNReal.ofReal (pathDensity f x_init u t m θ p.2) *
              ENNReal.ofReal (f (p.2 (Fin.last m)) (u (t + m + 1)) θ p.1) := by
      ext ⟨x_last, y_pref⟩
      simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
        pathDensity_succ]
      have hsnoc := @Fin.insertNth_last' (m + 1) X x_last y_pref
      have hpref :
          (fun j : Fin (m + 1) =>
              @Fin.insertNth (m + 1) (fun _ => X) (Fin.last (m + 1)) x_last y_pref j.castSucc) =
            y_pref := by
        rw [hsnoc]
        ext j
        simp
      have hlast_prev :
          @Fin.insertNth (m + 1) (fun _ => X) (Fin.last (m + 1)) x_last y_pref
              (Fin.last m).castSucc = y_pref (Fin.last m) :=
        congrFun hpref (Fin.last m)
      have hlast :
          @Fin.insertNth (m + 1) (fun _ => X) (Fin.last (m + 1)) x_last y_pref
              (Fin.last (m + 1)) = x_last := by
        rw [hsnoc]
        simp
      rw [hpref, hlast_prev, hlast]
      exact ENNReal.ofReal_mul (pathDensity_nonneg hf x_init u t m θ y_pref)
    rw [h_eq, MeasureTheory.lintegral_prod_symm]
    · have h_inner :
          ∀ y_pref : Fin (m + 1) → X,
            ∫⁻ x_last : X,
              ENNReal.ofReal (pathDensity f x_init u t m θ y_pref) *
                ENNReal.ofReal (f (y_pref (Fin.last m)) (u (t + m + 1)) θ x_last) ∂ν =
              ENNReal.ofReal (pathDensity f x_init u t m θ y_pref) := by
        intro y_pref
        have hf_step : Measurable (f (y_pref (Fin.last m)) (u (t + m + 1)) θ) :=
          (hf_meas (u (t + m + 1)) θ).comp (measurable_const.prodMk measurable_id)
        rw [lintegral_const_mul _ hf_step.ennreal_ofReal]
        have hprob := hf.isProbDensity (y_pref (Fin.last m)) (u (t + m + 1)) θ
        rw [← ofReal_integral_eq_lintegral_ofReal hprob.integrable
          (ae_of_all _ (hf.nonneg (y_pref (Fin.last m)) (u (t + m + 1)) θ)),
          hprob.integral_eq_one, ENNReal.ofReal_one, mul_one]
      simp_rw [h_inner]
      exact ih
    · refine ((measurable_pathDensity hf_meas x_init u t m θ).comp
        measurable_snd).ennreal_ofReal.aemeasurable.mul ?_
      have hpair : Measurable fun p : X × (Fin (m + 1) → X) => (p.2 (Fin.last m), p.1) :=
        ((measurable_pi_apply (Fin.last m)).comp measurable_snd).prodMk measurable_fst
      exact ((hf_meas (u (t + m + 1)) θ).comp hpair).ennreal_ofReal.aemeasurable

/-- Multi-step path densities are integrable over `(Fin (n + 1) → X)` under `Measure.pi`. -/
lemma integrable_pathDensity [MeasurableSpace X] (ν : Measure X) [SigmaFinite ν]
    {f : X → U → Θ → X → ℝ} (hf : IsControlledMarkovDensity ν f)
    (hf_meas : ∀ u θ, Measurable (fun p : X × X => f p.1 u θ p.2))
    (x_init : X) (u : ℕ → U) (t n : ℕ) (θ : Θ) :
    Integrable (pathDensity f x_init u t n θ) (Measure.pi fun _ : Fin (n + 1) => ν) := by
  refine ⟨(measurable_pathDensity hf_meas x_init u t n θ).aestronglyMeasurable, ?_⟩
  have heq :
      (fun y => ‖pathDensity f x_init u t n θ y‖ₑ) =
        fun y => ENNReal.ofReal (pathDensity f x_init u t n θ y) := by
    ext y
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (pathDensity_nonneg hf x_init u t n θ y)]
  rw [HasFiniteIntegral, heq, lintegral_pathDensity_eq_one ν hf hf_meas x_init u t θ n]
  exact ENNReal.one_lt_top

/-- Multi-step path densities integrate to `1` over `(Fin (n + 1) → X)` under the product
measure `Measure.pi (fun _ => ν)`. -/
theorem integral_pathDensity_eq_one [MeasurableSpace X] (ν : Measure X) [SigmaFinite ν]
    {f : X → U → Θ → X → ℝ} (hf : IsControlledMarkovDensity ν f)
    (hf_meas : ∀ u θ, Measurable (fun p : X × X => f p.1 u θ p.2))
    (x_init : X) (u : ℕ → U) (t n : ℕ) (θ : Θ) :
    ∫ y : Fin (n + 1) → X, pathDensity f x_init u t n θ y
        ∂(Measure.pi fun _ : Fin (n + 1) => ν) = 1 := by
  have h_eq := ofReal_integral_eq_lintegral_ofReal
    (integrable_pathDensity ν hf hf_meas x_init u t n θ)
    (ae_of_all _ (pathDensity_nonneg hf x_init u t n θ))
  rw [lintegral_pathDensity_eq_one ν hf hf_meas x_init u t θ n,
    ← ENNReal.ofReal_one] at h_eq
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg (pathDensity_nonneg hf x_init u t n θ)) zero_le_one).mp h_eq

/-- Marginal predictive density `p(x_{t+1:t+n+1} | ξ_{0:t}, u_{t:t+n})` integrated over `θ ~ b_t`.
-/
noncomputable def predictiveMarginal [MeasurableSpace Θ] (μ : Measure Θ)
    (b_t : Θ → ℝ) (f : X → U → Θ → X → ℝ) (x_init : X) (u : ℕ → U) (t n : ℕ)
    (y : Fin (n + 1) → X) : ℝ :=
  ∫ ϑ, b_t ϑ * pathDensity f x_init u t n ϑ y ∂μ

lemma predictiveMarginal_def [MeasurableSpace Θ] (μ : Measure Θ)
    (b_t : Θ → ℝ) (f : X → U → Θ → X → ℝ) (x_init : X) (u : ℕ → U) (t n : ℕ)
    (y : Fin (n + 1) → X) :
    predictiveMarginal μ b_t f x_init u t n y =
      ∫ ϑ, b_t ϑ * pathDensity f x_init u t n ϑ y ∂μ :=
  (rfl)

/-- Future posterior density `b_{t+n+1}(θ)` given future realizations `y = x_{t+1:t+n+1}`. -/
noncomputable def futurePosterior [MeasurableSpace Θ] (μ : Measure Θ)
    (b_t : Θ → ℝ) (f : X → U → Θ → X → ℝ) (x_init : X) (u : ℕ → U) (t n : ℕ)
    (y : Fin (n + 1) → X) (θ : Θ) : ℝ :=
  (b_t θ * pathDensity f x_init u t n θ y) / predictiveMarginal μ b_t f x_init u t n y

/-- Expected future posterior `E_{x_{t+1:k+1}}[b_{k+1}(θ) | ξ_{0:t}, u_{t+1:k}]`
(`eq:expected_belief`, `main.tex:390`). -/
noncomputable def expectedFuturePosterior [MeasurableSpace Θ] [MeasurableSpace X]
    (μ : Measure Θ) (ν : Measure X) (b_t : Θ → ℝ) (f : X → U → Θ → X → ℝ)
    (x_init : X) (u : ℕ → U) (t n : ℕ) (θ : Θ) : ℝ :=
  ∫ y : Fin (n + 1) → X,
    predictiveMarginal μ b_t f x_init u t n y * futurePosterior μ b_t f x_init u t n y θ
      ∂(Measure.pi fun _ : Fin (n + 1) => ν)

/-- Tower-property collapse of `eq:expected_belief` (`main.tex:390`): the expectation of the
normalized future posterior `b_{t+n+1}(θ)` under the marginal predictive distribution over
`x_{t+1:t+n+1}` equals `b_t(θ)` identically (independent of future planned controls `u_{t+1:k}`).
-/
theorem expectedFuturePosterior_eq_prior [MeasurableSpace Θ] [MeasurableSpace X]
    (μ : Measure Θ) (ν : Measure X) [SigmaFinite ν]
    {b_t : Θ → ℝ} {f : X → U → Θ → X → ℝ}
    (hf : IsControlledMarkovDensity ν f)
    (hf_meas : ∀ u θ, Measurable (fun p : X × X => f p.1 u θ p.2))
    (x_init : X) (u : ℕ → U) (t n : ℕ) (θ : Θ)
    (h_pos : ∀ y : Fin (n + 1) → X,
      predictiveMarginal μ b_t f x_init u t n y ≠ 0 ∨
        b_t θ * pathDensity f x_init u t n θ y = 0) :
    expectedFuturePosterior μ ν b_t f x_init u t n θ = b_t θ := by
  have hcongr :
      (fun y : Fin (n + 1) → X =>
          predictiveMarginal μ b_t f x_init u t n y * futurePosterior μ b_t f x_init u t n y θ) =
        fun y => b_t θ * pathDensity f x_init u t n θ y := by
    ext y
    rw [futurePosterior]
    rcases h_pos y with hne | h0
    · exact mul_div_cancel₀ _ hne
    · simp [h0]
  rw [expectedFuturePosterior, hcongr, integral_const_mul,
    integral_pathDensity_eq_one ν hf hf_meas x_init u t n θ, mul_one]

/-- Predictive update factor
`E_{θ̄ ~ b_t, x_{k+1} ~ f(· | x_t, u_{t:k}, θ̄)}[f(x_{k+1} | x_t, u_{t:k}, θ)]`
appearing on the right-hand side of `thm:predictive_belief` (`eq:bayesian_predictive`,
`main.tex:357`). -/
noncomputable def predictiveFactor [MeasurableSpace Θ] [MeasurableSpace X]
    (μ : Measure Θ) (ν : Measure X) (b_t : Θ → ℝ)
    (f_step : X → Θ → ℝ) (θ : Θ) : ℝ :=
  ∫ θbar, b_t θbar * (∫ x, f_step x θ * f_step x θbar ∂ν) ∂μ

lemma predictiveFactor_def [MeasurableSpace Θ] [MeasurableSpace X]
    (μ : Measure Θ) (ν : Measure X) (b_t : Θ → ℝ)
    (f_step : X → Θ → ℝ) (θ : Θ) :
    predictiveFactor μ ν b_t f_step θ =
      ∫ θbar, b_t θbar * (∫ x, f_step x θ * f_step x θbar ∂ν) ∂μ :=
  (rfl)

end PredictiveTower

end Papers.arxiv_2502_09918
