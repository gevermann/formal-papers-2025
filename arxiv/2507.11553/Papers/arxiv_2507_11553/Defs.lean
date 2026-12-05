module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiarash Firouzi, "Stochastic Dynamics of
   Ripple XRP for Cross-Border Settlement Optimization", arXiv:2507.11553 (v1),
   https://arxiv.org/abs/2507.11553v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.BrownianMotion.Geometric.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Probability.CDF

/-!
# Shared Definitions for XRP Stochastic Dynamics and Settlement Optimization

Shared types and core definitions for Sections 3.1–3.6 of Kiarash Firouzi, *"Stochastic Dynamics
of Ripple XRP for Cross-Border Settlement Optimization"* (`arXiv:2507.11553v1`,
`https://arxiv.org/abs/2507.11553v1`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2507_11553.compoundPoissonJump`, `Papers.arxiv_2507_11553.jumpProduct`, and
  `Papers.arxiv_2507_11553.jumpDiffusionPrice`: compound Poisson jump sum, multiplicative jump
  factor, and closed-form jump-diffusion spot price process built on
  `TauCeti.Probability.geometricBrownianMotion`.
* `Papers.arxiv_2507_11553.isFellerCondition` and
  `Papers.arxiv_2507_11553.hestonExpectedVariance`: Heston Feller boundary condition and
  analytical mean-reverting expected variance trajectory.
* `Papers.arxiv_2507_11553.Regime`, `Papers.arxiv_2507_11553.regimeEquivFin2`,
  `Papers.arxiv_2507_11553.regimeTransitionMatrix`,
  `Papers.arxiv_2507_11553.regimeStationaryDist`,
  `Papers.arxiv_2507_11553.regimeJumpDiffusionPrice`, and
  `Papers.arxiv_2507_11553.regimeReturnMixtureMeasure`: two-state HMM regime type, transition
  matrix, stationary distribution weights, regime-modulated jump-diffusion price, and Gaussian
  return mixture measure.
* `Papers.arxiv_2507_11553.latencyProcess`, `Papers.arxiv_2507_11553.liquidityProcess`,
  `Papers.arxiv_2507_11553.settlementSuccessProb`,
  `Papers.arxiv_2507_11553.settlementReliabilityBound`, and
  `Papers.arxiv_2507_11553.hedgedPortfolio`: corridor latency and liquidity processes, joint
  settlement success probability, analytical Gaussian reliability bound, and synthetic two-asset
  hedging portfolio.

## Source correspondence

* `sn-article.tex` (`arXiv:2507.11553v1`, `\section` `\label{sec3}`,
  Sections 3.1–3.6):
  * Section 3.1 (`\eqref{eq:xrp-jump}`, `\eqref{eq:xrp-solution}`): compound Poisson jump sum,
    multiplicative jump factor, and closed-form Merton jump-diffusion spot price process.
  * Section 3.2: Heston Feller condition and expected variance trajectory.
  * Section 3.3: two-state HMM regimes, transition matrix, stationary
    distribution, regime-modulated spot price, and conditional Gaussian return mixture measure.
  * Section 3.4: corridor settlement latency process, liquidity depth process, and settlement
    success probability.
  * Section 3.5 (`\begin{theorem}\label{th1}`): analytical Gaussian settlement reliability bound.
  * Section 3.6: synthetic two-asset hedging portfolio.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

namespace Papers.arxiv_2507_11553

/-! ### Section 3.1: Jump-Diffusion Definitions -/

/-- Compound Poisson jump sum `∑_{i=0}^{N-1} (Y i - 1)` for `N` jumps with magnitudes `Y`. -/
def compoundPoissonJump (Y : ℕ → ℝ) (N : ℕ) : ℝ := ∑ i ∈ Finset.range N, (Y i - 1)

/-- Multiplicative jump factor `∏_{i=0}^{N-1} Y i` for `N` jumps with multipliers `Y`. -/
def jumpProduct (Y : ℕ → ℝ) (N : ℕ) : ℝ := ∏ i ∈ Finset.range N, Y i

/-- Unfolding lemma for `compoundPoissonJump`. -/
theorem compoundPoissonJump_def (Y : ℕ → ℝ) (N : ℕ) :
    compoundPoissonJump Y N = ∑ i ∈ Finset.range N, (Y i - 1) := rfl

/-- Unfolding lemma for `jumpProduct`. -/
theorem jumpProduct_def (Y : ℕ → ℝ) (N : ℕ) :
    jumpProduct Y N = ∏ i ∈ Finset.range N, Y i := rfl

/-- With zero jumps, the compound Poisson sum vanishes. -/
@[simp] theorem compoundPoissonJump_zero (Y : ℕ → ℝ) : compoundPoissonJump Y 0 = 0 := by
  simp [compoundPoissonJump_def]

/-- With zero jumps, the multiplicative jump factor equals `1`. -/
@[simp] theorem jumpProduct_zero (Y : ℕ → ℝ) : jumpProduct Y 0 = 1 := by
  simp [jumpProduct_def]

/-- Adding one jump multiplies `jumpProduct` by `Y N`. -/
@[simp] theorem jumpProduct_succ (Y : ℕ → ℝ) (N : ℕ) :
    jumpProduct Y (N + 1) = jumpProduct Y N * Y N := by
  simp [jumpProduct_def, Finset.prod_range_succ]

/-- Adding one jump increments `compoundPoissonJump` by `Y N - 1`. -/
@[simp] theorem compoundPoissonJump_succ (Y : ℕ → ℝ) (N : ℕ) :
    compoundPoissonJump Y (N + 1) = compoundPoissonJump Y N + (Y N - 1) := by
  simp only [compoundPoissonJump_def, Finset.sum_range_succ]

/-- Closed-form jump-diffusion spot price at time `t` and sample `ω`, defined as the product of
`TauCeti.Probability.geometricBrownianMotion P₀ (μ + lam * κ) σ W t ω` and the multiplicative jump
factor `jumpProduct (fun i ↦ Y i ω) (N t ω)`, with continuous drift `μ`, jump intensity `lam`,
expected relative jump size `κ`, volatility `σ`, driving path `W`, jump count `N`, and jump
multipliers `Y`. -/
def jumpDiffusionPrice {Ω : Type*} (P₀ μ σ lam κ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (N : ℝ≥0 → Ω → ℕ) (Y : ℕ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  TauCeti.Probability.geometricBrownianMotion P₀ (μ + lam * κ) σ W t ω *
    jumpProduct (fun i ↦ Y i ω) (N t ω)

/-- Unfolding lemma for `jumpDiffusionPrice`. -/
theorem jumpDiffusionPrice_def {Ω : Type*} (P₀ μ σ lam κ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (N : ℝ≥0 → Ω → ℕ) (Y : ℕ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    jumpDiffusionPrice P₀ μ σ lam κ W N Y t ω =
      TauCeti.Probability.geometricBrownianMotion P₀ (μ + lam * κ) σ W t ω *
        jumpProduct (fun i ↦ Y i ω) (N t ω) := rfl

/-! ### Section 3.2: Heston Variance Definitions -/

/-- Feller boundary condition `ξ ^ 2 ≤ 2 * θ * ω` for a square-root variance process with long-run
variance `ω`, mean-reversion speed `θ`, and volatility of volatility `ξ`. -/
def isFellerCondition (ω θ ξ : ℝ) : Prop := ξ ^ 2 ≤ 2 * θ * ω

/-- Unfolding lemma for `isFellerCondition`. -/
theorem isFellerCondition_def (ω θ ξ : ℝ) : isFellerCondition ω θ ξ ↔ ξ ^ 2 ≤ 2 * θ * ω :=
  Iff.rfl

/-- Analytical expected variance trajectory `ω + (σ₀Sq - ω) * exp (-θ * t)` at time `t` for a
mean-reverting variance process with long-run variance `ω`, reversion speed `θ`, and initial
variance `σ₀Sq`. -/
def hestonExpectedVariance (ω θ σ₀Sq t : ℝ) : ℝ := ω + (σ₀Sq - ω) * Real.exp (-θ * t)

/-- Unfolding lemma for `hestonExpectedVariance`. -/
theorem hestonExpectedVariance_def (ω θ σ₀Sq t : ℝ) :
    hestonExpectedVariance ω θ σ₀Sq t = ω + (σ₀Sq - ω) * Real.exp (-θ * t) := rfl

/-! ### Section 3.3: Hidden Markov Model Regime Definitions -/

/-- Two-state latent operational regime type with states `stable` and `volatile`. -/
inductive Regime : Type
  /-- Low-volatility normal operational state. -/
  | stable
  /-- High-volatility stress operational state. -/
  | volatile
  deriving DecidableEq

/-- Canonical equivalence between `Regime` and `Fin 2`. -/
def regimeEquivFin2 : Regime ≃ Fin 2 where
  toFun
    | .stable => 0
    | .volatile => 1
  invFun i := if i = 0 then .stable else .volatile
  left_inv r := by cases r <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Finite type instance for `Regime` via `regimeEquivFin2`. -/
instance instFintypeRegime : Fintype Regime :=
  Fintype.ofEquiv (Fin 2) regimeEquivFin2.symm

/-- Discrete measurable space structure on `Regime`. -/
instance instMeasurableSpaceRegime : MeasurableSpace Regime := ⊤

/-- Singleton measurability for `Regime`. -/
instance instMeasurableSingletonClassRegime : MeasurableSingletonClass Regime := ⟨fun _ ↦ trivial⟩

/-- Universal quantification over `Regime` splits into `stable` and `volatile`. -/
theorem forall_regime_iff {P : Regime → Prop} :
    (∀ r : Regime, P r) ↔ P .stable ∧ P .volatile :=
  ⟨fun h ↦ ⟨h .stable, h .volatile⟩, fun ⟨h₁, h₂⟩ r ↦ by cases r <;> assumption⟩

/-- Sum over `Regime` decomposes into the `stable` and `volatile` summands. -/
theorem sum_regime {M : Type*} [AddCommMonoid M] (f : Regime → M) :
    ∑ r : Regime, f r = f .stable + f .volatile := by
  rw [← Equiv.sum_comp regimeEquivFin2.symm f, Fin.sum_univ_two]
  rfl

/-- Two-state transition matrix on `Regime` with rows `(1 - p₁₂, p₁₂)` at `.stable` and
`(p₂₁, 1 - p₂₁)` at `.volatile`, parameterized by real entries `p₁₂` and `p₂₁`. -/
def regimeTransitionMatrix (p₁₂ p₂₁ : ℝ) : Matrix Regime Regime ℝ :=
  Matrix.of fun r₁ r₂ ↦
    match r₁, r₂ with
    | .stable, .stable => 1 - p₁₂
    | .stable, .volatile => p₁₂
    | .volatile, .stable => p₂₁
    | .volatile, .volatile => 1 - p₂₁

/-- Entry evaluation lemma for `regimeTransitionMatrix` at `(.stable, .stable)`. -/
@[simp] theorem regimeTransitionMatrix_stable_stable (p₁₂ p₂₁ : ℝ) :
    regimeTransitionMatrix p₁₂ p₂₁ .stable .stable = 1 - p₁₂ := rfl

/-- Entry evaluation lemma for `regimeTransitionMatrix` at `(.stable, .volatile)`. -/
@[simp] theorem regimeTransitionMatrix_stable_volatile (p₁₂ p₂₁ : ℝ) :
    regimeTransitionMatrix p₁₂ p₂₁ .stable .volatile = p₁₂ := rfl

/-- Entry evaluation lemma for `regimeTransitionMatrix` at `(.volatile, .stable)`. -/
@[simp] theorem regimeTransitionMatrix_volatile_stable (p₁₂ p₂₁ : ℝ) :
    regimeTransitionMatrix p₁₂ p₂₁ .volatile .stable = p₂₁ := rfl

/-- Entry evaluation lemma for `regimeTransitionMatrix` at `(.volatile, .volatile)`. -/
@[simp] theorem regimeTransitionMatrix_volatile_volatile (p₁₂ p₂₁ : ℝ) :
    regimeTransitionMatrix p₁₂ p₂₁ .volatile .volatile = 1 - p₂₁ := rfl

/-- Stationary distribution weights on `Regime` for `regimeTransitionMatrix p₁₂ p₂₁`, assigning
`p₂₁ / (p₁₂ + p₂₁)` to `.stable` and `p₁₂ / (p₁₂ + p₂₁)` to `.volatile`. -/
def regimeStationaryDist (p₁₂ p₂₁ : ℝ) : Regime → ℝ
  | .stable => p₂₁ / (p₁₂ + p₂₁)
  | .volatile => p₁₂ / (p₁₂ + p₂₁)

/-- Value of `regimeStationaryDist` at `.stable`. -/
@[simp] theorem regimeStationaryDist_stable (p₁₂ p₂₁ : ℝ) :
    regimeStationaryDist p₁₂ p₂₁ .stable = p₂₁ / (p₁₂ + p₂₁) := rfl

/-- Value of `regimeStationaryDist` at `.volatile`. -/
@[simp] theorem regimeStationaryDist_volatile (p₁₂ p₂₁ : ℝ) :
    regimeStationaryDist p₁₂ p₂₁ .volatile = p₁₂ / (p₁₂ + p₂₁) := rfl

/-- Regime-modulated jump-diffusion spot price at time `t` and sample `ω`, evaluating
`jumpDiffusionPrice` at the regime `R t ω` with regime-dependent drift `μ`, volatility `σ`,
jump intensity `lam`, and expected relative jump size `κ`. -/
def regimeJumpDiffusionPrice {Ω : Type*} (P₀ : ℝ) (μ σ lam κ : Regime → ℝ)
    (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (Y : ℕ → Ω → ℝ)
    (R : ℝ≥0 → Ω → Regime) (t : ℝ≥0) (ω : Ω) : ℝ :=
  jumpDiffusionPrice P₀ (μ (R t ω)) (σ (R t ω)) (lam (R t ω)) (κ (R t ω)) W N Y t ω

/-- Unfolding lemma for `regimeJumpDiffusionPrice`. -/
theorem regimeJumpDiffusionPrice_def {Ω : Type*} (P₀ : ℝ) (μ σ lam κ : Regime → ℝ)
    (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (Y : ℕ → Ω → ℝ)
    (R : ℝ≥0 → Ω → Regime) (t : ℝ≥0) (ω : Ω) :
    regimeJumpDiffusionPrice P₀ μ σ lam κ W N Y R t ω =
      jumpDiffusionPrice P₀ (μ (R t ω)) (σ (R t ω)) (lam (R t ω)) (κ (R t ω)) W N Y t ω := rfl

/-- Two-state Gaussian mixture measure on `ℝ` combining `gaussianReal (μ_r r) (v_r r)` with
nonnegative weights `w r` over `r ∈ {.stable, .volatile}`. -/
def regimeReturnMixtureMeasure (w : Regime → ℝ≥0) (μ_r : Regime → ℝ)
    (v_r : Regime → ℝ≥0) : Measure ℝ :=
  (w .stable : ℝ≥0∞) • gaussianReal (μ_r .stable) (v_r .stable) +
    (w .volatile : ℝ≥0∞) • gaussianReal (μ_r .volatile) (v_r .volatile)

/-- Unfolding lemma for `regimeReturnMixtureMeasure`. -/
theorem regimeReturnMixtureMeasure_def (w : Regime → ℝ≥0) (μ_r : Regime → ℝ)
    (v_r : Regime → ℝ≥0) :
    regimeReturnMixtureMeasure w μ_r v_r =
      (w .stable : ℝ≥0∞) • gaussianReal (μ_r .stable) (v_r .stable) +
        (w .volatile : ℝ≥0∞) • gaussianReal (μ_r .volatile) (v_r .volatile) := rfl

/-! ### Sections 3.4–3.6: Latency, Liquidity, Settlement, and Hedging Definitions -/

/-- Settlement latency value `L₀ + α * (t : ℝ) + β * W_L t ω` at time `t` and sample `ω`, with
initial latency `L₀`, drift `α`, volatility coefficient `β`, and driving path `W_L`. -/
def latencyProcess {Ω : Type*} (L₀ α β : ℝ) (W_L : ℝ≥0 → Ω → ℝ) (t : ℝ≥0)
    (ω : Ω) : ℝ :=
  L₀ + α * (t : ℝ) + β * W_L t ω

/-- Liquidity depth value `Q₀ + γ * (t : ℝ) + δ * W_Q t ω` at time `t` and sample `ω`, with
initial liquidity `Q₀`, drift `γ`, volatility coefficient `δ`, and driving path `W_Q`. -/
def liquidityProcess {Ω : Type*} (Q₀ γ δ : ℝ) (W_Q : ℝ≥0 → Ω → ℝ) (t : ℝ≥0)
    (ω : Ω) : ℝ :=
  Q₀ + γ * (t : ℝ) + δ * W_Q t ω

/-- Unfolding lemma for `latencyProcess`. -/
theorem latencyProcess_def {Ω : Type*} (L₀ α β : ℝ) (W_L : ℝ≥0 → Ω → ℝ) (t : ℝ≥0)
    (ω : Ω) :
    latencyProcess L₀ α β W_L t ω = L₀ + α * (t : ℝ) + β * W_L t ω := rfl

/-- Unfolding lemma for `liquidityProcess`. -/
theorem liquidityProcess_def {Ω : Type*} (Q₀ γ δ : ℝ) (W_Q : ℝ≥0 → Ω → ℝ) (t : ℝ≥0)
    (ω : Ω) :
    liquidityProcess Q₀ γ δ W_Q t ω = Q₀ + γ * (t : ℝ) + δ * W_Q t ω := rfl

/-- Real-valued `P`-measure `P.real {ω | L t ω < L_max ∧ Q_min < Q t ω}` of settlement success at
time `t`, where latency `L t ω` falls below `L_max` and liquidity `Q t ω` exceeds `Q_min`. -/
def settlementSuccessProb {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (L Q : ℝ≥0 → Ω → ℝ) (L_max Q_min : ℝ) (t : ℝ≥0) : ℝ :=
  P.real {ω | L t ω < L_max ∧ Q_min < Q t ω}

/-- Unfolding lemma for `settlementSuccessProb`. -/
theorem settlementSuccessProb_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (L Q : ℝ≥0 → Ω → ℝ) (L_max Q_min : ℝ) (t : ℝ≥0) :
    settlementSuccessProb P L Q L_max Q_min t =
      P.real {ω | L t ω < L_max ∧ Q_min < Q t ω} := rfl

/-- Standard normal CDF evaluated at `(L_max - L₀ - α * (t : ℝ)) / (β * √(t : ℝ))`, giving the
analytical Gaussian settlement reliability bound at time `t` for initial latency `L₀`, threshold
`L_max`, drift `α`, and volatility `β`. -/
def settlementReliabilityBound (L₀ α β L_max : ℝ) (t : ℝ≥0) : ℝ :=
  cdf (gaussianReal 0 1) ((L_max - L₀ - α * (t : ℝ)) / (β * √(t : ℝ)))

/-- Unfolding lemma for `settlementReliabilityBound`. -/
theorem settlementReliabilityBound_def (L₀ α β L_max : ℝ) (t : ℝ≥0) :
    settlementReliabilityBound L₀ α β L_max t =
      cdf (gaussianReal 0 1) ((L_max - L₀ - α * (t : ℝ)) / (β * √(t : ℝ))) := rfl

/-- Two-asset portfolio linear combination `w_X * P_t ω + w_U * U_t ω` at outcome `ω` with
weights `w_X`, `w_U` and asset values `P_t`, `U_t`. -/
def hedgedPortfolio {Ω : Type*} (w_X w_U : ℝ) (P_t U_t : Ω → ℝ) (ω : Ω) : ℝ :=
  w_X * P_t ω + w_U * U_t ω

/-- Unfolding lemma for `hedgedPortfolio`. -/
theorem hedgedPortfolio_def {Ω : Type*} (w_X w_U : ℝ) (P_t U_t : Ω → ℝ) (ω : Ω) :
    hedgedPortfolio w_X w_U P_t U_t ω = w_X * P_t ω + w_U * U_t ω := rfl

end Papers.arxiv_2507_11553
