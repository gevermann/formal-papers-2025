module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Krisanu Sarkar, "Hindsight-Guided Momentum (HGM) Optimizer: An Approach to Adaptive Learning
Rates", arXiv:2506.22479 (v1), https://arxiv.org/abs/2506.22479v1. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2506_22479/README.md.
-/

public import PaperLib.Optimization.FirstOrder.Adam
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Hindsight-Guided Momentum (HGM) Optimizer: Definitions, Invariants, and Benchmarks

Core mathematical objects, update equations, structural invariants, Adam equivalence at zero
hindsight sensitivity, and non-convex benchmark test functions for Krisanu Sarkar,
*Hindsight-Guided Momentum (HGM) Optimizer: An Approach to Adaptive Learning Rates*
(`arXiv:2506.22479v1`).

Parameters and gradients live in the Euclidean space `EuclideanSpace ℝ (Fin d)` so that inner
products `inner ℝ g m` and Euclidean norms `‖g‖` in the hindsight cosine-similarity computation act
directly on the optimizer's parameter carrier.

## Main declarations

- **Hyperparameters & admissibility**: `HgmParams`, `HgmParams.IsAdmissible`,
  `HgmParams.isAdmissible_iff`, `HgmParams.toAdamParams`, `HgmParams.IsAdmissible.toAdamParams`,
  `hgmPaperDefaultParams`, `hgmPaperDefaultParams_isAdmissible`,
  `hgmPaperDefaultParams_moment_ratio_lt_one`, `exists_hgmParams_isAdmissible`,
  `exists_hgmParams_not_isAdmissible`.
- **Optimizer state & Adam projection**: `HgmState`, `HgmState.init`, `HgmState.toAdamState`,
  `HgmState.toAdamState_init`.
- **Update primitives & trajectories**: `hgmFirstMomentHat`, `hgmSecondMomentHat`, `hgmCosineSim`,
  `hgmSmoothSignal`, `hgmEffectiveLr`, `hgmStep`, `hgmStep_params_eq_hat`,
  `norm_sq_hgmStep_params_sub`, `hgmRollout`, `hgmFeedback`.
- **Moment bridges & positivity invariants**: `hgmFirstMomentHat_eq_adamFirstMomentHat`,
  `hgmSecondMomentHat_eq_adamSecondMomentHat`, `toAdamState_firstMoment_hgmStep`,
  `toAdamState_secondMoment_hgmStep`, `hgmStep_secondMoment_nonneg`,
  `hgmRollout_secondMoment_nonneg`, `hgmRollout_init_secondMoment_nonneg`,
  `hgmSecondMomentHat_nonneg`, `sqrt_hgmSecondMomentHat_add_eps_pos`,
  `norm_mul_norm_add_eps_pos`.
- **Cosine similarity, smoothed hindsight & learning-rate modulation**: `abs_hgmCosineSim_le_one`,
  `abs_hgmCosineSim_lt_one`, `abs_hgmSmoothSignal_le_one`, `abs_hgmStep_hindsight_le_one`,
  `abs_hgmRollout_hindsight_le_one`, `abs_hgmRollout_init_hindsight_le`,
  `abs_hgmRollout_init_hindsight_le_one`, `hgmEffectiveLr_pos`, `hgmEffectiveLr_nonneg`,
  `hgmEffectiveLr_ge_of_abs_le_one`, `hgmEffectiveLr_le_of_abs_le_one`,
  `hgmEffectiveLr_gt_lr_of_pos`, `hgmEffectiveLr_lt_lr_of_neg`, `strictMono_hgmEffectiveLr`,
  `hgmFeedback_of_grad_zero`.
- **Exact Adam reduction (`γ = 0` and step 1)**: `toAdamState_hgmStep_init`,
  `toAdamState_hgmStep_of_gamma_zero`, `toAdamState_hgmRollout_of_gamma_zero`,
  `toAdamState_hgmFeedback_of_gamma_zero`.
- **Benchmark functions & directional-adaptation witnesses**: `rosenbrock`, `rosenbrock_nonneg`,
  `rosenbrock_eq_zero_iff`, `hasGradientAt_rosenbrock`, `not_convexOn_rosenbrock`, `rastrigin`,
  `rastrigin_nonneg`, `rastrigin_eq_zero_iff`, `hasGradientAt_rastrigin`, `not_convexOn_rastrigin`,
  `hgmPaperDefaultParams_aligned_fin2_boost`, `hgmPaperDefaultParams_antialigned_fin2_damping`.

## Source correspondence

Anchored to compiled `main.tex` (`arXiv:2506.22479v1`):
- Algorithm 1 (`\label{alg:hgm}`, lines 43–68) and Section 3 (lines 91–141): `HgmParams`,
  `HgmState`, `hgmFirstMomentHat`, `hgmSecondMomentHat`, `hgmCosineSim`, `hgmSmoothSignal`,
  `hgmEffectiveLr`, `hgmStep`, `hgmRollout`, `hgmFeedback`.
- Section 4 (lines 142–161) and Section 6 (lines 206–265): hindsight bounds, directional
  acceleration (`hgmEffectiveLr_gt_lr_of_pos`), oscillation damping (`hgmEffectiveLr_lt_lr_of_neg`),
  exponential envelope `[α exp(-|γ|), α exp(|γ|)]`, and step-2 boost/damping witnesses against Adam.
- Section 7.1–7.2 (lines 277–283): `hgmPaperDefaultParams` (`α = 0.001`, `β₁ = 0.9`, `β₂ = 0.99`,
  `γ = 10.0`, `β_s = 0.9`, `ε = 10⁻⁸`).
- Section 7.4 (lines 295–312): 2D Rosenbrock function `rosenbrock`.
- Section 7.5 (lines 314–323) and Section 6 table: exact reduction
  to Adam when `γ = 0` (`toAdamState_hgmStep_of_gamma_zero`,
  `toAdamState_hgmRollout_of_gamma_zero`, `toAdamState_hgmFeedback_of_gamma_zero`).
- Section 8 (lines 331–336): scalar hindsight state component in `HgmState`.
- Appendix B.3 (lines 807–822): `d`-dimensional Rastrigin function
  `rastrigin`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_22479

open Optimization

/-! ### Hyperparameters, admissibility, and projection to Adam -/

/-- Hyperparameters of the Hindsight-Guided Momentum (HGM) optimizer: base learning rate `lr` (`α`),
moment decay rates `beta1` (`β₁`) and `beta2` (`β₂`), hindsight sensitivity `gamma` (`γ`), hindsight
smoothing factor `betaS` (`β_s`), and denominator stabilization constant `eps` (`ε`). -/
@[ext]
structure HgmParams where
  /-- Base step size (learning rate) `α`. -/
  lr : ℝ
  /-- Exponential decay rate `β₁` for the first moment estimate. -/
  beta1 : ℝ
  /-- Exponential decay rate `β₂` for the second moment estimate. -/
  beta2 : ℝ
  /-- Sensitivity coefficient `γ` scaling the smoothed hindsight signal in `exp(γ s_t)`. -/
  gamma : ℝ
  /-- Exponential smoothing coefficient `β_s` for the hindsight cosine-similarity signal. -/
  betaS : ℝ
  /-- Positive numerical stabilization constant `ε` in denominators. -/
  eps : ℝ

/-- Admissibility condition for HGM hyperparameters: `α > 0`, `β₁, β₂, β_s ∈ [0, 1)`, and `ε > 0`.
The sensitivity `γ` may be any real number (with `γ > 0` yielding directional acceleration and
oscillation damping, and `γ = 0` recovering Adam). -/
def HgmParams.IsAdmissible (cfg : HgmParams) : Prop :=
  0 < cfg.lr ∧ 0 ≤ cfg.beta1 ∧ cfg.beta1 < 1 ∧ 0 ≤ cfg.beta2 ∧ cfg.beta2 < 1 ∧
    0 ≤ cfg.betaS ∧ cfg.betaS < 1 ∧ 0 < cfg.eps

@[simp, grind =]
theorem HgmParams.isAdmissible_iff (cfg : HgmParams) :
    cfg.IsAdmissible ↔
      0 < cfg.lr ∧ 0 ≤ cfg.beta1 ∧ cfg.beta1 < 1 ∧ 0 ≤ cfg.beta2 ∧ cfg.beta2 < 1 ∧
        0 ≤ cfg.betaS ∧ cfg.betaS < 1 ∧ 0 < cfg.eps :=
  Iff.rfl

/-- Strict positivity of `lr` for admissible HGM parameters. -/
theorem HgmParams.IsAdmissible.lr_pos {cfg : HgmParams} (h : cfg.IsAdmissible) :
    0 < cfg.lr := h.1

/-- Nonnegativity of `beta1` for admissible HGM parameters. -/
theorem HgmParams.IsAdmissible.beta1_nonneg {cfg : HgmParams} (h : cfg.IsAdmissible) :
    0 ≤ cfg.beta1 := h.2.1

/-- Strict upper bound `beta1 < 1` for admissible HGM parameters. -/
theorem HgmParams.IsAdmissible.beta1_lt_one {cfg : HgmParams} (h : cfg.IsAdmissible) :
    cfg.beta1 < 1 := h.2.2.1

/-- Nonnegativity of `beta2` for admissible HGM parameters. -/
theorem HgmParams.IsAdmissible.beta2_nonneg {cfg : HgmParams} (h : cfg.IsAdmissible) :
    0 ≤ cfg.beta2 := h.2.2.2.1

/-- Strict upper bound `beta2 < 1` for admissible HGM parameters. -/
theorem HgmParams.IsAdmissible.beta2_lt_one {cfg : HgmParams} (h : cfg.IsAdmissible) :
    cfg.beta2 < 1 := h.2.2.2.2.1

/-- Nonnegativity of `betaS` for admissible HGM parameters. -/
theorem HgmParams.IsAdmissible.betaS_nonneg {cfg : HgmParams} (h : cfg.IsAdmissible) :
    0 ≤ cfg.betaS := h.2.2.2.2.2.1

/-- Strict upper bound `betaS < 1` for admissible HGM parameters. -/
theorem HgmParams.IsAdmissible.betaS_lt_one {cfg : HgmParams} (h : cfg.IsAdmissible) :
    cfg.betaS < 1 := h.2.2.2.2.2.2.1

/-- Strict positivity of `eps` for admissible HGM parameters. -/
theorem HgmParams.IsAdmissible.eps_pos {cfg : HgmParams} (h : cfg.IsAdmissible) :
    0 < cfg.eps := h.2.2.2.2.2.2.2

/-- Underlying `AdamParams` obtained by forgetting the hindsight parameters `gamma` and `betaS`. -/
def HgmParams.toAdamParams (cfg : HgmParams) : AdamParams :=
  ⟨cfg.lr, cfg.beta1, cfg.beta2, cfg.eps⟩

/-- Definitional unfolding of `HgmParams.toAdamParams`. -/
theorem HgmParams.toAdamParams_def (cfg : HgmParams) :
    cfg.toAdamParams = ⟨cfg.lr, cfg.beta1, cfg.beta2, cfg.eps⟩ := rfl

@[simp, grind =]
theorem HgmParams.toAdamParams_lr (cfg : HgmParams) : cfg.toAdamParams.lr = cfg.lr := rfl

@[simp, grind =]
theorem HgmParams.toAdamParams_beta1 (cfg : HgmParams) : cfg.toAdamParams.beta1 = cfg.beta1 := rfl

@[simp, grind =]
theorem HgmParams.toAdamParams_beta2 (cfg : HgmParams) : cfg.toAdamParams.beta2 = cfg.beta2 := rfl

@[simp, grind =]
theorem HgmParams.toAdamParams_eps (cfg : HgmParams) : cfg.toAdamParams.eps = cfg.eps := rfl

/-- Admissible HGM hyperparameters project to admissible Adam hyperparameters. -/
theorem HgmParams.IsAdmissible.toAdamParams {cfg : HgmParams} (h : cfg.IsAdmissible) :
    cfg.toAdamParams.IsAdmissible := by
  rw [AdamParams.isAdmissible_iff]
  exact ⟨h.lr_pos, h.beta1_nonneg, h.beta1_lt_one, h.beta2_nonneg, h.beta2_lt_one, h.eps_pos⟩

/-- Default HGM hyperparameters used in the multilayer perceptron experiments:
`α = 10⁻³`, `β₁ = 0.9`, `β₂ = 0.99`, `γ = 10`, `β_s = 0.9`, and `ε = 10⁻⁸`. -/
noncomputable def hgmPaperDefaultParams : HgmParams where
  lr := 1 / 1000
  beta1 := 9 / 10
  beta2 := 99 / 100
  gamma := 10
  betaS := 9 / 10
  eps := 1 / 100000000

/-- Definitional unfolding of `hgmPaperDefaultParams`. -/
theorem hgmPaperDefaultParams_def :
    hgmPaperDefaultParams =
      { lr := 1 / 1000
        beta1 := 9 / 10
        beta2 := 99 / 100
        gamma := 10
        betaS := 9 / 10
        eps := 1 / 100000000 } := rfl

@[simp, grind =] theorem hgmPaperDefaultParams_lr : hgmPaperDefaultParams.lr = 1 / 1000 := rfl
@[simp, grind =] theorem hgmPaperDefaultParams_beta1 : hgmPaperDefaultParams.beta1 = 9 / 10 := rfl
@[simp, grind =] theorem hgmPaperDefaultParams_beta2 : hgmPaperDefaultParams.beta2 = 99 / 100 := rfl
@[simp, grind =] theorem hgmPaperDefaultParams_gamma : hgmPaperDefaultParams.gamma = 10 := rfl
@[simp, grind =] theorem hgmPaperDefaultParams_betaS : hgmPaperDefaultParams.betaS = 9 / 10 := rfl
@[simp, grind =]
theorem hgmPaperDefaultParams_eps : hgmPaperDefaultParams.eps = 1 / 100000000 := rfl

/-- The default HGM hyperparameters satisfy `HgmParams.IsAdmissible`. -/
theorem hgmPaperDefaultParams_isAdmissible : hgmPaperDefaultParams.IsAdmissible := by
  rw [HgmParams.isAdmissible_iff]; norm_num

/-- The default moment decay rates `(β₁, β₂) = (0.9, 0.99)` satisfy `β₁ ^ 2 / β₂ < 1`. -/
theorem hgmPaperDefaultParams_moment_ratio_lt_one :
    hgmPaperDefaultParams.beta1 ^ 2 / hgmPaperDefaultParams.beta2 < 1 := by
  norm_num

/-- Inhabitation witness for `HgmParams.IsAdmissible`. -/
theorem exists_hgmParams_isAdmissible : ∃ cfg : HgmParams, cfg.IsAdmissible :=
  ⟨hgmPaperDefaultParams, hgmPaperDefaultParams_isAdmissible⟩

/-- Non-tautology witness for `HgmParams.IsAdmissible`. -/
theorem exists_hgmParams_not_isAdmissible : ∃ cfg : HgmParams, ¬ cfg.IsAdmissible := by
  refine ⟨{ hgmPaperDefaultParams with lr := 0 }, ?_⟩
  rw [HgmParams.isAdmissible_iff]; norm_num

/-! ### Optimizer state, initialization, and projection to `AdamState` -/

/-- State of the HGM optimizer in dimension `d`: step counter `step`, parameter vector `params` and
first-moment vector `firstMoment` in `EuclideanSpace ℝ (Fin d)`, coordinatewise second-moment
estimate `secondMoment : Fin d → ℝ`, and global scalar smoothed hindsight signal `hindsight : ℝ`. -/
@[ext]
structure HgmState (d : ℕ) where
  /-- Number of completed update steps `t ≥ 0`. -/
  step : ℕ
  /-- Current parameter vector `θ_t` in `EuclideanSpace ℝ (Fin d)`. -/
  params : EuclideanSpace ℝ (Fin d)
  /-- Exponential moving average `m_t` of past gradients in `EuclideanSpace ℝ (Fin d)`. -/
  firstMoment : EuclideanSpace ℝ (Fin d)
  /-- Coordinatewise exponential moving average `v_t` of squared past gradients. -/
  secondMoment : Fin d → ℝ
  /-- Global scalar smoothed hindsight alignment signal `s_t`. -/
  hindsight : ℝ

/-- Initial HGM state at step `0` with initial parameter vector `θ₀` and zero moment and hindsight
accumulators. -/
def HgmState.init {d : ℕ} (θ₀ : EuclideanSpace ℝ (Fin d)) : HgmState d :=
  ⟨0, θ₀, 0, 0, 0⟩

/-- Definitional unfolding of `HgmState.init`. -/
theorem HgmState.init_def {d : ℕ} (θ₀ : EuclideanSpace ℝ (Fin d)) :
    HgmState.init θ₀ = ⟨0, θ₀, 0, 0, 0⟩ := rfl

@[simp, grind =] theorem HgmState.init_step {d : ℕ} (θ₀ : EuclideanSpace ℝ (Fin d)) :
    (HgmState.init θ₀).step = 0 := rfl

@[simp, grind =] theorem HgmState.init_params {d : ℕ} (θ₀ : EuclideanSpace ℝ (Fin d)) :
    (HgmState.init θ₀).params = θ₀ := rfl

@[simp, grind =] theorem HgmState.init_firstMoment {d : ℕ} (θ₀ : EuclideanSpace ℝ (Fin d)) :
    (HgmState.init θ₀).firstMoment = 0 := rfl

@[simp, grind =] theorem HgmState.init_secondMoment {d : ℕ} (θ₀ : EuclideanSpace ℝ (Fin d)) :
    (HgmState.init θ₀).secondMoment = 0 := rfl

@[simp, grind =] theorem HgmState.init_hindsight {d : ℕ} (θ₀ : EuclideanSpace ℝ (Fin d)) :
    (HgmState.init θ₀).hindsight = 0 := rfl

/-- Projection of an `HgmState d` to `AdamState (Fin d)` forgetting the scalar `hindsight` signal
and viewing `EuclideanSpace ℝ (Fin d)` vectors as `Fin d → ℝ`. -/
def HgmState.toAdamState {d : ℕ} (st : HgmState d) : AdamState (Fin d) :=
  ⟨st.step, st.params.ofLp, st.firstMoment.ofLp, st.secondMoment⟩

/-- Definitional unfolding of `HgmState.toAdamState`. -/
theorem HgmState.toAdamState_def {d : ℕ} (st : HgmState d) :
    st.toAdamState = ⟨st.step, st.params.ofLp, st.firstMoment.ofLp, st.secondMoment⟩ := rfl

@[simp, grind =] theorem HgmState.toAdamState_step {d : ℕ} (st : HgmState d) :
    st.toAdamState.step = st.step := rfl

@[simp, grind =] theorem HgmState.toAdamState_params {d : ℕ} (st : HgmState d) :
    st.toAdamState.params = st.params.ofLp := rfl

@[simp, grind =] theorem HgmState.toAdamState_firstMoment {d : ℕ} (st : HgmState d) :
    st.toAdamState.firstMoment = st.firstMoment.ofLp := rfl

@[simp, grind =] theorem HgmState.toAdamState_secondMoment {d : ℕ} (st : HgmState d) :
    st.toAdamState.secondMoment = st.secondMoment := rfl

@[simp, grind =] theorem HgmState.toAdamState_init {d : ℕ} (θ₀ : EuclideanSpace ℝ (Fin d)) :
    (HgmState.init θ₀).toAdamState = AdamState.init θ₀.ofLp := by
  ext i <;> simp

/-! ### Update equations, single-step transition, rollouts, and closed-loop feedback -/

/-- Bias-corrected first moment `m̂_t(i) = m_t(i) / (1 - β₁ ^ t)`. Meaningful for `1 ≤ st.step` and
`cfg.beta1 ∈ [0, 1)`; at `st.step = 0`, Lean's totalized division returns `0`. -/
noncomputable def hgmFirstMomentHat (cfg : HgmParams) {d : ℕ} (st : HgmState d) (i : Fin d) : ℝ :=
  st.firstMoment i / (1 - cfg.beta1 ^ st.step)

/-- Definitional unfolding of `hgmFirstMomentHat`. -/
theorem hgmFirstMomentHat_def (cfg : HgmParams) {d : ℕ} (st : HgmState d) (i : Fin d) :
    hgmFirstMomentHat cfg st i = st.firstMoment i / (1 - cfg.beta1 ^ st.step) := rfl

/-- Bias-corrected second moment `v̂_t(i) = v_t(i) / (1 - β₂ ^ t)`. Meaningful for `1 ≤ st.step` and
`cfg.beta2 ∈ [0, 1)`; at `st.step = 0`, Lean's totalized division returns `0`. -/
noncomputable def hgmSecondMomentHat (cfg : HgmParams) {d : ℕ} (st : HgmState d) (i : Fin d) : ℝ :=
  st.secondMoment i / (1 - cfg.beta2 ^ st.step)

/-- Definitional unfolding of `hgmSecondMomentHat`. -/
theorem hgmSecondMomentHat_def (cfg : HgmParams) {d : ℕ} (st : HgmState d) (i : Fin d) :
    hgmSecondMomentHat cfg st i = st.secondMoment i / (1 - cfg.beta2 ^ st.step) := rfl

/-- Stabilized cosine similarity `⟨g, m⟩ / (‖g‖ * ‖m‖ + ε)` measuring directional alignment between
the current gradient `g` and prior momentum `m` on `EuclideanSpace ℝ (Fin d)`. For `ε > 0`, the
denominator is strictly positive for all `g` and `m`. -/
noncomputable def hgmCosineSim {d : ℕ} (g m : EuclideanSpace ℝ (Fin d)) (eps : ℝ) : ℝ :=
  inner ℝ g m / (‖g‖ * ‖m‖ + eps)

/-- Definitional unfolding of `hgmCosineSim`. -/
theorem hgmCosineSim_def {d : ℕ} (g m : EuclideanSpace ℝ (Fin d)) (eps : ℝ) :
    hgmCosineSim g m eps = inner ℝ g m / (‖g‖ * ‖m‖ + eps) := rfl

@[simp, grind =]
theorem hgmCosineSim_zero_left {d : ℕ} (m : EuclideanSpace ℝ (Fin d)) (eps : ℝ) :
    hgmCosineSim 0 m eps = 0 := by
  simp [hgmCosineSim_def]

@[simp, grind =]
theorem hgmCosineSim_zero_right {d : ℕ} (g : EuclideanSpace ℝ (Fin d)) (eps : ℝ) :
    hgmCosineSim g 0 eps = 0 := by
  simp [hgmCosineSim_def]

@[simp, grind =]
theorem hgmCosineSim_neg_left {d : ℕ} (g m : EuclideanSpace ℝ (Fin d)) (eps : ℝ) :
    hgmCosineSim (-g) m eps = -hgmCosineSim g m eps := by
  rw [hgmCosineSim_def, hgmCosineSim_def, inner_neg_left, norm_neg, neg_div]

@[simp, grind =]
theorem hgmCosineSim_neg_right {d : ℕ} (g m : EuclideanSpace ℝ (Fin d)) (eps : ℝ) :
    hgmCosineSim g (-m) eps = -hgmCosineSim g m eps := by
  rw [hgmCosineSim_def, hgmCosineSim_def, inner_neg_right, norm_neg, neg_div]

/-- Symmetry of `hgmCosineSim` in its two vector arguments. -/
theorem hgmCosineSim_comm {d : ℕ} (g m : EuclideanSpace ℝ (Fin d)) (eps : ℝ) :
    hgmCosineSim g m eps = hgmCosineSim m g eps := by
  rw [hgmCosineSim_def, hgmCosineSim_def, real_inner_comm, mul_comm ‖g‖ ‖m‖]

/-- Exponential moving average `s_t = β_s * s_{t-1} + (1 - β_s) * c_t` smoothing the raw cosine
similarity signal `c_t`. -/
noncomputable def hgmSmoothSignal (betaS sPrev c : ℝ) : ℝ :=
  betaS * sPrev + (1 - betaS) * c

/-- Definitional unfolding of `hgmSmoothSignal`. -/
theorem hgmSmoothSignal_def (betaS sPrev c : ℝ) :
    hgmSmoothSignal betaS sPrev c = betaS * sPrev + (1 - betaS) * c := rfl

@[simp, grind =]
theorem hgmSmoothSignal_zero_left (sPrev c : ℝ) : hgmSmoothSignal 0 sPrev c = c := by
  simp [hgmSmoothSignal_def]

@[simp, grind =]
theorem hgmSmoothSignal_one_left (sPrev c : ℝ) : hgmSmoothSignal 1 sPrev c = sPrev := by
  simp [hgmSmoothSignal_def]

@[simp, grind =]
theorem hgmSmoothSignal_self (betaS x : ℝ) : hgmSmoothSignal betaS x x = x := by
  rw [hgmSmoothSignal_def]; ring

/-- Exponentially modulated effective learning rate `η_t = α * exp(γ * s_t)`. -/
noncomputable def hgmEffectiveLr (lr gamma s : ℝ) : ℝ :=
  lr * Real.exp (gamma * s)

/-- Definitional unfolding of `hgmEffectiveLr`. -/
theorem hgmEffectiveLr_def (lr gamma s : ℝ) :
    hgmEffectiveLr lr gamma s = lr * Real.exp (gamma * s) := rfl

@[simp, grind =]
theorem hgmEffectiveLr_zero_lr (gamma s : ℝ) : hgmEffectiveLr 0 gamma s = 0 := by
  simp [hgmEffectiveLr_def]

@[simp, grind =]
theorem hgmEffectiveLr_zero_gamma (lr s : ℝ) : hgmEffectiveLr lr 0 s = lr := by
  simp [hgmEffectiveLr_def]

@[simp, grind =]
theorem hgmEffectiveLr_zero_signal (lr gamma : ℝ) : hgmEffectiveLr lr gamma 0 = lr := by
  simp [hgmEffectiveLr_def]

/-- Single HGM transition from `st` under observed gradient `g : EuclideanSpace ℝ (Fin d)`:
increments `step` to `t = st.step + 1`, updates moments `m` and `v` and their bias corrections
`m̂` and `v̂`, computes cosine alignment `c` between `g` and the prior momentum `st.firstMoment`,
updates smoothed hindsight `s`, modulates the step size `η = α * exp(γ * s)`, and updates
`θ_t(i) = θ_{t-1}(i) - η * (m̂(i) / (√(v̂(i)) + ε))`. -/
noncomputable def hgmStep (cfg : HgmParams) {d : ℕ} (st : HgmState d)
    (g : EuclideanSpace ℝ (Fin d)) : HgmState d :=
  let t := st.step + 1
  let m : EuclideanSpace ℝ (Fin d) := cfg.beta1 • st.firstMoment + (1 - cfg.beta1) • g
  let v : Fin d → ℝ := fun i ↦ cfg.beta2 * st.secondMoment i + (1 - cfg.beta2) * (g i) ^ 2
  let mHat : Fin d → ℝ := fun i ↦ m i / (1 - cfg.beta1 ^ t)
  let vHat : Fin d → ℝ := fun i ↦ v i / (1 - cfg.beta2 ^ t)
  let c : ℝ := hgmCosineSim g st.firstMoment cfg.eps
  let s : ℝ := hgmSmoothSignal cfg.betaS st.hindsight c
  let η : ℝ := hgmEffectiveLr cfg.lr cfg.gamma s
  { step := t
    params := WithLp.toLp 2 (fun i ↦
      st.params i - η * (mHat i / (Real.sqrt (vHat i) + cfg.eps)))
    firstMoment := m
    secondMoment := v
    hindsight := s }

/-- Definitional unfolding of `hgmStep`. -/
theorem hgmStep_def (cfg : HgmParams) {d : ℕ} (st : HgmState d) (g : EuclideanSpace ℝ (Fin d)) :
    hgmStep cfg st g =
      { step := st.step + 1
        params := WithLp.toLp 2 (fun i ↦ st.params i -
          hgmEffectiveLr cfg.lr cfg.gamma
            (hgmSmoothSignal cfg.betaS st.hindsight
              (hgmCosineSim g st.firstMoment cfg.eps)) *
            (((cfg.beta1 • st.firstMoment + (1 - cfg.beta1) • g) i /
                (1 - cfg.beta1 ^ (st.step + 1))) /
              (Real.sqrt ((cfg.beta2 * st.secondMoment i + (1 - cfg.beta2) * (g i) ^ 2) /
                (1 - cfg.beta2 ^ (st.step + 1))) + cfg.eps)))
        firstMoment := cfg.beta1 • st.firstMoment + (1 - cfg.beta1) • g
        secondMoment := fun i ↦ cfg.beta2 * st.secondMoment i + (1 - cfg.beta2) * (g i) ^ 2
        hindsight := hgmSmoothSignal cfg.betaS st.hindsight
          (hgmCosineSim g st.firstMoment cfg.eps) } := rfl

@[simp, grind =]
theorem hgmStep_step (cfg : HgmParams) {d : ℕ} (st : HgmState d) (g : EuclideanSpace ℝ (Fin d)) :
    (hgmStep cfg st g).step = st.step + 1 := rfl

@[simp, grind =]
theorem hgmStep_firstMoment (cfg : HgmParams) {d : ℕ} (st : HgmState d)
    (g : EuclideanSpace ℝ (Fin d)) :
    (hgmStep cfg st g).firstMoment = cfg.beta1 • st.firstMoment + (1 - cfg.beta1) • g := rfl

/-- Coordinatewise evaluation of `(hgmStep cfg st g).firstMoment`. -/
theorem hgmStep_firstMoment_apply (cfg : HgmParams) {d : ℕ} (st : HgmState d)
    (g : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (hgmStep cfg st g).firstMoment i = cfg.beta1 * st.firstMoment i + (1 - cfg.beta1) * g i := rfl

@[simp, grind =]
theorem hgmStep_secondMoment (cfg : HgmParams) {d : ℕ} (st : HgmState d)
    (g : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (hgmStep cfg st g).secondMoment i =
      cfg.beta2 * st.secondMoment i + (1 - cfg.beta2) * (g i) ^ 2 := rfl

@[simp, grind =]
theorem hgmStep_hindsight (cfg : HgmParams) {d : ℕ} (st : HgmState d)
    (g : EuclideanSpace ℝ (Fin d)) :
    (hgmStep cfg st g).hindsight =
      hgmSmoothSignal cfg.betaS st.hindsight (hgmCosineSim g st.firstMoment cfg.eps) := rfl

/-- Vector-level expression for `(hgmStep cfg st g).params`. -/
theorem hgmStep_params (cfg : HgmParams) {d : ℕ} (st : HgmState d)
    (g : EuclideanSpace ℝ (Fin d)) :
    (hgmStep cfg st g).params = WithLp.toLp 2 (fun i ↦ st.params i -
      hgmEffectiveLr cfg.lr cfg.gamma (hgmStep cfg st g).hindsight *
        (hgmFirstMomentHat cfg (hgmStep cfg st g) i /
          (Real.sqrt (hgmSecondMomentHat cfg (hgmStep cfg st g) i) + cfg.eps))) := rfl

@[simp, grind =]
theorem hgmStep_params_apply (cfg : HgmParams) {d : ℕ} (st : HgmState d)
    (g : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (hgmStep cfg st g).params i = st.params i -
      hgmEffectiveLr cfg.lr cfg.gamma
        (hgmSmoothSignal cfg.betaS st.hindsight (hgmCosineSim g st.firstMoment cfg.eps)) *
        (((cfg.beta1 * st.firstMoment i + (1 - cfg.beta1) * g i) /
            (1 - cfg.beta1 ^ (st.step + 1))) /
          (Real.sqrt ((cfg.beta2 * st.secondMoment i + (1 - cfg.beta2) * (g i) ^ 2) /
            (1 - cfg.beta2 ^ (st.step + 1))) + cfg.eps)) := rfl

/-- Coordinatewise parameter update of `hgmStep` expressed via `hgmEffectiveLr`,
`hgmFirstMomentHat`, and `hgmSecondMomentHat` of the post-step state. -/
theorem hgmStep_params_eq_hat (cfg : HgmParams) {d : ℕ} (st : HgmState d)
    (g : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (hgmStep cfg st g).params i = st.params i -
      hgmEffectiveLr cfg.lr cfg.gamma (hgmStep cfg st g).hindsight *
        (hgmFirstMomentHat cfg (hgmStep cfg st g) i /
          (Real.sqrt (hgmSecondMomentHat cfg (hgmStep cfg st g) i) + cfg.eps)) := rfl

/-- Squared Euclidean step norm `‖θ_t - θ_{t-1}‖ ^ 2` for a single HGM transition. -/
theorem norm_sq_hgmStep_params_sub (cfg : HgmParams) {d : ℕ} (st : HgmState d)
    (g : EuclideanSpace ℝ (Fin d)) :
    ‖(hgmStep cfg st g).params - st.params‖ ^ 2 =
      (hgmEffectiveLr cfg.lr cfg.gamma (hgmStep cfg st g).hindsight) ^ 2 *
        ∑ i : Fin d,
          (hgmFirstMomentHat cfg (hgmStep cfg st g) i /
            (Real.sqrt (hgmSecondMomentHat cfg (hgmStep cfg st g) i) + cfg.eps)) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.sub_apply, hgmStep_params_eq_hat]
  ring

/-- `n`-step HGM rollout under a time-varying gradient oracle
`grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def hgmRollout (cfg : HgmParams) {d : ℕ}
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ℕ → HgmState d → HgmState d
  | 0, st => st
  | n + 1, st =>
    let s := hgmRollout cfg grad n st
    hgmStep cfg s (grad s.step s.params)

section RolloutAPI

variable (cfg : HgmParams) {d : ℕ}
  (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))

@[simp, grind =]
theorem hgmRollout_zero (st : HgmState d) : hgmRollout cfg grad 0 st = st := rfl

@[simp, grind =]
theorem hgmRollout_succ (n : ℕ) (st : HgmState d) :
    hgmRollout cfg grad (n + 1) st =
      hgmStep cfg (hgmRollout cfg grad n st)
        (grad (hgmRollout cfg grad n st).step (hgmRollout cfg grad n st).params) := rfl

@[simp, grind =]
theorem hgmRollout_step (n : ℕ) (st : HgmState d) :
    (hgmRollout cfg grad n st).step = st.step + n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [hgmRollout_succ, hgmStep_step, ih]; omega

/-- Semigroup composition law for `hgmRollout`. -/
theorem hgmRollout_add (m n : ℕ) (st : HgmState d) :
    hgmRollout cfg grad (m + n) st = hgmRollout cfg grad n (hgmRollout cfg grad m st) := by
  induction n with
  | zero => simp
  | succ n ih => rw [← Nat.add_assoc, hgmRollout_succ, hgmRollout_succ, ih]

end RolloutAPI

/-- Closed-loop autonomous HGM trajectory running `n` iterations of a stationary gradient oracle
`grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)` from `HgmState.init θ₀`. -/
noncomputable def hgmFeedback (cfg : HgmParams) {d : ℕ}
    (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) : HgmState d :=
  hgmRollout cfg (fun _ ↦ grad) n (HgmState.init θ₀)

section FeedbackAPI

variable (cfg : HgmParams) {d : ℕ} (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))

/-- Definitional unfolding of `hgmFeedback`. -/
theorem hgmFeedback_def (n : ℕ) (θ₀ : EuclideanSpace ℝ (Fin d)) :
    hgmFeedback cfg grad n θ₀ = hgmRollout cfg (fun _ ↦ grad) n (HgmState.init θ₀) := rfl

@[simp, grind =]
theorem hgmFeedback_zero (θ₀ : EuclideanSpace ℝ (Fin d)) :
    hgmFeedback cfg grad 0 θ₀ = HgmState.init θ₀ := rfl

@[simp, grind =]
theorem hgmFeedback_succ (n : ℕ) (θ₀ : EuclideanSpace ℝ (Fin d)) :
    hgmFeedback cfg grad (n + 1) θ₀ =
      hgmStep cfg (hgmFeedback cfg grad n θ₀) (grad (hgmFeedback cfg grad n θ₀).params) := rfl

@[simp, grind =]
theorem hgmFeedback_step (n : ℕ) (θ₀ : EuclideanSpace ℝ (Fin d)) :
    (hgmFeedback cfg grad n θ₀).step = n := by
  simp [hgmFeedback_def]

end FeedbackAPI

/-! ### Moment bridges to Adam and positivity/nonnegativity invariants -/

/-- Bias-corrected first moments of HGM coincide with those of its projected `AdamState`. -/
theorem hgmFirstMomentHat_eq_adamFirstMomentHat (cfg : HgmParams) {d : ℕ} (st : HgmState d)
    (i : Fin d) :
    hgmFirstMomentHat cfg st i = adamFirstMomentHat cfg.toAdamParams st.toAdamState i := by
  rw [hgmFirstMomentHat_def, adamFirstMomentHat_def]; rfl

/-- Bias-corrected second moments of HGM coincide with those of its projected `AdamState`. -/
theorem hgmSecondMomentHat_eq_adamSecondMomentHat (cfg : HgmParams) {d : ℕ} (st : HgmState d)
    (i : Fin d) :
    hgmSecondMomentHat cfg st i = adamSecondMomentHat cfg.toAdamParams st.toAdamState i := by
  rw [hgmSecondMomentHat_def, adamSecondMomentHat_def]; rfl

/-- Single-step first-moment update of `hgmStep` matches `adamStep` coordinatewise. -/
theorem toAdamState_firstMoment_hgmStep (cfg : HgmParams) {d : ℕ} (st : HgmState d)
    (g : EuclideanSpace ℝ (Fin d)) :
    (hgmStep cfg st g).toAdamState.firstMoment =
      (adamStep cfg.toAdamParams st.toAdamState g.ofLp).firstMoment := by
  ext i; simp

/-- Single-step second-moment update of `hgmStep` matches `adamStep` coordinatewise. -/
theorem toAdamState_secondMoment_hgmStep (cfg : HgmParams) {d : ℕ} (st : HgmState d)
    (g : EuclideanSpace ℝ (Fin d)) :
    (hgmStep cfg st g).toAdamState.secondMoment =
      (adamStep cfg.toAdamParams st.toAdamState g.ofLp).secondMoment := by
  ext i; simp

/-- Single-step nonnegativity preservation of the HGM second moment when `β₂ ∈ [0, 1]`. -/
theorem hgmStep_secondMoment_nonneg (cfg : HgmParams) {d : ℕ} (st : HgmState d)
    (g : EuclideanSpace ℝ (Fin d)) (i : Fin d) (hβ2_0 : 0 ≤ cfg.beta2) (hβ2_1 : cfg.beta2 ≤ 1)
    (hv : 0 ≤ st.secondMoment i) :
    0 ≤ (hgmStep cfg st g).secondMoment i :=
  adamStep_secondMoment_nonneg cfg.toAdamParams st.toAdamState g.ofLp i hβ2_0 hβ2_1 hv

/-- Rollout invariance of coordinatewise second-moment nonnegativity when `β₂ ∈ [0, 1]`. -/
theorem hgmRollout_secondMoment_nonneg (cfg : HgmParams) {d : ℕ}
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (n : ℕ) (st : HgmState d)
    (i : Fin d) (hβ2_0 : 0 ≤ cfg.beta2) (hβ2_1 : cfg.beta2 ≤ 1) (hv : 0 ≤ st.secondMoment i) :
    0 ≤ (hgmRollout cfg grad n st).secondMoment i := by
  induction n with
  | zero => exact hv
  | succ n ih => exact hgmStep_secondMoment_nonneg cfg _ _ i hβ2_0 hβ2_1 ih

/-- Every `hgmRollout` iterate from `HgmState.init θ₀` has nonnegative second moment when
`β₂ ∈ [0, 1]`. -/
theorem hgmRollout_init_secondMoment_nonneg (cfg : HgmParams) {d : ℕ}
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (i : Fin d) (hβ2_0 : 0 ≤ cfg.beta2) (hβ2_1 : cfg.beta2 ≤ 1) :
    0 ≤ (hgmRollout cfg grad n (HgmState.init θ₀)).secondMoment i :=
  hgmRollout_secondMoment_nonneg cfg grad n (HgmState.init θ₀) i hβ2_0 hβ2_1 (by simp)

/-- Nonnegativity of the bias-corrected second moment `v̂` when `β₂ ∈ [0, 1)`, `st.step ≠ 0`, and
`0 ≤ st.secondMoment i`. -/
theorem hgmSecondMomentHat_nonneg (cfg : HgmParams) {d : ℕ} (st : HgmState d) (i : Fin d)
    (hβ2_0 : 0 ≤ cfg.beta2) (hβ2_1 : cfg.beta2 < 1) (ht : st.step ≠ 0)
    (hv : 0 ≤ st.secondMoment i) :
    0 ≤ hgmSecondMomentHat cfg st i := by
  rw [hgmSecondMomentHat_eq_adamSecondMomentHat]
  exact adamSecondMomentHat_nonneg cfg.toAdamParams st.toAdamState i hβ2_0 hβ2_1 ht hv

/-- Strict positivity of the stabilized denominator `√(v̂_t(i)) + ε` whenever `0 < ε`. -/
theorem sqrt_hgmSecondMomentHat_add_eps_pos (cfg : HgmParams) {d : ℕ} (st : HgmState d) (i : Fin d)
    (heps : 0 < cfg.eps) :
    0 < Real.sqrt (hgmSecondMomentHat cfg st i) + cfg.eps :=
  add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) heps

/-- Strict positivity of the cosine-similarity denominator `‖g‖ * ‖m‖ + ε` whenever `0 < ε`. -/
theorem norm_mul_norm_add_eps_pos {d : ℕ} (g m : EuclideanSpace ℝ (Fin d)) {eps : ℝ}
    (heps : 0 < eps) :
    0 < ‖g‖ * ‖m‖ + eps :=
  add_pos_of_nonneg_of_pos (mul_nonneg (norm_nonneg g) (norm_nonneg m)) heps

/-! ### Cosine similarity, smoothed hindsight bounds, and learning-rate modulation -/

/-- By Cauchy–Schwarz, the stabilized cosine similarity satisfies `|c_t| ≤ 1` whenever `0 ≤ ε`. -/
theorem abs_hgmCosineSim_le_one {d : ℕ} (g m : EuclideanSpace ℝ (Fin d)) {eps : ℝ}
    (heps : 0 ≤ eps) :
    |hgmCosineSim g m eps| ≤ 1 := by
  have hden : 0 ≤ ‖g‖ * ‖m‖ + eps :=
    add_nonneg (mul_nonneg (norm_nonneg g) (norm_nonneg m)) heps
  rw [hgmCosineSim_def, abs_div, abs_of_nonneg hden]
  exact div_le_one_of_le₀ (le_add_of_le_of_nonneg (abs_real_inner_le_norm g m) heps) hden

/-- When `0 < ε`, the stabilized cosine similarity strictly obeys `|c_t| < 1`. -/
theorem abs_hgmCosineSim_lt_one {d : ℕ} (g m : EuclideanSpace ℝ (Fin d)) {eps : ℝ}
    (heps : 0 < eps) :
    |hgmCosineSim g m eps| < 1 := by
  have hden : 0 < ‖g‖ * ‖m‖ + eps := norm_mul_norm_add_eps_pos g m heps
  rw [hgmCosineSim_def, abs_div, abs_of_pos hden, div_lt_one hden]
  linarith [abs_real_inner_le_norm g m]

/-- Convex-combination bound: if `β_s ∈ [0, 1]`, `|sPrev| ≤ 1`, and `|c| ≤ 1`, then
`|hgmSmoothSignal β_s sPrev c| ≤ 1`. -/
theorem abs_hgmSmoothSignal_le_one {betaS sPrev c : ℝ} (h0 : 0 ≤ betaS) (h1 : betaS ≤ 1)
    (hs : |sPrev| ≤ 1) (hc : |c| ≤ 1) :
    |hgmSmoothSignal betaS sPrev c| ≤ 1 := by
  have h1' : 0 ≤ 1 - betaS := sub_nonneg.mpr h1
  calc
    |hgmSmoothSignal betaS sPrev c|
      ≤ |betaS * sPrev| + |(1 - betaS) * c| := by
        rw [hgmSmoothSignal_def]; exact abs_add_le _ _
    _ = betaS * |sPrev| + (1 - betaS) * |c| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg h1']
    _ ≤ betaS * 1 + (1 - betaS) * 1 := by gcongr
    _ = 1 := by ring

/-- Single-step invariance of `|s_t| ≤ 1` under `hgmStep` when `β_s ∈ [0, 1]` and `0 ≤ ε`. -/
theorem abs_hgmStep_hindsight_le_one (cfg : HgmParams) {d : ℕ} (st : HgmState d)
    (g : EuclideanSpace ℝ (Fin d)) (hβ0 : 0 ≤ cfg.betaS) (hβ1 : cfg.betaS ≤ 1)
    (heps : 0 ≤ cfg.eps) (hs : |st.hindsight| ≤ 1) :
    |(hgmStep cfg st g).hindsight| ≤ 1 := by
  rw [hgmStep_hindsight]
  exact abs_hgmSmoothSignal_le_one hβ0 hβ1 hs (abs_hgmCosineSim_le_one g st.firstMoment heps)

/-- Rollout invariance of `|s_t| ≤ 1` along `hgmRollout` from any state satisfying
`|st.hindsight| ≤ 1` when `β_s ∈ [0, 1]` and `0 ≤ ε`. -/
theorem abs_hgmRollout_hindsight_le_one (cfg : HgmParams) {d : ℕ}
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (n : ℕ) (st : HgmState d)
    (hβ0 : 0 ≤ cfg.betaS) (hβ1 : cfg.betaS ≤ 1) (heps : 0 ≤ cfg.eps) (hs : |st.hindsight| ≤ 1) :
    |(hgmRollout cfg grad n st).hindsight| ≤ 1 := by
  induction n with
  | zero => exact hs
  | succ n ih => exact abs_hgmStep_hindsight_le_one cfg _ _ hβ0 hβ1 heps ih

/-- Quantitative warmup envelope `|s_n| ≤ 1 - β_s ^ n` along `hgmRollout` starting from
`HgmState.init θ₀` when `β_s ∈ [0, 1]` and `0 ≤ ε`. -/
theorem abs_hgmRollout_init_hindsight_le (cfg : HgmParams) {d : ℕ}
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (hβ0 : 0 ≤ cfg.betaS) (hβ1 : cfg.betaS ≤ 1)
    (heps : 0 ≤ cfg.eps) :
    |(hgmRollout cfg grad n (HgmState.init θ₀)).hindsight| ≤ 1 - cfg.betaS ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let s := hgmRollout cfg grad n (HgmState.init θ₀)
    have h1' : 0 ≤ 1 - cfg.betaS := sub_nonneg.mpr hβ1
    have hc : |hgmCosineSim (grad s.step s.params) s.firstMoment cfg.eps| ≤ 1 :=
      abs_hgmCosineSim_le_one _ _ heps
    rw [hgmRollout_succ, hgmStep_hindsight, hgmSmoothSignal_def]
    calc
      |cfg.betaS * s.hindsight +
          (1 - cfg.betaS) * hgmCosineSim (grad s.step s.params) s.firstMoment cfg.eps|
        ≤ |cfg.betaS * s.hindsight| +
            |(1 - cfg.betaS) * hgmCosineSim (grad s.step s.params) s.firstMoment cfg.eps| :=
          abs_add_le _ _
      _ = cfg.betaS * |s.hindsight| +
            (1 - cfg.betaS) * |hgmCosineSim (grad s.step s.params) s.firstMoment cfg.eps| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hβ0, abs_of_nonneg h1']
      _ ≤ cfg.betaS * (1 - cfg.betaS ^ n) + (1 - cfg.betaS) * 1 := by gcongr
      _ = 1 - cfg.betaS ^ (n + 1) := by ring

/-- Every `hgmRollout` iterate starting from `HgmState.init θ₀` satisfies `|s_n| ≤ 1` when
`β_s ∈ [0, 1]` and `0 ≤ ε`. -/
theorem abs_hgmRollout_init_hindsight_le_one (cfg : HgmParams) {d : ℕ}
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (hβ0 : 0 ≤ cfg.betaS) (hβ1 : cfg.betaS ≤ 1)
    (heps : 0 ≤ cfg.eps) :
    |(hgmRollout cfg grad n (HgmState.init θ₀)).hindsight| ≤ 1 :=
  abs_hgmRollout_hindsight_le_one cfg grad n (HgmState.init θ₀) hβ0 hβ1 heps (by simp)

/-- Strict positivity of the modulated learning rate `hgmEffectiveLr lr gamma s` when `0 < lr`. -/
theorem hgmEffectiveLr_pos {lr gamma s : ℝ} (hlr : 0 < lr) :
    0 < hgmEffectiveLr lr gamma s :=
  mul_pos hlr (Real.exp_pos _)

/-- Nonnegativity of the modulated learning rate `hgmEffectiveLr lr gamma s` when `0 ≤ lr`. -/
theorem hgmEffectiveLr_nonneg {lr gamma s : ℝ} (hlr : 0 ≤ lr) :
    0 ≤ hgmEffectiveLr lr gamma s :=
  mul_nonneg hlr (Real.exp_nonneg _)

/-- Lower envelope `α * exp(-|γ|) ≤ η_t` whenever `0 ≤ α` and `|s_t| ≤ 1`. -/
theorem hgmEffectiveLr_ge_of_abs_le_one {lr gamma s : ℝ} (hlr : 0 ≤ lr) (hs : |s| ≤ 1) :
    lr * Real.exp (-|gamma|) ≤ hgmEffectiveLr lr gamma s := by
  rw [hgmEffectiveLr_def]
  have hmul : |gamma * s| ≤ |gamma| := by
    rw [abs_mul]
    calc
      |gamma| * |s| ≤ |gamma| * 1 := by gcongr
      _ = |gamma| := mul_one _
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp hmul).1) hlr

/-- Upper envelope `η_t ≤ α * exp(|γ|)` whenever `0 ≤ α` and `|s_t| ≤ 1`. -/
theorem hgmEffectiveLr_le_of_abs_le_one {lr gamma s : ℝ} (hlr : 0 ≤ lr) (hs : |s| ≤ 1) :
    hgmEffectiveLr lr gamma s ≤ lr * Real.exp |gamma| := by
  rw [hgmEffectiveLr_def]
  have hmul : |gamma * s| ≤ |gamma| := by
    rw [abs_mul]
    calc
      |gamma| * |s| ≤ |gamma| * 1 := by gcongr
      _ = |gamma| := mul_one _
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp hmul).2) hlr

/-- Directional acceleration: when `0 < lr`, `0 < gamma`, and `0 < s`, the modulated learning rate
strictly exceeds the base learning rate `lr`. -/
theorem hgmEffectiveLr_gt_lr_of_pos {lr gamma s : ℝ} (hlr : 0 < lr) (hγ : 0 < gamma)
    (hs : 0 < s) :
    lr < hgmEffectiveLr lr gamma s := by
  rw [hgmEffectiveLr_def]
  exact lt_mul_of_one_lt_right hlr (Real.one_lt_exp_iff.mpr (mul_pos hγ hs))

/-- Oscillation damping: when `0 < lr`, `0 < gamma`, and `s < 0`, the modulated learning rate is
strictly smaller than the base learning rate `lr`. -/
theorem hgmEffectiveLr_lt_lr_of_neg {lr gamma s : ℝ} (hlr : 0 < lr) (hγ : 0 < gamma)
    (hs : s < 0) :
    hgmEffectiveLr lr gamma s < lr := by
  rw [hgmEffectiveLr_def]
  exact mul_lt_of_lt_one_right hlr (Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hγ hs))

/-- Strict monotonicity of `s ↦ hgmEffectiveLr lr gamma s` when `0 < lr` and `0 < gamma`. -/
theorem strictMono_hgmEffectiveLr {lr gamma : ℝ} (hlr : 0 < lr) (hγ : 0 < gamma) :
    StrictMono (hgmEffectiveLr lr gamma) := fun _ _ hab ↦ by
  rw [hgmEffectiveLr_def, hgmEffectiveLr_def]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hab hγ)) hlr

/-- Global stationarity of closed-loop HGM feedback at a critical point `grad θ₀ = 0`:
`params = θ₀`, `firstMoment = 0`, `secondMoment = 0`, `hindsight = 0`, and `step = n` for all
`n : ℕ`. -/
theorem hgmFeedback_of_grad_zero (cfg : HgmParams) {d : ℕ}
    (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (hg : grad θ₀ = 0) (n : ℕ) :
    hgmFeedback cfg grad n θ₀ =
      { step := n, params := θ₀, firstMoment := 0, secondMoment := 0, hindsight := 0 } := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hgmFeedback_succ, ih]
    ext <;> simp [hg]

/-! ### Exact equivalence with Adam on step 1 and when `gamma = 0` -/

/-- On the very first step from `HgmState.init θ₀`, since `m₀ = 0` and `s₀ = 0`, the hindsight
signal vanishes (`s₁ = 0`) and `hgmStep` coincides identically with `adamStep` for every `gamma`. -/
theorem toAdamState_hgmStep_init (cfg : HgmParams) {d : ℕ} (θ₀ g : EuclideanSpace ℝ (Fin d)) :
    (hgmStep cfg (HgmState.init θ₀) g).toAdamState =
      adamStep cfg.toAdamParams (AdamState.init θ₀.ofLp) g.ofLp := by
  ext i <;> simp

/-- When hindsight sensitivity vanishes (`cfg.gamma = 0`), a single `hgmStep` projects to the exact
`adamStep` transition on `AdamState (Fin d)`. -/
theorem toAdamState_hgmStep_of_gamma_zero {cfg : HgmParams} {d : ℕ} (st : HgmState d)
    (g : EuclideanSpace ℝ (Fin d)) (hγ : cfg.gamma = 0) :
    (hgmStep cfg st g).toAdamState = adamStep cfg.toAdamParams st.toAdamState g.ofLp := by
  ext i <;> simp [hγ]

/-- When `cfg.gamma = 0`, the `n`-step `hgmRollout` trajectory projects at every step to the
`n`-step `adamRollout` trajectory under the corresponding coordinate gradient oracle. -/
theorem toAdamState_hgmRollout_of_gamma_zero {cfg : HgmParams} {d : ℕ}
    (grad : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (n : ℕ) (st : HgmState d)
    (hγ : cfg.gamma = 0) :
    (hgmRollout cfg grad n st).toAdamState =
      adamRollout cfg.toAdamParams (fun k x ↦ (grad k (WithLp.toLp 2 x)).ofLp) n
        st.toAdamState := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hgmRollout_succ, toAdamState_hgmStep_of_gamma_zero _ _ hγ, adamRollout_succ, ← ih]
    simp

/-- When `cfg.gamma = 0`, closed-loop `hgmFeedback` from `θ₀` projects at every iteration to
closed-loop `adamFeedback` from `θ₀.ofLp`. -/
theorem toAdamState_hgmFeedback_of_gamma_zero {cfg : HgmParams} {d : ℕ}
    (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (hγ : cfg.gamma = 0) :
    (hgmFeedback cfg grad n θ₀).toAdamState =
      adamFeedback cfg.toAdamParams (fun x ↦ (grad (WithLp.toLp 2 x)).ofLp) n θ₀.ofLp := by
  rw [hgmFeedback_def, adamFeedback_def, toAdamState_hgmRollout_of_gamma_zero _ _ _ hγ,
    HgmState.toAdamState_init]

/-! ### Non-convex benchmark functions: 2D Rosenbrock and `d`-dimensional Rastrigin -/

/-- Helper bridging a Fréchet derivative matching `h ↦ ∑ i, g i * h i` on `EuclideanSpace ℝ (Fin d)`
to `HasGradientAt`. -/
private lemma hasGradientAt_of_hasFDerivAt_coord {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin d)} (g : Fin d → ℝ)
    (hfd : HasFDerivAt f L x) (hL : ∀ h : EuclideanSpace ℝ (Fin d), L h = ∑ i : Fin d, g i * h i) :
    HasGradientAt f (WithLp.toLp 2 g) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hfd using 1
  ext h
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, hL]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

/-- The classical 2D Rosenbrock valley benchmark function
`f(x₀, x₁) = (1 - x₀) ^ 2 + 100 * (x₁ - x₀ ^ 2) ^ 2` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def rosenbrock (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 - x 0) ^ 2 + 100 * (x 1 - (x 0) ^ 2) ^ 2

/-- Function-level unfolding of `rosenbrock`. -/
theorem rosenbrock_def :
    rosenbrock = fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 - x 0) ^ 2 + 100 * (x 1 - (x 0) ^ 2) ^ 2 :=
  rfl

@[simp, grind =]
theorem rosenbrock_apply (x : EuclideanSpace ℝ (Fin 2)) :
    rosenbrock x = (1 - x 0) ^ 2 + 100 * (x 1 - (x 0) ^ 2) ^ 2 := rfl

/-- Nonnegativity of `rosenbrock` across `EuclideanSpace ℝ (Fin 2)`. -/
theorem rosenbrock_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ rosenbrock x := by
  rw [rosenbrock_apply]; positivity

/-- `rosenbrock` vanishes uniquely at its global minimizer `(1, 1)`. -/
theorem rosenbrock_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2)) :
    rosenbrock x = 0 ↔ x = WithLp.toLp 2 ![1, 1] := by
  constructor
  · intro h
    rw [rosenbrock_apply] at h
    have h1 : (1 - x 0) ^ 2 = 0 := by
      nlinarith [sq_nonneg (1 - x 0), sq_nonneg (x 1 - (x 0) ^ 2)]
    have hx0 : x 0 = 1 := by linarith [sq_eq_zero_iff.mp h1]
    rw [hx0] at h
    have h2 : (x 1 - 1) ^ 2 = 0 := by nlinarith
    have hx1 : x 1 = 1 := by linarith [sq_eq_zero_iff.mp h2]
    ext i
    fin_cases i <;> simp [hx0, hx1]
  · rintro rfl
    simp

/-- Exact Euclidean gradient of `rosenbrock` at any point `x : EuclideanSpace ℝ (Fin 2)`. -/
theorem hasGradientAt_rosenbrock (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt rosenbrock
      (WithLp.toLp 2
        ![-2 * (1 - x 0) - 400 * x 0 * (x 1 - (x 0) ^ 2), 200 * (x 1 - (x 0) ^ 2)]) x := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) p0 x := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) p1 x := p1.hasFDerivAt
  have hterm1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 - y 0) ^ 2)
      ((2 • (1 - x 0) ^ (2 - 1)) • (0 - p0)) x :=
    ((hasFDerivAt_const (1 : ℝ) x).sub hp0).pow 2
  have hterm2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 100 * (y 1 - (y 0) ^ 2) ^ 2)
      ((100 : ℝ) • ((2 • (x 1 - (x 0) ^ 2) ^ (2 - 1)) • (p1 - (2 • (x 0) ^ (2 - 1)) • p0))) x :=
    ((hp1.sub (hp0.pow 2)).pow 2).const_mul 100
  refine hasGradientAt_of_hasFDerivAt_coord _ (hterm1.add hterm2) fun h ↦ ?_
  simp only [add_apply, smul_apply, sub_apply, zero_apply, p0, p1, PiLp.proj_apply,
    nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- `rosenbrock` is non-convex on `EuclideanSpace ℝ (Fin 2)`, witnessed along the segment between
`(-1, 1)` and `(1, 1)` with midpoint `(0, 1)`. -/
theorem not_convexOn_rosenbrock : ¬ ConvexOn ℝ Set.univ rosenbrock := by
  intro hconv
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hmid : rosenbrock ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ≤
      (1 / 2 : ℝ) • rosenbrock x + (1 / 2 : ℝ) • rosenbrock y :=
    hconv.2 (Set.mem_univ x) (Set.mem_univ y) (by norm_num) (by norm_num) (by norm_num)
  have hxy : ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) = WithLp.toLp 2 ![0, 1] := by
    ext i
    fin_cases i
    · simp [x, y]
    · simp only [PiLp.add_apply, PiLp.smul_apply, x, y, smul_eq_mul]; norm_num
  rw [hxy] at hmid
  simp only [rosenbrock_apply, x, y, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul] at hmid
  norm_num at hmid

/-- The `d`-dimensional Rastrigin benchmark function
`f(x) = A * d + ∑ i, (x_i ^ 2 - A * cos(2 * π * x_i))` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def rastrigin {d : ℕ} (A : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  A * (d : ℝ) + ∑ i : Fin d, ((x i) ^ 2 - A * Real.cos (2 * Real.pi * x i))

/-- Function-level unfolding of `rastrigin`. -/
theorem rastrigin_def {d : ℕ} (A : ℝ) :
    rastrigin (d := d) A =
      fun x : EuclideanSpace ℝ (Fin d) ↦
        A * (d : ℝ) + ∑ i : Fin d, ((x i) ^ 2 - A * Real.cos (2 * Real.pi * x i)) := rfl

/-- Pointwise evaluation of `rastrigin`. -/
theorem rastrigin_apply {d : ℕ} (A : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rastrigin A x = A * (d : ℝ) + ∑ i : Fin d, ((x i) ^ 2 - A * Real.cos (2 * Real.pi * x i)) :=
  rfl

/-- Sum-of-nonnegative-terms representation
`rastrigin A x = ∑ i, (x_i ^ 2 + A * (1 - cos(2 * π * x_i)))`. -/
theorem rastrigin_eq_sum {d : ℕ} (A : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rastrigin A x = ∑ i : Fin d, ((x i) ^ 2 + A * (1 - Real.cos (2 * Real.pi * x i))) := by
  have hconst : ∑ _i : Fin d, A = A * (d : ℝ) := by
    simp [mul_comm]
  rw [rastrigin_apply, ← hconst, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

@[simp, grind =]
theorem rastrigin_zero {d : ℕ} (A : ℝ) : rastrigin A (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  rw [rastrigin_eq_sum]
  simp

/-- Nonnegativity of `rastrigin A x` whenever `0 ≤ A`. -/
theorem rastrigin_nonneg {d : ℕ} {A : ℝ} (hA : 0 ≤ A) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ rastrigin A x := by
  rw [rastrigin_eq_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  exact add_nonneg (sq_nonneg _)
    (mul_nonneg hA (sub_nonneg.mpr (Real.cos_le_one (2 * Real.pi * x i))))

/-- For `0 ≤ A`, `rastrigin A x = 0` holds if and only if `x = 0`. -/
theorem rastrigin_eq_zero_iff {d : ℕ} {A : ℝ} (hA : 0 ≤ A) (x : EuclideanSpace ℝ (Fin d)) :
    rastrigin A x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [rastrigin_eq_sum] at h
    have hterm_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        0 ≤ (x i) ^ 2 + A * (1 - Real.cos (2 * Real.pi * x i)) := fun i _ ↦
      add_nonneg (sq_nonneg _)
        (mul_nonneg hA (sub_nonneg.mpr (Real.cos_le_one (2 * Real.pi * x i))))
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp h
    ext i
    have hi := hall i (Finset.mem_univ i)
    have hcos : 0 ≤ A * (1 - Real.cos (2 * Real.pi * x i)) :=
      mul_nonneg hA (sub_nonneg.mpr (Real.cos_le_one (2 * Real.pi * x i)))
    have hsq : (x i) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    simpa using sq_eq_zero_iff.mp hsq
  · rintro rfl
    exact rastrigin_zero A

/-- Exact Euclidean gradient of `rastrigin A` at any point `x : EuclideanSpace ℝ (Fin d)`. -/
theorem hasGradientAt_rastrigin {d : ℕ} (A : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (rastrigin A)
      (WithLp.toLp 2 (fun i ↦ 2 * x i + 2 * Real.pi * A * Real.sin (2 * Real.pi * x i))) x := by
  let g : Fin d → ℝ := fun i ↦ 2 * x i + 2 * Real.pi * A * Real.sin (2 * Real.pi * x i)
  let P : ∀ i : Fin d, EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun i ↦ PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i
  have hcoord : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (y i) ^ 2 - A * Real.cos (2 * Real.pi * y i))
        (g i • P i) x := by
    intro i _
    have h1d : HasDerivAt (fun t : ℝ ↦ t ^ 2 - A * Real.cos (2 * Real.pi * t)) (g i) (x i) := by
      have hlin : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t) (2 * Real.pi) (x i) := by
        simpa using (hasDerivAt_id (x i)).const_mul (2 * Real.pi)
      have hcos : HasDerivAt (fun t : ℝ ↦ A * Real.cos (2 * Real.pi * t))
          (A * (-Real.sin (2 * Real.pi * x i) * (2 * Real.pi))) (x i) :=
        (hlin.cos).const_mul A
      have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x i) (x i) := by
        simpa using hasDerivAt_pow 2 (x i)
      convert hpow.sub hcos using 1
      simp only [g]
      ring
    exact h1d.comp_hasFDerivAt x (P i).hasFDerivAt
  have hsum := HasFDerivAt.sum hcoord
  have hfull : HasFDerivAt (rastrigin A) (∑ i ∈ Finset.univ, g i • P i) x := by
    simpa [rastrigin_def] using hsum.const_add (A * (d : ℝ))
  refine hasGradientAt_of_hasFDerivAt_coord g hfull fun h ↦ ?_
  simp [P]

/-- For every positive dimension `0 < d`, `rastrigin 10` is non-convex on
`EuclideanSpace ℝ (Fin d)`, witnessed along the first coordinate axis between `0` and `e₀` with
midpoint `(1/2) e₀`. -/
theorem not_convexOn_rastrigin {d : ℕ} (hd : 0 < d) :
    ¬ ConvexOn ℝ Set.univ (rastrigin (d := d) 10) := by
  intro hconv
  let i₀ : Fin d := ⟨0, hd⟩
  let x : EuclideanSpace ℝ (Fin d) := 0
  let y : EuclideanSpace ℝ (Fin d) := PiLp.single 2 i₀ 1
  have hmid : rastrigin 10 ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ≤
      (1 / 2 : ℝ) • rastrigin 10 x + (1 / 2 : ℝ) • rastrigin 10 y :=
    hconv.2 (Set.mem_univ x) (Set.mem_univ y) (by norm_num) (by norm_num) (by norm_num)
  have hxy : ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) = PiLp.single 2 i₀ (1 / 2 : ℝ) := by
    ext i
    by_cases hi : i = i₀
    · subst hi; simp [x, y]
    · simp [x, y, hi]
  have hy_val : rastrigin 10 y = 1 := by
    rw [rastrigin_eq_sum, Finset.sum_eq_single i₀]
    · simp [y, Real.cos_two_pi]
    · intro i _ hi
      simp [y, hi]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  have hmid_val : rastrigin 10 (PiLp.single 2 i₀ (1 / 2 : ℝ)) = 81 / 4 := by
    rw [rastrigin_eq_sum, Finset.sum_eq_single i₀]
    · have hpi : (2 : ℝ) * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
      simp only [PiLp.single_eq_same, hpi, Real.cos_pi]
      norm_num
    · intro i _ hi
      simp [hi]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  rw [hxy, hmid_val, show rastrigin 10 x = 0 from rastrigin_zero 10, hy_val] at hmid
  simp only [smul_eq_mul] at hmid
  norm_num at hmid

/-! ### Directional-boost and oscillation-damping witnesses under `hgmPaperDefaultParams` -/

private lemma hgm_and_adam_step_disp_eq {cfg : HgmParams} {d : ℕ} (hcfg : cfg.IsAdmissible)
    (st₁ : HgmState d) (g : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |(hgmStep cfg st₁ g).params i - st₁.params i| =
        hgmEffectiveLr cfg.lr cfg.gamma (hgmStep cfg st₁ g).hindsight *
          (|hgmFirstMomentHat cfg (hgmStep cfg st₁ g) i| /
            (Real.sqrt (hgmSecondMomentHat cfg (hgmStep cfg st₁ g) i) + cfg.eps)) ∧
      |(adamStep cfg.toAdamParams st₁.toAdamState g.ofLp).params i - st₁.params i| =
        cfg.lr *
          (|hgmFirstMomentHat cfg (hgmStep cfg st₁ g) i| /
            (Real.sqrt (hgmSecondMomentHat cfg (hgmStep cfg st₁ g) i) + cfg.eps)) := by
  have hden_pos : 0 < Real.sqrt (hgmSecondMomentHat cfg (hgmStep cfg st₁ g) i) + cfg.eps :=
    sqrt_hgmSecondMomentHat_add_eps_pos cfg (hgmStep cfg st₁ g) i hcfg.eps_pos
  have hη_pos : 0 < hgmEffectiveLr cfg.lr cfg.gamma (hgmStep cfg st₁ g).hindsight :=
    hgmEffectiveLr_pos hcfg.lr_pos
  refine ⟨?_, ?_⟩
  · rw [hgmStep_params_eq_hat cfg st₁ g i, sub_sub_cancel_left, abs_neg, abs_mul, abs_div,
      abs_of_pos hη_pos, abs_of_pos hden_pos]
  · have hm_eq :
        adamFirstMomentHat cfg.toAdamParams
            (adamStep cfg.toAdamParams st₁.toAdamState g.ofLp) i =
          hgmFirstMomentHat cfg (hgmStep cfg st₁ g) i := by
      rw [hgmFirstMomentHat_eq_adamFirstMomentHat, adamFirstMomentHat_def, adamFirstMomentHat_def,
        ← toAdamState_firstMoment_hgmStep]
      rfl
    have hv_eq :
        adamSecondMomentHat cfg.toAdamParams
            (adamStep cfg.toAdamParams st₁.toAdamState g.ofLp) i =
          hgmSecondMomentHat cfg (hgmStep cfg st₁ g) i := by
      rw [hgmSecondMomentHat_eq_adamSecondMomentHat, adamSecondMomentHat_def,
        adamSecondMomentHat_def, ← toAdamState_secondMoment_hgmStep]
      rfl
    change |(adamStep cfg.toAdamParams st₁.toAdamState g.ofLp).params i - st₁.toAdamState.params i|
      = _
    rw [abs_adamStep_params_sub_eq cfg.toAdamParams st₁.toAdamState g.ofLp i hcfg.lr_pos.le
        hcfg.eps_pos, hm_eq, hv_eq, HgmParams.toAdamParams_lr, HgmParams.toAdamParams_eps,
      mul_div_assoc]

/-- Directional-acceleration witness on `EuclideanSpace ℝ (Fin 2)` under `hgmPaperDefaultParams`:
given two consecutive aligned gradients `g = (1, 1)` starting from the origin, at step `2` the
smoothed hindsight signal is strictly positive (`0 < st₂.hindsight`) and HGM takes a strictly
larger coordinate step than Adam on every coordinate `i : Fin 2`. -/
theorem hgmPaperDefaultParams_aligned_fin2_boost :
    let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let st₁ := hgmStep hgmPaperDefaultParams (HgmState.init 0) g
    let st₂ := hgmStep hgmPaperDefaultParams st₁ g
    let ast₁ := adamStep hgmPaperDefaultParams.toAdamParams (AdamState.init 0) g.ofLp
    let ast₂ := adamStep hgmPaperDefaultParams.toAdamParams ast₁ g.ofLp
    0 < st₂.hindsight ∧
      ∀ i : Fin 2, |ast₂.params i - ast₁.params i| < |st₂.params i - st₁.params i| := by
  dsimp only
  set cfg := hgmPaperDefaultParams
  set g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  set st₁ := hgmStep cfg (HgmState.init 0) g
  set st₂ := hgmStep cfg st₁ g
  set ast₁ := adamStep cfg.toAdamParams (AdamState.init 0) g.ofLp
  set ast₂ := adamStep cfg.toAdamParams ast₁ g.ofLp
  have hcfg : cfg.IsAdmissible := hgmPaperDefaultParams_isAdmissible
  have hast₁ : st₁.toAdamState = ast₁ := toAdamState_hgmStep_init cfg 0 g
  have hinner_pos : 0 < inner ℝ g st₁.firstMoment := by
    simp only [st₁, hgmStep_firstMoment, HgmState.init_firstMoment, smul_zero, zero_add,
      PiLp.inner_apply, Fin.sum_univ_two, PiLp.smul_apply, smul_eq_mul, g, Matrix.cons_val_zero,
      Matrix.cons_val_one, cfg, hgmPaperDefaultParams_beta1]
    norm_num
  have hc_pos : 0 < hgmCosineSim g st₁.firstMoment cfg.eps :=
    div_pos hinner_pos (norm_mul_norm_add_eps_pos g st₁.firstMoment hcfg.eps_pos)
  have hs_pos : 0 < st₂.hindsight := by
    have hs₁ : st₁.hindsight = 0 := by simp [st₁]
    rw [show st₂.hindsight = hgmSmoothSignal cfg.betaS st₁.hindsight
      (hgmCosineSim g st₁.firstMoment cfg.eps) from rfl, hs₁, hgmSmoothSignal_def]
    have h1βS : 0 < 1 - cfg.betaS := sub_pos.mpr hcfg.betaS_lt_one
    linarith [mul_pos h1βS hc_pos]
  refine ⟨hs_pos, fun i ↦ ?_⟩
  have hgi : g i = 1 := by fin_cases i <;> rfl
  have hm₁i : st₁.firstMoment i = 1 / 10 := by simp [st₁, hgi, cfg]; norm_num
  have hmHat_ne : hgmFirstMomentHat cfg st₂ i ≠ 0 := by
    rw [hgmFirstMomentHat_def]
    simp only [st₂, hgmStep_step, st₁, HgmState.init_step, zero_add]
    rw [hgmStep_firstMoment_apply, hm₁i, hgi]
    simp only [cfg, hgmPaperDefaultParams_beta1]
    norm_num
  have hr_pos :
      0 < |hgmFirstMomentHat cfg st₂ i| /
          (Real.sqrt (hgmSecondMomentHat cfg st₂ i) + cfg.eps) :=
    div_pos (abs_pos.mpr hmHat_ne) (sqrt_hgmSecondMomentHat_add_eps_pos cfg st₂ i hcfg.eps_pos)
  have hη_gt : cfg.lr < hgmEffectiveLr cfg.lr cfg.gamma st₂.hindsight :=
    hgmEffectiveLr_gt_lr_of_pos hcfg.lr_pos (by simp [cfg]) hs_pos
  obtain ⟨hhgm_disp, hadam_disp⟩ := hgm_and_adam_step_disp_eq hcfg st₁ g i
  rw [show ast₂ = adamStep cfg.toAdamParams st₁.toAdamState g.ofLp by rw [hast₁],
    show ast₁.params i = st₁.params i by rw [← hast₁]; rfl, hadam_disp, hhgm_disp]
  exact mul_lt_mul_of_pos_right hη_gt hr_pos

/-- Oscillation-damping witness on `EuclideanSpace ℝ (Fin 2)` under `hgmPaperDefaultParams`:
when gradient `g₁ = (1, 1)` at step `1` reverses to `g₂ = (-1, -1)` at step `2`, the smoothed
hindsight signal becomes strictly negative (`st₂.hindsight < 0`) and HGM strictly damps every
coordinate step below Adam. -/
theorem hgmPaperDefaultParams_antialigned_fin2_damping :
    let g₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let g₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, -1]
    let st₁ := hgmStep hgmPaperDefaultParams (HgmState.init 0) g₁
    let st₂ := hgmStep hgmPaperDefaultParams st₁ g₂
    let ast₁ := adamStep hgmPaperDefaultParams.toAdamParams (AdamState.init 0) g₁.ofLp
    let ast₂ := adamStep hgmPaperDefaultParams.toAdamParams ast₁ g₂.ofLp
    st₂.hindsight < 0 ∧
      ∀ i : Fin 2, |st₂.params i - st₁.params i| < |ast₂.params i - ast₁.params i| := by
  dsimp only
  set cfg := hgmPaperDefaultParams
  set g₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  set g₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, -1]
  set st₁ := hgmStep cfg (HgmState.init 0) g₁
  set st₂ := hgmStep cfg st₁ g₂
  set ast₁ := adamStep cfg.toAdamParams (AdamState.init 0) g₁.ofLp
  set ast₂ := adamStep cfg.toAdamParams ast₁ g₂.ofLp
  have hcfg : cfg.IsAdmissible := hgmPaperDefaultParams_isAdmissible
  have hast₁ : st₁.toAdamState = ast₁ := toAdamState_hgmStep_init cfg 0 g₁
  have hg₂_eq : g₂ = -g₁ := by ext i; fin_cases i <;> simp [g₁, g₂]
  have hinner_pos : 0 < inner ℝ g₁ st₁.firstMoment := by
    simp only [st₁, hgmStep_firstMoment, HgmState.init_firstMoment, smul_zero, zero_add,
      PiLp.inner_apply, Fin.sum_univ_two, PiLp.smul_apply, smul_eq_mul, g₁, Matrix.cons_val_zero,
      Matrix.cons_val_one, cfg, hgmPaperDefaultParams_beta1]
    norm_num
  have hc_neg : hgmCosineSim g₂ st₁.firstMoment cfg.eps < 0 := by
    rw [hg₂_eq, hgmCosineSim_neg_left, neg_lt_zero]
    exact div_pos hinner_pos (norm_mul_norm_add_eps_pos g₁ st₁.firstMoment hcfg.eps_pos)
  have hs_neg : st₂.hindsight < 0 := by
    have hs₁ : st₁.hindsight = 0 := by simp [st₁]
    rw [show st₂.hindsight = hgmSmoothSignal cfg.betaS st₁.hindsight
      (hgmCosineSim g₂ st₁.firstMoment cfg.eps) from rfl, hs₁, hgmSmoothSignal_def]
    have h1βS : 0 < 1 - cfg.betaS := sub_pos.mpr hcfg.betaS_lt_one
    linarith [mul_neg_of_pos_of_neg h1βS hc_neg]
  refine ⟨hs_neg, fun i ↦ ?_⟩
  have hg₁i : g₁ i = 1 := by fin_cases i <;> rfl
  have hg₂i : g₂ i = -1 := by fin_cases i <;> rfl
  have hm₁i : st₁.firstMoment i = 1 / 10 := by simp [st₁, hg₁i, cfg]; norm_num
  have hmHat_ne : hgmFirstMomentHat cfg st₂ i ≠ 0 := by
    rw [hgmFirstMomentHat_def]
    simp only [st₂, hgmStep_step, st₁, HgmState.init_step, zero_add]
    rw [hgmStep_firstMoment_apply, hm₁i, hg₂i]
    simp only [cfg, hgmPaperDefaultParams_beta1]
    norm_num
  have hr_pos :
      0 < |hgmFirstMomentHat cfg st₂ i| /
          (Real.sqrt (hgmSecondMomentHat cfg st₂ i) + cfg.eps) :=
    div_pos (abs_pos.mpr hmHat_ne) (sqrt_hgmSecondMomentHat_add_eps_pos cfg st₂ i hcfg.eps_pos)
  have hη_lt : hgmEffectiveLr cfg.lr cfg.gamma st₂.hindsight < cfg.lr :=
    hgmEffectiveLr_lt_lr_of_neg hcfg.lr_pos (by simp [cfg]) hs_neg
  obtain ⟨hhgm_disp, hadam_disp⟩ := hgm_and_adam_step_disp_eq hcfg st₁ g₂ i
  rw [show ast₂ = adamStep cfg.toAdamParams st₁.toAdamState g₂.ofLp by rw [hast₁],
    show ast₁.params i = st₁.params i by rw [← hast₁]; rfl, hhgm_disp, hadam_disp]
  exact mul_lt_mul_of_pos_right hη_lt hr_pos

end Papers.arxiv_2506_22479
