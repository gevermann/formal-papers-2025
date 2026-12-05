module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Awais, Abu Safyan Ali, Giacomo
   Dimarco, Federica Ferrarese, Lorenzo Pareschi, "A data augmentation strategy for deep neural
   networks with application to epidemic modelling", arXiv:2502.21033v2,
   https://arxiv.org/abs/2502.21033v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.MetricSpace.Lipschitz

import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Feed-Forward and Nonlinear Autoregressive Neural Networks for Epidemic Forecasting

This module formalizes Section 4 of Muhammad Awais, Abu Safyan Ali, Giacomo Dimarco, Federica
Ferrarese, and Lorenzo Pareschi, *"A data augmentation strategy for deep neural networks with
application to epidemic modelling"* (`arXiv:2502.21033`), under standard Lean axioms.

We formalize the multilayer neural network architectures, empirical real-and-synthetic combined
training loss, open-loop and closed-loop nonlinear autoregressive (`NAR`) dynamics, global
Lipschitz regularity under hyperbolic tangent activations, discrete Gronwall multi-step forecast
error bounds, and concrete non-vacuity and extrapolation witnesses:

1. **Feed-forward neural network (`FNN`) realizations and architecture**:
   scalar-time to infected-fraction evaluator `fnnEval` built on `NeuralNetwork.ANN`, continuity
   and `C^∞` smoothness under `Real.tanh`, structural collapse of unactivated consecutive affine
   layers (`realize_cons_comp`, `realize_single_comp`,
   `not_exists_unactivated_twoLayer_approx_sq_Icc`), universal
   interpolation of continuous epidemic trajectories on `[t_l, T]` under both `Real.sigmoid` and
   `Real.tanh` (`exists_fnn_sigmoid_approx_Icc`, `exists_fnn_tanh_approx_Icc`), and the exact
   3-hidden-layer width-10 architecture `threeLayerFNN` (`251` scalar parameters).
2. **Empirical mean-squared error and combined real-synthetic loss**:
   `empiricalMSE` and `combinedLoss`, weight specializations `(ω_r, ω_s) = (1, 0)` and `(0, 1)`,
   nonnegativity, zero-loss characterization, pointwise residual control, compact parameter-space
   minimizer existence, global optimality of exact interpolants, and the synthetic-augmentation
   error transfer bound `empiricalMSE_true_le_combinedLoss_add_synthetic`.
3. **Nonlinear autoregressive (`NAR`) dynamics and forecast stability**:
   order-`d` lag-window evaluator `narStepEval`, the exact order-2 3-hidden-layer width-10
   architecture `threeLayerNAR2` (`261` scalar parameters), `lagWindow`, `narOpenLoop`, and
   recursive `narClosedLoop` rollout, exact trajectory reproduction under vanishing open-loop
   training error, global `1`-Lipschitz continuity of `Real.tanh` and explicit matrix-norm
   Lipschitz bounds for arbitrary multilayer `Real.tanh` networks, discrete Gronwall multi-step
   error bounds (`narClosedLoop_window_error_le`, `narClosedLoop_exactInit_error_le`,
   `narClosedLoop_exactInit_linear_error_le`, `narClosedLoop_exactInit_geom_error_le`), and a
   nonzero-weight `threeLayerNAR2` / `threeLayerFNN` witness on `Real.tanh`.

## Main declarations

- **Feed-forward realizations and `threeLayerFNN`**:
  `Papers.arxiv_2502_21033.fnnEval`,
  `Papers.arxiv_2502_21033.continuous_fnnEval`,
  `Papers.arxiv_2502_21033.contDiff_fnnEval_tanh`,
  `Papers.arxiv_2502_21033.realize_cons_comp`,
  `Papers.arxiv_2502_21033.realize_single_comp`,
  `Papers.arxiv_2502_21033.not_exists_unactivated_twoLayer_approx_sq_Icc`,
  `Papers.arxiv_2502_21033.exists_fnn_sigmoid_approx_Icc`,
  `Papers.arxiv_2502_21033.exists_fnn_tanh_approx_Icc`,
  `Papers.arxiv_2502_21033.threeLayerFNN`,
  `Papers.arxiv_2502_21033.paramCount_threeLayerFNN`.
- **Empirical MSE and combined real-synthetic training loss**:
  `Papers.arxiv_2502_21033.empiricalMSE`,
  `Papers.arxiv_2502_21033.combinedLoss`,
  `Papers.arxiv_2502_21033.combinedLoss_realOnly`,
  `Papers.arxiv_2502_21033.combinedLoss_syntheticOnly`,
  `Papers.arxiv_2502_21033.combinedLoss_eq_zero_iff`,
  `Papers.arxiv_2502_21033.isMinOn_combinedLoss_of_interpolant`,
  `Papers.arxiv_2502_21033.exists_isMinOn_combinedLoss_compact`,
  `Papers.arxiv_2502_21033.empiricalMSE_true_le_combinedLoss_add_synthetic`.
- **Nonlinear autoregressive (`NAR`) dynamics and stability**:
  `Papers.arxiv_2502_21033.narStepEval`,
  `Papers.arxiv_2502_21033.threeLayerNAR2`,
  `Papers.arxiv_2502_21033.paramCount_threeLayerNAR2`,
  `Papers.arxiv_2502_21033.lagWindow`,
  `Papers.arxiv_2502_21033.narOpenLoop`,
  `Papers.arxiv_2502_21033.narClosedLoop`,
  `Papers.arxiv_2502_21033.narClosedLoop_eq_of_narOpenLoop_eq`,
  `Papers.arxiv_2502_21033.lipschitzWith_tanh`,
  `Papers.arxiv_2502_21033.annLipConst`,
  `Papers.arxiv_2502_21033.lipschitzWith_narStepEval_tanh`,
  `Papers.arxiv_2502_21033.narGrowthFactor`,
  `Papers.arxiv_2502_21033.narClosedLoop_window_error_le`,
  `Papers.arxiv_2502_21033.narClosedLoop_exactInit_error_le`,
  `Papers.arxiv_2502_21033.exists_threeLayerNAR2_tanh_reproduction_and_fnn_divergence`.

## Source correspondence

From `draft_arxiv_SIRNN.tex` (`arXiv:2502.21033v2`):

- Section 4 (lines 238–271, Eq. (4.1)) and Section 4.1 (lines 286–297): multilayer feed-forward
  evaluation `fnnEval`, unactivated first-layer affine composition (`realize_cons_comp`,
  `realize_single_comp`) and affine collapse `not_exists_unactivated_twoLayer_approx_sq_Icc`,
  compact-interval interpolation `exists_fnn_sigmoid_approx_Icc` and `exists_fnn_tanh_approx_Icc`,
  and width-10 3-hidden-layer architecture `threeLayerFNN`.
- Parameter minimization (Eq. (4.2), lines 247–250), combined loss (Eqs. (4.3)–(4.4),
  lines 252–260), pointwise error (Eq. (3.6)), and Section 4.1 weight choices `(ω_r, ω_s) = (1, 0)`
  and `(0, 1)` (line 285): `empiricalMSE`, `combinedLoss`, `combinedLoss_realOnly`,
  `combinedLoss_syntheticOnly`, `combinedLoss_eq_zero_iff`, `isMinOn_combinedLoss_of_interpolant`,
  `exists_isMinOn_combinedLoss_compact`, and `empiricalMSE_true_le_combinedLoss_add_synthetic`.
- Section 4 (lines 272–280) and Section 4.1 (lines 299–326): `narStepEval`, width-10
  3-hidden-layer order-2 architecture `threeLayerNAR2`, lag-window map `lagWindow`, open-loop
  predictor `narOpenLoop`, closed-loop recursive predictor `narClosedLoop`, exact reproduction
  `narClosedLoop_eq_of_narOpenLoop_eq`, global `Real.tanh` network Lipschitz continuity
  `lipschitzWith_narStepEval_tanh`, discrete Gronwall closed-loop forecast bounds
  `narClosedLoop_window_error_le` and `narClosedLoop_exactInit_error_le`, and the concrete
  comparison witness `exists_threeLayerNAR2_tanh_reproduction_and_fnn_divergence`.
-/

@[expose] public section

open scoped BigOperators NNReal

namespace Papers.arxiv_2502_21033

/-! ### Multilayer Feed-Forward Realizations and 3-Hidden-Layer FNN Architecture -/

section FeedForward

/-- Scalar-input, scalar-output feed-forward neural network evaluator mapping a time coordinate
`t : ℝ` to the predicted infected population fraction `I(t) : ℝ`. -/
def fnnEval (net : NeuralNetwork.ANN) (σ : ℝ → ℝ)
    (hin : net.inDim = 1) (hout : net.outDim = 1) (t : ℝ) : ℝ :=
  net.realizeAt σ hin hout (fun _ ↦ t) 0

/-- Definitional expansion of `fnnEval`. -/
lemma fnnEval_def (net : NeuralNetwork.ANN) (σ : ℝ → ℝ)
    (hin : net.inDim = 1) (hout : net.outDim = 1) (t : ℝ) :
    fnnEval net σ hin hout t = net.realizeAt σ hin hout (fun _ ↦ t) 0 := rfl

@[simp, grind =]
theorem fnnEval_mk (c : NeuralNetwork.ANNChain 1 1) (σ : ℝ → ℝ) (t : ℝ) :
    fnnEval ⟨1, 1, c⟩ σ rfl rfl t = c.realize σ (fun _ ↦ t) 0 := rfl

/-- Compatibility between `fnnEval` and `NeuralNetwork.ANN.realizeEuclidScalar` on `ℝ^1`. -/
theorem fnnEval_eq_realizeEuclidScalar (net : NeuralNetwork.ANN) (σ : ℝ → ℝ)
    (hin : net.inDim = 1) (hout : net.outDim = 1) (t : ℝ) :
    fnnEval net σ hin hout t =
      net.realizeEuclidScalar σ hin hout (WithLp.toLp 2 (fun _ ↦ t)) := rfl

@[simp, grind =]
theorem fnnEval_single (L : NeuralNetwork.AffineLayer 1 1) (σ : ℝ → ℝ) (t : ℝ) :
    fnnEval (NeuralNetwork.ANN.single L) σ rfl rfl t = L.weight 0 0 * t + L.bias 0 := by
  change L.eval (fun _ ↦ t) 0 = L.weight 0 0 * t + L.bias 0
  rw [NeuralNetwork.AffineLayer.eval_apply]
  simp [Matrix.mulVec, dotProduct]

@[simp, grind =]
theorem fnnEval_singleHiddenLayer1D {N : ℕ} (w₁ b₁ w₂ : Fin N → ℝ) (b₂ : ℝ)
    (σ : ℝ → ℝ) (t : ℝ) :
    fnnEval (NeuralNetwork.ANN.singleHiddenLayer1D w₁ b₁ w₂ b₂) σ rfl rfl t =
      ∑ k : Fin N, w₂ k * σ (w₁ k * t + b₁ k) + b₂ := by
  change (NeuralNetwork.ANN.singleHiddenLayer1D w₁ b₁ w₂ b₂).realize σ (fun _ ↦ t) 0 = _
  exact NeuralNetwork.ANN.realize_singleHiddenLayer1D w₁ b₁ w₂ b₂ σ (fun _ ↦ t)

/-- For every continuous scalar activation `σ : ℝ → ℝ`, `fnnEval net σ hin hout` is continuous. -/
theorem continuous_fnnEval (net : NeuralNetwork.ANN) {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hin : net.inDim = 1) (hout : net.outDim = 1) :
    Continuous (fnnEval net σ hin hout) := by
  rw [funext (fnnEval_def net σ hin hout)]
  exact (continuous_apply (0 : Fin 1)).comp
    ((net.continuous_realizeAt hσ hin hout).comp (continuous_pi fun _ ↦ continuous_id))

/-- If `σ : ℝ → ℝ` is `ContDiff ℝ k`, then `fnnEval net σ hin hout` is `ContDiff ℝ k`. -/
theorem contDiff_fnnEval (net : NeuralNetwork.ANN) {k : WithTop ℕ∞} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ k σ) (hin : net.inDim = 1) (hout : net.outDim = 1) :
    ContDiff ℝ k (fnnEval net σ hin hout) := by
  rw [funext (fnnEval_def net σ hin hout)]
  exact (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp
    ((net.contDiff_realizeAt hσ hin hout).comp
      (contDiff_pi.mpr fun _ ↦ contDiff_id))

/-- Every `Real.tanh`-activated feed-forward trajectory predictor `fnnEval` is `C^k` for every
regularity order `k : WithTop ℕ∞` (in particular `C^∞`). -/
theorem contDiff_fnnEval_tanh (net : NeuralNetwork.ANN) {k : WithTop ℕ∞}
    (hin : net.inDim = 1) (hout : net.outDim = 1) :
    ContDiff ℝ k (fnnEval net Real.tanh hin hout) :=
  contDiff_fnnEval net NeuralNetwork.contDiff_tanh hin hout

/-- Composing an unactivated initial affine map `L₁ : AffineLayer d m` directly into a second
affine map `L₂ : AffineLayer m k` before applying `multidimAct σ` and a remaining layer chain
`c : ANNChain k n` is realized identically by the reduced-depth chain
`ANNChain.cons (L₂.comp L₁) c`. -/
theorem realize_cons_comp {d m k n : ℕ} (L₁ : NeuralNetwork.AffineLayer d m)
    (L₂ : NeuralNetwork.AffineLayer m k) (c : NeuralNetwork.ANNChain k n)
    (σ : ℝ → ℝ) (x : Fin d → ℝ) :
    (NeuralNetwork.ANNChain.cons (L₂.comp L₁) c).realize σ x =
      c.realize σ (NeuralNetwork.multidimAct σ (L₂.eval (L₁.eval x))) := by
  rw [NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.AffineLayer.eval_comp]

/-- When an unactivated first affine map `L₁ : AffineLayer d m` is followed immediately by a
linear readout layer `L₂ : AffineLayer m n` without any hidden activation, the two-layer network
collapses to the single affine transformation `L₂.comp L₁`. -/
theorem realize_single_comp {d m n : ℕ} (L₁ : NeuralNetwork.AffineLayer d m)
    (L₂ : NeuralNetwork.AffineLayer m n) (σ : ℝ → ℝ) (x : Fin d → ℝ) :
    (NeuralNetwork.ANNChain.single (L₂.comp L₁)).realize σ x = L₂.eval (L₁.eval x) := by
  rw [NeuralNetwork.ANNChain.realize_single, NeuralNetwork.AffineLayer.eval_comp]

/-- Without a nonlinear hidden activation between `L₁ : AffineLayer 1 m` and
`L₂ : AffineLayer m 1`, the collapsed two-layer map cannot approximate `t ↦ t ^ 2` uniformly
within `< 1 / 16` on `[0, 1]`, regardless of the width `m`. -/
theorem not_exists_unactivated_twoLayer_approx_sq_Icc {m : ℕ}
    (L₁ : NeuralNetwork.AffineLayer 1 m) (L₂ : NeuralNetwork.AffineLayer m 1) (σ : ℝ → ℝ) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      1 / 16 ≤ |fnnEval (NeuralNetwork.ANN.single (L₂.comp L₁)) σ rfl rfl t - t ^ 2| := by
  obtain ⟨t, ht, hbound⟩ := NeuralNetwork.not_exists_affineLayer_approx_sq_Icc (L₂.comp L₁)
  exact ⟨t, ht, hbound⟩

private lemma sigmoid_eq_half_tanh_add_half (u : ℝ) :
    Real.sigmoid u = (Real.tanh (u / 2) + 1) / 2 := by
  have h1 := Real.sigmoidWindow_apply_self u
  have h2 := Real.sigmoidWindow_apply_self_eq_tanh u
  linarith

/-- **Universal Compact-Interval Interpolation (`Real.sigmoid`)**: for every continuous epidemic
trajectory `I : ℝ → ℝ` on `[tl, T]` and tolerance `ε > 0`, there exists a single-hidden-layer
feed-forward network whose `Real.sigmoid` evaluation uniformly approximates `I` within `ε` on
`[tl, T]`. -/
theorem exists_fnn_sigmoid_approx_Icc {tl T ε : ℝ} {I : ℝ → ℝ}
    (hI : ContinuousOn I (Set.Icc tl T)) (hε : 0 < ε) :
    ∃ (N : ℕ) (w₁ b₁ w₂ : Fin N → ℝ) (b₂ : ℝ),
      ∀ t ∈ Set.Icc tl T,
        |fnnEval (NeuralNetwork.ANN.singleHiddenLayer1D w₁ b₁ w₂ b₂)
          Real.sigmoid rfl rfl t - I t| < ε := by
  obtain ⟨N, w₁, b₁, w₂, b₂, happrox⟩ :=
    NeuralNetwork.exists_singleHiddenLayer1D_sigmoid_approx_Icc hI hε
  exact ⟨N, w₁, b₁, w₂, b₂, fun t ht ↦ happrox t ht⟩

/-- **Universal Compact-Interval Interpolation (`Real.tanh`)**: for every continuous epidemic
trajectory `I : ℝ → ℝ` on `[tl, T]` and tolerance `ε > 0`, there exists a single-hidden-layer
feed-forward network whose `Real.tanh` evaluation uniformly approximates `I` within `ε` on
`[tl, T]`. -/
theorem exists_fnn_tanh_approx_Icc {tl T ε : ℝ} {I : ℝ → ℝ}
    (hI : ContinuousOn I (Set.Icc tl T)) (hε : 0 < ε) :
    ∃ (N : ℕ) (w₁ b₁ w₂ : Fin N → ℝ) (b₂ : ℝ),
      ∀ t ∈ Set.Icc tl T,
        |fnnEval (NeuralNetwork.ANN.singleHiddenLayer1D w₁ b₁ w₂ b₂)
          Real.tanh rfl rfl t - I t| < ε := by
  obtain ⟨N, w₁, b₁, w₂, b₂, happrox⟩ := exists_fnn_sigmoid_approx_Icc hI hε
  refine ⟨N, fun k ↦ w₁ k / 2, fun k ↦ b₁ k / 2, fun k ↦ w₂ k / 2,
    b₂ + ∑ k : Fin N, w₂ k / 2, fun t ht ↦ ?_⟩
  have heq : fnnEval (NeuralNetwork.ANN.singleHiddenLayer1D
        (fun k ↦ w₁ k / 2) (fun k ↦ b₁ k / 2) (fun k ↦ w₂ k / 2)
        (b₂ + ∑ k : Fin N, w₂ k / 2)) Real.tanh rfl rfl t =
      fnnEval (NeuralNetwork.ANN.singleHiddenLayer1D w₁ b₁ w₂ b₂)
        Real.sigmoid rfl rfl t := by
    rw [fnnEval_singleHiddenLayer1D, fnnEval_singleHiddenLayer1D]
    have hsum : ∑ k : Fin N, w₂ k * Real.sigmoid (w₁ k * t + b₁ k) =
        (∑ k : Fin N, (w₂ k / 2) * Real.tanh ((w₁ k / 2) * t + b₁ k / 2)) +
          ∑ k : Fin N, w₂ k / 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [sigmoid_eq_half_tanh_add_half,
        show (w₁ k * t + b₁ k) / 2 = (w₁ k / 2) * t + b₁ k / 2 by ring]
      ring
    linarith
  rw [heq]
  exact happrox t ht

/-- Three-hidden-layer, width-10 scalar feed-forward neural network (`ℝ^1 → ℝ^10 → ℝ^10 → ℝ^10 →
ℝ^1`) used for epidemic trajectory interpolation and extrapolation. -/
def threeLayerFNN (L₁ : NeuralNetwork.AffineLayer 1 10)
    (L₂ L₃ : NeuralNetwork.AffineLayer 10 10)
    (L₄ : NeuralNetwork.AffineLayer 10 1) : NeuralNetwork.ANN :=
  ⟨1, 1, NeuralNetwork.ANNChain.cons L₁
    (NeuralNetwork.ANNChain.cons L₂
      (NeuralNetwork.ANNChain.cons L₃
        (NeuralNetwork.ANNChain.single L₄)))⟩

/-- Definitional expansion of `threeLayerFNN`. -/
lemma threeLayerFNN_def (L₁ : NeuralNetwork.AffineLayer 1 10)
    (L₂ L₃ : NeuralNetwork.AffineLayer 10 10)
    (L₄ : NeuralNetwork.AffineLayer 10 1) :
    threeLayerFNN L₁ L₂ L₃ L₄ =
      ⟨1, 1, NeuralNetwork.ANNChain.cons L₁
        (NeuralNetwork.ANNChain.cons L₂
          (NeuralNetwork.ANNChain.cons L₃
            (NeuralNetwork.ANNChain.single L₄)))⟩ := rfl

@[simp, grind =]
lemma inDim_threeLayerFNN (L₁ : NeuralNetwork.AffineLayer 1 10)
    (L₂ L₃ : NeuralNetwork.AffineLayer 10 10) (L₄ : NeuralNetwork.AffineLayer 10 1) :
    (threeLayerFNN L₁ L₂ L₃ L₄).inDim = 1 := rfl

@[simp, grind =]
lemma outDim_threeLayerFNN (L₁ : NeuralNetwork.AffineLayer 1 10)
    (L₂ L₃ : NeuralNetwork.AffineLayer 10 10) (L₄ : NeuralNetwork.AffineLayer 10 1) :
    (threeLayerFNN L₁ L₂ L₃ L₄).outDim = 1 := rfl

@[simp, grind =]
lemma length_threeLayerFNN (L₁ : NeuralNetwork.AffineLayer 1 10)
    (L₂ L₃ : NeuralNetwork.AffineLayer 10 10) (L₄ : NeuralNetwork.AffineLayer 10 1) :
    (threeLayerFNN L₁ L₂ L₃ L₄).length = 4 := rfl

@[simp, grind =]
lemma hiddenLength_threeLayerFNN (L₁ : NeuralNetwork.AffineLayer 1 10)
    (L₂ L₃ : NeuralNetwork.AffineLayer 10 10) (L₄ : NeuralNetwork.AffineLayer 10 1) :
    (threeLayerFNN L₁ L₂ L₃ L₄).hiddenLength = 3 := rfl

@[simp, grind =]
lemma dims_threeLayerFNN (L₁ : NeuralNetwork.AffineLayer 1 10)
    (L₂ L₃ : NeuralNetwork.AffineLayer 10 10) (L₄ : NeuralNetwork.AffineLayer 10 1) :
    (threeLayerFNN L₁ L₂ L₃ L₄).dims = [1, 10, 10, 10, 1] := rfl

@[simp, grind =]
lemma hiddenDim_threeLayerFNN (L₁ : NeuralNetwork.AffineLayer 1 10)
    (L₂ L₃ : NeuralNetwork.AffineLayer 10 10) (L₄ : NeuralNetwork.AffineLayer 10 1) :
    (threeLayerFNN L₁ L₂ L₃ L₄).hiddenDim = [10, 10, 10] := rfl

/-- Total number of trainable weights and biases in `threeLayerFNN` (`20 + 110 + 110 + 11 = 251`).
-/
@[simp, grind =]
theorem paramCount_threeLayerFNN (L₁ : NeuralNetwork.AffineLayer 1 10)
    (L₂ L₃ : NeuralNetwork.AffineLayer 10 10) (L₄ : NeuralNetwork.AffineLayer 10 1) :
    (threeLayerFNN L₁ L₂ L₃ L₄).paramCount = 251 := by
  simp [threeLayerFNN_def]

/-- Every layer width of `threeLayerFNN` is strictly positive. -/
theorem hasPosDims_threeLayerFNN (L₁ : NeuralNetwork.AffineLayer 1 10)
    (L₂ L₃ : NeuralNetwork.AffineLayer 10 10) (L₄ : NeuralNetwork.AffineLayer 10 1) :
    (threeLayerFNN L₁ L₂ L₃ L₄).HasPosDims := by
  simp [threeLayerFNN_def]

/-- Explicit four-layer evaluation formula for `threeLayerFNN`. -/
@[simp, grind =]
theorem fnnEval_threeLayerFNN (L₁ : NeuralNetwork.AffineLayer 1 10)
    (L₂ L₃ : NeuralNetwork.AffineLayer 10 10)
    (L₄ : NeuralNetwork.AffineLayer 10 1) (σ : ℝ → ℝ) (t : ℝ) :
    fnnEval (threeLayerFNN L₁ L₂ L₃ L₄) σ rfl rfl t =
      L₄.eval (NeuralNetwork.multidimAct σ
        (L₃.eval (NeuralNetwork.multidimAct σ
          (L₂.eval (NeuralNetwork.multidimAct σ
            (L₁.eval (fun _ ↦ t))))))) 0 := rfl

/-- Under `Real.tanh`, `threeLayerFNN` defines a smooth (`C^∞`) trajectory on `ℝ`. -/
theorem contDiff_threeLayerFNN_tanh (L₁ : NeuralNetwork.AffineLayer 1 10)
    (L₂ L₃ : NeuralNetwork.AffineLayer 10 10) (L₄ : NeuralNetwork.AffineLayer 10 1) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fnnEval (threeLayerFNN L₁ L₂ L₃ L₄) Real.tanh rfl rfl) :=
  contDiff_fnnEval_tanh (threeLayerFNN L₁ L₂ L₃ L₄) rfl rfl

end FeedForward

/-! ### Empirical Mean-Squared Error and Combined Real-Synthetic Training Loss -/

section CombinedLoss

/-- Empirical mean-squared error `(∑ i, (target i - pred i) ^ 2) / N` over `N` sampled time
points. When `N = 0`, real division by `0` totalizes this expression to `0`. -/
noncomputable def empiricalMSE {N : ℕ} (target pred : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, (target i - pred i) ^ 2) / (N : ℝ)

/-- Definitional expansion of `empiricalMSE`. -/
lemma empiricalMSE_def {N : ℕ} (target pred : Fin N → ℝ) :
    empiricalMSE target pred = (∑ i : Fin N, (target i - pred i) ^ 2) / (N : ℝ) := rfl

@[simp, grind =]
theorem empiricalMSE_zero_samples (target pred : Fin 0 → ℝ) :
    empiricalMSE target pred = 0 := by
  simp [empiricalMSE_def]

/-- Scaling identity `(N : ℝ) * empiricalMSE target pred = ∑ i, (target i - pred i) ^ 2`. -/
theorem mul_empiricalMSE_eq_sum_sq {N : ℕ} (target pred : Fin N → ℝ) :
    (N : ℝ) * empiricalMSE target pred = ∑ i : Fin N, (target i - pred i) ^ 2 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · rw [empiricalMSE_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN)]

/-- For `0 < N`, the empirical MSE between constant trajectories `a` and `b` is `(a - b) ^ 2`. -/
theorem empiricalMSE_const {N : ℕ} (hN : 0 < N) (a b : ℝ) :
    empiricalMSE (fun _ : Fin N ↦ a) (fun _ : Fin N ↦ b) = (a - b) ^ 2 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [empiricalMSE_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hN_ne]

/-- Empirical MSE is always nonnegative. -/
theorem empiricalMSE_nonneg {N : ℕ} (target pred : Fin N → ℝ) :
    0 ≤ empiricalMSE target pred :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg N)

@[simp, grind =]
theorem empiricalMSE_self {N : ℕ} (target : Fin N → ℝ) :
    empiricalMSE target target = 0 := by
  simp [empiricalMSE_def]

/-- Symmetry of `empiricalMSE`. -/
theorem empiricalMSE_comm {N : ℕ} (target pred : Fin N → ℝ) :
    empiricalMSE target pred = empiricalMSE pred target := by
  rw [empiricalMSE_def, empiricalMSE_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact-fit characterization: `empiricalMSE target pred = 0` if and only if `pred = target`. -/
theorem empiricalMSE_eq_zero_iff {N : ℕ} (target pred : Fin N → ℝ) :
    empiricalMSE target pred = 0 ↔ pred = target := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, empiricalMSE_self]⟩
  ext i
  have hsum : ∑ j : Fin N, (target j - pred j) ^ 2 = 0 := by
    have := mul_empiricalMSE_eq_sum_sq target pred
    rw [h, mul_zero] at this
    exact this.symm
  have hi : (target i - pred i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i)
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hi)).symm

/-- Strict positivity characterization of `empiricalMSE`. -/
theorem empiricalMSE_pos_iff {N : ℕ} (target pred : Fin N → ℝ) :
    0 < empiricalMSE target pred ↔ pred ≠ target := by
  rw [lt_iff_le_and_ne, and_iff_right (empiricalMSE_nonneg target pred), ne_comm,
    Ne, empiricalMSE_eq_zero_iff]

/-- Pointwise absolute error bound in terms of `empiricalMSE`: at every sample index `i : Fin N`,
`|target i - pred i| ≤ √((N : ℝ) * empiricalMSE target pred)`. -/
theorem abs_sub_le_sqrt_mul_empiricalMSE {N : ℕ} (target pred : Fin N → ℝ) (i : Fin N) :
    |target i - pred i| ≤ Real.sqrt ((N : ℝ) * empiricalMSE target pred) := by
  rw [← Real.sqrt_sq_eq_abs, mul_empiricalMSE_eq_sum_sq]
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (f := fun j : Fin N ↦ (target j - pred j) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

/-- Quadratic triangle inequality for `empiricalMSE`:
`empiricalMSE u w ≤ 2 * empiricalMSE u v + 2 * empiricalMSE v w`. -/
theorem empiricalMSE_le_two_mul_add {N : ℕ} (u v w : Fin N → ℝ) :
    empiricalMSE u w ≤ 2 * empiricalMSE u v + 2 * empiricalMSE v w := by
  rw [empiricalMSE_def, empiricalMSE_def, empiricalMSE_def, ← mul_div_assoc, ← mul_div_assoc,
    ← add_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg N)
  nlinarith [sq_nonneg ((u i - v i) - (v i - w i))]

/-- Continuity of `θ ↦ empiricalMSE target (pred θ)` whenever every sample prediction `θ ↦ pred θ i`
is continuous. -/
theorem continuous_empiricalMSE {Θ : Type*} [TopologicalSpace Θ] {N : ℕ}
    (target : Fin N → ℝ) {pred : Θ → Fin N → ℝ}
    (hpred : ∀ i : Fin N, Continuous (fun θ ↦ pred θ i)) :
    Continuous (fun θ ↦ empiricalMSE target (pred θ)) := by
  change Continuous fun θ ↦ (∑ i : Fin N, (target i - pred θ i) ^ 2) / (N : ℝ)
  fun_prop

/-- Weighted real-and-synthetic training loss
`ωr * empiricalMSE Ir predR + ωs * empiricalMSE Is predS` combining empirical mean-squared errors
on `Nr` real observations and `Ns` synthetic social-SIR trajectory points. -/
noncomputable def combinedLoss {Nr Ns : ℕ} (ωr ωs : ℝ)
    (Ir predR : Fin Nr → ℝ) (Is predS : Fin Ns → ℝ) : ℝ :=
  ωr * empiricalMSE Ir predR + ωs * empiricalMSE Is predS

/-- Definitional expansion of `combinedLoss`. -/
lemma combinedLoss_def {Nr Ns : ℕ} (ωr ωs : ℝ)
    (Ir predR : Fin Nr → ℝ) (Is predS : Fin Ns → ℝ) :
    combinedLoss ωr ωs Ir predR Is predS =
      ωr * empiricalMSE Ir predR + ωs * empiricalMSE Is predS := rfl

/-- Real-data-only weight specialization `(ωr, ωs) = (1, 0)`. -/
@[simp, grind =]
theorem combinedLoss_realOnly {Nr Ns : ℕ} (Ir predR : Fin Nr → ℝ) (Is predS : Fin Ns → ℝ) :
    combinedLoss 1 0 Ir predR Is predS = empiricalMSE Ir predR := by
  simp [combinedLoss_def]

/-- Synthetic-data-only weight specialization `(ωr, ωs) = (0, 1)`. -/
@[simp, grind =]
theorem combinedLoss_syntheticOnly {Nr Ns : ℕ} (Ir predR : Fin Nr → ℝ) (Is predS : Fin Ns → ℝ) :
    combinedLoss 0 1 Ir predR Is predS = empiricalMSE Is predS := by
  simp [combinedLoss_def]

/-- For nonnegative weights `0 ≤ ωr` and `0 ≤ ωs`, `combinedLoss` is nonnegative. -/
theorem combinedLoss_nonneg {Nr Ns : ℕ} {ωr ωs : ℝ} (hωr : 0 ≤ ωr) (hωs : 0 ≤ ωs)
    (Ir predR : Fin Nr → ℝ) (Is predS : Fin Ns → ℝ) :
    0 ≤ combinedLoss ωr ωs Ir predR Is predS :=
  add_nonneg (mul_nonneg hωr (empiricalMSE_nonneg Ir predR))
    (mul_nonneg hωs (empiricalMSE_nonneg Is predS))

@[simp, grind =]
theorem combinedLoss_self {Nr Ns : ℕ} (ωr ωs : ℝ) (Ir : Fin Nr → ℝ) (Is : Fin Ns → ℝ) :
    combinedLoss ωr ωs Ir Ir Is Is = 0 := by
  simp [combinedLoss_def]

/-- With strictly positive weights `0 < ωr` and `0 < ωs`, `combinedLoss` vanishes if and only if
the network matches both the real dataset and the synthetic dataset at every sample point. -/
theorem combinedLoss_eq_zero_iff {Nr Ns : ℕ} {ωr ωs : ℝ} (hωr : 0 < ωr) (hωs : 0 < ωs)
    (Ir predR : Fin Nr → ℝ) (Is predS : Fin Ns → ℝ) :
    combinedLoss ωr ωs Ir predR Is predS = 0 ↔ predR = Ir ∧ predS = Is := by
  rw [combinedLoss_def,
    add_eq_zero_iff_of_nonneg (mul_nonneg hωr.le (empiricalMSE_nonneg Ir predR))
      (mul_nonneg hωs.le (empiricalMSE_nonneg Is predS)),
    mul_eq_zero, mul_eq_zero, or_iff_right hωr.ne', or_iff_right hωs.ne',
    empiricalMSE_eq_zero_iff, empiricalMSE_eq_zero_iff]

/-- Global parameter-space optimality: for nonnegative weights `0 ≤ ωr` and `0 ≤ ωs`, any parameter
`θStar : Θ` simultaneously interpolating both real and synthetic datasets is a global minimizer
(`IsMinOn ... Set.univ`) of the combined training objective. -/
theorem isMinOn_combinedLoss_of_interpolant {Θ : Type*} {Nr Ns : ℕ} {ωr ωs : ℝ}
    (hωr : 0 ≤ ωr) (hωs : 0 ≤ ωs) (Ir : Fin Nr → ℝ) (Is : Fin Ns → ℝ)
    (predR : Θ → Fin Nr → ℝ) (predS : Θ → Fin Ns → ℝ) {θStar : Θ}
    (hR : predR θStar = Ir) (hS : predS θStar = Is) :
    IsMinOn (fun θ ↦ combinedLoss ωr ωs Ir (predR θ) Is (predS θ)) Set.univ θStar := by
  intro θ _
  change combinedLoss ωr ωs Ir (predR θStar) Is (predS θStar) ≤
    combinedLoss ωr ωs Ir (predR θ) Is (predS θ)
  rw [hR, hS, combinedLoss_self]
  exact combinedLoss_nonneg hωr hωs Ir (predR θ) Is (predS θ)

/-- Continuity of the parameter-to-loss map `θ ↦ combinedLoss ωr ωs Ir (predR θ) Is (predS θ)`
when all sample evaluations depend continuously on `θ`. -/
theorem continuous_combinedLoss {Θ : Type*} [TopologicalSpace Θ] {Nr Ns : ℕ}
    (ωr ωs : ℝ) (Ir : Fin Nr → ℝ) (Is : Fin Ns → ℝ)
    {predR : Θ → Fin Nr → ℝ} {predS : Θ → Fin Ns → ℝ}
    (hR : ∀ i : Fin Nr, Continuous (fun θ ↦ predR θ i))
    (hS : ∀ j : Fin Ns, Continuous (fun θ ↦ predS θ j)) :
    Continuous (fun θ ↦ combinedLoss ωr ωs Ir (predR θ) Is (predS θ)) :=
  (continuous_const.mul (continuous_empiricalMSE Ir hR)).add
    (continuous_const.mul (continuous_empiricalMSE Is hS))

/-- Existence of an optimal parameter `θ* ∈ K` minimizing `combinedLoss` over any nonempty compact
parameter set `K : Set Θ` under continuous sample predictions. -/
theorem exists_isMinOn_combinedLoss_compact {Θ : Type*} [TopologicalSpace Θ] {Nr Ns : ℕ}
    (ωr ωs : ℝ) (Ir : Fin Nr → ℝ) (Is : Fin Ns → ℝ)
    {predR : Θ → Fin Nr → ℝ} {predS : Θ → Fin Ns → ℝ}
    (hR : ∀ i : Fin Nr, Continuous (fun θ ↦ predR θ i))
    (hS : ∀ j : Fin Ns, Continuous (fun θ ↦ predS θ j))
    {K : Set Θ} (hK : IsCompact K) (hKne : K.Nonempty) :
    ∃ θStar ∈ K, IsMinOn (fun θ ↦ combinedLoss ωr ωs Ir (predR θ) Is (predS θ)) K θStar :=
  hK.exists_isMinOn hKne (continuous_combinedLoss ωr ωs Ir Is hR hS).continuousOn

/-- Controlling the real-grid empirical MSE by `combinedLoss / ωr` when `0 < ωr` and `0 ≤ ωs`. -/
theorem empiricalMSE_predR_le_combinedLoss {Nr Ns : ℕ} {ωr ωs : ℝ}
    (hωr : 0 < ωr) (hωs : 0 ≤ ωs) (Ir predR : Fin Nr → ℝ) (Is predS : Fin Ns → ℝ) :
    empiricalMSE Ir predR ≤ combinedLoss ωr ωs Ir predR Is predS / ωr := by
  rw [le_div_iff₀ hωr, mul_comm, combinedLoss_def]
  linarith [mul_nonneg hωs (empiricalMSE_nonneg Is predS)]

/-- Controlling the synthetic-grid empirical MSE by `combinedLoss / ωs` when `0 ≤ ωr` and
`0 < ωs`. -/
theorem empiricalMSE_predS_le_combinedLoss {Nr Ns : ℕ} {ωr ωs : ℝ}
    (hωr : 0 ≤ ωr) (hωs : 0 < ωs) (Ir predR : Fin Nr → ℝ) (Is predS : Fin Ns → ℝ) :
    empiricalMSE Is predS ≤ combinedLoss ωr ωs Ir predR Is predS / ωs := by
  rw [le_div_iff₀ hωs, mul_comm, combinedLoss_def]
  linarith [mul_nonneg hωr (empiricalMSE_nonneg Ir predR)]

/-- **Synthetic-Augmentation Error Transfer Bound**: for any true fine-grid epidemic trajectory
`Itrue : Fin Ns → ℝ`, synthetic trajectory `Is : Fin Ns → ℝ`, real-grid observations
`Ir : Fin Nr → ℝ`, and network predictions `predR`, `predS` with `0 ≤ ωr` and `0 < ωs`, the
fine-grid MSE against `Itrue` is bounded by twice the normalized combined training loss plus twice
the synthetic-model discrepancy `empiricalMSE Itrue Is`. -/
theorem empiricalMSE_true_le_combinedLoss_add_synthetic {Nr Ns : ℕ} {ωr ωs : ℝ}
    (hωr : 0 ≤ ωr) (hωs : 0 < ωs) (Itrue Is predS : Fin Ns → ℝ)
    (Ir predR : Fin Nr → ℝ) :
    empiricalMSE Itrue predS ≤
      2 * (combinedLoss ωr ωs Ir predR Is predS / ωs) + 2 * empiricalMSE Itrue Is := by
  have htri := empiricalMSE_le_two_mul_add Itrue Is predS
  have hsyn := empiricalMSE_predS_le_combinedLoss hωr hωs Ir predR Is predS
  linarith

/-- Pointwise fine-grid error corollary of `empiricalMSE_true_le_combinedLoss_add_synthetic`. -/
theorem abs_sub_true_le_of_combinedLoss {Nr Ns : ℕ} {ωr ωs : ℝ}
    (hωr : 0 ≤ ωr) (hωs : 0 < ωs) (Itrue Is predS : Fin Ns → ℝ)
    (Ir predR : Fin Nr → ℝ) (i : Fin Ns) :
    |Itrue i - predS i| ≤
      Real.sqrt ((Ns : ℝ) *
        (2 * (combinedLoss ωr ωs Ir predR Is predS / ωs) + 2 * empiricalMSE Itrue Is)) := by
  refine (abs_sub_le_sqrt_mul_empiricalMSE Itrue predS i).trans (Real.sqrt_le_sqrt ?_)
  exact mul_le_mul_of_nonneg_left
    (empiricalMSE_true_le_combinedLoss_add_synthetic hωr hωs Itrue Is predS Ir predR)
    (Nat.cast_nonneg Ns)

end CombinedLoss

/-! ### Nonlinear Autoregressive (`NAR`) Architecture, Open/Closed-Loop Rollout & Stability -/

section NARArchitecture

/-- Order-`d` nonlinear autoregressive (`NAR`) one-step evaluator mapping a lag window
`window : Fin d → ℝ` of `d` past infected fractions to the predicted next infected fraction. -/
def narStepEval (net : NeuralNetwork.ANN) (σ : ℝ → ℝ) {d : ℕ}
    (hin : net.inDim = d) (hout : net.outDim = 1) (window : Fin d → ℝ) : ℝ :=
  net.realizeAt σ hin hout window 0

/-- Definitional expansion of `narStepEval`. -/
lemma narStepEval_def (net : NeuralNetwork.ANN) (σ : ℝ → ℝ) {d : ℕ}
    (hin : net.inDim = d) (hout : net.outDim = 1) (window : Fin d → ℝ) :
    narStepEval net σ hin hout window = net.realizeAt σ hin hout window 0 := rfl

@[simp, grind =]
theorem narStepEval_mk {d : ℕ} (c : NeuralNetwork.ANNChain d 1) (σ : ℝ → ℝ)
    (window : Fin d → ℝ) :
    narStepEval ⟨d, 1, c⟩ σ rfl rfl window = c.realize σ window 0 := rfl

/-- At `d = 1`, `fnnEval` agrees with `narStepEval` applied to the constant 1-element tuple. -/
theorem fnnEval_eq_narStepEval (net : NeuralNetwork.ANN) (σ : ℝ → ℝ)
    (hin : net.inDim = 1) (hout : net.outDim = 1) (t : ℝ) :
    fnnEval net σ hin hout t = narStepEval net σ hin hout (fun _ ↦ t) := rfl

/-- Continuity of `narStepEval` for any continuous activation `σ : ℝ → ℝ`. -/
theorem continuous_narStepEval (net : NeuralNetwork.ANN) {σ : ℝ → ℝ} (hσ : Continuous σ)
    {d : ℕ} (hin : net.inDim = d) (hout : net.outDim = 1) :
    Continuous (narStepEval net σ hin hout) := by
  rw [funext (narStepEval_def net σ hin hout)]
  exact (continuous_apply (0 : Fin 1)).comp (net.continuous_realizeAt hσ hin hout)

/-- `C^k` smoothness of `narStepEval` for any `C^k` activation `σ : ℝ → ℝ`. -/
theorem contDiff_narStepEval (net : NeuralNetwork.ANN) {k : WithTop ℕ∞} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ k σ) {d : ℕ} (hin : net.inDim = d) (hout : net.outDim = 1) :
    ContDiff ℝ k (narStepEval net σ hin hout) := by
  rw [funext (narStepEval_def net σ hin hout)]
  exact (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp
    (net.contDiff_realizeAt hσ hin hout)

/-- Every `Real.tanh`-activated `narStepEval` map is `C^k` for every `k : WithTop ℕ∞`. -/
theorem contDiff_narStepEval_tanh (net : NeuralNetwork.ANN) {k : WithTop ℕ∞} {d : ℕ}
    (hin : net.inDim = d) (hout : net.outDim = 1) :
    ContDiff ℝ k (narStepEval net Real.tanh hin hout) :=
  contDiff_narStepEval net NeuralNetwork.contDiff_tanh hin hout

/-- Order-2 (`d = 2`), three-hidden-layer, width-10 nonlinear autoregressive network
(`ℝ^2 → ℝ^10 → ℝ^10 → ℝ^10 → ℝ^1`) mapping `(I(t - 2 Δt), I(t - Δt))` to `I(t)`. -/
def threeLayerNAR2 (L₁ : NeuralNetwork.AffineLayer 2 10)
    (L₂ L₃ : NeuralNetwork.AffineLayer 10 10)
    (L₄ : NeuralNetwork.AffineLayer 10 1) : NeuralNetwork.ANN :=
  ⟨2, 1, NeuralNetwork.ANNChain.cons L₁
    (NeuralNetwork.ANNChain.cons L₂
      (NeuralNetwork.ANNChain.cons L₃
        (NeuralNetwork.ANNChain.single L₄)))⟩

/-- Definitional expansion of `threeLayerNAR2`. -/
lemma threeLayerNAR2_def (L₁ : NeuralNetwork.AffineLayer 2 10)
    (L₂ L₃ : NeuralNetwork.AffineLayer 10 10)
    (L₄ : NeuralNetwork.AffineLayer 10 1) :
    threeLayerNAR2 L₁ L₂ L₃ L₄ =
      ⟨2, 1, NeuralNetwork.ANNChain.cons L₁
        (NeuralNetwork.ANNChain.cons L₂
          (NeuralNetwork.ANNChain.cons L₃
            (NeuralNetwork.ANNChain.single L₄)))⟩ := rfl

@[simp, grind =]
lemma inDim_threeLayerNAR2 (L₁ : NeuralNetwork.AffineLayer 2 10)
    (L₂ L₃ : NeuralNetwork.AffineLayer 10 10) (L₄ : NeuralNetwork.AffineLayer 10 1) :
    (threeLayerNAR2 L₁ L₂ L₃ L₄).inDim = 2 := rfl

@[simp, grind =]
lemma outDim_threeLayerNAR2 (L₁ : NeuralNetwork.AffineLayer 2 10)
    (L₂ L₃ : NeuralNetwork.AffineLayer 10 10) (L₄ : NeuralNetwork.AffineLayer 10 1) :
    (threeLayerNAR2 L₁ L₂ L₃ L₄).outDim = 1 := rfl

@[simp, grind =]
lemma length_threeLayerNAR2 (L₁ : NeuralNetwork.AffineLayer 2 10)
    (L₂ L₃ : NeuralNetwork.AffineLayer 10 10) (L₄ : NeuralNetwork.AffineLayer 10 1) :
    (threeLayerNAR2 L₁ L₂ L₃ L₄).length = 4 := rfl

@[simp, grind =]
lemma hiddenLength_threeLayerNAR2 (L₁ : NeuralNetwork.AffineLayer 2 10)
    (L₂ L₃ : NeuralNetwork.AffineLayer 10 10) (L₄ : NeuralNetwork.AffineLayer 10 1) :
    (threeLayerNAR2 L₁ L₂ L₃ L₄).hiddenLength = 3 := rfl

@[simp, grind =]
lemma dims_threeLayerNAR2 (L₁ : NeuralNetwork.AffineLayer 2 10)
    (L₂ L₃ : NeuralNetwork.AffineLayer 10 10) (L₄ : NeuralNetwork.AffineLayer 10 1) :
    (threeLayerNAR2 L₁ L₂ L₃ L₄).dims = [2, 10, 10, 10, 1] := rfl

@[simp, grind =]
lemma hiddenDim_threeLayerNAR2 (L₁ : NeuralNetwork.AffineLayer 2 10)
    (L₂ L₃ : NeuralNetwork.AffineLayer 10 10) (L₄ : NeuralNetwork.AffineLayer 10 1) :
    (threeLayerNAR2 L₁ L₂ L₃ L₄).hiddenDim = [10, 10, 10] := rfl

/-- Total number of trainable weights and biases in `threeLayerNAR2` (`30 + 110 + 110 + 11 = 261`).
-/
@[simp, grind =]
theorem paramCount_threeLayerNAR2 (L₁ : NeuralNetwork.AffineLayer 2 10)
    (L₂ L₃ : NeuralNetwork.AffineLayer 10 10) (L₄ : NeuralNetwork.AffineLayer 10 1) :
    (threeLayerNAR2 L₁ L₂ L₃ L₄).paramCount = 261 := by
  simp [threeLayerNAR2_def]

/-- Every layer width of `threeLayerNAR2` is strictly positive. -/
theorem hasPosDims_threeLayerNAR2 (L₁ : NeuralNetwork.AffineLayer 2 10)
    (L₂ L₃ : NeuralNetwork.AffineLayer 10 10) (L₄ : NeuralNetwork.AffineLayer 10 1) :
    (threeLayerNAR2 L₁ L₂ L₃ L₄).HasPosDims := by
  simp [threeLayerNAR2_def]

/-- Explicit four-layer evaluation formula for `threeLayerNAR2`. -/
@[simp, grind =]
theorem narStepEval_threeLayerNAR2 (L₁ : NeuralNetwork.AffineLayer 2 10)
    (L₂ L₃ : NeuralNetwork.AffineLayer 10 10)
    (L₄ : NeuralNetwork.AffineLayer 10 1) (σ : ℝ → ℝ) (window : Fin 2 → ℝ) :
    narStepEval (threeLayerNAR2 L₁ L₂ L₃ L₄) σ rfl rfl window =
      L₄.eval (NeuralNetwork.multidimAct σ
        (L₃.eval (NeuralNetwork.multidimAct σ
          (L₂.eval (NeuralNetwork.multidimAct σ
            (L₁.eval window)))))) 0 := rfl

/-- Under `Real.tanh`, `threeLayerNAR2` defines a smooth (`C^∞`) one-step transition map on `ℝ^2`.
-/
theorem contDiff_threeLayerNAR2_tanh (L₁ : NeuralNetwork.AffineLayer 2 10)
    (L₂ L₃ : NeuralNetwork.AffineLayer 10 10) (L₄ : NeuralNetwork.AffineLayer 10 1) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (narStepEval (threeLayerNAR2 L₁ L₂ L₃ L₄) Real.tanh rfl rfl) :=
  contDiff_narStepEval_tanh (threeLayerNAR2 L₁ L₂ L₃ L₄) rfl rfl

end NARArchitecture

section NARDynamics

/-- Extract the length-`d` lag window `(y n, y (n + 1), ..., y (n + d - 1))` starting at discrete
time index `n`. -/
def lagWindow (d : ℕ) (y : ℕ → ℝ) (n : ℕ) : Fin d → ℝ :=
  fun k ↦ y (n + k.val)

/-- Definitional expansion of `lagWindow`. -/
lemma lagWindow_def (d : ℕ) (y : ℕ → ℝ) (n : ℕ) :
    lagWindow d y n = fun k ↦ y (n + k.val) := rfl

@[simp, grind =]
lemma lagWindow_apply (d : ℕ) (y : ℕ → ℝ) (n : ℕ) (k : Fin d) :
    lagWindow d y n k = y (n + k.val) := rfl

/-- Shift compatibility of `lagWindow`. -/
theorem lagWindow_add (d : ℕ) (y : ℕ → ℝ) (m n : ℕ) :
    lagWindow d y (m + n) = lagWindow d (fun j ↦ y (m + j)) n := by
  ext k
  simp [add_assoc]

/-- Open-loop one-step NAR prediction `f (lagWindow d y n)` predicting `y (n + d)` from the true
lagged states `y n, ..., y (n + d - 1)`. -/
def narOpenLoop {d : ℕ} (f : (Fin d → ℝ) → ℝ) (y : ℕ → ℝ) (n : ℕ) : ℝ :=
  f (lagWindow d y n)

/-- Definitional expansion of `narOpenLoop`. -/
lemma narOpenLoop_def {d : ℕ} (f : (Fin d → ℝ) → ℝ) (y : ℕ → ℝ) (n : ℕ) :
    narOpenLoop f y n = f (lagWindow d y n) := rfl

@[simp, grind =]
lemma narOpenLoop_apply {d : ℕ} (f : (Fin d → ℝ) → ℝ) (y : ℕ → ℝ) (n : ℕ) :
    narOpenLoop f y n = f (lagWindow d y n) := rfl

/-- Closed-loop recursive NAR trajectory rollout generated from an initial lag window
`init : Fin d → ℝ` by feeding the network's own predictions back into subsequent lag windows. -/
def narClosedLoop {d : ℕ} (f : (Fin d → ℝ) → ℝ) (init : Fin d → ℝ) (n : ℕ) : ℝ :=
  if h : n < d then
    init ⟨n, h⟩
  else
    f (fun k : Fin d ↦ narClosedLoop f init (n - d + k.val))
termination_by n
decreasing_by
  have hk : k.val < d := k.isLt
  omega

/-- On the initial lag indices `n < d`, `narClosedLoop` returns `init ⟨n, hn⟩`. -/
@[simp, grind =]
theorem narClosedLoop_lt {d : ℕ} (f : (Fin d → ℝ) → ℝ) (init : Fin d → ℝ)
    {n : ℕ} (hn : n < d) :
    narClosedLoop f init n = init ⟨n, hn⟩ := by
  rw [narClosedLoop]
  simp [hn]

/-- For `d ≤ n`, `narClosedLoop f init n` applies `f` to the preceding `d`-step closed-loop lag
window starting at `n - d`. -/
@[grind =]
theorem narClosedLoop_ge {d : ℕ} (f : (Fin d → ℝ) → ℝ) (init : Fin d → ℝ)
    {n : ℕ} (hn : d ≤ n) :
    narClosedLoop f init n = f (lagWindow d (narClosedLoop f init) (n - d)) := by
  have hnot : ¬ n < d := Nat.not_lt.mpr hn
  rw [narClosedLoop]
  simp [hnot, lagWindow_def]

/-- Shifted recurrence identity `narClosedLoop f init (m + d) = f (lagWindow d ... m)`. -/
@[grind =]
theorem narClosedLoop_add {d : ℕ} (f : (Fin d → ℝ) → ℝ) (init : Fin d → ℝ) (m : ℕ) :
    narClosedLoop f init (m + d) = f (lagWindow d (narClosedLoop f init) m) := by
  rw [narClosedLoop_ge f init (Nat.le_add_left d m), Nat.add_sub_cancel]

/-- The initial `d`-step window of `narClosedLoop f init` recovers `init`. -/
@[simp, grind =]
theorem lagWindow_narClosedLoop_zero {d : ℕ} (f : (Fin d → ℝ) → ℝ) (init : Fin d → ℝ) :
    lagWindow d (narClosedLoop f init) 0 = init := by
  ext k
  simp

/-- At the first forecast step `n = d`, closed-loop prediction initialized from `lagWindow d y 0`
coincides with the first open-loop prediction `narOpenLoop f y 0`. -/
@[simp, grind =]
theorem narClosedLoop_at_order {d : ℕ} (f : (Fin d → ℝ) → ℝ) (y : ℕ → ℝ) :
    narClosedLoop f (lagWindow d y 0) d = narOpenLoop f y 0 := by
  rw [narClosedLoop_ge f _ le_rfl, Nat.sub_self, lagWindow_narClosedLoop_zero, narOpenLoop_apply]

/-- **Exact Closed-Loop Trajectory Reproduction**: if the one-step open-loop predictor matches `y`
for the first `N` steps (`∀ m < N, narOpenLoop f y m = y (m + d)`), then the closed-loop trajectory
initialized with `lagWindow d y 0` reproduces `y n` exactly for all `n < N + d`. -/
theorem narClosedLoop_eq_of_narOpenLoop_eq {d N : ℕ} {f : (Fin d → ℝ) → ℝ} {y : ℕ → ℝ}
    (hopen : ∀ m < N, narOpenLoop f y m = y (m + d)) :
    ∀ n < N + d, narClosedLoop f (lagWindow d y 0) n = y n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hlt : n < d
    · rw [narClosedLoop_lt _ _ hlt, lagWindow_apply, Nat.zero_add]
    · have hge : d ≤ n := Nat.le_of_not_lt hlt
      rw [narClosedLoop_ge _ _ hge]
      have hwin : lagWindow d (narClosedLoop f (lagWindow d y 0)) (n - d) =
          lagWindow d y (n - d) := by
        ext k
        have hk : k.val < d := k.isLt
        rw [lagWindow_apply, lagWindow_apply]
        exact ih (n - d + k.val) (by omega) (by omega)
      rw [hwin, ← narOpenLoop_apply f y (n - d), hopen (n - d) (by omega),
        Nat.sub_add_cancel hge]

/-- Vanishing empirical MSE of the open-loop NAR predictor over `N` training windows implies exact
closed-loop trajectory reproduction over `N + d` steps. -/
theorem narClosedLoop_eq_of_openLoop_mse_zero {d N : ℕ} {f : (Fin d → ℝ) → ℝ} {y : ℕ → ℝ}
    (hmse : empiricalMSE (fun m : Fin N ↦ y (m.val + d))
      (fun m : Fin N ↦ narOpenLoop f y m.val) = 0) :
    ∀ n < N + d, narClosedLoop f (lagWindow d y 0) n = y n := by
  have heq := (empiricalMSE_eq_zero_iff
    (fun m : Fin N ↦ y (m.val + d)) (fun m : Fin N ↦ narOpenLoop f y m.val)).mp hmse
  refine narClosedLoop_eq_of_narOpenLoop_eq fun m hm ↦ ?_
  exact congrFun heq ⟨m, hm⟩

end NARDynamics

/-! ### Global Lipschitz Continuity of `Real.tanh` Networks and Discrete Gronwall Error Bounds -/

section LipschitzAndStability

private lemma cosh_sq_sub_sinh_sq_eq_one (x : ℝ) :
    Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := by
  rw [Real.cosh_eq, Real.sinh_eq]
  have hprod : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination hprod

private lemma hasDerivAt_real_tanh (x : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hfun : (fun u : ℝ ↦ Real.sinh u / Real.cosh u) = Real.tanh :=
    (funext Real.tanh_eq_sinh_div_cosh).symm
  have hne : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hdiv : HasDerivAt (fun u : ℝ ↦ Real.sinh u / Real.cosh u)
      ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2) x :=
    (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hne
  have hval : (Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2 =
      1 - Real.tanh x ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hne]
  rw [← hval, ← hfun]
  exact hdiv

private lemma deriv_real_tanh (x : ℝ) : deriv Real.tanh x = 1 - Real.tanh x ^ 2 :=
  (hasDerivAt_real_tanh x).deriv

private lemma deriv_real_tanh_pos (x : ℝ) : 0 < deriv Real.tanh x := by
  rw [deriv_real_tanh, Real.tanh_eq_sinh_div_cosh]
  have hpos : 0 < Real.cosh x ^ 2 := sq_pos_of_pos (Real.cosh_pos x)
  have hnum : 1 - (Real.sinh x / Real.cosh x) ^ 2 = 1 / Real.cosh x ^ 2 := by
    have hne : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
    field_simp [hne]
    exact cosh_sq_sub_sinh_sq_eq_one x
  rw [hnum]
  exact div_pos zero_lt_one hpos

/-- The hyperbolic tangent activation `Real.tanh` is globally `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_tanh : LipschitzWith 1 Real.tanh := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun x ↦ (hasDerivAt_real_tanh x).differentiableAt) fun x ↦ ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_nnNorm, Real.norm_eq_abs,
    abs_of_pos (deriv_real_tanh_pos x), deriv_real_tanh]
  linarith [sq_nonneg (Real.tanh x)]

private lemma lipschitzWith_multidimAct {K : NNReal} {σ : ℝ → ℝ} (hσ : LipschitzWith K σ)
    {d : ℕ} : LipschitzWith K (NeuralNetwork.multidimAct σ (d := d)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_pi_le_iff (mul_nonneg K.coe_nonneg dist_nonneg)]
  intro i
  rw [NeuralNetwork.multidimAct_apply, NeuralNetwork.multidimAct_apply]
  exact (hσ.dist_le_mul (x i) (y i)).trans
    (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y i) K.coe_nonneg)

private lemma lipschitzWith_castVec {m n : ℕ} (h : m = n) :
    LipschitzWith 1 (NeuralNetwork.castVec h) := by
  subst h
  exact LipschitzWith.id

/-- Explicit `ℓ^∞ → ℓ^∞` row-sum operator norm `max_i ∑_j ‖W_{i,j}‖₊` of an `AffineLayer m n`. -/
noncomputable def affineLayerLipConst {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) : NNReal :=
  Finset.univ.sup fun i : Fin n ↦ ∑ j : Fin m, ‖L.weight i j‖₊

/-- Definitional expansion of `affineLayerLipConst`. -/
lemma affineLayerLipConst_def {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    affineLayerLipConst L = Finset.univ.sup fun i : Fin n ↦ ∑ j : Fin m, ‖L.weight i j‖₊ := rfl

/-- Every `L : NeuralNetwork.AffineLayer m n` is globally `affineLayerLipConst L`-Lipschitz on
`Fin m → ℝ` equipped with the `ℓ^∞` metric. -/
theorem lipschitzWith_affineLayer_eval {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    LipschitzWith (affineLayerLipConst L) L.eval := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_pi_le_iff (mul_nonneg (affineLayerLipConst L).coe_nonneg dist_nonneg)]
  intro i
  have hdiff : L.eval x i - L.eval y i = ∑ j : Fin m, L.weight i j * (x j - y j) := by
    rw [NeuralNetwork.AffineLayer.eval_apply, NeuralNetwork.AffineLayer.eval_apply]
    simp only [Matrix.mulVec, dotProduct, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib,
      ← mul_sub]
  rw [Real.dist_eq, hdiff]
  have hrow_le : ((∑ j : Fin m, ‖L.weight i j‖₊ : NNReal) : ℝ) ≤ affineLayerLipConst L := by
    exact_mod_cast Finset.le_sup (f := fun r : Fin n ↦ ∑ j : Fin m, ‖L.weight r j‖₊)
      (Finset.mem_univ i)
  calc
    |∑ j : Fin m, L.weight i j * (x j - y j)|
        ≤ ∑ j : Fin m, |L.weight i j * (x j - y j)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin m, |L.weight i j| * dist (x j) (y j) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, Real.dist_eq]
    _ ≤ ∑ j : Fin m, |L.weight i j| * dist x y :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (dist_le_pi_dist x y j) (abs_nonneg _)
    _ = ((∑ j : Fin m, ‖L.weight i j‖₊ : NNReal) : ℝ) * dist x y := by
        rw [← Finset.sum_mul, NNReal.coe_sum]
        congr 1
    _ ≤ (affineLayerLipConst L : ℝ) * dist x y :=
        mul_le_mul_of_nonneg_right hrow_le dist_nonneg

/-- Product Lipschitz constant of an `ANNChain` under a `Kσ`-Lipschitz scalar activation. -/
noncomputable def chainLipConst {m n : ℕ} : NeuralNetwork.ANNChain m n → NNReal → NNReal
  | .single L, _ => affineLayerLipConst L
  | .cons head tail, Kσ => chainLipConst tail Kσ * (Kσ * affineLayerLipConst head)

@[simp, grind =]
lemma chainLipConst_single {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) (Kσ : NNReal) :
    chainLipConst (.single L) Kσ = affineLayerLipConst L := rfl

@[simp, grind =]
lemma chainLipConst_cons {m k n : ℕ} (head : NeuralNetwork.AffineLayer m k)
    (tail : NeuralNetwork.ANNChain k n) (Kσ : NNReal) :
    chainLipConst (.cons head tail) Kσ =
      chainLipConst tail Kσ * (Kσ * affineLayerLipConst head) := rfl

/-- Every `ANNChain` realized with a `Kσ`-Lipschitz scalar activation `σ` is globally Lipschitz
with constant `chainLipConst c Kσ`. -/
theorem lipschitzWith_chain_realize {m n : ℕ} (c : NeuralNetwork.ANNChain m n)
    {Kσ : NNReal} {σ : ℝ → ℝ} (hσ : LipschitzWith Kσ σ) :
    LipschitzWith (chainLipConst c Kσ) (c.realize σ) := by
  induction c with
  | single L => exact lipschitzWith_affineLayer_eval L
  | cons head tail ih =>
    exact ih.comp ((lipschitzWith_multidimAct hσ).comp (lipschitzWith_affineLayer_eval head))

/-- Explicit global Lipschitz constant of a bundled `NeuralNetwork.ANN` under a `Kσ`-Lipschitz
scalar activation. -/
noncomputable def annLipConst (net : NeuralNetwork.ANN) (Kσ : NNReal) : NNReal :=
  chainLipConst net.chain Kσ

/-- Definitional expansion of `annLipConst`. -/
lemma annLipConst_def (net : NeuralNetwork.ANN) (Kσ : NNReal) :
    annLipConst net Kσ = chainLipConst net.chain Kσ := rfl

/-- Every `NeuralNetwork.ANN` realized with a `Kσ`-Lipschitz scalar activation `σ` is globally
`annLipConst net Kσ`-Lipschitz. -/
theorem lipschitzWith_ann_realize (net : NeuralNetwork.ANN) {Kσ : NNReal} {σ : ℝ → ℝ}
    (hσ : LipschitzWith Kσ σ) :
    LipschitzWith (annLipConst net Kσ) (net.realize σ) :=
  lipschitzWith_chain_realize net.chain hσ

/-- Every `Real.tanh`-activated `NeuralNetwork.ANN` is globally Lipschitz with constant
`annLipConst net 1`. -/
theorem lipschitzWith_ann_realize_tanh (net : NeuralNetwork.ANN) :
    LipschitzWith (annLipConst net 1) (net.realize Real.tanh) :=
  lipschitzWith_ann_realize net lipschitzWith_tanh

/-- For any `Kσ`-Lipschitz activation `σ`, the order-`d` NAR one-step map `narStepEval` is
globally `annLipConst net Kσ`-Lipschitz on `Fin d → ℝ`. -/
theorem lipschitzWith_narStepEval (net : NeuralNetwork.ANN) {Kσ : NNReal} {σ : ℝ → ℝ}
    (hσ : LipschitzWith Kσ σ) {d : ℕ} (hin : net.inDim = d) (hout : net.outDim = 1) :
    LipschitzWith (annLipConst net Kσ) (narStepEval net σ hin hout) := by
  have hrealizeAt : LipschitzWith (annLipConst net Kσ) (net.realizeAt σ hin hout) := by
    have hcomp := (lipschitzWith_castVec hout.symm).comp
      ((lipschitzWith_ann_realize net hσ).comp (lipschitzWith_castVec hin))
    change LipschitzWith _ (NeuralNetwork.castVec hout.symm ∘ net.realize σ ∘
      NeuralNetwork.castVec hin)
    simpa only [one_mul, mul_one] using hcomp
  have heval := (LipschitzWith.eval (0 : Fin 1)).comp hrealizeAt
  change LipschitzWith _ (Function.eval (0 : Fin 1) ∘ net.realizeAt σ hin hout)
  simpa only [one_mul] using heval

/-- Every `Real.tanh`-activated `narStepEval` predictor is globally `annLipConst net 1`-Lipschitz
on `Fin d → ℝ`. -/
theorem lipschitzWith_narStepEval_tanh (net : NeuralNetwork.ANN) {d : ℕ}
    (hin : net.inDim = d) (hout : net.outDim = 1) :
    LipschitzWith (annLipConst net 1) (narStepEval net Real.tanh hin hout) :=
  lipschitzWith_narStepEval net lipschitzWith_tanh hin hout

/-- Existential global Lipschitz regularity of any `Real.tanh`-activated NAR predictor. -/
theorem exists_lipschitzWith_narStepEval_tanh (net : NeuralNetwork.ANN) {d : ℕ}
    (hin : net.inDim = d) (hout : net.outDim = 1) :
    ∃ K : NNReal, LipschitzWith K (narStepEval net Real.tanh hin hout) :=
  ⟨annLipConst net 1, lipschitzWith_narStepEval_tanh net hin hout⟩

/-- Explicit norm-difference inequality for `narStepEval net Real.tanh hin hout` on `Fin d → ℝ`. -/
theorem abs_narStepEval_tanh_sub_le (net : NeuralNetwork.ANN) {d : ℕ}
    (hin : net.inDim = d) (hout : net.outDim = 1) (u v : Fin d → ℝ) :
    |narStepEval net Real.tanh hin hout u - narStepEval net Real.tanh hin hout v| ≤
      (annLipConst net 1 : ℝ) * ‖u - v‖ := by
  have h := (lipschitzWith_narStepEval_tanh net hin hout).dist_le_mul u v
  rwa [Real.dist_eq, dist_eq_norm] at h

/-- Per-step closed-loop error amplification factor `max 1 L` of a Lipschitz NAR predictor. -/
def narGrowthFactor (L : ℝ) : ℝ :=
  max 1 L

/-- Definitional expansion of `narGrowthFactor`. -/
lemma narGrowthFactor_def (L : ℝ) : narGrowthFactor L = max 1 L := rfl

theorem one_le_narGrowthFactor (L : ℝ) : 1 ≤ narGrowthFactor L :=
  le_max_left 1 L

theorem le_narGrowthFactor (L : ℝ) : L ≤ narGrowthFactor L :=
  le_max_right 1 L

theorem narGrowthFactor_pos (L : ℝ) : 0 < narGrowthFactor L :=
  lt_of_lt_of_le zero_lt_one (one_le_narGrowthFactor L)

@[simp, grind =]
theorem narGrowthFactor_eq_one_of_le {L : ℝ} (hL : L ≤ 1) :
    narGrowthFactor L = 1 :=
  max_eq_left hL

@[simp, grind =]
theorem narGrowthFactor_eq_self_of_ge {L : ℝ} (hL : 1 ≤ L) :
    narGrowthFactor L = L :=
  max_eq_right hL

/-- **Multi-Step Closed-Loop vs Open-Loop Window Error Bound (Discrete Gronwall Stability)**:
if `f : (Fin d → ℝ) → ℝ` is `L`-Lipschitz with respect to the `ℓ^∞` norm on `Fin d → ℝ`, the
initial window satisfies `|init k - y k| ≤ ε₀` for all `k : Fin d`, and the one-step open-loop
residual satisfies `|narOpenLoop f y m - y (m + d)| ≤ δ` for all `m < N`, then for every step
`m ≤ N` and every lag coordinate `k : Fin d`,
`|narClosedLoop f init (m + k.val) - y (m + k.val)| ≤ G^m * ε₀ + δ * ∑ j < m, G^j`
where `G = narGrowthFactor L = max 1 L`. -/
theorem narClosedLoop_window_error_le {d N : ℕ} {f : (Fin d → ℝ) → ℝ} {y : ℕ → ℝ}
    {init : Fin d → ℝ} {L ε₀ δ : ℝ}
    (hf : ∀ u v : Fin d → ℝ, |f u - f v| ≤ L * ‖u - v‖)
    (hinit : ∀ k : Fin d, |init k - y k.val| ≤ ε₀)
    (hres : ∀ m < N, |narOpenLoop f y m - y (m + d)| ≤ δ)
    {m : ℕ} (hm : m ≤ N) (k : Fin d) :
    |narClosedLoop f init (m + k.val) - y (m + k.val)| ≤
      narGrowthFactor L ^ m * ε₀ + δ * ∑ j ∈ Finset.range m, narGrowthFactor L ^ j := by
  have hε₀ : 0 ≤ ε₀ := (abs_nonneg _).trans (hinit k)
  have hL : 0 ≤ L := by
    let u : Fin d → ℝ := fun _ ↦ 1
    have hnorm_le : ‖u - 0‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp [u]
    have h1_le : (1 : ℝ) ≤ ‖u - 0‖ := by
      have hk := norm_le_pi_norm (u - 0) k
      simpa only [Pi.sub_apply, Pi.zero_apply, sub_zero, Real.norm_eq_abs, u, abs_one] using hk
    have hnorm_eq : ‖u - 0‖ = 1 := le_antisymm hnorm_le h1_le
    have hfu := hf u 0
    rw [hnorm_eq, mul_one] at hfu
    exact (abs_nonneg _).trans hfu
  let G : ℝ := narGrowthFactor L
  have hG1 : 1 ≤ G := one_le_narGrowthFactor L
  have hLG : L ≤ G := le_narGrowthFactor L
  have hG0 : 0 ≤ G := (narGrowthFactor_pos L).le
  induction m generalizing k with
  | zero =>
    simp only [Nat.zero_add, pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, mul_zero,
      add_zero]
    rw [narClosedLoop_lt f init k.isLt]
    exact hinit k
  | succ m' ih =>
    have hm'_lt : m' < N := Nat.lt_of_succ_le hm
    have hδ : 0 ≤ δ := (abs_nonneg _).trans (hres 0 (Nat.zero_lt_of_lt hm'_lt))
    let B : ℝ := G ^ m' * ε₀ + δ * ∑ j ∈ Finset.range m', G ^ j
    have hB_nonneg : 0 ≤ B :=
      add_nonneg (mul_nonneg (pow_nonneg hG0 m') hε₀)
        (mul_nonneg hδ (Finset.sum_nonneg fun j _ ↦ pow_nonneg hG0 j))
    have hB_step : G * B + δ =
        G ^ (m' + 1) * ε₀ + δ * ∑ j ∈ Finset.range (m' + 1), G ^ j := by
      dsimp [B]
      rw [Finset.sum_range_succ' (fun j ↦ G ^ j) m']
      have hmul_sum : G * ∑ j ∈ Finset.range m', G ^ j =
          ∑ j ∈ Finset.range m', G ^ (j + 1) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']
      rw [← hmul_sum, pow_zero]
      ring
    by_cases hk1 : k.val + 1 < d
    · let k' : Fin d := ⟨k.val + 1, hk1⟩
      have hidx : m' + 1 + k.val = m' + k'.val := by dsimp [k']; omega
      rw [hidx]
      have hprev : |narClosedLoop f init (m' + k'.val) - y (m' + k'.val)| ≤ B :=
        ih hm'_lt.le k'
      calc
        |narClosedLoop f init (m' + k'.val) - y (m' + k'.val)| ≤ B := hprev
        _ = 1 * B + 0 := by ring
        _ ≤ G * B + δ := add_le_add (mul_le_mul_of_nonneg_right hG1 hB_nonneg) hδ
        _ = G ^ (m' + 1) * ε₀ + δ * ∑ j ∈ Finset.range (m' + 1), G ^ j := hB_step
    · have hk_eq : m' + 1 + k.val = m' + d := by
        have := k.isLt
        omega
      rw [hk_eq, narClosedLoop_add]
      have hwin_norm : ‖lagWindow d (narClosedLoop f init) m' - lagWindow d y m'‖ ≤ B := by
        refine (pi_norm_le_iff_of_nonneg hB_nonneg).mpr fun j ↦ ?_
        simpa only [Pi.sub_apply, Real.norm_eq_abs, lagWindow_apply] using ih hm'_lt.le j
      have hflip : |f (lagWindow d (narClosedLoop f init) m') - f (lagWindow d y m')| ≤
          L * B :=
        (hf _ _).trans (mul_le_mul_of_nonneg_left hwin_norm hL)
      have hop : |narOpenLoop f y m' - y (m' + d)| ≤ δ := hres m' hm'_lt
      calc
        |f (lagWindow d (narClosedLoop f init) m') - y (m' + d)|
            ≤ |f (lagWindow d (narClosedLoop f init) m') - f (lagWindow d y m')| +
                |narOpenLoop f y m' - y (m' + d)| :=
              abs_sub_le _ (f (lagWindow d y m')) _
        _ ≤ L * B + δ := add_le_add hflip hop
        _ ≤ G * B + δ := add_le_add (mul_le_mul_of_nonneg_right hLG hB_nonneg) le_rfl
        _ = G ^ (m' + 1) * ε₀ + δ * ∑ j ∈ Finset.range (m' + 1), G ^ j := hB_step

/-- `m`-step forecast error bound at horizon index `m + d - 1` (`0 < d`, `m ≤ N`). -/
theorem narClosedLoop_forecast_error_le {d N : ℕ} (hd : 0 < d) {f : (Fin d → ℝ) → ℝ}
    {y : ℕ → ℝ} {init : Fin d → ℝ} {L ε₀ δ : ℝ}
    (hf : ∀ u v : Fin d → ℝ, |f u - f v| ≤ L * ‖u - v‖)
    (hinit : ∀ k : Fin d, |init k - y k.val| ≤ ε₀)
    (hres : ∀ m < N, |narOpenLoop f y m - y (m + d)| ≤ δ)
    {m : ℕ} (hm : m ≤ N) :
    |narClosedLoop f init (m + d - 1) - y (m + d - 1)| ≤
      narGrowthFactor L ^ m * ε₀ + δ * ∑ j ∈ Finset.range m, narGrowthFactor L ^ j := by
  let kLast : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
  have hidx : m + kLast.val = m + d - 1 := by dsimp [kLast]; omega
  simpa only [hidx] using narClosedLoop_window_error_le hf hinit hres hm kLast

/-- **Exact-History Closed-Loop Forecast Bound**: when initialized with the true `d`-step history
window `lagWindow d y 0` at the end of the training interval (`ε₀ = 0`), the `m`-step closed-loop
forecast error at index `m + d - 1` (`0 < d`, `m ≤ N`) satisfies
`|narClosedLoop f (lagWindow d y 0) (m + d - 1) - y (m + d - 1)| ≤ δ * ∑ j < m, (max 1 L)^j`. -/
theorem narClosedLoop_exactInit_error_le {d N : ℕ} (hd : 0 < d) {f : (Fin d → ℝ) → ℝ}
    {y : ℕ → ℝ} {L δ : ℝ}
    (hf : ∀ u v : Fin d → ℝ, |f u - f v| ≤ L * ‖u - v‖)
    (hres : ∀ m < N, |narOpenLoop f y m - y (m + d)| ≤ δ)
    {m : ℕ} (hm : m ≤ N) :
    |narClosedLoop f (lagWindow d y 0) (m + d - 1) - y (m + d - 1)| ≤
      δ * ∑ j ∈ Finset.range m, narGrowthFactor L ^ j := by
  have h := narClosedLoop_forecast_error_le hd hf
    (init := lagWindow d y 0) (ε₀ := 0) (fun k ↦ by simp) hres hm
  simpa only [mul_zero, zero_add] using h

/-- In the non-expansive regime `L ≤ 1`, the `m`-step closed-loop forecast error from exact
history grows at most linearly: `≤ m * δ`. -/
theorem narClosedLoop_exactInit_linear_error_le {d N : ℕ} (hd : 0 < d) {f : (Fin d → ℝ) → ℝ}
    {y : ℕ → ℝ} {L δ : ℝ} (hL : L ≤ 1)
    (hf : ∀ u v : Fin d → ℝ, |f u - f v| ≤ L * ‖u - v‖)
    (hres : ∀ m < N, |narOpenLoop f y m - y (m + d)| ≤ δ)
    {m : ℕ} (hm : m ≤ N) :
    |narClosedLoop f (lagWindow d y 0) (m + d - 1) - y (m + d - 1)| ≤ (m : ℝ) * δ := by
  have h := narClosedLoop_exactInit_error_le hd hf hres hm
  rw [narGrowthFactor_eq_one_of_le hL] at h
  simpa only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    mul_comm δ (m : ℝ)] using h

/-- In the expansive regime `1 < L`, the `m`-step closed-loop forecast error from exact history
satisfies the closed-form geometric bound `≤ δ * ((L ^ m - 1) / (L - 1))`. -/
theorem narClosedLoop_exactInit_geom_error_le {d N : ℕ} (hd : 0 < d) {f : (Fin d → ℝ) → ℝ}
    {y : ℕ → ℝ} {L δ : ℝ} (hL : 1 < L)
    (hf : ∀ u v : Fin d → ℝ, |f u - f v| ≤ L * ‖u - v‖)
    (hres : ∀ m < N, |narOpenLoop f y m - y (m + d)| ≤ δ)
    {m : ℕ} (hm : m ≤ N) :
    |narClosedLoop f (lagWindow d y 0) (m + d - 1) - y (m + d - 1)| ≤
      δ * ((L ^ m - 1) / (L - 1)) := by
  have h := narClosedLoop_exactInit_error_le hd hf hres hm
  rw [narGrowthFactor_eq_self_of_ge hL.le] at h
  have hgeom : (∑ j ∈ Finset.range m, L ^ j) = (L ^ m - 1) / (L - 1) := by
    have hne : L - 1 ≠ 0 := sub_ne_zero.mpr hL.ne'
    rw [eq_div_iff hne, geom_sum_mul L m]
  rwa [hgeom] at h

/-- Closed-loop multi-step error bound specialized directly to any `Real.tanh`-activated
`NeuralNetwork.ANN` NAR predictor `narStepEval net Real.tanh hin hout`. -/
theorem narClosedLoop_tanh_ann_error_le (net : NeuralNetwork.ANN) {d N : ℕ} (hd : 0 < d)
    (hin : net.inDim = d) (hout : net.outDim = 1) {y : ℕ → ℝ} {δ : ℝ}
    (hres : ∀ m < N, |narOpenLoop (narStepEval net Real.tanh hin hout) y m - y (m + d)| ≤ δ)
    {m : ℕ} (hm : m ≤ N) :
    |narClosedLoop (narStepEval net Real.tanh hin hout) (lagWindow d y 0) (m + d - 1) -
        y (m + d - 1)| ≤
      δ * ∑ j ∈ Finset.range m, narGrowthFactor (annLipConst net 1 : ℝ) ^ j :=
  narClosedLoop_exactInit_error_le hd (abs_narStepEval_tanh_sub_le net hin hout) hres hm

end LipschitzAndStability

/-! ### Non-Vacuity Witnesses: Nonzero-Weight `threeLayerNAR2` vs `threeLayerFNN` -/

section Witnesses

private lemma tanh_strictMono : StrictMono Real.tanh :=
  strictMono_of_deriv_pos deriv_real_tanh_pos

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  simpa only [Real.tanh_zero] using tanh_strictMono hx

private lemma tanh_lt_self_of_pos {x : ℝ} (hx : 0 < x) : Real.tanh x < x := by
  have hanti : StrictAntiOn (fun u : ℝ ↦ Real.tanh u - u) (Set.Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) ?_ fun u hu ↦ ?_
    · exact ((NeuralNetwork.contDiff_tanh (k := 1)).continuous.sub continuous_id).continuousOn
    · rw [interior_Ici] at hu
      have hpos : 0 < Real.tanh u := tanh_pos_of_pos hu
      have hd : HasDerivAt (fun v : ℝ ↦ Real.tanh v - v) (1 - Real.tanh u ^ 2 - 1) u :=
        (hasDerivAt_real_tanh u).sub (hasDerivAt_id u)
      rw [hd.deriv]
      nlinarith
  have hlt := hanti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx.le hx
  simpa only [Real.tanh_zero, sub_zero, sub_lt_zero] using hlt

private noncomputable def witnessNARLayer1 : NeuralNetwork.AffineLayer 2 10 where
  weight := Matrix.of fun i j ↦ if i = 0 then (if j = 0 then (1 / 4 : ℝ) else 1 / 2) else 0
  bias := 0

private def witnessHiddenLayer : NeuralNetwork.AffineLayer 10 10 where
  weight := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0
  bias := 0

private def witnessReadoutLayer : NeuralNetwork.AffineLayer 10 1 where
  weight := Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
  bias := 0

private noncomputable def witnessFNNLayer1 : NeuralNetwork.AffineLayer 1 10 where
  weight := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
  bias := fun i ↦ if i = 0 then Real.tanh 0 else 0

private lemma eval_witnessHidden_tanh (z : Fin 10 → ℝ) :
    witnessHiddenLayer.eval (NeuralNetwork.multidimAct Real.tanh z) =
      fun i : Fin 10 ↦ if i = 0 then Real.tanh (z 0) else 0 := by
  ext i
  rw [NeuralNetwork.AffineLayer.eval_apply]
  simp only [witnessHiddenLayer, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply,
    add_zero]
  by_cases hi : i = 0
  · subst hi
    rw [Finset.sum_eq_single (0 : Fin 10)]
    · simp [NeuralNetwork.multidimAct_apply]
    · intro j _ hj; simp [hj]
    · intro h0; exact False.elim (h0 (Finset.mem_univ 0))
  · simp [hi]

private lemma narStepEval_witnessNAR2 (u : Fin 2 → ℝ) :
    narStepEval (threeLayerNAR2 witnessNARLayer1 witnessHiddenLayer witnessHiddenLayer
        witnessReadoutLayer) Real.tanh rfl rfl u =
      Real.tanh (Real.tanh (Real.tanh ((1 / 4) * u 0 + (1 / 2) * u 1))) := by
  rw [narStepEval_threeLayerNAR2]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h1 : witnessNARLayer1.eval u =
      fun i : Fin 10 ↦ if i = 0 then (1 / 4) * u 0 + (1 / 2) * u 1 else 0 := by
    ext i
    rw [NeuralNetwork.AffineLayer.eval_apply]
    simp only [witnessNARLayer1, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply,
      add_zero, Fin.sum_univ_two, Fin.isValue, h10, ↓reduceIte]
    split_ifs <;> ring
  have h2 := eval_witnessHidden_tanh (witnessNARLayer1.eval u)
  have h20 : (witnessNARLayer1.eval u) 0 = (1 / 4) * u 0 + (1 / 2) * u 1 := by
    simpa using congrFun h1 0
  rw [h20] at h2
  have h3 := eval_witnessHidden_tanh
    (witnessHiddenLayer.eval (NeuralNetwork.multidimAct Real.tanh (witnessNARLayer1.eval u)))
  have h30 : (witnessHiddenLayer.eval
      (NeuralNetwork.multidimAct Real.tanh (witnessNARLayer1.eval u))) 0 =
      Real.tanh ((1 / 4) * u 0 + (1 / 2) * u 1) := by
    simpa using congrFun h2 0
  rw [h30] at h3
  rw [h3, NeuralNetwork.AffineLayer.eval_apply]
  simp only [witnessReadoutLayer, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply,
    add_zero]
  rw [Finset.sum_eq_single (0 : Fin 10)]
  · simp [NeuralNetwork.multidimAct_apply]
  · intro j _ hj; simp [hj]
  · intro h0; exact False.elim (h0 (Finset.mem_univ 0))

private lemma fnnEval_witnessFNN (t : ℝ) :
    fnnEval (threeLayerFNN witnessFNNLayer1 witnessHiddenLayer witnessHiddenLayer
        witnessReadoutLayer) Real.tanh rfl rfl t =
      Real.tanh (Real.tanh (Real.tanh t)) := by
  rw [fnnEval_threeLayerFNN]
  have h1 : witnessFNNLayer1.eval (fun _ ↦ t) =
      fun i : Fin 10 ↦ if i = 0 then t else 0 := by
    ext i
    rw [NeuralNetwork.AffineLayer.eval_apply]
    simp only [witnessFNNLayer1, Real.tanh_zero, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fin.sum_univ_one]
    split_ifs <;> ring
  have h2 := eval_witnessHidden_tanh (witnessFNNLayer1.eval (fun _ ↦ t))
  have h20 : (witnessFNNLayer1.eval (fun _ ↦ t)) 0 = t := by
    simpa using congrFun h1 0
  rw [h20] at h2
  have h3 := eval_witnessHidden_tanh
    (witnessHiddenLayer.eval
      (NeuralNetwork.multidimAct Real.tanh (witnessFNNLayer1.eval (fun _ ↦ t))))
  have h30 : (witnessHiddenLayer.eval
      (NeuralNetwork.multidimAct Real.tanh (witnessFNNLayer1.eval (fun _ ↦ t)))) 0 =
      Real.tanh t := by
    simpa using congrFun h2 0
  rw [h30] at h3
  rw [h3, NeuralNetwork.AffineLayer.eval_apply]
  simp only [witnessReadoutLayer, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply,
    add_zero]
  rw [Finset.sum_eq_single (0 : Fin 10)]
  · simp [NeuralNetwork.multidimAct_apply]
  · intro j _ hj; simp [hj]
  · intro h0; exact False.elim (h0 (Finset.mem_univ 0))

/-- **Non-Vacuity & Extrapolation Divergence Witness**: there exist concrete `threeLayerNAR2` and
`threeLayerFNN` networks with strictly nonzero weight matrices in every layer and a positive,
strictly decaying trajectory `y : ℕ → ℝ` (`0 < y 2 < y 1 < y 0 < 1`) such that:
1. every open-loop residual of `threeLayerNAR2` on `y` vanishes (`empiricalMSE = 0`) and
   `narClosedLoop` reproduces `y` identically across every forecast horizon `N`;
2. `threeLayerNAR2` is globally `(3 / 4)`-Lipschitz (`L ≤ 3 / 4 ≤ 1`), activating the linear
   multi-step error bound; and
3. `threeLayerFNN` under `Real.tanh` strictly diverges from `y` on the post-training horizon
   (`t = 2`), with `y 2 < fnnEval ... 2`. -/
theorem exists_threeLayerNAR2_tanh_reproduction_and_fnn_divergence :
    ∃ (L₁ : NeuralNetwork.AffineLayer 2 10) (L₂ L₃ : NeuralNetwork.AffineLayer 10 10)
      (L₄ : NeuralNetwork.AffineLayer 10 1) (F₁ : NeuralNetwork.AffineLayer 1 10)
      (y : ℕ → ℝ),
      L₁.weight ≠ 0 ∧ L₂.weight ≠ 0 ∧ L₃.weight ≠ 0 ∧ L₄.weight ≠ 0 ∧ F₁.weight ≠ 0 ∧
      0 < y 2 ∧ y 2 < y 1 ∧ y 1 < y 0 ∧ y 0 < 1 ∧
      (annLipConst (threeLayerNAR2 L₁ L₂ L₃ L₄) 1 : ℝ) ≤ 3 / 4 ∧
      (∀ N : ℕ, empiricalMSE (fun m : Fin N ↦ y (m.val + 2))
        (fun m : Fin N ↦ narOpenLoop
          (narStepEval (threeLayerNAR2 L₁ L₂ L₃ L₄) Real.tanh rfl rfl) y m.val) = 0) ∧
      (∀ n : ℕ, narClosedLoop
        (narStepEval (threeLayerNAR2 L₁ L₂ L₃ L₄) Real.tanh rfl rfl)
        (lagWindow 2 y 0) n = y n) ∧
      y 2 < fnnEval (threeLayerFNN F₁ L₂ L₃ L₄) Real.tanh rfl rfl 2 := by
  let netNAR : NeuralNetwork.ANN :=
    threeLayerNAR2 witnessNARLayer1 witnessHiddenLayer witnessHiddenLayer witnessReadoutLayer
  let step : (Fin 2 → ℝ) → ℝ := narStepEval netNAR Real.tanh rfl rfl
  let init : Fin 2 → ℝ := ![1 / 2, 1 / 4]
  let y : ℕ → ℝ := narClosedLoop step init
  have hy0 : y 0 = 1 / 2 := by
    change narClosedLoop step init 0 = 1 / 2
    rw [narClosedLoop_lt step init (by decide : 0 < 2)]
    rfl
  have hy1 : y 1 = 1 / 4 := by
    change narClosedLoop step init 1 = 1 / 4
    rw [narClosedLoop_lt step init (by decide : 1 < 2)]
    rfl
  have hy2 : y 2 = Real.tanh (Real.tanh (Real.tanh (1 / 4))) := by
    change narClosedLoop step init (0 + 2) = Real.tanh (Real.tanh (Real.tanh (1 / 4)))
    rw [narClosedLoop_add step init 0, lagWindow_narClosedLoop_zero]
    change narStepEval (threeLayerNAR2 witnessNARLayer1 witnessHiddenLayer witnessHiddenLayer
      witnessReadoutLayer) Real.tanh rfl rfl init = _
    rw [narStepEval_witnessNAR2]
    have hi0 : init 0 = 1 / 2 := rfl
    have hi1 : init 1 = 1 / 4 := rfl
    rw [hi0, hi1]
    norm_num
  refine ⟨witnessNARLayer1, witnessHiddenLayer, witnessHiddenLayer, witnessReadoutLayer,
    witnessFNNLayer1, y, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [witnessNARLayer1] at h00
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [witnessHiddenLayer] at h00
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [witnessHiddenLayer] at h00
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [witnessReadoutLayer] at h00
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [witnessFNNLayer1] at h00
  · rw [hy2]
    exact tanh_pos_of_pos (tanh_pos_of_pos (tanh_pos_of_pos (by norm_num)))
  · rw [hy2, hy1]
    have ht1 : Real.tanh (1 / 4) < 1 / 4 := tanh_lt_self_of_pos (by norm_num)
    have ht1_pos : 0 < Real.tanh (1 / 4) := tanh_pos_of_pos (by norm_num)
    have ht2 : Real.tanh (Real.tanh (1 / 4)) < Real.tanh (1 / 4) := tanh_lt_self_of_pos ht1_pos
    have ht2_pos : 0 < Real.tanh (Real.tanh (1 / 4)) := tanh_pos_of_pos ht1_pos
    have ht3 : Real.tanh (Real.tanh (Real.tanh (1 / 4))) < Real.tanh (Real.tanh (1 / 4)) :=
      tanh_lt_self_of_pos ht2_pos
    linarith
  · linarith
  · linarith
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    let c34 : NNReal := ⟨3 / 4, by norm_num⟩
    have hL1_nn : affineLayerLipConst witnessNARLayer1 ≤ c34 := by
      refine Finset.sup_le fun i _ ↦ ?_
      rw [← NNReal.coe_le_coe, NNReal.coe_sum, Fin.sum_univ_two]
      change (‖witnessNARLayer1.weight i 0‖₊ : ℝ) + ‖witnessNARLayer1.weight i 1‖₊ ≤ 3 / 4
      by_cases hi : i = 0
      · subst hi
        simp only [witnessNARLayer1, Matrix.of_apply, ↓reduceIte, Fin.isValue, h10,
          coe_nnNorm, Real.norm_eq_abs]
        norm_num
      · simp only [witnessNARLayer1, Matrix.of_apply, hi, ↓reduceIte, nnNorm_zero,
          NNReal.coe_zero]
        norm_num
    have hLH_nn : affineLayerLipConst witnessHiddenLayer ≤ 1 := by
      refine Finset.sup_le fun i _ ↦ ?_
      by_cases hi : i = 0
      · subst hi
        rw [Finset.sum_eq_single (0 : Fin 10)]
        · simp [witnessHiddenLayer]
        · intro j _ hj; simp [witnessHiddenLayer, hj]
        · intro h0; exact False.elim (h0 (Finset.mem_univ 0))
      · simp [witnessHiddenLayer, hi]
    have hLR_nn : affineLayerLipConst witnessReadoutLayer ≤ 1 := by
      refine Finset.sup_le fun _ _ ↦ ?_
      rw [Finset.sum_eq_single (0 : Fin 10)]
      · simp [witnessReadoutLayer]
      · intro j _ hj; simp [witnessReadoutLayer, hj]
      · intro h0; exact False.elim (h0 (Finset.mem_univ 0))
    have htot_nn : annLipConst netNAR 1 ≤ c34 := by
      simp only [netNAR, annLipConst_def, threeLayerNAR2_def, chainLipConst_cons,
        chainLipConst_single, one_mul]
      calc
        affineLayerLipConst witnessReadoutLayer * affineLayerLipConst witnessHiddenLayer *
            affineLayerLipConst witnessHiddenLayer * affineLayerLipConst witnessNARLayer1
            ≤ 1 * 1 * 1 * c34 := by gcongr
        _ = c34 := by simp
    exact NNReal.coe_le_coe.mpr htot_nn
  · intro N
    rw [empiricalMSE_eq_zero_iff]
    ext m
    change step (lagWindow 2 y m.val) = narClosedLoop step init (m.val + 2)
    exact (narClosedLoop_add step init m.val).symm
  · intro n
    have hinit_eq : lagWindow 2 y 0 = init := lagWindow_narClosedLoop_zero step init
    rw [hinit_eq]
    rfl
  · rw [hy2, fnnEval_witnessFNN]
    exact tanh_strictMono (tanh_strictMono (tanh_strictMono (by norm_num)))

end Witnesses

end Papers.arxiv_2502_21033
