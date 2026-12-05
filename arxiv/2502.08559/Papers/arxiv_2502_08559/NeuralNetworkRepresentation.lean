module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Sperl, Luca Saluzzi, Dante Kalise,
   Lars Grüne, "Separable Approximations of Optimal Value Functions and Their Representation by
   Neural Networks", arXiv:2502.08559, https://arxiv.org/abs/2502.08559v2, DOI:
   https://doi.org/10.1137/25m173346x. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.ShallowNetwork.QuantitativeRate
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Papers.arxiv_2502_08559.SeparableApproximationRates

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Efficient Neural Network Representation for Functions with Decaying Sensitivity

This module formalizes Section 5 (`sections/Connection_NN.tex`) of *Separable approximations of
high-dimensional functions with decaying sensitivity* (`arXiv:2502.08559`):

1. **Separable-Structured Neural Networks (S-NN) and `NeuralNetwork.ANN` Compilation**:
   `SeparableNetParams`, `SeparableNetParams.zero`, `SeparableNetParams.eval`, smoothness and
   `d`-separability of realized S-NNs, active neuron and parameter counts (`neuronCount`,
   `trainableParamCount`), compilation `SeparableNetParams.toANN` into a depth-2
   `NeuralNetwork.ANN` (`dims = [∑ j, n j, s * M, 1]`), exact scalar realization bridge
   `SeparableNetParams.toANN_realizeEuclidScalar`, structural input-layer weight sparsity outside
   `localCoordFinset G n l j`, and comparison with dense `ANN.paramCount`.
2. **Hypercube Bridges and Local Component `C¹` Norm Estimate**:
   exact bridges between `agentCube n R` and
   `ShallowNetwork.closedCube (neighborhoodDim G n l j) R`, `ContDiffOn` preservation for
   `sepComponent G V l j`, and the sharp `C¹` norm bound
   `ShallowNetwork.c1CubeNorm (neighborhoodDim G n l j) R (sepComponent G V l j) ≤
     2 * c1NormOn (agentCube n R) V`.
3. **Polynomial-Size S-NN Approximation under Exponential and Polynomial Sensitivity Decay**:
   uniform dimension-monotone Mhaskar constants `mhaskarUniformConst`, constructive truncation radii
   (`expDecayRadius`, `polyDecayRadius`) and width constants (`snnWidthConst`), quantitative S-NN
   and `NeuralNetwork.ANN` representation theorems under arbitrary exponential truncation bounds
   (`exists_separableNetParams_of_expDecay_bound`), `thm.ExpDecay` hypotheses
   (`exists_separableNetParams_expDecay`, `exists_ann_expDecay`,
   `exists_uniform_const_separableNetParams_expDecay`), and `thm.PolyDecay` hypotheses
   (`exists_separableNetParams_polyDecay`).

## Main declarations

- **Section 1 (S-NN architecture & `ANN` compilation)**:
  `DecayingSensitivity.SeparableNetParams`, `DecayingSensitivity.SeparableNetParams.zero`,
  `DecayingSensitivity.SeparableNetParams.eval`,
  `DecayingSensitivity.SeparableNetParams.contDiff_eval`,
  `DecayingSensitivity.SeparableNetParams.isDSeparableAgent_eval`,
  `DecayingSensitivity.SeparableNetParams.neuronCount`,
  `DecayingSensitivity.SeparableNetParams.trainableParamCount`,
  `DecayingSensitivity.SeparableNetParams.inputLayer`,
  `DecayingSensitivity.SeparableNetParams.outputLayer`,
  `DecayingSensitivity.SeparableNetParams.toANN`,
  `DecayingSensitivity.SeparableNetParams.toANN_realizeEuclidScalar`,
  `DecayingSensitivity.SeparableNetParams.toANN_layerAt_zero_weight_eq_zero_of_notMem`,
  `DecayingSensitivity.SeparableNetParams.trainableParamCount_le_paramCount_toANN`.
- **Section 2 (Hypercube bridge & `C¹` component estimate)**:
  `DecayingSensitivity.c1NormOn_closedCube_eq_c1CubeNorm`,
  `DecayingSensitivity.localStateProj_mem_closedCube`,
  `DecayingSensitivity.localStateLift_mem_agentCube_of_mem_closedCube`,
  `DecayingSensitivity.sepComponent_eq_zero_of_neighborhoodDim_eq_zero`,
  `DecayingSensitivity.contDiffOn_sepComponent`,
  `DecayingSensitivity.c1CubeNorm_sepComponent_le`,
  `DecayingSensitivity.c1CubeNorm_sepComponent_le_two_mul`.
- **Section 3 (`\label{thm:separableNN}` & polynomial-decay counterpart)**:
  `DecayingSensitivity.mhaskarDimConst`, `DecayingSensitivity.mhaskarUniformConst`,
  `DecayingSensitivity.snnWidthConst`, `DecayingSensitivity.expDecayRadius`,
  `DecayingSensitivity.polyDecayRadius`,
  `DecayingSensitivity.exists_separableNetParams_approx_sepApprox`,
  `DecayingSensitivity.exists_separableNetParams_of_expDecay_bound`,
  `DecayingSensitivity.exists_separableNetParams_expDecay`,
  `DecayingSensitivity.exists_ann_expDecay`,
  `DecayingSensitivity.exists_uniform_const_separableNetParams_expDecay`,
  `DecayingSensitivity.exists_separableNetParams_polyDecay`.

## Source correspondence

- `sections/Connection_NN.tex`:
  - `\label{sec:NN}`, `\label{fig:NN_architecture}` (lines 5–62): `SeparableNetParams`,
    `SeparableNetParams.eval`, `SeparableNetParams.neuronCount`,
    `SeparableNetParams.trainableParamCount`, `SeparableNetParams.toANN`,
    `SeparableNetParams.toANN_realizeEuclidScalar`,
    `SeparableNetParams.toANN_layerAt_zero_weight_eq_zero_of_notMem`.
  - `\label{thm:separableNN}`, `\label{eq:NN:estimate_W_j}` (lines 8–50):
    `c1CubeNorm_sepComponent_le`, `c1CubeNorm_sepComponent_le_two_mul`, `mhaskarUniformConst`,
    `exists_separableNetParams_of_expDecay_bound`, `exists_separableNetParams_expDecay`,
    `exists_ann_expDecay`, `exists_uniform_const_separableNetParams_expDecay`.
  - Polynomial-decay remark (line 63): `exists_separableNetParams_polyDecay`.

## Formalization Notes

1. **Omitted anchor offset `V(0)` in line 23 of the proof of `\label{thm:separableNN}`**
   (`Connection_NN.tex`, line 23): Theorem `\ref{thm.ExpDecay}` bounds `|V(x) - Ψ_l(x) - V(0)|`
   rather than `|V(x) - Ψ_l(x)|` when `V(0) ≠ 0`. Setting the output-neuron bias of the S-NN to
   `W.outBias := V 0` absorbs `V(0)` into the single output bias already counted in `+ 1` of
   `P(W) = ∑_{j=1}^s (d_{j,l} M + M) + s M + 1`, so `\label{thm:separableNN}` holds in full
   generality without assuming `V(0) = 0` and with zero additional neurons or parameters.
-/

@[expose] public section

namespace Papers.arxiv_2502_08559

open Filter Finset Function Matrix Set Topology
open scoped ContDiff InnerProductSpace Matrix.Norms.L2Operator NNReal Real

namespace DecayingSensitivity

/-! ### 1. Separable-Structured Neural Network Architecture and `NeuralNetwork.ANN` Compilation -/

/-- Trainable parameters of a separable-structured neural network (S-NN) on `AgentState n` with
forward-neighborhood radius `l` and subnetwork hidden width `M`: one shallow subnetwork per
subsystem `j : Fin s` acting on `ℝ^{d_{j, l}}`, together with a scalar output bias `outBias`. -/
@[ext]
structure SeparableNetParams {s : ℕ} (G : Digraph (Fin s)) (n : Fin s → ℕ) (l M : ℕ) where
  /-- Shallow subnetwork parameters `θ_j : ShallowNetwork.Params (neighborhoodDim G n l j) M` for
  subsystem `j`. -/
  subParams : ∀ j : Fin s, ShallowNetwork.Params (neighborhoodDim G n l j) M
  /-- Scalar bias of the linear output neuron aggregating the `s` subnetworks. -/
  outBias : ℝ

namespace SeparableNetParams

section Architecture
variable {s : ℕ} {G : Digraph (Fin s)} {n : Fin s → ℕ} {l M : ℕ}

/-- All-zero parameter configuration for `SeparableNetParams G n l M`. -/
noncomputable def zero (G : Digraph (Fin s)) (n : Fin s → ℕ) (l M : ℕ) :
    SeparableNetParams G n l M where
  subParams j := ShallowNetwork.Params.zero (neighborhoodDim G n l j) M
  outBias := 0

lemma zero_def (G : Digraph (Fin s)) (n : Fin s → ℕ) (l M : ℕ) :
    SeparableNetParams.zero G n l M =
      { subParams := fun j ↦ ShallowNetwork.Params.zero (neighborhoodDim G n l j) M
        outBias := 0 } := rfl

@[simp, grind =] theorem subParams_zero (j : Fin s) :
    (SeparableNetParams.zero G n l M).subParams j =
      ShallowNetwork.Params.zero (neighborhoodDim G n l j) M := rfl

@[simp, grind =] theorem outBias_zero :
    (SeparableNetParams.zero G n l M).outBias = 0 := rfl

/-- Canonical `Inhabited` instance for `SeparableNetParams G n l M` via `zero`. -/
noncomputable instance instInhabited (G : Digraph (Fin s)) (n : Fin s → ℕ) (l M : ℕ) :
    Inhabited (SeparableNetParams G n l M) :=
  ⟨SeparableNetParams.zero G n l M⟩

/-- Pointwise realization `W(x; θ) = outBias + ∑_{j=1}^s W_j(z_{j, l}; θ_j)` of an S-NN with scalar
activation `σ : ℝ → ℝ`. -/
noncomputable def eval (σ : ℝ → ℝ) (W : SeparableNetParams G n l M) (x : AgentState n) : ℝ :=
  W.outBias + ∑ j : Fin s, ShallowNetwork.eval σ (W.subParams j) (localStateProj G n l j x)

lemma eval_def (σ : ℝ → ℝ) (W : SeparableNetParams G n l M) (x : AgentState n) :
    W.eval σ x =
      W.outBias + ∑ j : Fin s, ShallowNetwork.eval σ (W.subParams j) (localStateProj G n l j x) :=
  rfl

@[simp, grind =] theorem eval_zero (σ : ℝ → ℝ) (x : AgentState n) :
    (SeparableNetParams.zero G n l M).eval σ x = 0 := by
  simp [eval_def]

@[simp, grind =] theorem eval_zero_width (σ : ℝ → ℝ) (W : SeparableNetParams G n l 0)
    (x : AgentState n) : W.eval σ x = W.outBias := by
  simp [eval_def]

/-- `C^m` smoothness of S-NN evaluation whenever the scalar activation `σ` is `C^m`. -/
theorem contDiff_eval {m : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ m σ)
    (W : SeparableNetParams G n l M) : ContDiff ℝ m (W.eval σ) := by
  have heq : W.eval σ = fun x ↦
      W.outBias + ∑ j : Fin s, ShallowNetwork.eval σ (W.subParams j) (localStateProj G n l j x) :=
    funext (eval_def σ W)
  rw [heq]
  exact contDiff_const.add <| ContDiff.sum fun j _ ↦
    (ShallowNetwork.contDiff_eval hσ (W.subParams j)).comp (localStateProj G n l j).contDiff

/-- Continuity of S-NN evaluation for every continuous activation `σ : ℝ → ℝ`. -/
theorem continuous_eval {σ : ℝ → ℝ} (hσ : Continuous σ) (W : SeparableNetParams G n l M) :
    Continuous (W.eval σ) :=
  (W.contDiff_eval (contDiff_zero.mpr hσ)).continuous

/-- Every S-NN with radius `l` realizes a `(maxNeighborhoodDim G n l)`-separable function on any
subset `Ω ⊆ AgentState n`. -/
theorem isDSeparableAgent_eval (σ : ℝ → ℝ) (W : SeparableNetParams G n l M)
    (Ω : Set (AgentState n)) :
    IsDSeparableAgent (maxNeighborhoodDim G n l) Ω (W.eval σ) := by
  rw [isDSeparableAgent_iff]
  let e := finSumFinEquiv (m := 1) (n := s)
  let dSum : Fin 1 ⊕ Fin s → ℕ := fun u ↦ Sum.casesOn u (fun _ ↦ 0) (neighborhoodDim G n l)
  refine ⟨1 + s, fun j ↦ dSum (e.symm j),
    fun j ↦ by
      dsimp only [dSum]
      rcases e.symm j with _ | j₂
      · exact Nat.zero_le _
      · exact neighborhoodDim_le_maxNeighborhoodDim G n l j₂,
    fun j ↦ Sum.casesOn (motive := fun u ↦ Fin (dSum u) → Fin (∑ i : Fin s, n i)) (e.symm j)
      (fun _ r ↦ Fin.elim0 r) (fun j₂ ↦ ⇑(localCoordEmb G n l j₂)),
    fun j ↦ Sum.casesOn (motive := fun u ↦ EuclideanSpace ℝ (Fin (dSum u)) → ℝ) (e.symm j)
      (fun _ _ ↦ W.outBias) (fun j₂ ↦ ShallowNetwork.eval σ (W.subParams j₂)),
    fun x _ ↦ ?_⟩
  dsimp only [dSum]
  have hsum := Equiv.sum_comp e.symm (fun u : Fin 1 ⊕ Fin s ↦
    Sum.casesOn (motive := fun u ↦ EuclideanSpace ℝ (Fin (dSum u)) → ℝ) u
      (fun _ _ ↦ W.outBias) (fun j₂ ↦ ShallowNetwork.eval σ (W.subParams j₂))
      (WithLp.toLp 2 fun r ↦ (agentStateFlatEquiv x).ofLp
        (Sum.casesOn (motive := fun u ↦ Fin (dSum u) → Fin (∑ i : Fin s, n i)) u
          (fun _ r ↦ Fin.elim0 r) (fun j₂ ↦ ⇑(localCoordEmb G n l j₂)) r)))
  rw [hsum, Fintype.sum_sum_type, Fin.sum_univ_one, eval_def]
  congr 1

/-- Total neuron count `N(W) = s * M + (∑ j, n_j) + 1` of an S-NN (`s * M` hidden neurons,
`∑ j, n_j` input neurons, and `1` output neuron; `Connection_NN.tex` line 45). -/
def neuronCount {s : ℕ} (n : Fin s → ℕ) (M : ℕ) : ℕ :=
  s * M + (∑ j : Fin s, n j) + 1

lemma neuronCount_def {s : ℕ} (n : Fin s → ℕ) (M : ℕ) :
    neuronCount n M = s * M + (∑ j : Fin s, n j) + 1 := rfl

@[simp, grind =] theorem neuronCount_zero_width {s : ℕ} (n : Fin s → ℕ) :
    neuronCount n 0 = (∑ j : Fin s, n j) + 1 := by
  simp [neuronCount_def]

/-- Active trainable parameter count `P(W) = (∑_{j=1}^s (d_{j, l} M + M)) + s M + 1` of an S-NN
(`Connection_NN.tex` lines 46–48). -/
noncomputable def trainableParamCount {s : ℕ} (G : Digraph (Fin s)) (n : Fin s → ℕ) (l M : ℕ) :
    ℕ :=
  (∑ j : Fin s, (neighborhoodDim G n l j * M + M)) + s * M + 1

lemma trainableParamCount_def {s : ℕ} (G : Digraph (Fin s)) (n : Fin s → ℕ) (l M : ℕ) :
    trainableParamCount G n l M =
      (∑ j : Fin s, (neighborhoodDim G n l j * M + M)) + s * M + 1 := rfl

@[simp, grind =] theorem trainableParamCount_zero_width {s : ℕ} (G : Digraph (Fin s))
    (n : Fin s → ℕ) (l : ℕ) : trainableParamCount G n l 0 = 1 := by
  simp [trainableParamCount_def]

/-- `trainableParamCount` equals `1` (`outBias`) plus the sum of `ShallowNetwork.Params` parameter
counts `M * d_{j, l} + (M + M)` across all `s` subnetworks. -/
theorem trainableParamCount_eq_sum_subParams {s : ℕ} (G : Digraph (Fin s)) (n : Fin s → ℕ)
    (l M : ℕ) :
    trainableParamCount G n l M =
      (∑ j : Fin s, (M * neighborhoodDim G n l j + (M + M))) + 1 := by
  rw [trainableParamCount_def]
  have h1 : (∑ j : Fin s, (neighborhoodDim G n l j * M + M)) =
      (∑ j : Fin s, M * neighborhoodDim G n l j) + s * M := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have h2 : (∑ j : Fin s, (M * neighborhoodDim G n l j + (M + M))) =
      (∑ j : Fin s, M * neighborhoodDim G n l j) + s * (M + M) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  rw [h1, h2]
  ring

/-- Polynomial neuron-count identity at subnetwork width `M = s ^ d * K ^ d`:
`neuronCount n (s ^ d * K ^ d) = s ^ (d + 1) * K ^ d + (∑ j, n j) + 1`. -/
theorem neuronCount_width_pow {s : ℕ} (n : Fin s → ℕ) (d K : ℕ) :
    neuronCount n (s ^ d * K ^ d) = s ^ (d + 1) * K ^ d + (∑ j : Fin s, n j) + 1 := by
  rw [neuronCount_def, pow_succ', mul_assoc]

/-- Active parameter upper bound `trainableParamCount G n l M ≤ s * M * (d + 2) + 1` whenever
`maxNeighborhoodDim G n l ≤ d`. -/
theorem trainableParamCount_le_mul_add_two {s : ℕ} (G : Digraph (Fin s)) (n : Fin s → ℕ)
    (l M d : ℕ) (hd : maxNeighborhoodDim G n l ≤ d) :
    trainableParamCount G n l M ≤ s * M * (d + 2) + 1 := by
  rw [trainableParamCount_def]
  have hsum : (∑ j : Fin s, (neighborhoodDim G n l j * M + M)) ≤ s * (d * M + M) := by
    calc
      (∑ j : Fin s, (neighborhoodDim G n l j * M + M))
        ≤ ∑ _ : Fin s, (d * M + M) := Finset.sum_le_sum fun j _ ↦ by
            exact Nat.add_le_add_right
              (Nat.mul_le_mul_right M ((neighborhoodDim_le_maxNeighborhoodDim G n l j).trans hd)) M
      _ = s * (d * M + M) := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
  have hlin : s * (d * M + M) + s * M + 1 = s * M * (d + 2) + 1 := by ring
  omega

/-- Paper's polynomial active parameter bound (`Connection_NN.tex` line 47): for `1 ≤ d` and
`maxNeighborhoodDim G n l ≤ d`, at width `M = s ^ d * K ^ d`,
`trainableParamCount G n l (s ^ d * K ^ d) ≤ s ^ (d + 1) * K ^ d * (d + s + 1) + 1`. -/
theorem trainableParamCount_width_pow_le {s : ℕ} (G : Digraph (Fin s)) (n : Fin s → ℕ)
    (l d K : ℕ) (hd1 : 1 ≤ d) (hd : maxNeighborhoodDim G n l ≤ d) :
    trainableParamCount G n l (s ^ d * K ^ d) ≤
      s ^ (d + 1) * K ^ d * (d + s + 1) + 1 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have h0d : 0 ^ d = 0 := Nat.zero_pow (by omega)
    have h0d1 : 0 ^ (d + 1) = 0 := Nat.zero_pow (by omega)
    simp [h0d, h0d1]
  · refine (trainableParamCount_le_mul_add_two G n l (s ^ d * K ^ d) d hd).trans ?_
    have heq : s * (s ^ d * K ^ d) = s ^ (d + 1) * K ^ d := by rw [pow_succ', mul_assoc]
    rw [heq]
    refine Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) 1
    omega

/-- Sparse first affine layer `ℝ^{∑ i, n_i} → ℝ^{s * M}` of an S-NN, embedding each subnetwork
direction `(W.subParams j).dirs m` along `localCoordEmb G n l j` via zero-extension. -/
noncomputable def inputLayer (W : SeparableNetParams G n l M) :
    NeuralNetwork.AffineLayer (∑ i : Fin s, n i) (s * M) where
  weight := Matrix.of fun h k ↦
    Function.extend (localCoordEmb G n l (finProdFinEquiv.symm h).1)
      ((W.subParams (finProdFinEquiv.symm h).1).dirs (finProdFinEquiv.symm h).2).ofLp 0 k
  bias h := (W.subParams (finProdFinEquiv.symm h).1).biases (finProdFinEquiv.symm h).2

lemma inputLayer_def (W : SeparableNetParams G n l M) :
    W.inputLayer =
      { weight := Matrix.of fun h k ↦
          Function.extend (localCoordEmb G n l (finProdFinEquiv.symm h).1)
            ((W.subParams (finProdFinEquiv.symm h).1).dirs (finProdFinEquiv.symm h).2).ofLp 0 k
        bias := fun h ↦
          (W.subParams (finProdFinEquiv.symm h).1).biases (finProdFinEquiv.symm h).2 } := rfl

/-- Linear output affine layer `ℝ^{s * M} → ℝ¹` aggregating all `s * M` hidden neurons with bias
`W.outBias`. -/
def outputLayer (W : SeparableNetParams G n l M) : NeuralNetwork.AffineLayer (s * M) 1 where
  weight := Matrix.of fun _ h ↦
    (W.subParams (finProdFinEquiv.symm h).1).weights (finProdFinEquiv.symm h).2
  bias _ := W.outBias

lemma outputLayer_def (W : SeparableNetParams G n l M) :
    W.outputLayer =
      { weight := Matrix.of fun _ h ↦
          (W.subParams (finProdFinEquiv.symm h).1).weights (finProdFinEquiv.symm h).2
        bias := fun _ ↦ W.outBias } := rfl

/-- Compilation of `W : SeparableNetParams G n l M` into a depth-2 `NeuralNetwork.ANN` with layer
dimensions `[∑ j : Fin s, n j, s * M, 1]`. -/
noncomputable def toANN (W : SeparableNetParams G n l M) : NeuralNetwork.ANN where
  inDim := ∑ j : Fin s, n j
  outDim := 1
  chain := NeuralNetwork.ANNChain.cons W.inputLayer (NeuralNetwork.ANNChain.single W.outputLayer)

lemma toANN_def (W : SeparableNetParams G n l M) :
    W.toANN =
      ⟨∑ j : Fin s, n j, 1,
        NeuralNetwork.ANNChain.cons W.inputLayer (NeuralNetwork.ANNChain.single W.outputLayer)⟩ :=
  rfl

@[simp, grind =] theorem inDim_toANN (W : SeparableNetParams G n l M) :
    W.toANN.inDim = ∑ j : Fin s, n j := rfl

@[simp, grind =] theorem outDim_toANN (W : SeparableNetParams G n l M) :
    W.toANN.outDim = 1 := rfl

@[simp, grind =] theorem length_toANN (W : SeparableNetParams G n l M) :
    W.toANN.length = 2 := by
  simp [toANN_def]

@[simp, grind =] theorem hiddenLength_toANN (W : SeparableNetParams G n l M) :
    W.toANN.hiddenLength = 1 := by
  simp [toANN_def]

@[simp, grind =] theorem dims_toANN (W : SeparableNetParams G n l M) :
    W.toANN.dims = [∑ j : Fin s, n j, s * M, 1] := by
  simp [toANN_def]

@[simp, grind =] theorem hiddenDim_toANN (W : SeparableNetParams G n l M) :
    W.toANN.hiddenDim = [s * M] := by
  simp [toANN_def]

@[simp, grind =] theorem layerAt_toANN_zero (W : SeparableNetParams G n l M) :
    W.toANN.layerAt 0 = W.inputLayer := rfl

@[simp, grind =] theorem layerAt_toANN_one (W : SeparableNetParams G n l M) :
    W.toANN.layerAt 1 = W.outputLayer := rfl

/-- Structural input-layer weight sparsity on `W.inputLayer`: every entry at hidden neuron
`finProdFinEquiv (j, m)` and input coordinate `k ∉ localCoordFinset G n l j` vanishes. -/
theorem inputLayer_weight_eq_zero_of_notMem (W : SeparableNetParams G n l M)
    (j : Fin s) (m : Fin M) {k : Fin (∑ i : Fin s, n i)}
    (hk : k ∉ localCoordFinset G n l j) :
    W.inputLayer.weight (finProdFinEquiv (j, m)) k = 0 := by
  rw [inputLayer_def]
  simp only [Matrix.of_apply]
  have hp : finProdFinEquiv.symm (finProdFinEquiv (j, m)) = (j, m) :=
    finProdFinEquiv.symm_apply_apply (j, m)
  rw [hp]
  dsimp only
  have hnot : ¬ ∃ r, localCoordEmb G n l j r = k := by
    intro h
    have hrng : k ∈ Set.range (localCoordEmb G n l j) := h
    rw [range_localCoordEmb, Set.mem_ofPred_eq, ← mem_localCoordFinset_iff] at hrng
    exact hk hrng
  exact Function.extend_apply' _ _ _ hnot

/-- Structural input-layer weight sparsity of the compiled `NeuralNetwork.ANN`: for every `(j,
m) : Fin s × Fin M` and input coordinate
`k ∉ localCoordFinset G n l j`, `(W.toANN.layerAt 0).weight (finProdFinEquiv (j, m)) k = 0`. -/
theorem toANN_layerAt_zero_weight_eq_zero_of_notMem (W : SeparableNetParams G n l M)
    (j : Fin s) (m : Fin M) {k : Fin (∑ i : Fin s, n i)}
    (hk : k ∉ localCoordFinset G n l j) :
    (W.toANN.layerAt 0).weight (finProdFinEquiv (j, m)) k = 0 :=
  W.inputLayer_weight_eq_zero_of_notMem j m hk

/-- The active trainable parameter count of `W` never exceeds the dense 2-layer parameter count
`W.toANN.paramCount`. -/
theorem trainableParamCount_le_paramCount_toANN (W : SeparableNetParams G n l M) :
    trainableParamCount G n l M ≤ W.toANN.paramCount := by
  rw [toANN_def, NeuralNetwork.ANN.paramCount_mk, NeuralNetwork.ANNChain.paramCount_cons,
    NeuralNetwork.ANNChain.paramCount_single, trainableParamCount_def]
  have hsum : (∑ j : Fin s, (neighborhoodDim G n l j * M + M)) ≤
      s * ((∑ i : Fin s, n i) * M + M) := by
    calc
      (∑ j : Fin s, (neighborhoodDim G n l j * M + M))
        ≤ ∑ _ : Fin s, ((∑ i : Fin s, n i) * M + M) := Finset.sum_le_sum fun j _ ↦ by
            refine Nat.add_le_add_right (Nat.mul_le_mul_right M ?_) M
            rw [neighborhoodDim_def]
            exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = s * ((∑ i : Fin s, n i) * M + M) := by
          rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
  have hd : s * ((∑ i : Fin s, n i) * M + M) + s * M + 1 =
      s * M * ((∑ i : Fin s, n i) + 1) + 1 * (s * M + 1) := by ring
  omega

private lemma inputLayer_eval_finProdFinEquiv (W : SeparableNetParams G n l M) (x : AgentState n)
    (j : Fin s) (m : Fin M) :
    W.inputLayer.eval (agentStateFlatEquiv x).ofLp (finProdFinEquiv (j, m)) =
      ⟪(W.subParams j).dirs m, localStateProj G n l j x⟫_ℝ + (W.subParams j).biases m := by
  rw [NeuralNetwork.AffineLayer.eval_apply, inputLayer_def]
  simp only [Matrix.of_apply, mulVec, dotProduct]
  have hp : finProdFinEquiv.symm (finProdFinEquiv (j, m)) = (j, m) :=
    finProdFinEquiv.symm_apply_apply (j, m)
  rw [hp]
  dsimp only
  congr 1
  have hsub : Finset.univ.map (localCoordEmb G n l j) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_map, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [(localCoordEmb G n l j).injective.extend_apply, localStateProj_apply,
      RCLike.inner_apply, conj_trivial]
    exact mul_comm _ _
  · intro k _ hk
    have hnot : ¬ ∃ r, localCoordEmb G n l j r = k := by simpa using hk
    rw [Function.extend_apply' _ _ _ hnot]
    simp

/-- **Exact realization bridge between `SeparableNetParams.toANN` and `SeparableNetParams.eval`**:
evaluating `W.toANN.realizeEuclidScalar σ` on `agentStateFlatEquiv x` coincides identically with
`W.eval σ x` for every `x : AgentState n`. -/
@[grind =] theorem toANN_realizeEuclidScalar (σ : ℝ → ℝ) (W : SeparableNetParams G n l M)
    (x : AgentState n) :
    W.toANN.realizeEuclidScalar σ W.inDim_toANN W.outDim_toANN (agentStateFlatEquiv x) =
      W.eval σ x := by
  change (NeuralNetwork.ANN.mk (∑ j : Fin s, n j) 1
    (NeuralNetwork.ANNChain.cons W.inputLayer
      (NeuralNetwork.ANNChain.single W.outputLayer))).realizeEuclidScalar
      σ rfl rfl (agentStateFlatEquiv x) = W.eval σ x
  rw [NeuralNetwork.ANN.realizeEuclidScalar_apply, NeuralNetwork.ANN.realizeAt_rfl,
    NeuralNetwork.ANN.realize_mk, NeuralNetwork.ANNChain.realize_cons,
    NeuralNetwork.ANNChain.realize_single, NeuralNetwork.AffineLayer.eval_apply, outputLayer_def]
  simp only [Matrix.of_apply, mulVec, dotProduct, NeuralNetwork.multidimAct_apply]
  rw [add_comm, eval_def]
  congr 1
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ShallowNetwork.eval_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hp : finProdFinEquiv.symm (finProdFinEquiv (j, m)) = (j, m) :=
    finProdFinEquiv.symm_apply_apply (j, m)
  rw [hp]
  dsimp only
  rw [inputLayer_eval_finProdFinEquiv, ShallowNetwork.ridgeAtom_def]

end Architecture

end SeparableNetParams

/-! ### 2. Hypercube Bridges and Local Component `C¹` Norm Estimate
-/

section CubeAndC1Estimate
variable {s : ℕ} {n : Fin s → ℕ}

/-- On `ShallowNetwork.closedCube d R`, `c1NormOn` agrees identically with
`ShallowNetwork.c1CubeNorm d R`. -/
@[simp, grind =] theorem c1NormOn_closedCube_eq_c1CubeNorm (d : ℕ) (R : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    c1NormOn (ShallowNetwork.closedCube d R) f = ShallowNetwork.c1CubeNorm d R f := by
  rw [c1NormOn_def, supNormOn_def, ShallowNetwork.c1CubeNorm_def]
  simp only [Real.norm_eq_abs]

/-- Projecting any `x ∈ agentCube n R` via `localStateProj G n l j` lands in
`ShallowNetwork.closedCube (neighborhoodDim G n l j) R`. -/
theorem localStateProj_mem_closedCube (G : Digraph (Fin s)) (n : Fin s → ℕ) (l : ℕ) (j : Fin s)
    {R : ℝ} {x : AgentState n} (hx : x ∈ agentCube n R) :
    localStateProj G n l j x ∈ ShallowNetwork.closedCube (neighborhoodDim G n l j) R := by
  rw [ShallowNetwork.mem_closedCube_iff]
  exact localStateProj_mem_Icc_of_mem_agentCube G n l j hx

/-- Lifting any `z ∈ ShallowNetwork.closedCube (neighborhoodDim G n l j) R` (`0 ≤ R`) via
`localStateLift G n l j` lands in `agentCube n R`. -/
theorem localStateLift_mem_agentCube_of_mem_closedCube (G : Digraph (Fin s)) (n : Fin s → ℕ)
    (l : ℕ) (j : Fin s) {R : ℝ} (hR : 0 ≤ R)
    {z : EuclideanSpace ℝ (Fin (neighborhoodDim G n l j))}
    (hz : z ∈ ShallowNetwork.closedCube (neighborhoodDim G n l j) R) :
    localStateLift G n l j z ∈ agentCube n R :=
  localStateLift_mem_agentCube G n l j hR (ShallowNetwork.mem_closedCube_iff.mp hz)

/-- Zeroing subsystem `j` after `localStateLift G n l j` also stays in `agentCube n R` (`0 ≤ R`). -/
theorem blockZero_localStateLift_mem_agentCube_of_mem_closedCube (G : Digraph (Fin s))
    (n : Fin s → ℕ) (l : ℕ) (j : Fin s) {R : ℝ} (hR : 0 ≤ R)
    {z : EuclideanSpace ℝ (Fin (neighborhoodDim G n l j))}
    (hz : z ∈ ShallowNetwork.closedCube (neighborhoodDim G n l j) R) :
    blockZero j (localStateLift G n l j z) ∈ agentCube n R :=
  isBlockZeroClosed_agentCube R j _ (localStateLift_mem_agentCube_of_mem_closedCube G n l j hR hz)

/-- Whenever `neighborhoodDim G n l j = 0`, `sepComponent G V l j` vanishes identically. -/
theorem sepComponent_eq_zero_of_neighborhoodDim_eq_zero (G : Digraph (Fin s))
    (V : AgentState n → ℝ) (l : ℕ) (j : Fin s) (hd : neighborhoodDim G n l j = 0)
    (z : EuclideanSpace ℝ (Fin (neighborhoodDim G n l j))) :
    sepComponent G V l j z = 0 := by
  have hz : z = 0 := by
    ext r
    exact Fin.elim0 (hd ▸ r)
  rw [hz, sepComponent_zero]

/-- If `V` is `C^m` on `agentCube n R` (`0 ≤ R`), then every local component `sepComponent G V l j`
is `C^m` on `ShallowNetwork.closedCube (neighborhoodDim G n l j) R`. -/
theorem contDiffOn_sepComponent {m : WithTop ℕ∞} (G : Digraph (Fin s)) {V : AgentState n → ℝ}
    (l : ℕ) (j : Fin s) {R : ℝ} (hR : 0 ≤ R) (hV : ContDiffOn ℝ m V (agentCube n R)) :
    ContDiffOn ℝ m (sepComponent G V l j)
      (ShallowNetwork.closedCube (neighborhoodDim G n l j) R) := by
  let L₁ : EuclideanSpace ℝ (Fin (neighborhoodDim G n l j)) →L[ℝ] AgentState n :=
    (localStateLift G n l j).toContinuousLinearMap
  let L₂ : EuclideanSpace ℝ (Fin (neighborhoodDim G n l j)) →L[ℝ] AgentState n :=
    (blockZero j).comp L₁
  have hmaps₁ : Set.MapsTo L₁ (ShallowNetwork.closedCube (neighborhoodDim G n l j) R)
      (agentCube n R) :=
    fun _ hz ↦ localStateLift_mem_agentCube_of_mem_closedCube G n l j hR hz
  have hmaps₂ : Set.MapsTo L₂ (ShallowNetwork.closedCube (neighborhoodDim G n l j) R)
      (agentCube n R) :=
    fun _ hz ↦ blockZero_localStateLift_mem_agentCube_of_mem_closedCube G n l j hR hz
  have heq : sepComponent G V l j = fun z ↦ V (L₁ z) - V (L₂ z) :=
    funext (sepComponent_def G V l j)
  rw [heq]
  exact (hV.comp L₁.contDiff.contDiffOn hmaps₁).sub (hV.comp L₂.contDiff.contDiffOn hmaps₂)

/-- **Local component `C¹` norm estimate** (`Connection_NN.tex`, line 29): for `0 < R` and
`ContDiffOn ℝ 1 V (agentCube n R)`, every local separable component `sepComponent G V l j` has
`C¹`-cube norm at most `2 * c1NormOn (agentCube n R) V`. -/
theorem c1CubeNorm_sepComponent_le (G : Digraph (Fin s)) {V : AgentState n → ℝ} (l : ℕ)
    (j : Fin s) {R : ℝ} (hR : 0 < R) (hV : ContDiffOn ℝ 1 V (agentCube n R)) :
    ShallowNetwork.c1CubeNorm (neighborhoodDim G n l j) R (sepComponent G V l j) ≤
      2 * c1NormOn (agentCube n R) V := by
  set Ω := agentCube n R
  set Q := ShallowNetwork.closedCube (neighborhoodDim G n l j) R
  obtain ⟨hb₀, hb₁, -, -⟩ :=
    contDiffOn_c1NormOn_bounds (isCompact_agentCube R) (uniqueDiffOn_agentCube hR) hV
  let L₁ : EuclideanSpace ℝ (Fin (neighborhoodDim G n l j)) →L[ℝ] AgentState n :=
    (localStateLift G n l j).toContinuousLinearMap
  let L₂ : EuclideanSpace ℝ (Fin (neighborhoodDim G n l j)) →L[ℝ] AgentState n :=
    (blockZero j).comp L₁
  have hL₁_norm : ‖L₁‖ ≤ 1 :=
    L₁.opNorm_le_bound zero_le_one fun v ↦ by simp [L₁]
  have hL₂_norm : ‖L₂‖ ≤ 1 :=
    L₂.opNorm_le_bound zero_le_one fun v ↦ by
      simpa [L₂, L₁] using (norm_blockZero_apply_le j (localStateLift G n l j v)).trans_eq
        ((localStateLift G n l j).norm_map v)
  have hmaps₁ : Set.MapsTo L₁ Q Ω :=
    fun _ hz ↦ localStateLift_mem_agentCube_of_mem_closedCube G n l j hR.le hz
  have hmaps₂ : Set.MapsTo L₂ Q Ω :=
    fun _ hz ↦ blockZero_localStateLift_mem_agentCube_of_mem_closedCube G n l j hR.le hz
  have hdV : DifferentiableOn ℝ V Ω := hV.differentiableOn one_ne_zero
  have hUQ : UniqueDiffOn ℝ Q := ShallowNetwork.uniqueDiffOn_closedCube _ hR
  have hval : ∀ z ∈ Q, |sepComponent G V l j z| ≤ 2 * supNormOn Ω V := fun z hz ↦ by
    rw [sepComponent_def]
    calc
      |V (L₁ z) - V (L₂ z)| ≤ |V (L₁ z)| + |V (L₂ z)| := abs_sub _ _
      _ ≤ supNormOn Ω V + supNormOn Ω V := add_le_add
          (by simpa only [Real.norm_eq_abs] using norm_le_supNormOn hb₀ (hmaps₁ hz))
          (by simpa only [Real.norm_eq_abs] using norm_le_supNormOn hb₀ (hmaps₂ hz))
      _ = 2 * supNormOn Ω V := by ring
  have hder : ∀ z ∈ Q,
      ‖fderivWithin ℝ (sepComponent G V l j) Q z‖ ≤ 2 * supNormOn Ω (fderivWithin ℝ V Ω) := by
    intro z hz
    have hfd₁ : HasFDerivWithinAt (fun w ↦ V (L₁ w))
        ((fderivWithin ℝ V Ω (L₁ z)).comp L₁) Q z :=
      (hdV (L₁ z) (hmaps₁ hz)).hasFDerivWithinAt.comp z L₁.hasFDerivAt.hasFDerivWithinAt hmaps₁
    have hfd₂ : HasFDerivWithinAt (fun w ↦ V (L₂ w))
        ((fderivWithin ℝ V Ω (L₂ z)).comp L₂) Q z :=
      (hdV (L₂ z) (hmaps₂ hz)).hasFDerivWithinAt.comp z L₂.hasFDerivAt.hasFDerivWithinAt hmaps₂
    have heq : sepComponent G V l j = fun w ↦ V (L₁ w) - V (L₂ w) :=
      funext (sepComponent_def G V l j)
    have hfd_sub : HasFDerivWithinAt (fun w ↦ V (L₁ w) - V (L₂ w))
        ((fderivWithin ℝ V Ω (L₁ z)).comp L₁ - (fderivWithin ℝ V Ω (L₂ z)).comp L₂) Q z :=
      hfd₁.sub hfd₂
    rw [heq, hfd_sub.fderivWithin (hUQ z hz)]
    have hM₁ : ‖fderivWithin ℝ V Ω (L₁ z)‖ ≤ supNormOn Ω (fderivWithin ℝ V Ω) :=
      norm_le_supNormOn hb₁ (hmaps₁ hz)
    have hM₂ : ‖fderivWithin ℝ V Ω (L₂ z)‖ ≤ supNormOn Ω (fderivWithin ℝ V Ω) :=
      norm_le_supNormOn hb₁ (hmaps₂ hz)
    calc
      ‖(fderivWithin ℝ V Ω (L₁ z)).comp L₁ - (fderivWithin ℝ V Ω (L₂ z)).comp L₂‖
        ≤ ‖(fderivWithin ℝ V Ω (L₁ z)).comp L₁‖ + ‖(fderivWithin ℝ V Ω (L₂ z)).comp L₂‖ :=
          norm_sub_le _ _
      _ ≤ ‖fderivWithin ℝ V Ω (L₁ z)‖ * ‖L₁‖ + ‖fderivWithin ℝ V Ω (L₂ z)‖ * ‖L₂‖ :=
          add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
            (ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ supNormOn Ω (fderivWithin ℝ V Ω) * 1 + supNormOn Ω (fderivWithin ℝ V Ω) * 1 :=
          add_le_add
            (mul_le_mul hM₁ hL₁_norm (norm_nonneg _) (supNormOn_nonneg _ _))
            (mul_le_mul hM₂ hL₂_norm (norm_nonneg _) (supNormOn_nonneg _ _))
      _ = 2 * supNormOn Ω (fderivWithin ℝ V Ω) := by ring
  refine (ShallowNetwork.c1CubeNorm_le_of_bounds hR.le hval hder).trans_eq ?_
  rw [c1NormOn_eq_add_supNormOn_fderivWithin]
  ring

/-- Local component `C¹` bound in terms of an explicit upper bound `C_V` on
`c1NormOn (agentCube n R) V`. -/
theorem c1CubeNorm_sepComponent_le_two_mul (G : Digraph (Fin s)) {V : AgentState n → ℝ} (l : ℕ)
    (j : Fin s) {R C_V : ℝ} (hR : 0 < R) (hV : ContDiffOn ℝ 1 V (agentCube n R))
    (hCV : c1NormOn (agentCube n R) V ≤ C_V) :
    ShallowNetwork.c1CubeNorm (neighborhoodDim G n l j) R (sepComponent G V l j) ≤ 2 * C_V :=
  (c1CubeNorm_sepComponent_le G l j hR hV).trans (by linarith)

end CubeAndC1Estimate

/-! ### 3. Main Theorem `\label{thm:separableNN}` and Polynomial-Decay Counterpart -/

section MainTheorem

/-- Dimension-dependent Mhaskar shallow network approximation constant (`1` at `k = 0`). -/
noncomputable def mhaskarDimConst (k : ℕ) : ℝ :=
  if hk : 1 ≤ k then
    Classical.choose (ShallowNetwork.exists_mu_params_sup_sub_le_of_c1CubeNorm_le (d := k) hk)
  else 1

lemma mhaskarDimConst_def (k : ℕ) :
    mhaskarDimConst k =
      if hk : 1 ≤ k then
        Classical.choose (ShallowNetwork.exists_mu_params_sup_sub_le_of_c1CubeNorm_le (d := k) hk)
      else 1 := rfl

@[simp, grind =] theorem mhaskarDimConst_zero : mhaskarDimConst 0 = 1 := by
  simp [mhaskarDimConst_def]

/-- `mhaskarDimConst k` is strictly positive for every `k : ℕ`. -/
theorem mhaskarDimConst_pos (k : ℕ) : 0 < mhaskarDimConst k := by
  rw [mhaskarDimConst_def]
  split_ifs with hk
  · exact (Classical.choose_spec
      (ShallowNetwork.exists_mu_params_sup_sub_le_of_c1CubeNorm_le (d := k) hk)).1
  · exact zero_lt_one

private lemma mhaskarDimConst_spec {k : ℕ} (hk : 1 ≤ k) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hnp : ¬ ∃ p : Polynomial ℝ, ∀ t : ℝ, σ t = p.eval t) {R : ℝ} (hR : 0 < R)
    {M : ℕ} (hM : 1 ≤ M) {f : EuclideanSpace ℝ (Fin k) → ℝ}
    (hf : ContDiffOn ℝ 1 f (ShallowNetwork.closedCube k R)) {C_f : ℝ} (hCf : 0 < C_f)
    (hle : ShallowNetwork.c1CubeNorm k R f ≤ C_f) :
    ∃ θ : ShallowNetwork.Params k M, ∀ x ∈ ShallowNetwork.closedCube k R,
      |ShallowNetwork.eval σ θ x - f x| ≤
        mhaskarDimConst k * max 1 R * (M : ℝ) ^ (-(1 : ℝ) / (k : ℝ)) * C_f := by
  have hspec := (Classical.choose_spec
    (ShallowNetwork.exists_mu_params_sup_sub_le_of_c1CubeNorm_le (d := k) hk)).2
    hσ hnp hR hM hf hCf hle
  simpa [mhaskarDimConst_def, hk] using hspec

/-- Uniform dimension-monotone Mhaskar constant bounding `ShallowNetwork` approximation error
across all subsystem dimensions `0 ≤ k ≤ d`, strictly positive (`≥ 1`) for every `d : ℕ`. -/
noncomputable def mhaskarUniformConst (d : ℕ) : ℝ :=
  (Finset.Icc 0 d).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le d)) mhaskarDimConst

lemma mhaskarUniformConst_def (d : ℕ) :
    mhaskarUniformConst d =
      (Finset.Icc 0 d).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le d)) mhaskarDimConst := rfl

/-- `mhaskarUniformConst d` is always at least `1` (hence strictly positive). -/
theorem one_le_mhaskarUniformConst (d : ℕ) : 1 ≤ mhaskarUniformConst d := by
  rw [mhaskarUniformConst_def, ← mhaskarDimConst_zero]
  exact Finset.le_sup' mhaskarDimConst (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le d⟩)

/-- `mhaskarUniformConst d` is strictly positive for every `d : ℕ`. -/
theorem mhaskarUniformConst_pos (d : ℕ) : 0 < mhaskarUniformConst d :=
  zero_lt_one.trans_le (one_le_mhaskarUniformConst d)

/-- `mhaskarUniformConst` is monotone in the neighborhood dimension bound `d`. -/
theorem mhaskarUniformConst_mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    mhaskarUniformConst d₁ ≤ mhaskarUniformConst d₂ := by
  rw [mhaskarUniformConst_def, mhaskarUniformConst_def]
  exact Finset.sup'_le _ _ fun k hk ↦
    Finset.le_sup' mhaskarDimConst (Finset.Icc_subset_Icc_right hd hk)

private lemma mhaskarDimConst_le_mhaskarUniformConst {k d : ℕ} (hkd : k ≤ d) :
    mhaskarDimConst k ≤ mhaskarUniformConst d := by
  rw [mhaskarUniformConst_def]
  exact Finset.le_sup' mhaskarDimConst (Finset.mem_Icc.mpr ⟨Nat.zero_le k, hkd⟩)

/-- Constructive subnetwork width factor `K = max 1 ⌈C_comp * μ_d * max 1 R / ε⌉` depending only on
`(d, R, C_comp, ε)`. -/
noncomputable def snnWidthConst (d : ℕ) (R C_comp ε : ℝ) : ℕ :=
  max 1 (Nat.ceil (C_comp * mhaskarUniformConst d * max 1 R / ε))

lemma snnWidthConst_def (d : ℕ) (R C_comp ε : ℝ) :
    snnWidthConst d R C_comp ε =
      max 1 (Nat.ceil (C_comp * mhaskarUniformConst d * max 1 R / ε)) := rfl

/-- `snnWidthConst d R C_comp ε` is always at least `1`. -/
theorem one_le_snnWidthConst (d : ℕ) (R C_comp ε : ℝ) : 1 ≤ snnWidthConst d R C_comp ε :=
  le_max_left _ _

/-- `snnWidthConst` bounds `C_comp * mhaskarUniformConst d * max 1 R / ε` from above. -/
theorem le_snnWidthConst (d : ℕ) (R C_comp ε : ℝ) :
    C_comp * mhaskarUniformConst d * max 1 R / ε ≤ (snnWidthConst d R C_comp ε : ℝ) := by
  rw [snnWidthConst_def]
  exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)

/-- Constructive graph-neighborhood radius `l = ⌈ln(ε / C̃) / ln(δ) - 1⌉` (`Connection_NN.tex`
line 21) ensuring `C̃ * δ ^ (l + 1) ≤ ε` for every `ε > 0`, `C̃ > 0`, and `δ ∈ (0, 1)`. -/
noncomputable def expDecayRadius (C_tilde δ ε : ℝ) : ℕ :=
  Nat.ceil (Real.log (ε / C_tilde) / Real.log δ - 1)

lemma expDecayRadius_def (C_tilde δ ε : ℝ) :
    expDecayRadius C_tilde δ ε = Nat.ceil (Real.log (ε / C_tilde) / Real.log δ - 1) := rfl

/-- Truncation error guarantee `C̃ * δ ^ (expDecayRadius C̃ δ ε + 1) ≤ ε` for all `ε > 0`,
`C̃ > 0`, and `δ ∈ (0, 1)` (including the regime `ε ≥ C̃` where `expDecayRadius = 0`). -/
theorem mul_pow_expDecayRadius_succ_le {C_tilde δ ε : ℝ} (hCt : 0 < C_tilde)
    (hδ : δ ∈ Set.Ioo 0 1) (hε : 0 < ε) :
    C_tilde * δ ^ (expDecayRadius C_tilde δ ε + 1) ≤ ε := by
  have hlogδ : Real.log δ < 0 := Real.log_neg hδ.1 hδ.2
  have hceil : Real.log (ε / C_tilde) / Real.log δ - 1 ≤
      (expDecayRadius C_tilde δ ε : ℝ) := by
    rw [expDecayRadius_def]
    exact Nat.le_ceil _
  have hdiv : Real.log (ε / C_tilde) / Real.log δ ≤ ((expDecayRadius C_tilde δ ε + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hmul : ((expDecayRadius C_tilde δ ε + 1 : ℕ) : ℝ) * Real.log δ ≤ Real.log (ε / C_tilde) := by
    calc
      ((expDecayRadius C_tilde δ ε + 1 : ℕ) : ℝ) * Real.log δ
        ≤ (Real.log (ε / C_tilde) / Real.log δ) * Real.log δ :=
            mul_le_mul_of_nonpos_right hdiv hlogδ.le
      _ = Real.log (ε / C_tilde) := div_mul_cancel₀ _ hlogδ.ne
  have hexp : δ ^ (expDecayRadius C_tilde δ ε + 1) ≤ ε / C_tilde := by
    have hrpow : δ ^ (expDecayRadius C_tilde δ ε + 1) =
        Real.exp (((expDecayRadius C_tilde δ ε + 1 : ℕ) : ℝ) * Real.log δ) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hδ.1, mul_comm]
    rw [hrpow, ← Real.exp_log (div_pos hε hCt)]
    exact Real.exp_le_exp.mpr hmul
  calc
    C_tilde * δ ^ (expDecayRadius C_tilde δ ε + 1) ≤ C_tilde * (ε / C_tilde) :=
        mul_le_mul_of_nonneg_left hexp hCt.le
    _ = ε := mul_div_cancel₀ _ hCt.ne'

/-- Existence of a finite truncation radius `l : ℕ` where the polynomial-decay tail bound drops
below `ε > 0`. -/
theorem exists_polyDecayRadius_prop {C α C_r β ε : ℝ} (hβ : β < α - 1) (hε : 0 < ε) :
    ∃ l : ℕ, polyDecayConst C α C_r β *
        ∑' m : ℕ, ((m + (l + 2) : ℕ) : ℝ) ^ (-α + β) ≤ ε := by
  let f : ℕ → ℝ := fun m ↦ ((m + 2 : ℕ) : ℝ) ^ (-α + β)
  have hf : Summable f := summable_polyDecay_tail hβ 0
  have hpart : Tendsto (fun l : ℕ ↦ ∑ i ∈ Finset.range l, f i) atTop (𝓝 (∑' i, f i)) :=
    hf.hasSum.tendsto_sum_nat
  have hsub : Tendsto (fun l : ℕ ↦ (∑' i, f i) - ∑ i ∈ Finset.range l, f i) atTop (𝓝 0) := by
    have h := tendsto_const_nhds (x := ∑' i, f i) |>.sub hpart
    simpa only [sub_self] using h
  have htail_eq : ∀ l : ℕ, (∑' m : ℕ, ((m + (l + 2) : ℕ) : ℝ) ^ (-α + β)) =
      (∑' i, f i) - ∑ i ∈ Finset.range l, f i := fun l ↦ by
    have hsplit := hf.sum_add_tsum_nat_add l
    have hshift : (∑' i : ℕ, f (i + l)) = ∑' m : ℕ, ((m + (l + 2) : ℕ) : ℝ) ^ (-α + β) := by
      refine tsum_congr fun m ↦ ?_
      dsimp only [f]
      rw [show m + l + 2 = m + (l + 2) by omega]
    rw [← hshift]
    linarith
  have htend : Tendsto (fun l : ℕ ↦
      polyDecayConst C α C_r β * ∑' m : ℕ, ((m + (l + 2) : ℕ) : ℝ) ^ (-α + β)) atTop (𝓝 0) := by
    have heq : (fun l : ℕ ↦ polyDecayConst C α C_r β *
        ∑' m : ℕ, ((m + (l + 2) : ℕ) : ℝ) ^ (-α + β)) =
        fun l ↦ polyDecayConst C α C_r β * ((∑' i, f i) - ∑ i ∈ Finset.range l, f i) :=
      funext fun l ↦ by rw [htail_eq l]
    rw [heq]
    simpa only [mul_zero] using hsub.const_mul (polyDecayConst C α C_r β)
  obtain ⟨l, hl⟩ := (htend.eventually (Iio_mem_nhds hε)).exists
  exact ⟨l, hl.le⟩

/-- Constructive graph-neighborhood radius ensuring the polynomial-decay truncation error
`polyDecayConst C α C_r β * ∑' m, (m + l + 2) ^ (-α + β) ≤ ε` whenever `β < α - 1` and `0 < ε`. -/
noncomputable def polyDecayRadius (C α C_r β ε : ℝ) : ℕ :=
  by
    classical
    exact if h : β < α - 1 ∧ 0 < ε then
      Nat.find (exists_polyDecayRadius_prop (C := C) (C_r := C_r) h.1 h.2)
    else 0

lemma polyDecayRadius_def (C α C_r β ε : ℝ) :
    polyDecayRadius C α C_r β ε =
      by
        classical
        exact if h : β < α - 1 ∧ 0 < ε then
          Nat.find (exists_polyDecayRadius_prop (C := C) (C_r := C_r) h.1 h.2)
        else 0 := rfl

/-- Polynomial truncation error guarantee at radius `polyDecayRadius C α C_r β ε`. -/
theorem polyDecayConst_mul_tsum_polyDecayRadius_le (C α C_r β ε : ℝ) (hβ : β < α - 1)
    (hε : 0 < ε) :
    polyDecayConst C α C_r β *
        ∑' m : ℕ, ((m + (polyDecayRadius C α C_r β ε + 2) : ℕ) : ℝ) ^ (-α + β) ≤ ε := by
  classical
  have h : β < α - 1 ∧ 0 < ε := ⟨hβ, hε⟩
  rw [polyDecayRadius_def]
  split_ifs
  exact Nat.find_spec (exists_polyDecayRadius_prop hβ hε)

/-- **Uniform S-NN approximation of `outBias + sepApprox G V l` from local component `C¹`
bounds**: given `1 ≤ d`, `maxNeighborhoodDim G n l ≤ d`, and a bound `C_comp > 0` on
`ShallowNetwork.c1CubeNorm (neighborhoodDim G n l j) R (sepComponent G V l j)` for all `j : Fin s`,
an S-NN of sublayer width `M = s ^ d * (snnWidthConst d R C_comp ε) ^ d` achieves uniform error
`≤ ε` on `agentCube n R` with polynomial neuron and active parameter counts. -/
theorem exists_separableNetParams_approx_sepApprox {s : ℕ} {n : Fin s → ℕ}
    {G : Digraph (Fin s)} {l d : ℕ} (hd1 : 1 ≤ d) (hd : maxNeighborhoodDim G n l ≤ d)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hnp : ¬ ∃ p : Polynomial ℝ, ∀ t : ℝ, σ t = p.eval t)
    {R C_comp ε : ℝ} (hR : 0 < R) (hCcomp : 0 < C_comp) (hε : 0 < ε)
    {V : AgentState n → ℝ} (hV : ContDiffOn ℝ 1 V (agentCube n R))
    (hcomp : ∀ j : Fin s,
      ShallowNetwork.c1CubeNorm (neighborhoodDim G n l j) R (sepComponent G V l j) ≤ C_comp)
    (outBias : ℝ) :
    ∃ W : SeparableNetParams G n l (s ^ d * (snnWidthConst d R C_comp ε) ^ d),
      W.outBias = outBias ∧
      (∀ x ∈ agentCube n R, |W.eval σ x - (outBias + sepApprox G V l x)| ≤ ε) ∧
      SeparableNetParams.neuronCount n (s ^ d * (snnWidthConst d R C_comp ε) ^ d) ≤
        s ^ (d + 1) * (snnWidthConst d R C_comp ε) ^ d + (∑ j : Fin s, n j) + 1 ∧
      SeparableNetParams.trainableParamCount G n l (s ^ d * (snnWidthConst d R C_comp ε) ^ d) ≤
        s ^ (d + 1) * (snnWidthConst d R C_comp ε) ^ d * (d + s + 1) + 1 := by
  let K : ℕ := snnWidthConst d R C_comp ε
  let M : ℕ := s ^ d * K ^ d
  have hK1 : 1 ≤ K := one_le_snnWidthConst d R C_comp ε
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hK_bound : C_comp * mhaskarUniformConst d * max 1 R / ε ≤ (K : ℝ) :=
    le_snnWidthConst d R C_comp ε
  have hcnt1 : SeparableNetParams.neuronCount n M ≤
      s ^ (d + 1) * K ^ d + (∑ j : Fin s, n j) + 1 := by
    rw [SeparableNetParams.neuronCount_width_pow]
  have hcnt2 : SeparableNetParams.trainableParamCount G n l M ≤
      s ^ (d + 1) * K ^ d * (d + s + 1) + 1 :=
    SeparableNetParams.trainableParamCount_width_pow_le G n l d K hd1 hd
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · let W0 : SeparableNetParams G n l M :=
      ⟨fun j ↦ Fin.elim0 j, outBias⟩
    refine ⟨W0, rfl, fun x _ ↦ ?_, hcnt1, hcnt2⟩
    have hval : W0.eval σ x - (outBias + sepApprox G V l x) = 0 := by
      rw [SeparableNetParams.eval_def, sepApprox_def]
      simp [W0]
    rw [hval, abs_zero]
    exact hε.le
  · have hM1 : 1 ≤ M := Nat.mul_pos (pow_pos hs d) (pow_pos hK1 d)
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
    have hsub_ex : ∀ j : Fin s, ∃ θ : ShallowNetwork.Params (neighborhoodDim G n l j) M,
        ∀ x ∈ agentCube n R,
          |ShallowNetwork.eval σ θ (localStateProj G n l j x) -
              sepComponent G V l j (localStateProj G n l j x)| ≤ ε / (s : ℝ) := by
      intro j
      by_cases hdj : neighborhoodDim G n l j = 0
      · refine ⟨ShallowNetwork.Params.zero (neighborhoodDim G n l j) M, fun x _ ↦ ?_⟩
        rw [ShallowNetwork.eval_zero, sepComponent_eq_zero_of_neighborhoodDim_eq_zero G V l j hdj,
          sub_self, abs_zero]
        exact div_nonneg hε.le hs_pos.le
      · have hdj1 : 1 ≤ neighborhoodDim G n l j := Nat.one_le_iff_ne_zero.mpr hdj
        have hdj_le : neighborhoodDim G n l j ≤ d :=
          (neighborhoodDim_le_maxNeighborhoodDim G n l j).trans hd
        have hV_j : ContDiffOn ℝ 1 (sepComponent G V l j)
            (ShallowNetwork.closedCube (neighborhoodDim G n l j) R) :=
          contDiffOn_sepComponent G l j hR.le hV
        obtain ⟨θ, hθ⟩ := mhaskarDimConst_spec hdj1 hσ hnp hR hM1 hV_j hCcomp (hcomp j)
        refine ⟨θ, fun x hx ↦ ?_⟩
        have hpx : localStateProj G n l j x ∈
            ShallowNetwork.closedCube (neighborhoodDim G n l j) R :=
          localStateProj_mem_closedCube G n l j hx
        refine (hθ (localStateProj G n l j x) hpx).trans ?_
        have hμ : mhaskarDimConst (neighborhoodDim G n l j) ≤ mhaskarUniformConst d :=
          mhaskarDimConst_le_mhaskarUniformConst hdj_le
        have hd_real : (0 : ℝ) < (neighborhoodDim G n l j : ℝ) := by exact_mod_cast hdj1
        have hdd_real : (neighborhoodDim G n l j : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdj_le
        have hexp_le : -(1 : ℝ) / (neighborhoodDim G n l j : ℝ) ≤ -(1 : ℝ) / (d : ℝ) := by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact one_div_le_one_div_of_le hd_real hdd_real
        have hM_real : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
        have hrpow_le : (M : ℝ) ^ (-(1 : ℝ) / (neighborhoodDim G n l j : ℝ)) ≤
            (M : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hM_real hexp_le
        have hrpow_eq : (M : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) = ((s : ℝ) * (K : ℝ))⁻¹ := by
          have hM_eq : (M : ℝ) = ((s : ℝ) * (K : ℝ)) ^ d := by
            dsimp only [M]
            push_cast
            rw [mul_pow]
          have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
          rw [hM_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            show (d : ℝ) * (-(1 : ℝ) / (d : ℝ)) = -1 by field_simp [hd_ne], Real.rpow_neg_one]
        have hnum : C_comp * mhaskarUniformConst d * max 1 R ≤ ε * (K : ℝ) := by
          rw [mul_comm ε (K : ℝ)]
          exact (div_le_iff₀ hε).mp hK_bound
        have hK_div : C_comp * mhaskarUniformConst d * max 1 R / (K : ℝ) ≤ ε :=
          (div_le_iff₀ hK_pos).mpr hnum
        have hRmax : 0 ≤ max 1 R := zero_le_one.trans (le_max_left 1 R)
        have hM_nonneg : 0 ≤ (M : ℝ) := zero_le_one.trans hM_real
        have hμ_nonneg : 0 ≤ mhaskarDimConst (neighborhoodDim G n l j) :=
          (mhaskarDimConst_pos _).le
        have hrpow_nonneg : 0 ≤ (M : ℝ) ^ (-(1 : ℝ) / (neighborhoodDim G n l j : ℝ)) :=
          Real.rpow_nonneg hM_nonneg _
        calc
          mhaskarDimConst (neighborhoodDim G n l j) * max 1 R *
              (M : ℝ) ^ (-(1 : ℝ) / (neighborhoodDim G n l j : ℝ)) * C_comp
            ≤ mhaskarUniformConst d * max 1 R * ((s : ℝ) * (K : ℝ))⁻¹ * C_comp := by
                rw [← hrpow_eq]
                refine mul_le_mul_of_nonneg_right ?_ hCcomp.le
                exact mul_le_mul (mul_le_mul_of_nonneg_right hμ hRmax) hrpow_le hrpow_nonneg
                  (mul_nonneg (mhaskarUniformConst_pos d).le hRmax)
          _ = (C_comp * mhaskarUniformConst d * max 1 R / (K : ℝ)) / (s : ℝ) := by
                rw [mul_inv, div_eq_mul_inv, div_eq_mul_inv]
                ring
          _ ≤ ε / (s : ℝ) := div_le_div_of_nonneg_right hK_div hs_pos.le
    choose subP hsubP using hsub_ex
    let W : SeparableNetParams G n l M := ⟨subP, outBias⟩
    refine ⟨W, rfl, fun x hx ↦ ?_, hcnt1, hcnt2⟩
    have hdiff : W.eval σ x - (outBias + sepApprox G V l x) =
        ∑ j : Fin s, (ShallowNetwork.eval σ (subP j) (localStateProj G n l j x) -
          sepComponent G V l j (localStateProj G n l j x)) := by
      rw [SeparableNetParams.eval_def, sepApprox_def]
      dsimp only [W]
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    rw [hdiff]
    calc
      |∑ j : Fin s, (ShallowNetwork.eval σ (subP j) (localStateProj G n l j x) -
          sepComponent G V l j (localStateProj G n l j x))|
        ≤ ∑ j : Fin s, |ShallowNetwork.eval σ (subP j) (localStateProj G n l j x) -
            sepComponent G V l j (localStateProj G n l j x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin s, (ε / (s : ℝ)) := Finset.sum_le_sum fun j _ ↦ hsubP j x hx
      _ = (s : ℝ) * (ε / (s : ℝ)) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ = ε := mul_div_cancel₀ _ hs_pos.ne'

private lemma abs_sub_add_le_of_sepApprox {s : ℕ} {n : Fin s → ℕ} {G : Digraph (Fin s)}
    {l M : ℕ} {σ : ℝ → ℝ} {W : SeparableNetParams G n l M} {V : AgentState n → ℝ}
    {x : AgentState n} {ε : ℝ}
    (hW_approx : |W.eval σ x - (V 0 + sepApprox G V l x)| ≤ ε)
    (htrunc : |V x - sepApprox G V l x - V 0| ≤ ε * ‖x‖ ^ 2) :
    |W.eval σ x - V x| ≤ ε * (1 + ‖x‖ ^ 2) := by
  have herr : |W.eval σ x - V x| ≤
      |W.eval σ x - (V 0 + sepApprox G V l x)| + |V x - sepApprox G V l x - V 0| := by
    have heq : W.eval σ x - V x =
        (W.eval σ x - (V 0 + sepApprox G V l x)) - (V x - sepApprox G V l x - V 0) := by ring
    rw [heq]
    exact abs_sub _ _
  calc
    |W.eval σ x - V x|
      ≤ |W.eval σ x - (V 0 + sepApprox G V l x)| + |V x - sepApprox G V l x - V 0| := herr
    _ ≤ ε + ε * ‖x‖ ^ 2 := add_le_add hW_approx htrunc
    _ = ε * (1 + ‖x‖ ^ 2) := by ring

/-- **S-NN approximation from an arbitrary exponential truncation bound**: given any `C̃ > 0` and
`δ ∈ (0, 1)` bounding `|V x - sepApprox G V l x - V 0| ≤ C̃ * δ ^ (l + 1) * ‖x‖ ^ 2` on
`agentCube n R`, an S-NN of radius `l = expDecayRadius C̃ δ ε` and width `M = s ^ d * K ^ d`
(`d = max 1 (maxNeighborhoodDim G n l)`, `K = snnWidthConst d R (2 * C_V) ε`) achieves
`|W.eval σ x - V x| ≤ ε * (1 + ‖x‖ ^ 2)` on `agentCube n R` with polynomial neuron and parameter
bounds. -/
theorem exists_separableNetParams_of_expDecay_bound {s : ℕ} {n : Fin s → ℕ}
    {G : Digraph (Fin s)} {R C_V C_tilde δ ε : ℝ} (hR : 0 < R) (hCV : 0 < C_V)
    (hCt : 0 < C_tilde) (hδ : δ ∈ Set.Ioo 0 1) (hε : 0 < ε) {V : AgentState n → ℝ}
    (hV_c1 : ContDiffOn ℝ 1 V (agentCube n R)) (hV_norm : c1NormOn (agentCube n R) V ≤ C_V)
    (hV_decay : ∀ l : ℕ, ∀ x ∈ agentCube n R,
      |V x - sepApprox G V l x - V 0| ≤ C_tilde * δ ^ (l + 1) * ‖x‖ ^ 2)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hnp : ¬ ∃ p : Polynomial ℝ, ∀ t : ℝ, σ t = p.eval t) :
    ∃ (l d M K : ℕ) (W : SeparableNetParams G n l M),
      l = expDecayRadius C_tilde δ ε ∧
      0 < d ∧ d = max 1 (maxNeighborhoodDim G n l) ∧
      0 < K ∧ M = s ^ d * K ^ d ∧
      (∀ x ∈ agentCube n R, |W.eval σ x - V x| ≤ ε * (1 + ‖x‖ ^ 2)) ∧
      SeparableNetParams.neuronCount n M ≤ s ^ (d + 1) * K ^ d + (∑ j : Fin s, n j) + 1 ∧
      SeparableNetParams.trainableParamCount G n l M ≤
        s ^ (d + 1) * K ^ d * (d + s + 1) + 1 := by
  let l : ℕ := expDecayRadius C_tilde δ ε
  let d : ℕ := max 1 (maxNeighborhoodDim G n l)
  let K : ℕ := snnWidthConst d R (2 * C_V) ε
  let M : ℕ := s ^ d * K ^ d
  have hd1 : 1 ≤ d := le_max_left 1 _
  have hd_le : maxNeighborhoodDim G n l ≤ d := le_max_right 1 _
  have hK1 : 1 ≤ K := one_le_snnWidthConst d R (2 * C_V) ε
  have hcomp : ∀ j : Fin s,
      ShallowNetwork.c1CubeNorm (neighborhoodDim G n l j) R (sepComponent G V l j) ≤ 2 * C_V :=
    fun j ↦ c1CubeNorm_sepComponent_le_two_mul G l j hR hV_c1 hV_norm
  obtain ⟨W, -, hW_approx, hcnt1, hcnt2⟩ :=
    exists_separableNetParams_approx_sepApprox hd1 hd_le hσ hnp hR (by positivity) hε hV_c1
      hcomp (V 0)
  refine ⟨l, d, M, K, W, rfl, hd1, rfl, hK1, rfl, fun x hx ↦ ?_, hcnt1, hcnt2⟩
  have htrunc : |V x - sepApprox G V l x - V 0| ≤ ε * ‖x‖ ^ 2 := by
    refine (hV_decay l x hx).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_pow_expDecayRadius_succ_le hCt hδ hε) (sq_nonneg ‖x‖)
  exact abs_sub_add_le_of_sepApprox (hW_approx x hx) htrunc

/-- **Main Theorem (`\label{thm:separableNN}`, `Connection_NN.tex` lines 8–50)**:
under exponential decaying sensitivity `γ(τ) = C * ρ ^ τ` on `Ω = agentCube n R` (`0 < R`),
graph growth bound `r k ≤ C_hat * μ ^ k`, `ContDiffOn ℝ 1 V (agentCube n R)` with
`c1NormOn (agentCube n R) V ≤ C_V`, and any smooth non-polynomial activation `σ : ℝ → ℝ`, for every
`ε > 0` there exists a separable-structured neural network `W` with `0 < d`, `0 < K`, error bound
`|W.eval σ x - V x| ≤ ε * (1 + ‖x‖ ^ 2)` on `agentCube n R`, and polynomial neuron and active
parameter bounds `s ^ (d + 1) * K ^ d + (∑ j, n j) + 1` and
`s ^ (d + 1) * K ^ d * (d + s + 1) + 1`. -/
theorem exists_separableNetParams_expDecay {s : ℕ} {n : Fin s → ℕ} {G : Digraph (Fin s)}
    {R C ρ C_hat μ δ C_V ε : ℝ} (hR : 0 < R) (hC : 0 < C) (hρ : ρ ∈ Set.Ioo 0 1)
    (hChat : 0 < C_hat) (hμ : 1 ≤ μ) (hδ : δ ∈ Set.Ioo (ρ * μ) 1)
    {r : ℕ → ℕ} (hr : IsGraphGrowthBound G r) (hr_exp : ∀ k : ℕ, (r k : ℝ) ≤ C_hat * μ ^ k)
    {V : AgentState n → ℝ}
    (hV_decay : HasDecayingSensitivity G (agentCube n R) (fun τ ↦ C * ρ ^ τ) V)
    (hV_c1 : ContDiffOn ℝ 1 V (agentCube n R)) (hCV : 0 < C_V)
    (hV_norm : c1NormOn (agentCube n R) V ≤ C_V) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hnp : ¬ ∃ p : Polynomial ℝ, ∀ t : ℝ, σ t = p.eval t) (hε : 0 < ε) :
    ∃ (l d M K : ℕ) (W : SeparableNetParams G n l M),
      0 < d ∧ d = max 1 (maxNeighborhoodDim G n l) ∧
      0 < K ∧ M = s ^ d * K ^ d ∧
      (∀ x ∈ agentCube n R, |W.eval σ x - V x| ≤ ε * (1 + ‖x‖ ^ 2)) ∧
      SeparableNetParams.neuronCount n M ≤ s ^ (d + 1) * K ^ d + (∑ j : Fin s, n j) + 1 ∧
      SeparableNetParams.trainableParamCount G n l M ≤
        s ^ (d + 1) * K ^ d * (d + s + 1) + 1 := by
  have hδ01 : δ ∈ Set.Ioo 0 1 :=
    ⟨(mul_pos hρ.1 (zero_lt_one.trans_le hμ)).trans hδ.1, hδ.2⟩
  obtain ⟨l, d, M, K, W, -, hd_pos, hd_eq, hK_pos, hM_eq, happrox, hcnt1, hcnt2⟩ :=
    exists_separableNetParams_of_expDecay_bound hR hCV (expDecayConst_pos hC hρ hChat hμ hδ) hδ01 hε
      hV_c1 hV_norm
      (fun l x hx ↦ abs_sub_sepApprox_le_expDecay (isBlockZeroClosed_agentCube R) hC hρ hChat hμ hδ
        hr hr_exp hV_decay l hx)
      hσ hnp
  exact ⟨l, d, M, K, W, hd_pos, hd_eq, hK_pos, hM_eq, happrox, hcnt1, hcnt2⟩

/-- **Compiled `NeuralNetwork.ANN` Corollary of `\label{thm:separableNN}`**: under the hypotheses
of `exists_separableNetParams_expDecay`, there exists a depth-2 `Φ : NeuralNetwork.ANN` with
`Φ.dims = [∑ j, n j, s * M, 1]`, sparse first-layer weights vanishing outside
`localCoordFinset G n l j`, uniform error
`|Φ.realizeEuclidScalar σ _ _ (agentStateFlatEquiv x) - V x| ≤ ε * (1 + ‖x‖ ^ 2)` on
`agentCube n R`, and polynomial size bounds. -/
theorem exists_ann_expDecay {s : ℕ} {n : Fin s → ℕ} {G : Digraph (Fin s)}
    {R C ρ C_hat μ δ C_V ε : ℝ} (hR : 0 < R) (hC : 0 < C) (hρ : ρ ∈ Set.Ioo 0 1)
    (hChat : 0 < C_hat) (hμ : 1 ≤ μ) (hδ : δ ∈ Set.Ioo (ρ * μ) 1)
    {r : ℕ → ℕ} (hr : IsGraphGrowthBound G r) (hr_exp : ∀ k : ℕ, (r k : ℝ) ≤ C_hat * μ ^ k)
    {V : AgentState n → ℝ}
    (hV_decay : HasDecayingSensitivity G (agentCube n R) (fun τ ↦ C * ρ ^ τ) V)
    (hV_c1 : ContDiffOn ℝ 1 V (agentCube n R)) (hCV : 0 < C_V)
    (hV_norm : c1NormOn (agentCube n R) V ≤ C_V) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hnp : ¬ ∃ p : Polynomial ℝ, ∀ t : ℝ, σ t = p.eval t) (hε : 0 < ε) :
    ∃ (l d M K : ℕ) (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = ∑ j : Fin s, n j)
      (hout : Φ.outDim = 1) (hd0 : Φ.dimAt 0 = ∑ i : Fin s, n i) (hd1 : Φ.dimAt 1 = s * M),
      0 < d ∧ d = max 1 (maxNeighborhoodDim G n l) ∧
      0 < K ∧ M = s ^ d * K ^ d ∧
      Φ.length = 2 ∧ Φ.dims = [∑ j : Fin s, n j, s * M, 1] ∧
      (∀ x ∈ agentCube n R,
        |Φ.realizeEuclidScalar σ hin hout (agentStateFlatEquiv x) - V x| ≤
          ε * (1 + ‖x‖ ^ 2)) ∧
      (∀ (j : Fin s) (m : Fin M) {k : Fin (∑ i : Fin s, n i)},
        k ∉ localCoordFinset G n l j →
          (Φ.layerAt 0).weight ((finProdFinEquiv (j, m)).cast hd1.symm) (k.cast hd0.symm) = 0) ∧
      SeparableNetParams.neuronCount n M ≤ s ^ (d + 1) * K ^ d + (∑ j : Fin s, n j) + 1 ∧
      SeparableNetParams.trainableParamCount G n l M ≤
        s ^ (d + 1) * K ^ d * (d + s + 1) + 1 := by
  obtain ⟨l, d, M, K, W, hd_pos, hd_eq, hK_pos, hM_eq, happrox, hcnt1, hcnt2⟩ :=
    exists_separableNetParams_expDecay hR hC hρ hChat hμ hδ hr hr_exp hV_decay hV_c1 hCV hV_norm
      hσ hnp hε
  refine ⟨l, d, M, K, W.toANN, W.inDim_toANN, W.outDim_toANN, rfl, rfl, hd_pos, hd_eq, hK_pos,
    hM_eq, W.length_toANN, W.dims_toANN, fun x hx ↦ ?_, fun j m k hk ↦ ?_, hcnt1, hcnt2⟩
  · simpa only [SeparableNetParams.toANN_realizeEuclidScalar] using happrox x hx
  · exact W.toANN_layerAt_zero_weight_eq_zero_of_notMem j m hk

/-- **Uniform dimension-independent quantifier order for `\label{thm:separableNN}`**: given
decay parameters `(C, ρ, C_hat, μ, δ)` and target accuracy `ε > 0`, the radius `l` is quantified
**before** `s, n, G, V, σ`; given any neighborhood bound `d ≥ 1` and `C_V > 0`, `K > 0` is
likewise quantified **before** `s, n, G, V, σ`. -/
theorem exists_uniform_const_separableNetParams_expDecay {R C ρ C_hat μ δ C_V ε : ℝ}
    (hR : 0 < R) (hC : 0 < C) (hρ : ρ ∈ Set.Ioo 0 1) (hChat : 0 < C_hat) (hμ : 1 ≤ μ)
    (hδ : δ ∈ Set.Ioo (ρ * μ) 1) (hCV : 0 < C_V) (hε : 0 < ε) (d : ℕ) (hd1 : 1 ≤ d) :
    ∃ (l K : ℕ), 0 < K ∧
      ∀ (s : ℕ) (n : Fin s → ℕ) (G : Digraph (Fin s)) (r : ℕ → ℕ),
        IsGraphGrowthBound G r → (∀ k : ℕ, (r k : ℝ) ≤ C_hat * μ ^ k) →
        maxNeighborhoodDim G n l ≤ d →
        ∀ (V : AgentState n → ℝ),
          HasDecayingSensitivity G (agentCube n R) (fun τ ↦ C * ρ ^ τ) V →
          ContDiffOn ℝ 1 V (agentCube n R) → c1NormOn (agentCube n R) V ≤ C_V →
          ∀ {σ : ℝ → ℝ}, ContDiff ℝ ∞ σ →
          (¬ ∃ p : Polynomial ℝ, ∀ t : ℝ, σ t = p.eval t) →
          ∃ W : SeparableNetParams G n l (s ^ d * K ^ d),
            (∀ x ∈ agentCube n R, |W.eval σ x - V x| ≤ ε * (1 + ‖x‖ ^ 2)) ∧
            SeparableNetParams.neuronCount n (s ^ d * K ^ d) ≤
              s ^ (d + 1) * K ^ d + (∑ j : Fin s, n j) + 1 ∧
            SeparableNetParams.trainableParamCount G n l (s ^ d * K ^ d) ≤
              s ^ (d + 1) * K ^ d * (d + s + 1) + 1 := by
  let l : ℕ := expDecayRadius (expDecayConst C ρ C_hat μ δ) δ ε
  let K : ℕ := snnWidthConst d R (2 * C_V) ε
  refine ⟨l, K, one_le_snnWidthConst d R (2 * C_V) ε,
    fun s n G r hr hr_exp hdim V hV_decay hV_c1 hV_norm σ hσ hnp ↦ ?_⟩
  have hδ01 : δ ∈ Set.Ioo 0 1 :=
    ⟨(mul_pos hρ.1 (zero_lt_one.trans_le hμ)).trans hδ.1, hδ.2⟩
  have hcomp : ∀ j : Fin s,
      ShallowNetwork.c1CubeNorm (neighborhoodDim G n l j) R (sepComponent G V l j) ≤ 2 * C_V :=
    fun j ↦ c1CubeNorm_sepComponent_le_two_mul G l j hR hV_c1 hV_norm
  obtain ⟨W, -, hW_approx, hcnt1, hcnt2⟩ :=
    exists_separableNetParams_approx_sepApprox hd1 hdim hσ hnp hR (by positivity) hε hV_c1
      hcomp (V 0)
  refine ⟨W, fun x hx ↦ ?_, hcnt1, hcnt2⟩
  have htrunc : |V x - sepApprox G V l x - V 0| ≤ ε * ‖x‖ ^ 2 := by
    refine (abs_sub_sepApprox_le_expDecay (isBlockZeroClosed_agentCube R) hC hρ hChat hμ hδ hr
      hr_exp hV_decay l hx).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_pow_expDecayRadius_succ_le (expDecayConst_pos hC hρ hChat hμ hδ) hδ01 hε)
      (sq_nonneg ‖x‖)
  exact abs_sub_add_le_of_sepApprox (hW_approx x hx) htrunc

/-- **Polynomial-Decay S-NN Counterpart (`Connection_NN.tex` line 63)**: under polynomial decaying
sensitivity `γ(τ) = C * (τ + 1) ^ (-α)` on `agentCube n R` (`0 < R`), polynomial graph
growth bound `r k ≤ C_r * (k + 1) ^ β` (`β < α - 1`), `ContDiffOn ℝ 1 V (agentCube n R)` with
`c1NormOn (agentCube n R) V ≤ C_V`, and any smooth non-polynomial activation `σ : ℝ → ℝ`, for every
`ε > 0` there exists an S-NN of radius `l = polyDecayRadius C α C_r β ε` (independent of `s` and
`n`) and width `M = s ^ d * K ^ d` achieving `|W.eval σ x - V x| ≤ ε * (1 + ‖x‖ ^ 2)` on
`agentCube n R` with polynomial neuron and active parameter bounds. -/
theorem exists_separableNetParams_polyDecay {s : ℕ} {n : Fin s → ℕ} {G : Digraph (Fin s)}
    {R C α C_r β C_V ε : ℝ} (hR : 0 < R) (hC : 0 < C) (hCr : 0 < C_r)
    (hβ : β < α - 1) {r : ℕ → ℕ} (hr : IsGraphGrowthBound G r)
    (hr_poly : ∀ k : ℕ, 1 ≤ k → (r k : ℝ) ≤ C_r * ((k : ℝ) + 1) ^ β)
    {V : AgentState n → ℝ}
    (hV_decay : HasDecayingSensitivity G (agentCube n R) (fun τ ↦ C * (τ + 1) ^ (-α)) V)
    (hV_c1 : ContDiffOn ℝ 1 V (agentCube n R)) (hCV : 0 < C_V)
    (hV_norm : c1NormOn (agentCube n R) V ≤ C_V) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hnp : ¬ ∃ p : Polynomial ℝ, ∀ t : ℝ, σ t = p.eval t) (hε : 0 < ε) :
    ∃ (l d M K : ℕ) (W : SeparableNetParams G n l M),
      l = polyDecayRadius C α C_r β ε ∧
      0 < d ∧ d = max 1 (maxNeighborhoodDim G n l) ∧
      0 < K ∧ M = s ^ d * K ^ d ∧
      (∀ x ∈ agentCube n R, |W.eval σ x - V x| ≤ ε * (1 + ‖x‖ ^ 2)) ∧
      SeparableNetParams.neuronCount n M ≤ s ^ (d + 1) * K ^ d + (∑ j : Fin s, n j) + 1 ∧
      SeparableNetParams.trainableParamCount G n l M ≤
        s ^ (d + 1) * K ^ d * (d + s + 1) + 1 := by
  let l : ℕ := polyDecayRadius C α C_r β ε
  let d : ℕ := max 1 (maxNeighborhoodDim G n l)
  let K : ℕ := snnWidthConst d R (2 * C_V) ε
  let M : ℕ := s ^ d * K ^ d
  have hd1 : 1 ≤ d := le_max_left 1 _
  have hd_le : maxNeighborhoodDim G n l ≤ d := le_max_right 1 _
  have hK1 : 1 ≤ K := one_le_snnWidthConst d R (2 * C_V) ε
  have hcomp : ∀ j : Fin s,
      ShallowNetwork.c1CubeNorm (neighborhoodDim G n l j) R (sepComponent G V l j) ≤ 2 * C_V :=
    fun j ↦ c1CubeNorm_sepComponent_le_two_mul G l j hR hV_c1 hV_norm
  obtain ⟨W, -, hW_approx, hcnt1, hcnt2⟩ :=
    exists_separableNetParams_approx_sepApprox hd1 hd_le hσ hnp hR (by positivity) hε hV_c1
      hcomp (V 0)
  refine ⟨l, d, M, K, W, rfl, hd1, rfl, hK1, rfl, fun x hx ↦ ?_, hcnt1, hcnt2⟩
  have htrunc : |V x - sepApprox G V l x - V 0| ≤ ε * ‖x‖ ^ 2 := by
    refine (abs_sub_sepApprox_le_polyDecay (isBlockZeroClosed_agentCube R) hC hCr hβ hr
      hr_poly hV_decay l hx).trans ?_
    have hrad := polyDecayConst_mul_tsum_polyDecayRadius_le C α C_r β ε hβ hε
    calc
      polyDecayConst C α C_r β * ‖x‖ ^ 2 *
          ∑' m : ℕ, ((m + (l + 2) : ℕ) : ℝ) ^ (-α + β)
        = (polyDecayConst C α C_r β *
            ∑' m : ℕ, ((m + (l + 2) : ℕ) : ℝ) ^ (-α + β)) * ‖x‖ ^ 2 := by ring
      _ ≤ ε * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hrad (sq_nonneg ‖x‖)
  exact abs_sub_add_le_of_sepApprox (hW_approx x hx) htrunc

end MainTheorem

end DecayingSensitivity

end Papers.arxiv_2502_08559
