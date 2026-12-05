module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sebastian Steffen and Mark Cannon, "Deep Learning Model Predictive Control for Deep Brain
Stimulation in Parkinson's Disease", arXiv:2504.00618v2 (2025-09-07),
https://arxiv.org/abs/2504.00618v2. Original paper copyright (c) 2025 Sebastian Steffen and Mark
Cannon, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2504.00618/README.md.
-/

public import PaperLib.Optimization.InputConvexNetwork.Basic

/-!
# Multi-Step Difference-of-ICNN Predictor Structures and Window/Horizon Slicing

Lean 4 formalization of Section III.A of Sebastian Steffen and Mark Cannon, *Deep Learning Model
Predictive Control for Deep Brain Stimulation in Parkinson's Disease* (`arXiv:2504.00618v2`),
defining the difference-of-convex input-convex neural network (`IcnnPair`) model, past-history
state assembly (`pastState`, `historyWindow`), causal control-horizon slicing (`horizonSlice`,
`predictorInput`), the `N`-step additive-disturbance predictor (`multiStepPredict`), and
concrete nontrivial intended-domain witnesses.

## Main declarations

- `Dynamics.IcnnPair`, `Dynamics.IcnnPair.IsConvex`, `Dynamics.IcnnPair.isConvex_def`,
  `Dynamics.IcnnPair.isConvex_iff`, `Dynamics.IcnnPair.evalPos`, `Dynamics.IcnnPair.evalPos_def`,
  `Dynamics.IcnnPair.evalPos_apply`, `Dynamics.IcnnPair.evalNeg`, `Dynamics.IcnnPair.evalNeg_def`,
  `Dynamics.IcnnPair.evalNeg_apply`, `Dynamics.IcnnPair.eval`, `Dynamics.IcnnPair.eval_def`,
  `Dynamics.IcnnPair.eval_apply`, `Dynamics.IcnnPair.IsSmoothAt`,
  `Dynamics.IcnnPair.isSmoothAt_def`, `Dynamics.IcnnPair.isSmoothAt_iff`,
  `Dynamics.IcnnPair.convexOn_evalPos`, `Dynamics.IcnnPair.convexOn_evalNeg`.
- `Dynamics.pastState`, `Dynamics.pastState_def`, `Dynamics.pastState_left`,
  `Dynamics.pastState_right`, `Dynamics.historyWindow`, `Dynamics.historyWindow_def`,
  `Dynamics.historyWindow_yPast`, `Dynamics.historyWindow_uPast`.
- `Dynamics.horizonSlice`, `Dynamics.horizonSlice_def`, `Dynamics.horizonSlice_apply`,
  `Dynamics.horizonSlice_add`, `Dynamics.horizonSlice_smul`, `Dynamics.horizonSlice_sub`,
  `Dynamics.horizonSlice_congr`.
- `Dynamics.predictorInput`, `Dynamics.predictorInput_def`, `Dynamics.predictorInput_left`,
  `Dynamics.predictorInput_right`, `Dynamics.predictorInput_convexCombo`,
  `Dynamics.predictorInput_sub`, `Dynamics.predictorInput_congr`.
- `Dynamics.multiStepPredict`, `Dynamics.multiStepPredict_def`,
  `Dynamics.multiStepPredict_apply`, `Dynamics.multiStepPredict_zero_disturbance`,
  `Dynamics.multiStepPredict_congr`.
- `Dynamics.exists_icnnPair_convex_nontrivial`, `Dynamics.exists_multiStep_icnnPair_family_fin2`.

## Source correspondence

- `\label{eq:nn_dynamics}` and Section III.A (`arXiv:2504.00618v2`):
  - Difference-of-ICNN predictor `f_i = f_{i,1} - f_{i,2}` with ReLU activations and
    nonnegative inter-layer weights: `IcnnPair`, `IcnnPair.IsConvex`, `IcnnPair.evalPos`,
    `IcnnPair.evalNeg`, `IcnnPair.eval`, `IcnnPair.IsSmoothAt`, `IcnnPair.convexOn_evalPos`,
    `IcnnPair.convexOn_evalNeg`.
  - Past observation and control window `z_k = [y_{\mathrm{past},k}, u_{\mathrm{past},k}]^T`:
    `pastState`, `historyWindow`.
  - Future control prefix `u_{k:k+i-1}` and predictor input `(z_k, u_{k:k+i-1})`:
    `horizonSlice`, `predictorInput`.
  - `N`-step predictor `y_{k+i} = f_i(z_k, u_{k:k+i-1}) + w_i`: `multiStepPredict`.
-/

@[expose] public section

namespace Papers.arxiv_2504_00618

namespace Dynamics

/-! ### 1. Difference-of-Convex ICNN Pair (`IcnnPair`) -/

/-- A pair of single-output fully input convex neural networks (`posNet`, `negNet`) sharing input
dimension `nIn`, representing a difference-of-convex predictor `f_i = f_{i,1} - f_{i,2}`. -/
@[ext]
structure IcnnPair (nIn : ℕ) where
  /-- Depth parameter `k₁` for the positive convex network (giving `k₁ + 1` hidden layers). -/
  depth₁ : ℕ
  /-- Depth parameter `k₂` for the negative convex network (giving `k₂ + 1` hidden layers). -/
  depth₂ : ℕ
  /-- Hidden-layer widths of the positive convex network. -/
  width₁ : Fin (depth₁ + 1) → ℕ
  /-- Hidden-layer widths of the negative convex network. -/
  width₂ : Fin (depth₂ + 1) → ℕ
  /-- Positive single-output fully input convex neural network `f_{i,1}`. -/
  posNet : Optimization.Ficnn nIn 1 width₁
  /-- Negative single-output fully input convex neural network `f_{i,2}`. -/
  negNet : Optimization.Ficnn nIn 1 width₂

namespace IcnnPair

section BasicAPI

variable {nIn : ℕ}

/-- Both component networks of an `IcnnPair` satisfy the FICNN nonnegativity constraint on
inter-layer and output weights, ensuring convexity of `evalPos` and `evalNeg`. -/
def IsConvex (p : IcnnPair nIn) : Prop :=
  p.posNet.IsNonnegWeights ∧ p.negNet.IsNonnegWeights

theorem isConvex_def (p : IcnnPair nIn) :
    p.IsConvex = (p.posNet.IsNonnegWeights ∧ p.negNet.IsNonnegWeights) :=
  rfl

@[simp, grind =]
theorem isConvex_iff (p : IcnnPair nIn) :
    p.IsConvex ↔ p.posNet.IsNonnegWeights ∧ p.negNet.IsNonnegWeights :=
  Iff.rfl

/-- Forward scalar evaluation of the positive component `f_{i,1}` under `Real.relu`. -/
def evalPos (p : IcnnPair nIn) (x : Fin nIn → ℝ) : ℝ :=
  p.posNet.evalScalar Real.relu x

theorem evalPos_def (p : IcnnPair nIn) :
    p.evalPos = p.posNet.evalScalar Real.relu :=
  rfl

@[simp, grind =]
theorem evalPos_apply (p : IcnnPair nIn) (x : Fin nIn → ℝ) :
    p.evalPos x = p.posNet.evalScalar Real.relu x :=
  rfl

/-- Forward scalar evaluation of the negative component `f_{i,2}` under `Real.relu`. -/
def evalNeg (p : IcnnPair nIn) (x : Fin nIn → ℝ) : ℝ :=
  p.negNet.evalScalar Real.relu x

theorem evalNeg_def (p : IcnnPair nIn) :
    p.evalNeg = p.negNet.evalScalar Real.relu :=
  rfl

@[simp, grind =]
theorem evalNeg_apply (p : IcnnPair nIn) (x : Fin nIn → ℝ) :
    p.evalNeg x = p.negNet.evalScalar Real.relu x :=
  rfl

/-- Difference-of-convex forward evaluation `evalPos x - evalNeg x`. -/
def eval (p : IcnnPair nIn) (x : Fin nIn → ℝ) : ℝ :=
  p.evalPos x - p.evalNeg x

theorem eval_def (p : IcnnPair nIn) :
    p.eval = fun x ↦ p.evalPos x - p.evalNeg x :=
  rfl

@[simp, grind =]
theorem eval_apply (p : IcnnPair nIn) (x : Fin nIn → ℝ) :
    p.eval x = p.evalPos x - p.evalNeg x :=
  rfl

/-- Non-vanishing pre-activation predicate at `x : Fin nIn → ℝ`: every hidden-layer pre-activation
of both `posNet` and `negNet` under `Real.relu` is nonzero at `x`. -/
def IsSmoothAt (p : IcnnPair nIn) (x : Fin nIn → ℝ) : Prop :=
  (∀ l i, p.posNet.preAct Real.relu x l i ≠ 0) ∧
    (∀ l i, p.negNet.preAct Real.relu x l i ≠ 0)

theorem isSmoothAt_def (p : IcnnPair nIn) (x : Fin nIn → ℝ) :
    p.IsSmoothAt x =
      ((∀ l i, p.posNet.preAct Real.relu x l i ≠ 0) ∧
        (∀ l i, p.negNet.preAct Real.relu x l i ≠ 0)) :=
  rfl

@[simp, grind =]
theorem isSmoothAt_iff (p : IcnnPair nIn) (x : Fin nIn → ℝ) :
    p.IsSmoothAt x ↔
      (∀ l i, p.posNet.preAct Real.relu x l i ≠ 0) ∧
        (∀ l i, p.negNet.preAct Real.relu x l i ≠ 0) :=
  Iff.rfl

/-- When `p.IsConvex` holds, the positive component `p.evalPos` is globally convex on
`Fin nIn → ℝ`. -/
theorem convexOn_evalPos (p : IcnnPair nIn) (hp : p.IsConvex) :
    ConvexOn ℝ Set.univ p.evalPos :=
  p.posNet.convexOn_evalScalar_relu hp.1

/-- When `p.IsConvex` holds, the negative component `p.evalNeg` is globally convex on
`Fin nIn → ℝ`. -/
theorem convexOn_evalNeg (p : IcnnPair nIn) (hp : p.IsConvex) :
    ConvexOn ℝ Set.univ p.evalNeg :=
  p.negNet.convexOn_evalScalar_relu hp.2

end BasicAPI

end IcnnPair

/-! ### 2. Past Observation/Control Window and Horizon Slicing -/

section WindowAndHorizon

/-- Concatenation `[yPast, uPast]^T` of `nY` past outputs and `nU` past inputs into a single
past-state vector in `Fin (nY + nU) → ℝ`. -/
def pastState {nY nU : ℕ} (yPast : Fin nY → ℝ) (uPast : Fin nU → ℝ) : Fin (nY + nU) → ℝ :=
  Fin.append yPast uPast

theorem pastState_def {nY nU : ℕ} (yPast : Fin nY → ℝ) (uPast : Fin nU → ℝ) :
    pastState yPast uPast = Fin.append yPast uPast :=
  rfl

@[simp, grind =]
theorem pastState_left {nY nU : ℕ} (yPast : Fin nY → ℝ) (uPast : Fin nU → ℝ) (r : Fin nY) :
    pastState yPast uPast (Fin.castAdd nU r) = yPast r :=
  Fin.append_left yPast uPast r

@[simp, grind =]
theorem pastState_right {nY nU : ℕ} (yPast : Fin nY → ℝ) (uPast : Fin nU → ℝ) (r : Fin nU) :
    pastState yPast uPast (Fin.natAdd nY r) = uPast r :=
  Fin.append_right yPast uPast r

/-- Past-information vector `z_k = [y_{k}, …, y_{k-nY+1}, u_{k-1}, …, u_{k-nU}]^T` extracted
from bi-infinite output and control trajectories `yHist, uHist : ℤ → ℝ` at discrete time `k`. -/
def historyWindow (nY nU : ℕ) (yHist uHist : ℤ → ℝ) (k : ℤ) : Fin (nY + nU) → ℝ :=
  pastState (fun r : Fin nY ↦ yHist (k - r.1)) (fun r : Fin nU ↦ uHist (k - 1 - r.1))

theorem historyWindow_def (nY nU : ℕ) (yHist uHist : ℤ → ℝ) (k : ℤ) :
    historyWindow nY nU yHist uHist k =
      pastState (fun r : Fin nY ↦ yHist (k - r.1))
        (fun r : Fin nU ↦ uHist (k - 1 - r.1)) :=
  rfl

@[simp, grind =]
theorem historyWindow_yPast (nY nU : ℕ) (yHist uHist : ℤ → ℝ) (k : ℤ) (r : Fin nY) :
    historyWindow nY nU yHist uHist k (Fin.castAdd nU r) = yHist (k - r.1) :=
  pastState_left _ _ r

@[simp, grind =]
theorem historyWindow_uPast (nY nU : ℕ) (yHist uHist : ℤ → ℝ) (k : ℤ) (r : Fin nU) :
    historyWindow nY nU yHist uHist k (Fin.natAdd nY r) = uHist (k - 1 - r.1) :=
  pastState_right _ _ r

/-- Causal prefix slice `u_{k:k+i}` of length `i.1 + 1` extracted from an `N`-step future
control sequence `uSeq : Fin N → ℝ` at prediction step `i : Fin N`. -/
def horizonSlice {N : ℕ} (uSeq : Fin N → ℝ) (i : Fin N) : Fin (i.1 + 1) → ℝ :=
  fun j ↦ uSeq ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt i.2)⟩

theorem horizonSlice_def {N : ℕ} (uSeq : Fin N → ℝ) (i : Fin N) :
    horizonSlice uSeq i =
      fun j ↦ uSeq ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt i.2)⟩ :=
  rfl

@[simp, grind =]
theorem horizonSlice_apply {N : ℕ} (uSeq : Fin N → ℝ) (i : Fin N) (j : Fin (i.1 + 1)) :
    horizonSlice uSeq i j = uSeq ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt i.2)⟩ :=
  rfl

/-- Additivity of `horizonSlice` in the control sequence. -/
theorem horizonSlice_add {N : ℕ} (uSeq₁ uSeq₂ : Fin N → ℝ) (i : Fin N) :
    horizonSlice (uSeq₁ + uSeq₂) i = horizonSlice uSeq₁ i + horizonSlice uSeq₂ i :=
  rfl

/-- Scalar homogeneity of `horizonSlice` in the control sequence. -/
theorem horizonSlice_smul {N : ℕ} (a : ℝ) (uSeq : Fin N → ℝ) (i : Fin N) :
    horizonSlice (a • uSeq) i = a • horizonSlice uSeq i :=
  rfl

/-- Linearity under subtraction of `horizonSlice` in the control sequence. -/
theorem horizonSlice_sub {N : ℕ} (uSeq₁ uSeq₂ : Fin N → ℝ) (i : Fin N) :
    horizonSlice (uSeq₁ - uSeq₂) i = horizonSlice uSeq₁ i - horizonSlice uSeq₂ i :=
  rfl

/-- Causality of `horizonSlice`: agreement of two control sequences up to step `i` implies
equality of their `i`-th horizon slices. -/
theorem horizonSlice_congr {N : ℕ} {uSeq₁ uSeq₂ : Fin N → ℝ} {i : Fin N}
    (h : ∀ j : Fin N, j.1 ≤ i.1 → uSeq₁ j = uSeq₂ j) :
    horizonSlice uSeq₁ i = horizonSlice uSeq₂ i :=
  funext fun j ↦ h ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt i.2)⟩ (Nat.lt_succ_iff.mp j.2)

/-- Combined input vector `(z, u_{k:k+i})` supplied to the `(i.1 + 1)`-step predictor network. -/
def predictorInput {nZ N : ℕ} (z : Fin nZ → ℝ) (uSeq : Fin N → ℝ) (i : Fin N) :
    Fin (nZ + (i.1 + 1)) → ℝ :=
  Fin.append z (horizonSlice uSeq i)

theorem predictorInput_def {nZ N : ℕ} (z : Fin nZ → ℝ) (uSeq : Fin N → ℝ) (i : Fin N) :
    predictorInput z uSeq i = Fin.append z (horizonSlice uSeq i) :=
  rfl

@[simp, grind =]
theorem predictorInput_left {nZ N : ℕ} (z : Fin nZ → ℝ) (uSeq : Fin N → ℝ) (i : Fin N)
    (r : Fin nZ) :
    predictorInput z uSeq i (Fin.castAdd (i.1 + 1) r) = z r :=
  Fin.append_left z (horizonSlice uSeq i) r

@[simp, grind =]
theorem predictorInput_right {nZ N : ℕ} (z : Fin nZ → ℝ) (uSeq : Fin N → ℝ) (i : Fin N)
    (j : Fin (i.1 + 1)) :
    predictorInput z uSeq i (Fin.natAdd nZ j) = horizonSlice uSeq i j :=
  Fin.append_right z (horizonSlice uSeq i) j

/-- Affine preservation of `predictorInput` in the control sequence at fixed past state `z`:
when `a + b = 1`, `predictorInput z (a • u₁ + b • u₂) i = a • predictorInput z u₁ i + ...`. -/
theorem predictorInput_convexCombo {nZ N : ℕ} (z : Fin nZ → ℝ) (u₁ u₂ : Fin N → ℝ)
    {a b : ℝ} (hab : a + b = 1) (i : Fin N) :
    predictorInput z (a • u₁ + b • u₂) i =
      a • predictorInput z u₁ i + b • predictorInput z u₂ i := by
  ext k
  refine Fin.addCases (fun r ↦ ?_) (fun j ↦ ?_) k
  · simp only [predictorInput_left, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc z r = (a + b) * z r := by rw [hab, one_mul]
      _ = a * z r + b * z r := by ring
  · simp

/-- Difference of two predictor inputs sharing past state `z` vanishes on the past-state block
and restricts to `horizonSlice (u₁ - u₂) i` on the future-control block. -/
theorem predictorInput_sub {nZ N : ℕ} (z : Fin nZ → ℝ) (u₁ u₂ : Fin N → ℝ) (i : Fin N) :
    predictorInput z u₁ i - predictorInput z u₂ i = predictorInput 0 (u₁ - u₂) i := by
  ext k
  refine Fin.addCases (fun r ↦ ?_) (fun j ↦ ?_) k
  · simp
  · simp

/-- Causality of `predictorInput`: agreement of two control sequences up to step `i` implies
equality of their `i`-th predictor inputs. -/
theorem predictorInput_congr {nZ N : ℕ} (z : Fin nZ → ℝ) {uSeq₁ uSeq₂ : Fin N → ℝ} {i : Fin N}
    (h : ∀ j : Fin N, j.1 ≤ i.1 → uSeq₁ j = uSeq₂ j) :
    predictorInput z uSeq₁ i = predictorInput z uSeq₂ i := by
  rw [predictorInput_def, predictorInput_def, horizonSlice_congr h]

/-- Multi-step difference-of-ICNN predictor output `f_i(z_k, u_{k:k+i}) + w_i` at prediction
step `i : Fin N` with additive modeling-error disturbance `w : Fin N → ℝ`. -/
def multiStepPredict {nZ N : ℕ} (nets : (i : Fin N) → IcnnPair (nZ + (i.1 + 1)))
    (z : Fin nZ → ℝ) (uSeq w : Fin N → ℝ) (i : Fin N) : ℝ :=
  (nets i).eval (predictorInput z uSeq i) + w i

theorem multiStepPredict_def {nZ N : ℕ} (nets : (i : Fin N) → IcnnPair (nZ + (i.1 + 1)))
    (z : Fin nZ → ℝ) (uSeq w : Fin N → ℝ) :
    multiStepPredict nets z uSeq w =
      fun i ↦ (nets i).eval (predictorInput z uSeq i) + w i :=
  rfl

@[simp, grind =]
theorem multiStepPredict_apply {nZ N : ℕ} (nets : (i : Fin N) → IcnnPair (nZ + (i.1 + 1)))
    (z : Fin nZ → ℝ) (uSeq w : Fin N → ℝ) (i : Fin N) :
    multiStepPredict nets z uSeq w i = (nets i).eval (predictorInput z uSeq i) + w i :=
  rfl

/-- Nominal zero-disturbance multi-step prediction `f_i(z, u_{k:k+i})` at step `i`. -/
theorem multiStepPredict_zero_disturbance {nZ N : ℕ}
    (nets : (i : Fin N) → IcnnPair (nZ + (i.1 + 1)))
    (z : Fin nZ → ℝ) (uSeq : Fin N → ℝ) (i : Fin N) :
    multiStepPredict nets z uSeq 0 i = (nets i).eval (predictorInput z uSeq i) := by
  simp [multiStepPredict_apply]

/-- Causality of `multiStepPredict`: agreement of two control sequences up to step `i` implies
equality of their `i`-th step predictions under identical past state and disturbance. -/
theorem multiStepPredict_congr {nZ N : ℕ} (nets : (i : Fin N) → IcnnPair (nZ + (i.1 + 1)))
    (z : Fin nZ → ℝ) {uSeq₁ uSeq₂ : Fin N → ℝ} (w : Fin N → ℝ) {i : Fin N}
    (h : ∀ j : Fin N, j.1 ≤ i.1 → uSeq₁ j = uSeq₂ j) :
    multiStepPredict nets z uSeq₁ w i = multiStepPredict nets z uSeq₂ w i := by
  rw [multiStepPredict_apply, multiStepPredict_apply, predictorInput_congr z h]

end WindowAndHorizon

/-! ### 3. Concrete Non-Degenerate Intended-Domain Witnesses -/

section Witnesses

private def samplePosNet (nIn : ℕ) :
    Optimization.Ficnn (k := 1) nIn 1 (fun _ ↦ 2) where
  firstSkip := Matrix.of fun _ _ ↦ 2
  firstBias := fun _ ↦ 1
  interWeight := fun _ ↦ Matrix.of fun a b ↦ if a = b then 2 else 1
  interSkip := fun _ ↦ Matrix.of fun _ _ ↦ 1
  interBias := fun _ ↦ 1
  outWeight := Matrix.of fun _ _ ↦ 2
  outSkip := Matrix.of fun _ _ ↦ 1
  outBias := fun _ ↦ 1

private def sampleNegNet (nIn : ℕ) :
    Optimization.Ficnn (k := 1) nIn 1 (fun _ ↦ 2) where
  firstSkip := Matrix.of fun _ _ ↦ 1
  firstBias := fun _ ↦ 1
  interWeight := fun _ ↦ Matrix.of fun a b ↦ if a = b then 1 else 0
  interSkip := fun _ ↦ 0
  interBias := fun _ ↦ 1
  outWeight := Matrix.of fun _ _ ↦ 1
  outSkip := 0
  outBias := fun _ ↦ 1

private def sampleIcnnPair (nIn : ℕ) : IcnnPair nIn where
  depth₁ := 1
  depth₂ := 1
  width₁ := fun _ ↦ 2
  width₂ := fun _ ↦ 2
  posNet := samplePosNet nIn
  negNet := sampleNegNet nIn

private lemma sampleIcnnPair_props (nIn : ℕ) (x : Fin nIn → ℝ) (hx : ∀ j, 0 ≤ x j) :
    (sampleIcnnPair nIn).IsConvex ∧
    (sampleIcnnPair nIn).evalPos x ≠ 0 ∧
    (sampleIcnnPair nIn).evalNeg x ≠ 0 ∧
    (sampleIcnnPair nIn).evalPos x ≠ (sampleIcnnPair nIn).evalNeg x ∧
    (sampleIcnnPair nIn).IsSmoothAt x := by
  let s : ℝ := ∑ j : Fin nIn, x j
  have hs : 0 ≤ s := Finset.sum_nonneg fun j _ ↦ hx j
  have hpos_pre0 : ∀ a : Fin 2,
      (samplePosNet nIn).preAct Real.relu x 0 a = 2 * s + 1 := fun a ↦ by
    rw [Optimization.Ficnn.preAct_zero]
    simp only [samplePosNet, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      ← Finset.mul_sum, s]
  have hpos_hid0 : ∀ a : Fin 2,
      (samplePosNet nIn).evalHidden Real.relu x 0 a = 2 * s + 1 := fun a ↦ by
    rw [Optimization.Ficnn.evalHidden_eq_comp_preAct, Function.comp_apply, hpos_pre0 a]
    exact Real.relu_of_nonneg (by linarith)
  have hpos_pre1 : ∀ a : Fin 2,
      (samplePosNet nIn).preAct Real.relu x (0 : Fin 1).succ a = 7 * s + 4 := fun a ↦ by
    have hsum1 : ((samplePosNet nIn).interWeight 0).mulVec (fun _ ↦ 2 * s + 1) a = 6 * s + 3 := by
      fin_cases a <;> simp [samplePosNet, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
    have hsum2 : ((samplePosNet nIn).interSkip 0).mulVec x a = s := by
      simp [samplePosNet, Matrix.mulVec, dotProduct, s]
    rw [Optimization.Ficnn.preAct_succ, show (samplePosNet nIn).evalHidden Real.relu x
      (0 : Fin 1).castSucc = fun _ ↦ 2 * s + 1 from funext hpos_hid0]
    simp only [Pi.add_apply, hsum1, hsum2]
    have hbias : (samplePosNet nIn).interBias 0 a = 1 := rfl
    rw [hbias]
    ring
  have hpos_hid1 : ∀ a : Fin 2,
      (samplePosNet nIn).evalHidden Real.relu x (0 : Fin 1).succ a = 7 * s + 4 := fun a ↦ by
    rw [Optimization.Ficnn.evalHidden_eq_comp_preAct, Function.comp_apply, hpos_pre1 a]
    exact Real.relu_of_nonneg (by linarith)
  have hpos_eval : (sampleIcnnPair nIn).evalPos x = 29 * s + 17 := by
    rw [IcnnPair.evalPos_apply, Optimization.Ficnn.evalScalar_def, Optimization.Ficnn.eval_apply]
    change (((samplePosNet nIn).outWeight).mulVec ((samplePosNet nIn).evalHidden Real.relu x
      (Fin.last 1)) + ((samplePosNet nIn).outSkip).mulVec x + (samplePosNet nIn).outBias) 0 =
      29 * s + 17
    rw [show (samplePosNet nIn).evalHidden Real.relu x (Fin.last 1) = fun _ ↦ 7 * s + 4 from
      funext hpos_hid1]
    simp only [samplePosNet, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fin.sum_univ_two, one_mul, s]
    ring
  have hneg_pre0 : ∀ a : Fin 2,
      (sampleNegNet nIn).preAct Real.relu x 0 a = s + 1 := fun a ↦ by
    rw [Optimization.Ficnn.preAct_zero]
    simp [sampleNegNet, Matrix.mulVec, dotProduct, s]
  have hneg_hid0 : ∀ a : Fin 2,
      (sampleNegNet nIn).evalHidden Real.relu x 0 a = s + 1 := fun a ↦ by
    rw [Optimization.Ficnn.evalHidden_eq_comp_preAct, Function.comp_apply, hneg_pre0 a]
    exact Real.relu_of_nonneg (by linarith)
  have hneg_pre1 : ∀ a : Fin 2,
      (sampleNegNet nIn).preAct Real.relu x (0 : Fin 1).succ a = s + 2 := fun a ↦ by
    rw [Optimization.Ficnn.preAct_succ, show (sampleNegNet nIn).evalHidden Real.relu x
      (0 : Fin 1).castSucc = fun _ ↦ s + 1 from funext hneg_hid0]
    fin_cases a <;> simp [sampleNegNet, Matrix.mulVec, dotProduct] <;> ring
  have hneg_hid1 : ∀ a : Fin 2,
      (sampleNegNet nIn).evalHidden Real.relu x (0 : Fin 1).succ a = s + 2 := fun a ↦ by
    rw [Optimization.Ficnn.evalHidden_eq_comp_preAct, Function.comp_apply, hneg_pre1 a]
    exact Real.relu_of_nonneg (by linarith)
  have hneg_eval : (sampleIcnnPair nIn).evalNeg x = 2 * s + 5 := by
    rw [IcnnPair.evalNeg_apply, Optimization.Ficnn.evalScalar_def, Optimization.Ficnn.eval_apply]
    change (((sampleNegNet nIn).outWeight).mulVec ((sampleNegNet nIn).evalHidden Real.relu x
      (Fin.last 1)) + ((sampleNegNet nIn).outSkip).mulVec x + (sampleNegNet nIn).outBias) 0 =
      2 * s + 5
    rw [show (sampleNegNet nIn).evalHidden Real.relu x (Fin.last 1) = fun _ ↦ s + 2 from
      funext hneg_hid1]
    simp [sampleNegNet, Matrix.mulVec, dotProduct]
    ring
  have hWpos : (samplePosNet nIn).IsNonnegWeights := by
    refine ⟨fun _ a b ↦ ?_, fun _ _ ↦ ?_⟩
    · simp only [samplePosNet, Matrix.of_apply]; split_ifs <;> norm_num
    · simp only [samplePosNet, Matrix.of_apply]; norm_num
  have hWneg : (sampleNegNet nIn).IsNonnegWeights := by
    refine ⟨fun _ a b ↦ ?_, fun _ _ ↦ ?_⟩
    · simp only [sampleNegNet, Matrix.of_apply]; split_ifs <;> norm_num
    · simp only [sampleNegNet, Matrix.of_apply]; norm_num
  refine ⟨⟨hWpos, hWneg⟩, ?_, ?_, ?_, ?_⟩
  · rw [hpos_eval]; linarith
  · rw [hneg_eval]; linarith
  · rw [hpos_eval, hneg_eval]; linarith
  · refine ⟨fun l a ↦ ?_, fun l a ↦ ?_⟩
    · fin_cases l
      · change (samplePosNet nIn).preAct Real.relu x 0 a ≠ 0
        rw [hpos_pre0 a]; linarith
      · change (samplePosNet nIn).preAct Real.relu x (0 : Fin 1).succ a ≠ 0
        rw [hpos_pre1 a]; linarith
    · fin_cases l
      · change (sampleNegNet nIn).preAct Real.relu x 0 a ≠ 0
        rw [hneg_pre0 a]; linarith
      · change (sampleNegNet nIn).preAct Real.relu x (0 : Fin 1).succ a ≠ 0
        rw [hneg_pre1 a]; linarith

/-- Non-vacuity witness on input dimension `3`: there exists a convex `IcnnPair 3` and input `x`
with nonzero `evalPos`, nonzero `evalNeg`, distinct `evalPos ≠ evalNeg`, and `IsSmoothAt x`. -/
theorem exists_icnnPair_convex_nontrivial :
    ∃ (p : IcnnPair 3) (x : Fin 3 → ℝ),
      p.IsConvex ∧ p.evalPos x ≠ 0 ∧ p.evalNeg x ≠ 0 ∧
        p.evalPos ≠ p.evalNeg ∧ p.evalPos x ≠ p.evalNeg x ∧ p.IsSmoothAt x := by
  let x : Fin 3 → ℝ := fun j ↦ (j.1 : ℝ) + 1
  have hx : ∀ j : Fin 3, 0 ≤ x j := fun j ↦ by positivity
  obtain ⟨hconv, hpos, hneg, hne_pt, hsmooth⟩ := sampleIcnnPair_props 3 x hx
  exact ⟨sampleIcnnPair 3, x, hconv, hpos, hneg, fun hfn ↦ hne_pt (congrFun hfn x),
    hne_pt, hsmooth⟩

/-- Non-vacuity witness for a `2`-step multi-step predictor family with past state dimension `2`:
both step networks are convex, evaluate to nonzero distinct components, are smooth at
`predictorInput z uSeq i`, and produce nonzero nominal predictions. -/
theorem exists_multiStep_icnnPair_family_fin2 :
    ∃ (nets : (i : Fin 2) → IcnnPair (2 + (i.1 + 1))) (z uSeq : Fin 2 → ℝ),
      ∀ i : Fin 2,
        (nets i).IsConvex ∧
        (nets i).evalPos (predictorInput z uSeq i) ≠ 0 ∧
        (nets i).evalNeg (predictorInput z uSeq i) ≠ 0 ∧
        (nets i).evalPos ≠ (nets i).evalNeg ∧
        (nets i).IsSmoothAt (predictorInput z uSeq i) ∧
        multiStepPredict nets z uSeq 0 i ≠ 0 := by
  let nets : (i : Fin 2) → IcnnPair (2 + (i.1 + 1)) := fun i ↦ sampleIcnnPair (2 + (i.1 + 1))
  let z : Fin 2 → ℝ := historyWindow 1 1 (fun t ↦ (t : ℝ) ^ 2 + 2) (fun t ↦ (t : ℝ) ^ 2 + 1) 0
  let uSeq : Fin 2 → ℝ := fun i ↦ if i.1 = 0 then 1 else 3
  refine ⟨nets, z, uSeq, fun i ↦ ?_⟩
  have hz : ∀ r : Fin 2, 0 ≤ z r := fun r ↦ by
    fin_cases r
    · change 0 ≤ z (Fin.castAdd 1 (0 : Fin 1))
      rw [show z (Fin.castAdd 1 (0 : Fin 1)) = ((0 - ((0 : Fin 1).1 : ℤ) : ℤ) : ℝ) ^ 2 + 2 from
        historyWindow_yPast 1 1 _ _ 0 0]
      exact add_nonneg (sq_nonneg _) (by norm_num)
    · change 0 ≤ z (Fin.natAdd 1 (0 : Fin 1))
      rw [show z (Fin.natAdd 1 (0 : Fin 1)) = ((0 - 1 - ((0 : Fin 1).1 : ℤ) : ℤ) : ℝ) ^ 2 + 1
        from historyWindow_uPast 1 1 _ _ 0 0]
      exact add_nonneg (sq_nonneg _) (by norm_num)
  have hx : ∀ k : Fin (2 + (i.1 + 1)), 0 ≤ predictorInput z uSeq i k := fun k ↦ by
    refine Fin.addCases (fun r ↦ ?_) (fun j ↦ ?_) k
    · simp only [predictorInput_left]; exact hz r
    · simp only [predictorInput_right, horizonSlice_apply, uSeq]; split_ifs <;> norm_num
  obtain ⟨hconv, hpos, hneg, hne_pt, hsmooth⟩ :=
    sampleIcnnPair_props (2 + (i.1 + 1)) (predictorInput z uSeq i) hx
  refine ⟨hconv, hpos, hneg, fun hfn ↦ hne_pt (congrFun hfn (predictorInput z uSeq i)), hsmooth,
    ?_⟩
  rw [multiStepPredict_zero_disturbance, IcnnPair.eval_apply]
  exact sub_ne_zero.mpr hne_pt

end Witnesses

end Dynamics

end Papers.arxiv_2504_00618
