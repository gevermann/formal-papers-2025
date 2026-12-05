module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dario Izzo, Sebastien Origer, Giacomo
   Acciarini, Francesco Biscani, "High-order expansion of Neural Ordinary Differential Equations
   flows", arXiv:2504.08769 (v1), https://arxiv.org/abs/2504.08769v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Dynamics.Flow.TimeDependent
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Dynamics.Flow.Variational

/-!
# SIREN Neural Architectures and NeuralODE Vector Fields

This module formalizes sinusoidal representation networks (SIRENs), min-max input normalization,
Sitzmann initialization bounds, smoothness (`C^∞` and `C^ω`), boundedness, global Lipschitz
regularity, and the NeuralODE vector fields studied by Izzo, Origer, Acciarini, and Biscani.

## Main declarations

* `SirenLayer`, `SirenLayer.eval`, `SirenLayer.paramCount`: single sinusoidal layer
  `φᵢ(xᵢ) = sin(ω₀ Wᵢ xᵢ + bᵢ)`.
* `SirenChain`, `SirenChain.eval`, `SirenChain.depth`, `SirenChain.paramCount`: nonempty hidden
  chain `φ_{n-1} ∘ ⋯ ∘ φ₀` of sinusoidal layers.
* `SirenNet`, `SirenNet.eval`, `SirenNet.paramCount`: full SIREN network
  `Φ(x) = Wₙ (φ_{n-1} ∘ ⋯ ∘ φ₀)(x) + bₙ`.
* `SirenLayerSpec`, `SirenShape`, `SirenSpec`, `SirenSpec.paramCount`, `SirenSpec.toSirenNet`,
  `SirenSpec.evalWithParams`: architecture specifications and smooth parameter unmarshaling.
* `sirenMinMaxNorm`, `sirenFirstInitBound`, `sirenHiddenInitBound`: affine min-max normalization
  to `[-1, 1]` and Sitzmann uniform initialization half-widths.
* Smoothness, boundedness, and global Lipschitz regularity: `SirenLayer.contDiff_eval`,
  `SirenChain.contDiff_eval`, `SirenNet.contDiff_eval`, `SirenSpec.contDiff_evalWithParams`,
  `SirenChain.norm_eval_le`, `SirenNet.exists_norm_eval_le`, and
  `SirenNet.exists_lipschitzWith_eval`.
* NeuralODE dynamics and use-case paradigms: `neuralOdeVecField`, `affineNeuralVecField` with
  global `C^∞` flow via `TauCeti.timeDependentFlow`, `neuralTotalHamiltonian`,
  `hamiltonianNeuralField` with exact energy conservation, `timeOptimalPontryaginH`,
  `switchingEventFun` with bang-bang optimality, `gcnetClosedLoopVecField`, and
  `sirenEventSurface`.

## Source correspondence

From `main.tex` (arXiv:2504.08769v1):

* Eq. (5) (`eq:SIREN`, lines 390–401): `SirenLayer`, `SirenChain`, `SirenNet`,
  `sirenMinMaxNorm`, `sirenFirstInitBound`, `sirenHiddenInitBound`.
* Eq. (1) (`eq:dyn`, lines 133–145): `neuralOdeVecField` and global flow existence for
  `affineNeuralVecField`.
* Lines 242, 247–252: `neuralTotalHamiltonian` and `hamiltonianNeuralField`.
* Lines 207, 230–235: `timeOptimalPontryaginH` and `switchingEventFun`.
* Lines 262–302: `gcnetClosedLoopVecField` and `sirenEventSurface`.
-/

@[expose] public section

open scoped ContDiff NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2504_08769

/-! ### SIREN Layer, Chain, and Full Network -/

section Architecture

/-- Single sinusoidal hidden layer `φᵢ(x) = sin(ω₀ Wᵢ x + bᵢ)` mapping `ℝ^{inDim}` to
`ℝ^{outDim}`. -/
@[ext]
structure SirenLayer (inDim outDim : ℕ) where
  /-- Weight matrix `W ∈ ℝ^{outDim × inDim}`. -/
  weight : Matrix (Fin outDim) (Fin inDim) ℝ
  /-- Bias vector `b ∈ ℝ^{outDim}`. -/
  bias : Fin outDim → ℝ

namespace SirenLayer

/-- Scalar parameter count `outDim * (inDim + 1)` of a `SirenLayer`. -/
def paramCount {inDim outDim : ℕ} (_L : SirenLayer inDim outDim) : ℕ := outDim * (inDim + 1)

lemma paramCount_def {inDim outDim : ℕ} (L : SirenLayer inDim outDim) :
    L.paramCount = outDim * (inDim + 1) := by rw [paramCount]

@[simp, grind =]
lemma paramCount_eq {inDim outDim : ℕ} (L : SirenLayer inDim outDim) :
    L.paramCount = outDim * (inDim + 1) := by rw [paramCount]

/-- Evaluation of a sinusoidal layer `φ(x) = sin(ω₀ W x + b)` with frequency scale `ω₀`. -/
noncomputable def eval {inDim outDim : ℕ} (ω₀ : ℝ) (L : SirenLayer inDim outDim)
    (x : TauCeti.CoordinateSpace inDim) : TauCeti.CoordinateSpace outDim :=
  WithLp.toLp 2 fun i : Fin outDim ↦
    Real.sin (ω₀ * (∑ j : Fin inDim, L.weight i j * x j) + L.bias i)

lemma eval_def {inDim outDim : ℕ} (ω₀ : ℝ) (L : SirenLayer inDim outDim)
    (x : TauCeti.CoordinateSpace inDim) :
    L.eval ω₀ x = WithLp.toLp 2 fun i : Fin outDim ↦
      Real.sin (ω₀ * (∑ j : Fin inDim, L.weight i j * x j) + L.bias i) := by rw [eval]

@[simp, grind =]
lemma eval_apply {inDim outDim : ℕ} (ω₀ : ℝ) (L : SirenLayer inDim outDim)
    (x : TauCeti.CoordinateSpace inDim) (i : Fin outDim) :
    L.eval ω₀ x i = Real.sin (ω₀ * (∑ j : Fin inDim, L.weight i j * x j) + L.bias i) := by
  rw [eval_def, PiLp.toLp_apply]

end SirenLayer

/-- Nonempty chain `φ_{n-1} ∘ ⋯ ∘ φ₀` of dimension-compatible sinusoidal hidden layers. -/
inductive SirenChain : ℕ → ℕ → Type
  /-- Single hidden layer `φ₀ : ℝ^m → ℝ^k`. -/
  | single {m k : ℕ} (layer : SirenLayer m k) : SirenChain m k
  /-- Append a sinusoidal layer `last : ℝ^k → ℝ^l` after a chain `init : ℝ^m → ℝ^k`. -/
  | cons {m k l : ℕ} (init : SirenChain m k) (last : SirenLayer k l) : SirenChain m l

namespace SirenChain

/-- Evaluation of a chain of sinusoidal hidden layers with shared frequency scale `ω₀`. -/
noncomputable def eval (ω₀ : ℝ) :
    {m k : ℕ} → SirenChain m k → TauCeti.CoordinateSpace m → TauCeti.CoordinateSpace k
  | _, _, .single L, x => L.eval ω₀ x
  | _, _, .cons c L, x => L.eval ω₀ (c.eval ω₀ x)

lemma eval_def (ω₀ : ℝ) {m k : ℕ} (c : SirenChain m k) (x : TauCeti.CoordinateSpace m) :
    c.eval ω₀ x = match m, k, c with
      | _, _, .single L => L.eval ω₀ x
      | _, _, .cons init last => last.eval ω₀ (init.eval ω₀ x) := by
  cases c <;> simp only [eval]

@[simp, grind =]
lemma eval_single (ω₀ : ℝ) {m k : ℕ} (L : SirenLayer m k) (x : TauCeti.CoordinateSpace m) :
    (single L).eval ω₀ x = L.eval ω₀ x := by simp only [eval]

@[simp, grind =]
lemma eval_cons (ω₀ : ℝ) {m k l : ℕ} (init : SirenChain m k) (last : SirenLayer k l)
    (x : TauCeti.CoordinateSpace m) :
    (cons init last).eval ω₀ x = last.eval ω₀ (init.eval ω₀ x) := by simp only [eval]

/-- Number of hidden sinusoidal layers (`≥ 1`) in a `SirenChain`. -/
def depth : {m k : ℕ} → SirenChain m k → ℕ
  | _, _, .single _ => 1
  | _, _, .cons c _ => c.depth + 1

lemma depth_def {m k : ℕ} (c : SirenChain m k) :
    c.depth = match m, k, c with
      | _, _, .single _ => 1
      | _, _, .cons init _ => init.depth + 1 := by
  cases c <;> simp only [depth]

@[simp, grind =]
lemma depth_single {m k : ℕ} (L : SirenLayer m k) : (single L).depth = 1 := by simp only [depth]

@[simp, grind =]
lemma depth_cons {m k l : ℕ} (init : SirenChain m k) (last : SirenLayer k l) :
    (cons init last).depth = init.depth + 1 := by simp only [depth]

/-- Every `SirenChain` has depth at least `1`. -/
lemma one_le_depth {m k : ℕ} (c : SirenChain m k) : 1 ≤ c.depth := by
  cases c with | single _ => rw [depth_single] | cons _ _ => rw [depth_cons]; omega

/-- Total number of scalar weights and biases in a `SirenChain`. -/
def paramCount : {m k : ℕ} → SirenChain m k → ℕ
  | _, _, .single L => L.paramCount
  | _, _, .cons c L => c.paramCount + L.paramCount

lemma paramCount_def {m k : ℕ} (c : SirenChain m k) :
    c.paramCount = match m, k, c with
      | _, _, .single L => L.paramCount
      | _, _, .cons init last => init.paramCount + last.paramCount := by
  cases c <;> simp only [paramCount]

@[simp, grind =]
lemma paramCount_single {m k : ℕ} (L : SirenLayer m k) :
    (single L).paramCount = L.paramCount := by simp only [paramCount]

@[simp, grind =]
lemma paramCount_cons {m k l : ℕ} (init : SirenChain m k) (last : SirenLayer k l) :
    (cons init last).paramCount = init.paramCount + last.paramCount := by simp only [paramCount]

end SirenChain

/-- Full SIREN neural network `Φ(x) = Wₙ (φ_{n-1} ∘ ⋯ ∘ φ₀)(x) + bₙ` mapping `ℝ^{inDim}` to
`ℝ^{outDim}` with frequency scale `ω₀` and hidden chain output dimension `hiddenDim`. -/
structure SirenNet (inDim outDim : ℕ) where
  /-- Output dimension of the last hidden sinusoidal layer. -/
  hiddenDim : ℕ
  /-- Frequency scaling factor `ω₀` applied to every hidden layer. -/
  ω₀ : ℝ
  /-- Nonempty chain of sinusoidal hidden layers. -/
  hidden : SirenChain inDim hiddenDim
  /-- Linear output weight matrix `Wₙ ∈ ℝ^{outDim × hiddenDim}`. -/
  outWeight : Matrix (Fin outDim) (Fin hiddenDim) ℝ
  /-- Output bias vector `bₙ ∈ ℝ^{outDim}`. -/
  outBias : Fin outDim → ℝ

namespace SirenNet

/-- Default SIREN frequency scaling factor `ω₀ = 30` from Sitzmann et al. -/
def defaultOmega0 : ℝ := 30

lemma defaultOmega0_def : defaultOmega0 = 30 := by rw [defaultOmega0]

/-- Evaluation of a full SIREN network `Φ(x) = Wₙ (φ_{n-1} ∘ ⋯ ∘ φ₀)(x) + bₙ`. -/
noncomputable def eval {inDim outDim : ℕ} (net : SirenNet inDim outDim)
    (x : TauCeti.CoordinateSpace inDim) : TauCeti.CoordinateSpace outDim :=
  WithLp.toLp 2 fun i : Fin outDim ↦
    (∑ j : Fin net.hiddenDim, net.outWeight i j * net.hidden.eval net.ω₀ x j) + net.outBias i

lemma eval_def {inDim outDim : ℕ} (net : SirenNet inDim outDim)
    (x : TauCeti.CoordinateSpace inDim) :
    net.eval x = WithLp.toLp 2 fun i : Fin outDim ↦
      (∑ j : Fin net.hiddenDim, net.outWeight i j * net.hidden.eval net.ω₀ x j) +
        net.outBias i := by rw [eval]

@[simp, grind =]
lemma eval_apply {inDim outDim : ℕ} (net : SirenNet inDim outDim)
    (x : TauCeti.CoordinateSpace inDim) (i : Fin outDim) :
    net.eval x i =
      (∑ j : Fin net.hiddenDim, net.outWeight i j * net.hidden.eval net.ω₀ x j) +
        net.outBias i := by rw [eval_def, PiLp.toLp_apply]

/-- Total number of scalar parameters of a `SirenNet`. -/
def paramCount {inDim outDim : ℕ} (net : SirenNet inDim outDim) : ℕ :=
  net.hidden.paramCount + outDim * (net.hiddenDim + 1)

lemma paramCount_def {inDim outDim : ℕ} (net : SirenNet inDim outDim) :
    net.paramCount = net.hidden.paramCount + outDim * (net.hiddenDim + 1) := by rw [paramCount]

@[simp, grind =]
lemma paramCount_eq {inDim outDim : ℕ} (net : SirenNet inDim outDim) :
    net.paramCount = net.hidden.paramCount + outDim * (net.hiddenDim + 1) := by rw [paramCount]

end SirenNet

end Architecture

/-! ### Parameterized Architecture Specifications and Flat Unmarshaling -/

section ParameterizedSpec

/-- Specification of a single sinusoidal layer with frequency scale `ω₀`. -/
@[ext]
structure SirenLayerSpec (inDim outDim : ℕ) where
  /-- Frequency scaling factor `ω₀`. -/
  ω₀ : ℝ

namespace SirenLayerSpec

/-- Scalar parameter count `outDim * (inDim + 1)` of a layer specification. -/
def paramCount {inDim outDim : ℕ} (_spec : SirenLayerSpec inDim outDim) : ℕ := outDim * (inDim + 1)

lemma paramCount_def {inDim outDim : ℕ} (spec : SirenLayerSpec inDim outDim) :
    spec.paramCount = outDim * (inDim + 1) := by rw [paramCount]

@[simp, grind =]
lemma paramCount_eq {inDim outDim : ℕ} (spec : SirenLayerSpec inDim outDim) :
    spec.paramCount = outDim * (inDim + 1) := by rw [paramCount]

end SirenLayerSpec

/-- Flat parameter index for weight entry `(i, j)` in a layer `ℝ^m → ℝ^k`. -/
def sirenWeightIdx (m : ℕ) {k : ℕ} (i : Fin k) (j : Fin m) : Fin (k * (m + 1)) :=
  ⟨i.1 * m + j.1, by have := i.2; have := j.2; nlinarith⟩

/-- Flat parameter index for bias entry `i` in a layer `ℝ^m → ℝ^k`. -/
def sirenBiasIdx (m : ℕ) {k : ℕ} (i : Fin k) : Fin (k * (m + 1)) :=
  ⟨k * m + i.1, by have := i.2; nlinarith⟩

/-- Unmarshal a flat vector `θ ∈ ℝ^{k (m + 1)}` into a `SirenLayer m k`. -/
def unmarshalSirenLayer {m k : ℕ} (θ : TauCeti.CoordinateSpace (k * (m + 1))) :
    SirenLayer m k where
  weight := Matrix.of fun i j ↦ θ (sirenWeightIdx m i j)
  bias := fun i ↦ θ (sirenBiasIdx m i)

lemma unmarshalSirenLayer_def {m k : ℕ} (θ : TauCeti.CoordinateSpace (k * (m + 1))) :
    unmarshalSirenLayer θ =
      ⟨Matrix.of fun i j ↦ θ (sirenWeightIdx m i j), fun i ↦ θ (sirenBiasIdx m i)⟩ := rfl

@[simp, grind =]
lemma unmarshalSirenLayer_weight {m k : ℕ} (θ : TauCeti.CoordinateSpace (k * (m + 1)))
    (i : Fin k) (j : Fin m) :
    (unmarshalSirenLayer θ).weight i j = θ (sirenWeightIdx m i j) := rfl

@[simp, grind =]
lemma unmarshalSirenLayer_bias {m k : ℕ} (θ : TauCeti.CoordinateSpace (k * (m + 1)))
    (i : Fin k) : (unmarshalSirenLayer θ).bias i = θ (sirenBiasIdx m i) := rfl

/-- Weightless inductive shape of a `SirenChain` with input dimension `m` specifying layer widths.
-/
inductive SirenShape (m : ℕ) : ℕ → Type
  /-- Single hidden layer of shape `m → k`. -/
  | single (k : ℕ) : SirenShape m k
  /-- Append a hidden layer of width `l` after a shape `m → k`. -/
  | cons {k : ℕ} (init : SirenShape m k) (l : ℕ) : SirenShape m l

namespace SirenShape

/-- Total scalar parameter count of a `SirenShape`. -/
def paramCount {m : ℕ} : {k : ℕ} → SirenShape m k → ℕ
  | k, single _ => k * (m + 1)
  | _, @cons _ k init l => init.paramCount + l * (k + 1)

lemma paramCount_def {m k : ℕ} (s : SirenShape m k) :
    s.paramCount = match k, s with
      | b, single _ => b * (m + 1)
      | _, @cons _ mid init l => init.paramCount + l * (mid + 1) := by
  cases s <;> rfl

@[simp, grind =]
lemma paramCount_single (m k : ℕ) : (single (m := m) k).paramCount = k * (m + 1) := rfl

@[simp, grind =]
lemma paramCount_cons {m k : ℕ} (init : SirenShape m k) (l : ℕ) :
    (cons init l).paramCount = init.paramCount + l * (k + 1) := rfl

/-- Unmarshal a flat parameter vector into a `SirenChain` of shape `s`. -/
def toSirenChain {m : ℕ} :
    {k : ℕ} → (s : SirenShape m k) → TauCeti.CoordinateSpace s.paramCount → SirenChain m k
  | _, single _, θ => SirenChain.single (unmarshalSirenLayer θ)
  | _, @cons _ k init l, θ =>
      SirenChain.cons
        (init.toSirenChain (WithLp.toLp 2 fun i ↦ θ (Fin.castAdd (l * (k + 1)) i)))
        (unmarshalSirenLayer (WithLp.toLp 2 fun i ↦ θ (Fin.natAdd init.paramCount i)))

@[simp, grind =]
lemma toSirenChain_single (m k : ℕ)
    (θ : TauCeti.CoordinateSpace (single (m := m) k).paramCount) :
    (single (m := m) k).toSirenChain θ = SirenChain.single (unmarshalSirenLayer θ) := rfl

@[simp, grind =]
lemma toSirenChain_cons {m k : ℕ} (init : SirenShape m k) (l : ℕ)
    (θ : TauCeti.CoordinateSpace (cons init l).paramCount) :
    (cons init l).toSirenChain θ =
      SirenChain.cons
        (init.toSirenChain (WithLp.toLp 2 fun i ↦ θ (Fin.castAdd (l * (k + 1)) i)))
        (unmarshalSirenLayer (WithLp.toLp 2 fun i ↦ θ (Fin.natAdd init.paramCount i))) := rfl

@[simp, grind =]
lemma paramCount_toSirenChain {m : ℕ} :
    {k : ℕ} → (s : SirenShape m k) → (θ : TauCeti.CoordinateSpace s.paramCount) →
      (s.toSirenChain θ).paramCount = s.paramCount
  | _, .single _, _ => by
    rw [toSirenChain_single, SirenChain.paramCount_single, SirenLayer.paramCount_eq,
      paramCount_single]
  | _, .cons init l, _ => by
    rw [toSirenChain_cons, SirenChain.paramCount_cons, SirenLayer.paramCount_eq,
      paramCount_toSirenChain init]
    rfl

end SirenShape

/-- Full weightless specification of a parameterized SIREN architecture `ℝ^{inDim} → ℝ^{outDim}`.
-/
structure SirenSpec (inDim outDim : ℕ) where
  /-- Output dimension of the last hidden layer. -/
  hiddenDim : ℕ
  /-- Frequency scaling factor `ω₀`. -/
  ω₀ : ℝ
  /-- Hidden-layer width specification. -/
  hiddenShape : SirenShape inDim hiddenDim

namespace SirenSpec

/-- Exact scalar parameter count of a SIREN specification. -/
def paramCount {inDim outDim : ℕ} (spec : SirenSpec inDim outDim) : ℕ :=
  spec.hiddenShape.paramCount + outDim * (spec.hiddenDim + 1)

lemma paramCount_def {inDim outDim : ℕ} (spec : SirenSpec inDim outDim) :
    spec.paramCount = spec.hiddenShape.paramCount + outDim * (spec.hiddenDim + 1) := rfl

@[simp, grind =]
lemma paramCount_eq {inDim outDim : ℕ} (spec : SirenSpec inDim outDim) :
    spec.paramCount = spec.hiddenShape.paramCount + outDim * (spec.hiddenDim + 1) := rfl

/-- Construct a `SirenNet` from a flat parameter vector `θ ∈ ℝ^{spec.paramCount}`. -/
def toSirenNet {inDim outDim : ℕ} (spec : SirenSpec inDim outDim)
    (θ : TauCeti.CoordinateSpace spec.paramCount) : SirenNet inDim outDim where
  hiddenDim := spec.hiddenDim
  ω₀ := spec.ω₀
  hidden :=
    spec.hiddenShape.toSirenChain
      (WithLp.toLp 2 fun i ↦ θ (Fin.castAdd (outDim * (spec.hiddenDim + 1)) i))
  outWeight := Matrix.of fun i j ↦
    θ (Fin.natAdd spec.hiddenShape.paramCount (sirenWeightIdx spec.hiddenDim i j))
  outBias := fun i ↦
    θ (Fin.natAdd spec.hiddenShape.paramCount (sirenBiasIdx spec.hiddenDim i))

lemma toSirenNet_def {inDim outDim : ℕ} (spec : SirenSpec inDim outDim)
    (θ : TauCeti.CoordinateSpace spec.paramCount) :
    spec.toSirenNet θ =
      { hiddenDim := spec.hiddenDim
        ω₀ := spec.ω₀
        hidden := spec.hiddenShape.toSirenChain
          (WithLp.toLp 2 fun i ↦ θ (Fin.castAdd (outDim * (spec.hiddenDim + 1)) i))
        outWeight := Matrix.of fun i j ↦
          θ (Fin.natAdd spec.hiddenShape.paramCount (sirenWeightIdx spec.hiddenDim i j))
        outBias := fun i ↦
          θ (Fin.natAdd spec.hiddenShape.paramCount (sirenBiasIdx spec.hiddenDim i)) } := rfl

@[grind =]
lemma paramCount_toSirenNet {inDim outDim : ℕ} (spec : SirenSpec inDim outDim)
    (θ : TauCeti.CoordinateSpace spec.paramCount) :
    (spec.toSirenNet θ).paramCount = spec.paramCount := by
  simp [toSirenNet]

/-- Parameterized evaluation `(θ, x) ↦ Φ_θ(x)` realizing the unmarshaled SIREN network. -/
noncomputable def evalWithParams {inDim outDim : ℕ} (spec : SirenSpec inDim outDim)
    (θ : TauCeti.CoordinateSpace spec.paramCount) (x : TauCeti.CoordinateSpace inDim) :
    TauCeti.CoordinateSpace outDim :=
  (spec.toSirenNet θ).eval x

lemma evalWithParams_def {inDim outDim : ℕ} (spec : SirenSpec inDim outDim)
    (θ : TauCeti.CoordinateSpace spec.paramCount) (x : TauCeti.CoordinateSpace inDim) :
    spec.evalWithParams θ x = (spec.toSirenNet θ).eval x := rfl

@[simp, grind =]
lemma evalWithParams_eq_toSirenNet_eval {inDim outDim : ℕ} (spec : SirenSpec inDim outDim)
    (θ : TauCeti.CoordinateSpace spec.paramCount) (x : TauCeti.CoordinateSpace inDim) :
    spec.evalWithParams θ x = (spec.toSirenNet θ).eval x := rfl

end SirenSpec

end ParameterizedSpec

/-! ### Min-Max Input Normalization and Sitzmann Initialization Bounds -/

section NormalizationAndInit

/-- Coordinatewise affine min-max normalization mapping `[lo i, hi i]` to `[-1, 1]`. -/
noncomputable def sirenMinMaxNorm {d : ℕ} (lo hi : Fin d → ℝ)
    (x : TauCeti.CoordinateSpace d) : TauCeti.CoordinateSpace d :=
  WithLp.toLp 2 fun i ↦ 2 * (x i - lo i) / (hi i - lo i) - 1

lemma sirenMinMaxNorm_def {d : ℕ} (lo hi : Fin d → ℝ) (x : TauCeti.CoordinateSpace d) :
    sirenMinMaxNorm lo hi x =
      WithLp.toLp 2 fun i ↦ 2 * (x i - lo i) / (hi i - lo i) - 1 := by rw [sirenMinMaxNorm]

@[simp, grind =]
lemma sirenMinMaxNorm_apply {d : ℕ} (lo hi : Fin d → ℝ)
    (x : TauCeti.CoordinateSpace d) (i : Fin d) :
    sirenMinMaxNorm lo hi x i = 2 * (x i - lo i) / (hi i - lo i) - 1 := by
  rw [sirenMinMaxNorm_def, PiLp.toLp_apply]

/-- At the lower endpoint `lo`, min-max normalization evaluates to `-1` when `lo < hi`. -/
lemma sirenMinMaxNorm_lo {d : ℕ} {lo hi : Fin d → ℝ} (h : ∀ i, lo i < hi i) (i : Fin d) :
    sirenMinMaxNorm lo hi (WithLp.toLp 2 lo) i = -1 := by
  rw [sirenMinMaxNorm_apply, PiLp.toLp_apply, sub_eq_iff_eq_add, neg_add_cancel,
    div_eq_iff (sub_ne_zero.mpr (h i).ne')]
  ring

/-- At the upper endpoint `hi`, min-max normalization evaluates to `1`. -/
lemma sirenMinMaxNorm_hi {d : ℕ} {lo hi : Fin d → ℝ} (h : ∀ i, lo i < hi i) (i : Fin d) :
    sirenMinMaxNorm lo hi (WithLp.toLp 2 hi) i = 1 := by
  have hne : hi i - lo i ≠ 0 := sub_ne_zero.mpr (h i).ne'
  simp only [sirenMinMaxNorm_apply]; field_simp [hne]; ring

/-- When `lo i < hi i` and `x i ∈ [lo i, hi i]` for all `i`, `sirenMinMaxNorm` maps every
coordinate into `[-1, 1]`. -/
theorem sirenMinMaxNorm_mem_Icc {d : ℕ} {lo hi : Fin d → ℝ} (h : ∀ i, lo i < hi i)
    {x : TauCeti.CoordinateSpace d} (hx : ∀ i, x i ∈ Set.Icc (lo i) (hi i)) (i : Fin d) :
    sirenMinMaxNorm lo hi x i ∈ Set.Icc (-1 : ℝ) 1 := by
  have hpos : 0 < hi i - lo i := sub_pos.mpr (h i)
  have hlo : 0 ≤ x i - lo i := sub_nonneg.mpr (hx i).1
  have hhi : x i - lo i ≤ hi i - lo i := sub_le_sub_right (hx i).2 (lo i)
  rw [sirenMinMaxNorm_apply, Set.mem_Icc]
  refine ⟨by linarith [show 0 ≤ 2 * (x i - lo i) / (hi i - lo i) by positivity], ?_⟩
  have hdiv : 2 * (x i - lo i) / (hi i - lo i) ≤ 2 := by rw [div_le_iff₀ hpos]; linarith
  linarith

/-- Min-max normalization is `C^k` (including `C^ω`) everywhere. -/
theorem contDiff_sirenMinMaxNorm {d : ℕ} (lo hi : Fin d → ℝ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (sirenMinMaxNorm lo hi) := by
  rw [show sirenMinMaxNorm lo hi = fun x ↦ WithLp.toLp 2 fun i ↦
      2 * (x i - lo i) / (hi i - lo i) - 1 from funext (sirenMinMaxNorm_def lo hi)]
  refine contDiff_piLp' 2 fun i ↦ ?_
  have hxi : ContDiff ℝ k fun x : TauCeti.CoordinateSpace d ↦ x i := contDiff_piLp_apply 2
  exact (((hxi.sub contDiff_const).const_smul (2 : ℝ)).div_const (hi i - lo i)).sub contDiff_const

/-- Sitzmann uniform weight initialization half-width `1 / m` for the first SIREN layer. -/
noncomputable def sirenFirstInitBound (m : ℕ) : ℝ := 1 / (m : ℝ)

lemma sirenFirstInitBound_def (m : ℕ) : sirenFirstInitBound m = 1 / (m : ℝ) := by
  rw [sirenFirstInitBound]

/-- Positivity of `sirenFirstInitBound m` for any positive fan-in `m ≥ 1`. -/
lemma sirenFirstInitBound_pos {m : ℕ} (hm : 1 ≤ m) : 0 < sirenFirstInitBound m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [sirenFirstInitBound_def]; positivity

/-- Sitzmann uniform weight initialization half-width `√(6 / m) / ω₀` for hidden SIREN layers. -/
noncomputable def sirenHiddenInitBound (m : ℕ) (ω₀ : ℝ) : ℝ := Real.sqrt (6 / (m : ℝ)) / ω₀

lemma sirenHiddenInitBound_def (m : ℕ) (ω₀ : ℝ) :
    sirenHiddenInitBound m ω₀ = Real.sqrt (6 / (m : ℝ)) / ω₀ := by rw [sirenHiddenInitBound]

/-- Positivity of `sirenHiddenInitBound m ω₀` for `m ≥ 1` and `ω₀ > 0`. -/
lemma sirenHiddenInitBound_pos {m : ℕ} (hm : 1 ≤ m) {ω₀ : ℝ} (hω : 0 < ω₀) :
    0 < sirenHiddenInitBound m ω₀ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [sirenHiddenInitBound_def]; exact div_pos (Real.sqrt_pos.mpr (by positivity)) hω

end NormalizationAndInit

/-! ### Smoothness, Boundedness, and Global Lipschitz Regularity -/

section Regularity

/-- A single SIREN layer is `C^k` (including `C^∞` and `C^ω`) everywhere. -/
theorem SirenLayer.contDiff_eval {inDim outDim : ℕ} (k : WithTop ℕ∞) (ω₀ : ℝ)
    (L : SirenLayer inDim outDim) : ContDiff ℝ k (L.eval ω₀) := by
  rw [show L.eval ω₀ = fun x ↦ WithLp.toLp 2 fun i ↦
      Real.sin (ω₀ * (∑ j : Fin inDim, L.weight i j * x j) + L.bias i) from
    funext (L.eval_def ω₀)]
  refine contDiff_piLp' 2 fun i ↦ ?_
  have hsum : ContDiff ℝ k fun x : TauCeti.CoordinateSpace inDim ↦
      ∑ j : Fin inDim, L.weight i j * x j :=
    ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_piLp_apply 2)
  exact ((contDiff_const.mul hsum).add contDiff_const).sin

/-- Every SIREN hidden chain is `C^k` (including `C^∞` and `C^ω`) everywhere. -/
theorem SirenChain.contDiff_eval {m k' : ℕ} (k : WithTop ℕ∞) (ω₀ : ℝ) (c : SirenChain m k') :
    ContDiff ℝ k (c.eval ω₀) := by
  induction c with
  | single L =>
    rw [show (single L).eval ω₀ = L.eval ω₀ from funext (eval_single ω₀ L)]
    exact L.contDiff_eval k ω₀
  | cons init last ih =>
    rw [show (cons init last).eval ω₀ = fun x ↦ last.eval ω₀ (init.eval ω₀ x) from
      funext (eval_cons ω₀ init last)]
    exact (last.contDiff_eval k ω₀).comp ih

/-- Every full SIREN network is `C^k` (including `C^∞` and `C^ω`) everywhere. -/
theorem SirenNet.contDiff_eval {inDim outDim : ℕ} (k : WithTop ℕ∞) (net : SirenNet inDim outDim) :
    ContDiff ℝ k net.eval := by
  rw [show net.eval = fun x ↦ WithLp.toLp 2 fun i ↦
      (∑ j : Fin net.hiddenDim, net.outWeight i j * net.hidden.eval net.ω₀ x j) + net.outBias i
    from funext net.eval_def]
  refine contDiff_piLp' 2 fun i ↦ ?_
  have hhid : ContDiff ℝ k (net.hidden.eval net.ω₀) := net.hidden.contDiff_eval k net.ω₀
  have hsum : ContDiff ℝ k fun x : TauCeti.CoordinateSpace inDim ↦
      ∑ j : Fin net.hiddenDim, net.outWeight i j * net.hidden.eval net.ω₀ x j :=
    ContDiff.sum fun j _ ↦ contDiff_const.mul ((contDiff_piLp_apply 2).comp hhid)
  exact hsum.add contDiff_const

private theorem contDiff_unmarshalSirenLayer_eval {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {m k' : ℕ} {κ : WithTop ℕ∞} (ω₀ : ℝ)
    {g : P → TauCeti.CoordinateSpace (k' * (m + 1))} {f : P → TauCeti.CoordinateSpace m}
    (hg : ContDiff ℝ κ g) (hf : ContDiff ℝ κ f) :
    ContDiff ℝ κ fun p ↦ (unmarshalSirenLayer (g p)).eval ω₀ (f p) := by
  have heq : (fun p ↦ (unmarshalSirenLayer (g p)).eval ω₀ (f p)) = fun p ↦
      WithLp.toLp 2 fun i : Fin k' ↦ Real.sin (ω₀ *
        (∑ j : Fin m, (g p) (sirenWeightIdx m i j) * (f p) j) + (g p) (sirenBiasIdx m i)) := by
    funext p; ext i; simp
  rw [heq]
  refine contDiff_piLp' 2 fun i ↦ ?_
  have hsum : ContDiff ℝ κ fun p : P ↦ ∑ j : Fin m, (g p) (sirenWeightIdx m i j) * (f p) j :=
    ContDiff.sum fun j _ ↦
      ((contDiff_piLp_apply 2 (i := sirenWeightIdx m i j)).comp hg).mul
        ((contDiff_piLp_apply 2 (i := j)).comp hf)
  exact ((contDiff_const.mul hsum).add
    ((contDiff_piLp_apply 2 (i := sirenBiasIdx m i)).comp hg)).sin

private theorem contDiff_sirenShape_eval {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {m : ℕ} {κ : WithTop ℕ∞} (ω₀ : ℝ) :
    {k' : ℕ} → (s : SirenShape m k') →
    {g : P → TauCeti.CoordinateSpace s.paramCount} → {f : P → TauCeti.CoordinateSpace m} →
    ContDiff ℝ κ g → ContDiff ℝ κ f →
    ContDiff ℝ κ fun p ↦ (s.toSirenChain (g p)).eval ω₀ (f p)
  | b, .single _, g, f, hg, hf => by
    have heq : (fun p ↦ ((SirenShape.single (m := m) b).toSirenChain (g p)).eval ω₀ (f p)) =
        fun p ↦ (unmarshalSirenLayer (g p)).eval ω₀ (f p) := by
      funext p; rw [SirenShape.toSirenChain_single, SirenChain.eval_single]
    rw [heq]
    exact contDiff_unmarshalSirenLayer_eval ω₀ hg hf
  | _, @SirenShape.cons _ mid init l, g, f, hg, hf => by
    have hg1 : ContDiff ℝ κ fun p : P ↦
        (WithLp.toLp 2 fun i ↦ g p (Fin.castAdd (l * (mid + 1)) i) :
          TauCeti.CoordinateSpace init.paramCount) := by
      refine contDiff_piLp' 2 fun i ↦ ?_
      change ContDiff ℝ κ fun p : P ↦ g p (Fin.castAdd (l * (mid + 1)) i)
      exact (contDiff_piLp_apply (E := fun _ : Fin (init.cons l).paramCount ↦ ℝ) 2
        (i := Fin.castAdd (l * (mid + 1)) i)).comp hg
    have hg2 : ContDiff ℝ κ fun p : P ↦
        (WithLp.toLp 2 fun i ↦ g p (Fin.natAdd init.paramCount i) :
          TauCeti.CoordinateSpace (l * (mid + 1))) := by
      refine contDiff_piLp' 2 fun i ↦ ?_
      change ContDiff ℝ κ fun p : P ↦ g p (Fin.natAdd init.paramCount i)
      exact (contDiff_piLp_apply (E := fun _ : Fin (init.cons l).paramCount ↦ ℝ) 2
        (i := Fin.natAdd init.paramCount i)).comp hg
    have hcons : ∀ p : P,
        ((init.cons l).toSirenChain (g p)).eval ω₀ (f p) =
          (unmarshalSirenLayer
            (WithLp.toLp 2 fun i ↦ g p (Fin.natAdd init.paramCount i))).eval ω₀
            ((init.toSirenChain
              (WithLp.toLp 2 fun i ↦ g p (Fin.castAdd (l * (mid + 1)) i))).eval ω₀ (f p)) :=
      fun p ↦ by rw [SirenShape.toSirenChain_cons, SirenChain.eval_cons]
    rw [funext hcons]
    exact contDiff_unmarshalSirenLayer_eval ω₀ hg2 (contDiff_sirenShape_eval ω₀ init hg1 hf)

/-- A parameterized SIREN network is jointly `C^k` (including `C^∞` and `C^ω`) in its parameters
and input vector. -/
theorem SirenSpec.contDiff_evalWithParams {inDim outDim : ℕ} (k : WithTop ℕ∞)
    (spec : SirenSpec inDim outDim) :
    ContDiff ℝ k (fun p : TauCeti.CoordinateSpace spec.paramCount × TauCeti.CoordinateSpace inDim ↦
      spec.evalWithParams p.1 p.2) := by
  have hfst : ContDiff ℝ k (fun p :
      TauCeti.CoordinateSpace spec.paramCount × TauCeti.CoordinateSpace inDim ↦ p.1) :=
    contDiff_fst
  have hθ : ContDiff ℝ k
      (fun p : TauCeti.CoordinateSpace spec.paramCount × TauCeti.CoordinateSpace inDim ↦
        (WithLp.toLp 2 fun i ↦ p.1 (Fin.castAdd (outDim * (spec.hiddenDim + 1)) i) :
          TauCeti.CoordinateSpace spec.hiddenShape.paramCount)) := by
    refine contDiff_piLp' 2 fun i ↦ ?_
    change ContDiff ℝ k fun p :
        TauCeti.CoordinateSpace spec.paramCount × TauCeti.CoordinateSpace inDim ↦
      p.1 (Fin.castAdd (outDim * (spec.hiddenDim + 1)) i)
    exact (contDiff_piLp_apply (E := fun _ : Fin spec.paramCount ↦ ℝ) 2
      (i := Fin.castAdd (outDim * (spec.hiddenDim + 1)) i)).comp hfst
  have hhid := contDiff_sirenShape_eval spec.ω₀ spec.hiddenShape hθ contDiff_snd
  have heq :
      (fun p : TauCeti.CoordinateSpace spec.paramCount × TauCeti.CoordinateSpace inDim ↦
        spec.evalWithParams p.1 p.2) =
      fun p ↦ WithLp.toLp 2 fun i : Fin outDim ↦
        (∑ j : Fin spec.hiddenDim,
          p.1 (Fin.natAdd spec.hiddenShape.paramCount (sirenWeightIdx spec.hiddenDim i j)) *
            (spec.hiddenShape.toSirenChain
              (WithLp.toLp 2 fun r ↦ p.1 (Fin.castAdd (outDim * (spec.hiddenDim + 1)) r))).eval
              spec.ω₀ p.2 j) +
          p.1 (Fin.natAdd spec.hiddenShape.paramCount (sirenBiasIdx spec.hiddenDim i)) := by
    funext p; ext i; simp [SirenNet.eval_apply, toSirenNet_def]
  rw [heq]
  refine contDiff_piLp' 2 fun i ↦ ?_
  have hsum : ContDiff ℝ k
      (fun p : TauCeti.CoordinateSpace spec.paramCount × TauCeti.CoordinateSpace inDim ↦
        ∑ j : Fin spec.hiddenDim,
          p.1 (Fin.natAdd spec.hiddenShape.paramCount (sirenWeightIdx spec.hiddenDim i j)) *
            (spec.hiddenShape.toSirenChain
              (WithLp.toLp 2 fun r ↦ p.1 (Fin.castAdd (outDim * (spec.hiddenDim + 1)) r))).eval
              spec.ω₀ p.2 j) :=
    ContDiff.sum fun j _ ↦
      ((contDiff_piLp_apply (E := fun _ : Fin spec.paramCount ↦ ℝ) 2
        (i := Fin.natAdd spec.hiddenShape.paramCount
          (sirenWeightIdx spec.hiddenDim i j))).comp hfst).mul
        ((contDiff_piLp_apply (E := fun _ : Fin spec.hiddenDim ↦ ℝ) 2 (i := j)).comp hhid)
  exact hsum.add
    ((contDiff_piLp_apply (E := fun _ : Fin spec.paramCount ↦ ℝ) 2
      (i := Fin.natAdd spec.hiddenShape.paramCount (sirenBiasIdx spec.hiddenDim i))).comp hfst)

/-- Every single sinusoidal layer has Euclidean output norm bounded by `√outDim`. -/
theorem SirenLayer.norm_eval_le {inDim outDim : ℕ} (ω₀ : ℝ) (L : SirenLayer inDim outDim)
    (x : TauCeti.CoordinateSpace inDim) : ‖L.eval ω₀ x‖ ≤ Real.sqrt outDim := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin outDim, ‖L.eval ω₀ x i‖ ^ 2
      ≤ ∑ _i : Fin outDim, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        rw [SirenLayer.eval_apply, Real.norm_eq_abs, sq_abs]; exact Real.sin_sq_le_one _
    _ = outDim := by simp

/-- Every SIREN hidden chain has Euclidean output norm bounded by `√hiddenDim`. -/
theorem SirenChain.norm_eval_le {inDim hiddenDim : ℕ} (ω₀ : ℝ) (c : SirenChain inDim hiddenDim)
    (x : TauCeti.CoordinateSpace inDim) : ‖c.eval ω₀ x‖ ≤ Real.sqrt hiddenDim := by
  cases c with
  | single L => rw [eval_single]; exact L.norm_eval_le ω₀ x
  | cons init last => rw [eval_cons]; exact last.norm_eval_le ω₀ (init.eval ω₀ x)

private lemma SirenChain.abs_eval_apply_le_one {inDim hiddenDim : ℕ} (ω₀ : ℝ)
    (c : SirenChain inDim hiddenDim) (x : TauCeti.CoordinateSpace inDim) (j : Fin hiddenDim) :
    |c.eval ω₀ x j| ≤ 1 := by
  cases c with
  | single L => rw [eval_single, SirenLayer.eval_apply]; exact Real.abs_sin_le_one _
  | cons init last => rw [eval_cons, SirenLayer.eval_apply]; exact Real.abs_sin_le_one _

/-- Every full SIREN network is globally bounded in Euclidean norm. -/
theorem SirenNet.exists_norm_eval_le {inDim outDim : ℕ} (net : SirenNet inDim outDim) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : TauCeti.CoordinateSpace inDim, ‖net.eval x‖ ≤ B := by
  let rowBound : Fin outDim → ℝ := fun i ↦
    (∑ j : Fin net.hiddenDim, |net.outWeight i j|) + |net.outBias i|
  refine ⟨Real.sqrt (∑ i : Fin outDim, rowBound i ^ 2), Real.sqrt_nonneg _, fun x ↦ ?_⟩
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Real.norm_eq_abs]
  have hcoord : |net.eval x i| ≤ rowBound i := by
    rw [SirenNet.eval_apply]
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (net.hidden.abs_eval_apply_le_one net.ω₀ x j)
  exact sq_le_sq' (by linarith [abs_nonneg (net.eval x i)]) hcoord

private lemma norm_toLp_le_of_coord_le {n : ℕ} {f c : Fin n → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hc : ∀ i, 0 ≤ c i) (hf : ∀ i, |f i| ≤ c i * r) :
    ‖WithLp.toLp 2 f‖ ≤ Real.sqrt (∑ i : Fin n, c i ^ 2) * r := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq hr,
    ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Real.sqrt_le_sqrt (by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [PiLp.toLp_apply, Real.norm_eq_abs, ← mul_pow]
    exact sq_le_sq' (by linarith [abs_nonneg (f i), mul_nonneg (hc i) hr]) (hf i))

/-- Every single sinusoidal layer is globally Lipschitz continuous. -/
theorem SirenLayer.exists_lipschitzWith_eval {inDim outDim : ℕ} (ω₀ : ℝ)
    (L : SirenLayer inDim outDim) : ∃ K : ℝ≥0, LipschitzWith K (L.eval ω₀) := by
  let c : Fin outDim → ℝ := fun i ↦ |ω₀| * ∑ j : Fin inDim, |L.weight i j|
  let K : ℝ≥0 := ⟨Real.sqrt (∑ i : Fin outDim, c i ^ 2), Real.sqrt_nonneg _⟩
  refine ⟨K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_eq_norm, show L.eval ω₀ x - L.eval ω₀ y =
      WithLp.toLp 2 (fun i ↦ L.eval ω₀ x i - L.eval ω₀ y i) from by ext i; simp]
  refine norm_toLp_le_of_coord_le dist_nonneg
    (fun i ↦ mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) fun i ↦ ?_
  have hsin := Real.lipschitzWith_sin.dist_le_mul
    (ω₀ * (∑ j : Fin inDim, L.weight i j * x j) + L.bias i)
    (ω₀ * (∑ j : Fin inDim, L.weight i j * y j) + L.bias i)
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hsin
  rw [SirenLayer.eval_apply, SirenLayer.eval_apply]
  refine hsin.trans ?_
  have hlin : (ω₀ * (∑ j, L.weight i j * x j) + L.bias i) -
      (ω₀ * (∑ j, L.weight i j * y j) + L.bias i) =
      ω₀ * ∑ j, L.weight i j * (x j - y j) := by
    rw [add_sub_add_right_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ (mul_sub _ _ _).symm
  rw [hlin, abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg ω₀)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul, dist_eq_norm]
  exact mul_le_mul_of_nonneg_left
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) j) (abs_nonneg _)

/-- Every SIREN hidden chain is globally Lipschitz continuous. -/
theorem SirenChain.exists_lipschitzWith_eval {m k : ℕ} (ω₀ : ℝ) (c : SirenChain m k) :
    ∃ K : ℝ≥0, LipschitzWith K (c.eval ω₀) := by
  induction c with
  | single L =>
    obtain ⟨K, hK⟩ := L.exists_lipschitzWith_eval ω₀
    exact ⟨K, by rwa [show (single L).eval ω₀ = L.eval ω₀ from funext (eval_single ω₀ L)]⟩
  | cons init last ih =>
    obtain ⟨K₁, hK₁⟩ := ih
    obtain ⟨K₂, hK₂⟩ := last.exists_lipschitzWith_eval ω₀
    exact ⟨K₂ * K₁, by
      rw [show (cons init last).eval ω₀ = fun x ↦ last.eval ω₀ (init.eval ω₀ x) from
        funext (eval_cons ω₀ init last)]
      exact hK₂.comp hK₁⟩

/-- Every full SIREN network is globally Lipschitz continuous. -/
theorem SirenNet.exists_lipschitzWith_eval {inDim outDim : ℕ} (net : SirenNet inDim outDim) :
    ∃ K : ℝ≥0, LipschitzWith K net.eval := by
  obtain ⟨K_hid, h_hid⟩ := net.hidden.exists_lipschitzWith_eval net.ω₀
  let outMap : TauCeti.CoordinateSpace net.hiddenDim → TauCeti.CoordinateSpace outDim :=
    fun y ↦ WithLp.toLp 2 fun i ↦
      (∑ j : Fin net.hiddenDim, net.outWeight i j * y j) + net.outBias i
  let c : Fin outDim → ℝ := fun i ↦ ∑ j : Fin net.hiddenDim, |net.outWeight i j|
  let K_out : ℝ≥0 := ⟨Real.sqrt (∑ i : Fin outDim, c i ^ 2), Real.sqrt_nonneg _⟩
  have h_out : LipschitzWith K_out outMap := by
    refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
    rw [dist_eq_norm, show outMap y - outMap z = WithLp.toLp 2 (fun i ↦ outMap y i - outMap z i)
      from by ext i; simp]
    refine norm_toLp_le_of_coord_le dist_nonneg
      (fun i ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun i ↦ ?_
    have hlin : outMap y i - outMap z i =
        ∑ j : Fin net.hiddenDim, net.outWeight i j * (y j - z j) := by
      simp only [outMap, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (mul_sub _ _ _).symm
    rw [hlin, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, dist_eq_norm]
    exact mul_le_mul_of_nonneg_left
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - z) j) (abs_nonneg _)
  have hcomp : net.eval = outMap ∘ net.hidden.eval net.ω₀ := by ext x i; simp [outMap]
  exact ⟨K_out * K_hid, hcomp ▸ h_out.comp h_hid⟩

end Regularity

/-! ### NeuralODE Dynamics and Four Application Paradigms -/

section NeuralODEDynamics

/-- Generic NeuralODE vector field `ẋ = f(x, p, N_{θ̃}(x), t)` with physical parameters `p` and
neural network parameters `θ̃`. -/
noncomputable def neuralOdeVecField {dx dp dy : ℕ} (spec : SirenSpec dx dy)
    (f : TauCeti.CoordinateSpace dx → TauCeti.CoordinateSpace dp →
      TauCeti.CoordinateSpace dy → ℝ → TauCeti.CoordinateSpace dx)
    (x : TauCeti.CoordinateSpace dx)
    (θ : TauCeti.CoordinateSpace dp × TauCeti.CoordinateSpace spec.paramCount) (t : ℝ) :
    TauCeti.CoordinateSpace dx :=
  f x θ.1 (spec.evalWithParams θ.2 x) t

lemma neuralOdeVecField_def {dx dp dy : ℕ} (spec : SirenSpec dx dy)
    (f : TauCeti.CoordinateSpace dx → TauCeti.CoordinateSpace dp →
      TauCeti.CoordinateSpace dy → ℝ → TauCeti.CoordinateSpace dx)
    (x : TauCeti.CoordinateSpace dx)
    (θ : TauCeti.CoordinateSpace dp × TauCeti.CoordinateSpace spec.paramCount) (t : ℝ) :
    neuralOdeVecField spec f x θ t = f x θ.1 (spec.evalWithParams θ.2 x) t := by
  rw [neuralOdeVecField]

@[simp, grind =]
lemma neuralOdeVecField_apply {dx dp dy : ℕ} (spec : SirenSpec dx dy)
    (f : TauCeti.CoordinateSpace dx → TauCeti.CoordinateSpace dp →
      TauCeti.CoordinateSpace dy → ℝ → TauCeti.CoordinateSpace dx)
    (x : TauCeti.CoordinateSpace dx)
    (θ : TauCeti.CoordinateSpace dp × TauCeti.CoordinateSpace spec.paramCount) (t : ℝ) :
    neuralOdeVecField spec f x θ t = f x θ.1 (spec.evalWithParams θ.2 x) t := by
  rw [neuralOdeVecField]

/-- When the outer dynamics `f` is jointly `C^k`, `neuralOdeVecField` is jointly `C^k` in state,
physical and neural parameters, and time. -/
theorem contDiff_neuralOdeVecField {dx dp dy : ℕ} (spec : SirenSpec dx dy)
    {f : TauCeti.CoordinateSpace dx → TauCeti.CoordinateSpace dp →
      TauCeti.CoordinateSpace dy → ℝ → TauCeti.CoordinateSpace dx} {k : WithTop ℕ∞}
    (hf : ContDiff ℝ k (fun q : TauCeti.CoordinateSpace dx × TauCeti.CoordinateSpace dp ×
      TauCeti.CoordinateSpace dy × ℝ ↦ f q.1 q.2.1 q.2.2.1 q.2.2.2)) :
    ContDiff ℝ k (fun q : TauCeti.CoordinateSpace dx ×
      (TauCeti.CoordinateSpace dp × TauCeti.CoordinateSpace spec.paramCount) × ℝ ↦
      neuralOdeVecField spec f q.1 q.2.1 q.2.2) := by
  have hnet : ContDiff ℝ k (fun q : TauCeti.CoordinateSpace dx ×
      (TauCeti.CoordinateSpace dp × TauCeti.CoordinateSpace spec.paramCount) × ℝ ↦
      spec.evalWithParams q.2.1.2 q.1) :=
    (spec.contDiff_evalWithParams k).comp
      ((contDiff_snd.comp (contDiff_fst.comp contDiff_snd)).prodMk contDiff_fst)
  convert hf.comp (contDiff_fst.prodMk ((contDiff_fst.comp (contDiff_fst.comp contDiff_snd)).prodMk
    (hnet.prodMk (contDiff_snd.comp contDiff_snd)))) using 1
  funext q; exact (neuralOdeVecField_apply spec f q.1 q.2.1 q.2.2).symm

/-- Autonomous affine-neural vector field `x ↦ A_lin x + B_lin (net.eval x)`. -/
noncomputable def affineNeuralVecField {n m : ℕ}
    (A_lin : TauCeti.CoordinateSpace n →L[ℝ] TauCeti.CoordinateSpace n)
    (B_lin : TauCeti.CoordinateSpace m →L[ℝ] TauCeti.CoordinateSpace n)
    (net : SirenNet n m) (x : TauCeti.CoordinateSpace n) : TauCeti.CoordinateSpace n :=
  A_lin x + B_lin (net.eval x)

lemma affineNeuralVecField_def {n m : ℕ}
    (A_lin : TauCeti.CoordinateSpace n →L[ℝ] TauCeti.CoordinateSpace n)
    (B_lin : TauCeti.CoordinateSpace m →L[ℝ] TauCeti.CoordinateSpace n)
    (net : SirenNet n m) (x : TauCeti.CoordinateSpace n) :
    affineNeuralVecField A_lin B_lin net x = A_lin x + B_lin (net.eval x) := by
  rw [affineNeuralVecField]

@[simp, grind =]
lemma affineNeuralVecField_apply {n m : ℕ}
    (A_lin : TauCeti.CoordinateSpace n →L[ℝ] TauCeti.CoordinateSpace n)
    (B_lin : TauCeti.CoordinateSpace m →L[ℝ] TauCeti.CoordinateSpace n)
    (net : SirenNet n m) (x : TauCeti.CoordinateSpace n) :
    affineNeuralVecField A_lin B_lin net x = A_lin x + B_lin (net.eval x) := by
  rw [affineNeuralVecField]

/-- An autonomous affine-neural vector field is `C^k` (including `C^ω`) everywhere. -/
theorem contDiff_affineNeuralVecField {n m : ℕ}
    (A_lin : TauCeti.CoordinateSpace n →L[ℝ] TauCeti.CoordinateSpace n)
    (B_lin : TauCeti.CoordinateSpace m →L[ℝ] TauCeti.CoordinateSpace n)
    (net : SirenNet n m) (k : WithTop ℕ∞) :
    ContDiff ℝ k (affineNeuralVecField A_lin B_lin net) := by
  rw [show affineNeuralVecField A_lin B_lin net = fun x ↦ A_lin x + B_lin (net.eval x) from
    funext (affineNeuralVecField_apply A_lin B_lin net)]
  exact A_lin.contDiff.add (B_lin.contDiff.comp (net.contDiff_eval k))

/-- An autonomous affine-neural vector field is globally Lipschitz continuous. -/
theorem exists_lipschitzWith_affineNeuralVecField {n m : ℕ}
    (A_lin : TauCeti.CoordinateSpace n →L[ℝ] TauCeti.CoordinateSpace n)
    (B_lin : TauCeti.CoordinateSpace m →L[ℝ] TauCeti.CoordinateSpace n)
    (net : SirenNet n m) :
    ∃ K : ℝ≥0, LipschitzWith K (affineNeuralVecField A_lin B_lin net) := by
  obtain ⟨K_net, h_net⟩ := net.exists_lipschitzWith_eval
  refine ⟨‖A_lin‖₊ + ‖B_lin‖₊ * K_net, ?_⟩
  rw [show affineNeuralVecField A_lin B_lin net = fun x ↦ A_lin x + B_lin (net.eval x) from
    funext (affineNeuralVecField_apply A_lin B_lin net)]
  exact A_lin.lipschitzWith.add (B_lin.lipschitzWith.comp h_net)

/-- The `TauCeti.timeDependentSuspension` of an autonomous affine-neural vector field is globally
Lipschitz and `C^ω` (`ContDiff ℝ ⊤`). -/
theorem affineNeuralSuspension_lipschitz_and_contDiff {n m : ℕ}
    (A_lin : TauCeti.CoordinateSpace n →L[ℝ] TauCeti.CoordinateSpace n)
    (B_lin : TauCeti.CoordinateSpace m →L[ℝ] TauCeti.CoordinateSpace n)
    (net : SirenNet n m) :
    (∃ K : ℝ≥0, LipschitzWith K (TauCeti.timeDependentSuspension
      (fun _ x ↦ affineNeuralVecField A_lin B_lin net x))) ∧
    ContDiff ℝ ⊤ (TauCeti.timeDependentSuspension
      (fun _ x ↦ affineNeuralVecField A_lin B_lin net x)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨K, hK⟩ := exists_lipschitzWith_affineNeuralVecField A_lin B_lin net
    refine ⟨K, LipschitzWith.of_dist_le_mul fun ⟨_, x₁⟩ ⟨_, x₂⟩ ↦ ?_⟩
    simp only [TauCeti.timeDependentSuspension_apply, Prod.dist_eq, dist_self,
      max_eq_right dist_nonneg]
    exact (hK.dist_le_mul x₁ x₂).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) K.2)
  · have hsusp : TauCeti.timeDependentSuspension
        (fun _ x ↦ affineNeuralVecField A_lin B_lin net x) =
        fun p : ℝ × TauCeti.CoordinateSpace n ↦
          ((1 : ℝ), affineNeuralVecField A_lin B_lin net p.2) :=
      funext fun p ↦ TauCeti.timeDependentSuspension_apply _ p.1 p.2
    rw [hsusp]
    exact contDiff_const.prodMk
      ((contDiff_affineNeuralVecField A_lin B_lin net ⊤).comp contDiff_snd)

/-- Every autonomous affine-neural system admits a unique global `C^∞` flow via
`TauCeti.timeDependentFlow`. -/
theorem affineNeural_global_smooth_flow {n m : ℕ}
    (A_lin : TauCeti.CoordinateSpace n →L[ℝ] TauCeti.CoordinateSpace n)
    (B_lin : TauCeti.CoordinateSpace m →L[ℝ] TauCeti.CoordinateSpace n)
    (net : SirenNet n m) :
    ∃ (K : ℝ≥0) (hv : LipschitzWith K (TauCeti.timeDependentSuspension
      (fun _ x ↦ affineNeuralVecField A_lin B_lin net x))),
      ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × TauCeti.CoordinateSpace n ↦
        TauCeti.timeDependentFlow (fun _ x ↦ affineNeuralVecField A_lin B_lin net x)
          hv p.1.1 p.1.2 p.2) ∧
      (∀ s t x, HasDerivAt
        (fun u ↦ TauCeti.timeDependentFlow
          (fun _ x ↦ affineNeuralVecField A_lin B_lin net x) hv s u x)
        (affineNeuralVecField A_lin B_lin net (TauCeti.timeDependentFlow
          (fun _ x ↦ affineNeuralVecField A_lin B_lin net x) hv s t x)) t) ∧
      (∀ {y : ℝ → TauCeti.CoordinateSpace n},
        (∀ t, HasDerivAt y (affineNeuralVecField A_lin B_lin net (y t)) t) →
        ∀ s t, y t = TauCeti.timeDependentFlow
          (fun _ x ↦ affineNeuralVecField A_lin B_lin net x) hv s t (y s)) := by
  obtain ⟨⟨K, hv⟩, _⟩ := affineNeuralSuspension_lipschitz_and_contDiff A_lin B_lin net
  refine ⟨K, hv, ?_, fun s t x ↦ TauCeti.hasDerivAt_timeDependentFlow _ hv s t x,
    fun hy s t ↦ TauCeti.eq_timeDependentFlow _ hv hy s t⟩
  rw [contDiff_infty]
  intro k
  exact (TauCeti.contDiff_timeDependentFlow hv k
    ((contDiff_affineNeuralVecField A_lin B_lin net (k + 1)).comp contDiff_snd)).of_le
    (by exact_mod_cast Nat.le_succ k)

/-! #### Hamiltonian NeuralODE -/

/-- Concatenate two coordinate vectors `q ∈ ℝ^{d₁}` and `p ∈ ℝ^{d₂}` into `ℝ^{d₁ + d₂}`. -/
def concatCoords {d₁ d₂ : ℕ} (q : TauCeti.CoordinateSpace d₁)
    (p : TauCeti.CoordinateSpace d₂) : TauCeti.CoordinateSpace (d₁ + d₂) :=
  WithLp.toLp 2 (Fin.append q p)

lemma concatCoords_def {d₁ d₂ : ℕ} (q : TauCeti.CoordinateSpace d₁)
    (p : TauCeti.CoordinateSpace d₂) :
    concatCoords q p = WithLp.toLp 2 (Fin.append q p) := by rw [concatCoords]

@[simp, grind =]
lemma concatCoords_castAdd {d₁ d₂ : ℕ} (q : TauCeti.CoordinateSpace d₁)
    (p : TauCeti.CoordinateSpace d₂) (i : Fin d₁) :
    concatCoords q p (Fin.castAdd d₂ i) = q i := by
  rw [concatCoords_def, PiLp.toLp_apply, Fin.append_left]

@[simp, grind =]
lemma concatCoords_natAdd {d₁ d₂ : ℕ} (q : TauCeti.CoordinateSpace d₁)
    (p : TauCeti.CoordinateSpace d₂) (j : Fin d₂) :
    concatCoords q p (Fin.natAdd d₁ j) = p j := by
  rw [concatCoords_def, PiLp.toLp_apply, Fin.append_right]

/-- Joint smoothness of coordinate concatenation `(q, p) ↦ concatCoords q p`. -/
theorem contDiff_concatCoords {d₁ d₂ : ℕ} (k : WithTop ℕ∞) :
    ContDiff ℝ k (fun qp : TauCeti.CoordinateSpace d₁ × TauCeti.CoordinateSpace d₂ ↦
      concatCoords qp.1 qp.2) := by
  have hfst : ContDiff ℝ k
      (fun qp : TauCeti.CoordinateSpace d₁ × TauCeti.CoordinateSpace d₂ ↦ qp.1) := contDiff_fst
  have hsnd : ContDiff ℝ k
      (fun qp : TauCeti.CoordinateSpace d₁ × TauCeti.CoordinateSpace d₂ ↦ qp.2) := contDiff_snd
  rw [show (fun qp : TauCeti.CoordinateSpace d₁ × TauCeti.CoordinateSpace d₂ ↦
      concatCoords qp.1 qp.2) = fun qp ↦ WithLp.toLp 2 (Fin.append qp.1 qp.2) from
    funext fun qp ↦ concatCoords_def qp.1 qp.2]
  refine contDiff_piLp' 2 fun i ↦ Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · simpa only [PiLp.toLp_apply, Fin.append_left] using
      show ContDiff ℝ k fun qp : TauCeti.CoordinateSpace d₁ × TauCeti.CoordinateSpace d₂ ↦
        qp.1 j from (contDiff_piLp_apply 2 (i := j)).comp hfst
  · simpa only [PiLp.toLp_apply, Fin.append_right] using
      show ContDiff ℝ k fun qp : TauCeti.CoordinateSpace d₁ × TauCeti.CoordinateSpace d₂ ↦
        qp.2 j from (contDiff_piLp_apply 2 (i := j)).comp hsnd

/-- Total Hamiltonian `H_total(q, p) = H_base(q, p) + N_H(q, p)` for a Hamiltonian NeuralODE. -/
noncomputable def neuralTotalHamiltonian {d : ℕ}
    (H_base : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℝ)
    (net_H : SirenNet (d + d) 1)
    (qp : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d) : ℝ :=
  H_base qp + (net_H.eval (concatCoords qp.1 qp.2)) 0

lemma neuralTotalHamiltonian_def {d : ℕ}
    (H_base : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℝ)
    (net_H : SirenNet (d + d) 1)
    (qp : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d) :
    neuralTotalHamiltonian H_base net_H qp =
      H_base qp + (net_H.eval (concatCoords qp.1 qp.2)) 0 := by rw [neuralTotalHamiltonian]

@[simp, grind =]
lemma neuralTotalHamiltonian_apply {d : ℕ}
    (H_base : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℝ)
    (net_H : SirenNet (d + d) 1)
    (qp : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d) :
    neuralTotalHamiltonian H_base net_H qp =
      H_base qp + (net_H.eval (concatCoords qp.1 qp.2)) 0 := by rw [neuralTotalHamiltonian]

/-- If `H_base` is `C^k`, then `neuralTotalHamiltonian H_base net_H` is `C^k`. -/
theorem contDiff_neuralTotalHamiltonian {d : ℕ}
    {H_base : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℝ}
    (net_H : SirenNet (d + d) 1) {k : WithTop ℕ∞} (hH : ContDiff ℝ k H_base) :
    ContDiff ℝ k (neuralTotalHamiltonian H_base net_H) := by
  have h0 : ContDiff ℝ k (fun y : TauCeti.CoordinateSpace 1 ↦ y 0) := contDiff_piLp_apply 2
  rw [show neuralTotalHamiltonian H_base net_H = fun qp ↦
      H_base qp + (net_H.eval (concatCoords qp.1 qp.2)) 0 from
    funext (neuralTotalHamiltonian_apply H_base net_H)]
  exact hH.add (h0.comp ((net_H.contDiff_eval k).comp (contDiff_concatCoords k)))

/-- Canonical Hamiltonian vector field `(∇_p H_total, -∇_q H_total)` computed via `fderiv` and
`InnerProductSpace.toDual.symm`. -/
noncomputable def hamiltonianNeuralField {d : ℕ}
    (H_base : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℝ)
    (net_H : SirenNet (d + d) 1)
    (qp : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d) :
    TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d :=
  let H := neuralTotalHamiltonian H_base net_H
  let toDualInv := (InnerProductSpace.toDual ℝ (TauCeti.CoordinateSpace d)).symm
  (toDualInv (fderiv ℝ (fun p' ↦ H (qp.1, p')) qp.2),
   -toDualInv (fderiv ℝ (fun q' ↦ H (q', qp.2)) qp.1))

lemma hamiltonianNeuralField_def {d : ℕ}
    (H_base : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℝ)
    (net_H : SirenNet (d + d) 1)
    (qp : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d) :
    hamiltonianNeuralField H_base net_H qp =
      ((InnerProductSpace.toDual ℝ (TauCeti.CoordinateSpace d)).symm
        (fderiv ℝ (fun p' ↦ neuralTotalHamiltonian H_base net_H (qp.1, p')) qp.2),
       -(InnerProductSpace.toDual ℝ (TauCeti.CoordinateSpace d)).symm
        (fderiv ℝ (fun q' ↦ neuralTotalHamiltonian H_base net_H (q', qp.2)) qp.1)) := by
  rw [hamiltonianNeuralField]

@[simp, grind =]
lemma hamiltonianNeuralField_apply {d : ℕ}
    (H_base : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℝ)
    (net_H : SirenNet (d + d) 1) (q p : TauCeti.CoordinateSpace d) :
    hamiltonianNeuralField H_base net_H (q, p) =
      ((InnerProductSpace.toDual ℝ (TauCeti.CoordinateSpace d)).symm
        (fderiv ℝ (fun p' ↦ neuralTotalHamiltonian H_base net_H (q, p')) p),
       -(InnerProductSpace.toDual ℝ (TauCeti.CoordinateSpace d)).symm
        (fderiv ℝ (fun q' ↦ neuralTotalHamiltonian H_base net_H (q', p)) q)) := by
  rw [hamiltonianNeuralField]

/-- When `H_base` is `C^{k + 1}`, the Hamiltonian NeuralODE vector field is `C^k`. -/
theorem contDiff_hamiltonianNeuralField {d : ℕ}
    {H_base : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℝ}
    (net_H : SirenNet (d + d) 1) {k : WithTop ℕ∞} (hH : ContDiff ℝ (k + 1) H_base) :
    ContDiff ℝ k (hamiltonianNeuralField H_base net_H) := by
  have hHtot := contDiff_neuralTotalHamiltonian net_H hH
  let toDualInvCLE :
      StrongDual ℝ (TauCeti.CoordinateSpace d) →L[ℝ] TauCeti.CoordinateSpace d :=
    (InnerProductSpace.toDual ℝ
      (TauCeti.CoordinateSpace d)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hdp : ContDiff ℝ k fun qp : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d ↦
      fderiv ℝ (fun p' ↦ neuralTotalHamiltonian H_base net_H (qp.1, p')) qp.2 :=
    (hHtot.comp (contDiff_fst.fst.prodMk contDiff_snd)).fderiv contDiff_snd le_rfl
  have hdq : ContDiff ℝ k fun qp : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d ↦
      fderiv ℝ (fun q' ↦ neuralTotalHamiltonian H_base net_H (q', qp.2)) qp.1 :=
    (hHtot.comp (contDiff_snd.prodMk contDiff_fst.snd)).fderiv contDiff_fst le_rfl
  rw [show hamiltonianNeuralField H_base net_H = fun qp ↦
      (toDualInvCLE (fderiv ℝ (fun p' ↦ neuralTotalHamiltonian H_base net_H (qp.1, p')) qp.2),
       -toDualInvCLE (fderiv ℝ (fun q' ↦ neuralTotalHamiltonian H_base net_H (q', qp.2)) qp.1))
    from funext (hamiltonianNeuralField_def H_base net_H)]
  exact (toDualInvCLE.contDiff.comp hdp).prodMk (toDualInvCLE.contDiff.comp hdq).neg

private lemma differentiableAt_neuralTotalHamiltonian {d : ℕ}
    {H_base : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℝ}
    (net_H : SirenNet (d + d) 1) {qp : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d}
    (hH : DifferentiableAt ℝ H_base qp) :
    DifferentiableAt ℝ (neuralTotalHamiltonian H_base net_H) qp := by
  have h0 : ContDiff ℝ 1 (fun y : TauCeti.CoordinateSpace 1 ↦ y 0) := contDiff_piLp_apply 2
  rw [show neuralTotalHamiltonian H_base net_H = fun x ↦
      H_base x + (net_H.eval (concatCoords x.1 x.2)) 0 from
    funext (neuralTotalHamiltonian_apply H_base net_H)]
  exact hH.add ((h0.comp ((net_H.contDiff_eval 1).comp (contDiff_concatCoords 1))).differentiable
    one_ne_zero qp)

private lemma fderiv_neuralTotalHamiltonian_apply_field {d : ℕ}
    {H_base : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℝ}
    (net_H : SirenNet (d + d) 1) {qp : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d}
    (hH : DifferentiableAt ℝ H_base qp) :
    fderiv ℝ (neuralTotalHamiltonian H_base net_H) qp
      (hamiltonianNeuralField H_base net_H qp) = 0 := by
  let H := neuralTotalHamiltonian H_base net_H
  have hdiff : DifferentiableAt ℝ H qp := differentiableAt_neuralTotalHamiltonian net_H hH
  have hfst : fderiv ℝ (fun q' ↦ H (q', qp.2)) qp.1 =
      (fderiv ℝ H qp).comp (ContinuousLinearMap.inl ℝ _ _) := by
    simpa only [Function.comp_def] using
      (hdiff.hasFDerivAt.comp qp.1 (hasFDerivAt_prodMk_left qp.1 qp.2)).fderiv
  have hsnd : fderiv ℝ (fun p' ↦ H (qp.1, p')) qp.2 =
      (fderiv ℝ H qp).comp (ContinuousLinearMap.inr ℝ _ _) := by
    simpa only [Function.comp_def] using
      (hdiff.hasFDerivAt.comp qp.2 (hasFDerivAt_prodMk_right qp.1 qp.2)).fderiv
  let gp := (InnerProductSpace.toDual ℝ (TauCeti.CoordinateSpace d)).symm
    (fderiv ℝ (fun p' ↦ H (qp.1, p')) qp.2)
  let gq := (InnerProductSpace.toDual ℝ (TauCeti.CoordinateSpace d)).symm
    (fderiv ℝ (fun q' ↦ H (q', qp.2)) qp.1)
  have hsplit : (gp, -gq) =
      ContinuousLinearMap.inl ℝ _ _ gp + ContinuousLinearMap.inr ℝ _ _ (-gq) := by ext <;> simp
  rw [hamiltonianNeuralField_def]
  change fderiv ℝ H qp (gp, -gq) = 0
  rw [hsplit, map_add, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
    ← hfst, ← hsnd,
    ← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := TauCeti.CoordinateSpace d)
      (y := fderiv ℝ (fun q' ↦ H (q', qp.2)) qp.1) (x := gp),
    ← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := TauCeti.CoordinateSpace d)
      (y := fderiv ℝ (fun p' ↦ H (qp.1, p')) qp.2) (x := -gq)]
  change ⟪gq, gp⟫_ℝ + ⟪gp, -gq⟫_ℝ = 0
  rw [inner_neg_right, real_inner_comm gq gp, add_neg_cancel]

/-- Exact energy conservation (pointwise): the time derivative of `neuralTotalHamiltonian` along
any solution of `hamiltonianNeuralField` is zero. -/
theorem hasDerivAt_neuralTotalHamiltonian_zero {d : ℕ}
    {H_base : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℝ}
    (net_H : SirenNet (d + d) 1)
    {γ : ℝ → TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d} {t : ℝ}
    (hγ : HasDerivAt γ (hamiltonianNeuralField H_base net_H (γ t)) t)
    (hH : DifferentiableAt ℝ H_base (γ t)) :
    HasDerivAt (fun s ↦ neuralTotalHamiltonian H_base net_H (γ s)) 0 t := by
  have hcomp := (differentiableAt_neuralTotalHamiltonian net_H hH).hasFDerivAt.comp_hasDerivAt t hγ
  rwa [fderiv_neuralTotalHamiltonian_apply_field net_H hH] at hcomp

/-- Exact energy conservation on intervals: `neuralTotalHamiltonian` is constant along any
integral curve of `hamiltonianNeuralField` on `Set.Icc a b`. -/
theorem neuralTotalHamiltonian_const_on_Icc {d : ℕ}
    {H_base : TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d → ℝ}
    (net_H : SirenNet (d + d) 1)
    {γ : ℝ → TauCeti.CoordinateSpace d × TauCeti.CoordinateSpace d} {a b : ℝ}
    (hγ : IsIntegralCurveOn γ (fun _ x ↦ hamiltonianNeuralField H_base net_H x) (Set.Icc a b))
    (hH : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ H_base (γ t))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc a b) (ht₂ : t₂ ∈ Set.Icc a b) :
    neuralTotalHamiltonian H_base net_H (γ t₁) = neuralTotalHamiltonian H_base net_H (γ t₂) := by
  rcases eq_or_lt_of_le (ht₁.1.trans ht₁.2) with hab | hab
  · have h1 : t₁ = a := le_antisymm (hab ▸ ht₁.2) ht₁.1
    have h2 : t₂ = a := le_antisymm (hab ▸ ht₂.2) ht₂.1
    rw [h1, h2]
  · have hderiv : ∀ t ∈ Set.Icc a b,
        HasDerivWithinAt (fun s ↦ neuralTotalHamiltonian H_base net_H (γ s)) 0
          (Set.Icc a b) t := fun t ht ↦ by
      have hcomp :=
        (differentiableAt_neuralTotalHamiltonian net_H (hH t ht)).hasFDerivAt.comp_hasDerivWithinAt
          t (hγ t ht)
      rwa [fderiv_neuralTotalHamiltonian_apply_field net_H (hH t ht)] at hcomp
    exact (convex_Icc a b).is_const_of_fderivWithin_eq_zero
      (fun t ht ↦ (hderiv t ht).hasFDerivWithinAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hderiv t ht).hasFDerivWithinAt.fderivWithin ((uniqueDiffOn_Icc hab) t ht)]
        ext; simp)
      ht₁ ht₂

/-! #### Pontryagin Bang-Bang Hunting-Control Switching Function -/

/-- Time-optimal Pontryagin Hamiltonian `H(x, λ, u) = 1 + ⟪λ, f₀(x) + u • g(x)⟫` for a
control-affine system with scalar control `u`. -/
noncomputable def timeOptimalPontryaginH {n : ℕ}
    (f₀ g : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (x lam : TauCeti.CoordinateSpace n) (u : ℝ) : ℝ :=
  1 + ⟪lam, f₀ x + u • g x⟫_ℝ

lemma timeOptimalPontryaginH_def {n : ℕ}
    (f₀ g : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (x lam : TauCeti.CoordinateSpace n) (u : ℝ) :
    timeOptimalPontryaginH f₀ g x lam u = 1 + ⟪lam, f₀ x + u • g x⟫_ℝ := by
  rw [timeOptimalPontryaginH]

@[simp, grind =]
lemma timeOptimalPontryaginH_apply {n : ℕ}
    (f₀ g : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (x lam : TauCeti.CoordinateSpace n) (u : ℝ) :
    timeOptimalPontryaginH f₀ g x lam u = 1 + ⟪lam, f₀ x⟫_ℝ + u * ⟪lam, g x⟫_ℝ := by
  rw [timeOptimalPontryaginH_def, inner_add_right, inner_smul_right, add_assoc]

/-- Pontryagin switching event function `S(x, λ) = ⟪λ, g(x)⟫` whose zeros locate bang-bang
switches of the optimal control. -/
noncomputable def switchingEventFun {n : ℕ}
    (g : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (x lam : TauCeti.CoordinateSpace n) : ℝ :=
  ⟪lam, g x⟫_ℝ

lemma switchingEventFun_def {n : ℕ}
    (g : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (x lam : TauCeti.CoordinateSpace n) :
    switchingEventFun g x lam = ⟪lam, g x⟫_ℝ := by rw [switchingEventFun]

@[simp, grind =]
lemma switchingEventFun_apply {n : ℕ}
    (g : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    (x lam : TauCeti.CoordinateSpace n) :
    switchingEventFun g x lam = ⟪lam, g x⟫_ℝ := by rw [switchingEventFun]

/-- When the control vector field `g` is `C^k`, `switchingEventFun` is jointly `C^k` in `(x, λ)`.
-/
theorem contDiff_switchingEventFun {n : ℕ}
    {g : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n}
    {k : WithTop ℕ∞} (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (fun p : TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace n ↦
      switchingEventFun g p.1 p.2) := by
  rw [show (fun p : TauCeti.CoordinateSpace n × TauCeti.CoordinateSpace n ↦
      switchingEventFun g p.1 p.2) = fun p ↦ ⟪p.2, g p.1⟫_ℝ from
    funext fun p ↦ switchingEventFun_apply g p.1 p.2]
  convert contDiff_snd.inner ℝ (hg.comp contDiff_fst) using 2
  rfl

/-- Exact bang-bang optimality for positive switching function: when `0 < switchingEventFun g x lam`
and `0 < u_max`, `u = 0` is the unique minimizer of `timeOptimalPontryaginH` on `[0, u_max]`. -/
theorem pontryagin_bang_zero_unique_min {n : ℕ}
    (f₀ g : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    {x lam : TauCeti.CoordinateSpace n} {u_max : ℝ} (hu_max : 0 < u_max)
    (hS : 0 < switchingEventFun g x lam) :
    (0 : ℝ) ∈ Set.Icc (0 : ℝ) u_max ∧
      (∀ u ∈ Set.Icc (0 : ℝ) u_max,
        timeOptimalPontryaginH f₀ g x lam 0 ≤ timeOptimalPontryaginH f₀ g x lam u) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) u_max,
        timeOptimalPontryaginH f₀ g x lam u = timeOptimalPontryaginH f₀ g x lam 0 → u = 0) := by
  rw [switchingEventFun_apply] at hS
  refine ⟨⟨le_rfl, hu_max.le⟩, fun u hu ↦ ?_, fun u _ heq ↦ ?_⟩
  · simp only [timeOptimalPontryaginH_apply, zero_mul, add_zero, le_add_iff_nonneg_right]
    exact mul_nonneg hu.1 hS.le
  · simp only [timeOptimalPontryaginH_apply, zero_mul, add_zero, add_eq_left] at heq
    exact (mul_eq_zero.mp heq).resolve_right hS.ne'

/-- Exact bang-bang optimality for negative switching function: when `switchingEventFun g x lam < 0`
and `0 < u_max`, `u = u_max` is the unique minimizer of `timeOptimalPontryaginH` on `[0, u_max]`.
-/
theorem pontryagin_bang_max_unique_min {n : ℕ}
    (f₀ g : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n)
    {x lam : TauCeti.CoordinateSpace n} {u_max : ℝ} (hu_max : 0 < u_max)
    (hS : switchingEventFun g x lam < 0) :
    u_max ∈ Set.Icc (0 : ℝ) u_max ∧
      (∀ u ∈ Set.Icc (0 : ℝ) u_max,
        timeOptimalPontryaginH f₀ g x lam u_max ≤ timeOptimalPontryaginH f₀ g x lam u) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) u_max,
        timeOptimalPontryaginH f₀ g x lam u = timeOptimalPontryaginH f₀ g x lam u_max →
          u = u_max) := by
  rw [switchingEventFun_apply] at hS
  refine ⟨⟨hu_max.le, le_rfl⟩, fun u hu ↦ ?_, fun u _ heq ↦ ?_⟩
  · simp only [timeOptimalPontryaginH_apply]
    have hmul : u_max * ⟪lam, g x⟫_ℝ ≤ u * ⟪lam, g x⟫_ℝ :=
      mul_le_mul_of_nonpos_right hu.2 hS.le
    linarith
  · simp only [timeOptimalPontryaginH_apply] at heq
    exact mul_right_cancel₀ hS.ne (add_left_cancel heq)

/-! #### Closed-Loop G&CNET State-Feedback and Neural Event Surfaces -/

/-- Closed-loop G&CNET vector field `x ↦ f_plant(x, net_ctrl(x))`. -/
noncomputable def gcnetClosedLoopVecField {nx nu : ℕ}
    (f_plant : TauCeti.CoordinateSpace nx → TauCeti.CoordinateSpace nu →
      TauCeti.CoordinateSpace nx)
    (net_ctrl : SirenNet nx nu) (x : TauCeti.CoordinateSpace nx) :
    TauCeti.CoordinateSpace nx :=
  f_plant x (net_ctrl.eval x)

lemma gcnetClosedLoopVecField_def {nx nu : ℕ}
    (f_plant : TauCeti.CoordinateSpace nx → TauCeti.CoordinateSpace nu →
      TauCeti.CoordinateSpace nx)
    (net_ctrl : SirenNet nx nu) (x : TauCeti.CoordinateSpace nx) :
    gcnetClosedLoopVecField f_plant net_ctrl x = f_plant x (net_ctrl.eval x) := by
  rw [gcnetClosedLoopVecField]

@[simp, grind =]
lemma gcnetClosedLoopVecField_apply {nx nu : ℕ}
    (f_plant : TauCeti.CoordinateSpace nx → TauCeti.CoordinateSpace nu →
      TauCeti.CoordinateSpace nx)
    (net_ctrl : SirenNet nx nu) (x : TauCeti.CoordinateSpace nx) :
    gcnetClosedLoopVecField f_plant net_ctrl x = f_plant x (net_ctrl.eval x) := by
  rw [gcnetClosedLoopVecField]

/-- When `f_plant` is jointly `C^k`, the closed-loop G&CNET vector field is `C^k`. -/
theorem contDiff_gcnetClosedLoopVecField {nx nu : ℕ}
    {f_plant : TauCeti.CoordinateSpace nx → TauCeti.CoordinateSpace nu →
      TauCeti.CoordinateSpace nx}
    (net_ctrl : SirenNet nx nu) {k : WithTop ℕ∞}
    (hf : ContDiff ℝ k (fun p : TauCeti.CoordinateSpace nx × TauCeti.CoordinateSpace nu ↦
      f_plant p.1 p.2)) :
    ContDiff ℝ k (gcnetClosedLoopVecField f_plant net_ctrl) := by
  rw [show gcnetClosedLoopVecField f_plant net_ctrl = fun x ↦ f_plant x (net_ctrl.eval x) from
    funext (gcnetClosedLoopVecField_apply f_plant net_ctrl)]
  exact hf.comp (contDiff_id.prodMk (net_ctrl.contDiff_eval k))

/-- Scalar neural event surface `e(x) = (net_ev(x))₀` represented by a scalar-output SIREN. -/
noncomputable def sirenEventSurface {n : ℕ} (net_ev : SirenNet n 1)
    (x : TauCeti.CoordinateSpace n) : ℝ :=
  (net_ev.eval x) 0

lemma sirenEventSurface_def {n : ℕ} (net_ev : SirenNet n 1) (x : TauCeti.CoordinateSpace n) :
    sirenEventSurface net_ev x = (net_ev.eval x) 0 := by rw [sirenEventSurface]

@[simp, grind =]
lemma sirenEventSurface_apply {n : ℕ} (net_ev : SirenNet n 1) (x : TauCeti.CoordinateSpace n) :
    sirenEventSurface net_ev x = (net_ev.eval x) 0 := by rw [sirenEventSurface]

/-- Every scalar SIREN event surface is `C^k` (including `C^ω`) everywhere. -/
theorem contDiff_sirenEventSurface {n : ℕ} (net_ev : SirenNet n 1) (k : WithTop ℕ∞) :
    ContDiff ℝ k (sirenEventSurface net_ev) := by
  have h0 : ContDiff ℝ k (fun y : TauCeti.CoordinateSpace 1 ↦ y 0) := contDiff_piLp_apply 2
  rw [show sirenEventSurface net_ev = fun x ↦ (net_ev.eval x) 0 from
    funext (sirenEventSurface_apply net_ev)]
  exact h0.comp (net_ev.contDiff_eval k)

/-- Every scalar SIREN event surface is `C^ω` (`ContDiff ℝ ⊤`). -/
theorem contDiff_top_sirenEventSurface {n : ℕ} (net_ev : SirenNet n 1) :
    ContDiff ℝ ⊤ (sirenEventSurface net_ev) :=
  contDiff_sirenEventSurface net_ev ⊤

/-! #### Benchmark Architecture Witness -/

/-- Benchmark SIREN specification (`2 → 4 → 2` with `ω₀ = 30`) having `22` scalar parameters. -/
def benchmarkSirenSpec : SirenSpec 2 2 where
  hiddenDim := 4
  ω₀ := SirenNet.defaultOmega0
  hiddenShape := SirenShape.single 4

/-- Exact scalar parameter count `22` for `benchmarkSirenSpec`. -/
lemma benchmarkSirenSpec_paramCount : benchmarkSirenSpec.paramCount = 22 := by
  rw [SirenSpec.paramCount_def, benchmarkSirenSpec]
  simp

end NeuralODEDynamics

end Papers.arxiv_2504_08769
