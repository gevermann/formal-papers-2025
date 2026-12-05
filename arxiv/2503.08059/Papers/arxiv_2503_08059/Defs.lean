module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Li, Chengli Zhao, Xue Zhang, Xiaojun
   Duan, "Symbolic Neural Ordinary Differential Equations", arXiv:2503.08059 (v1),
   https://arxiv.org/abs/2503.08059. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Symbolic Neural Ordinary Differential Equations: Core Definitions

Core structures and definitions for Symbolic Neural Ordinary Differential Equations (SNODEs),
including the multi-layer Symbolic Neural Network (`SymNet`) with Hadamard product layers,
the composite vector field (`SnodeVectorField`) combining `SymNet` and a general residual
neural network (`GeNN`), the continuous-depth `ODESolve` trajectory predicate (`IsSnodeSolution`),
Euler/RK4 numerical steps, and the three-stage training loss functionals.

## Main declarations

* `SymNet`: A $K$-layer symbolic neural network mapping $\mathbb{R}^{m_1} \to \mathbb{R}^{d}$
  via recursive Hadamard product augmentation $\bm{L}_{k+1} = [\bm{\psi}_k \odot \bm{\phi}_k,
  \bm{L}_k^\top]^\top$ where $[\bm{\psi}_k, \bm{\phi}_k]^\top = \bm{W}_k \bm{L}_k + \bm{b}_k$,
  followed by an affine readout $\bm{W}_{K+1} \bm{L}_{K+1} + \bm{b}_{K+1}$.
* `SnodeVectorField`: The composite vector field $\hat{\bm{F}} = \hat{\bm{F}}_1 + \hat{\bm{F}}_2$
  combining a symbolic network $\hat{\bm{F}}_1$ and a general feedforward network $\hat{\bm{F}}_2$.
* `IsSnodeSolution`: Continuous-depth solution of $\partial_t \bm{s} = \hat{\bm{F}}(\bm{s}, \bm{u},
  t)$ with initial condition $\bm{s}(\bm{x}, t_0) = \bm{s}_0(\bm{x})$.
* `eulerStep`, `rk4Step`: Discrete numerical integration steps for `ODESolve`.
* `flowMatchingLoss`, `odeTrajectoryLoss`, `residualTrajectoryLoss`: Three-stage training
  objectives $\mathcal{L}_1, \mathcal{L}_2, \mathcal{L}_3$ with $L^1$ sparsity regularization.

## Source correspondence

* Section 2 (Euler discretization of ResNet / NODE) and Section 3.1, Eqs. `(eq_general)`,
  `(E_ODEsolve)`, `(E_symbol)`, Figure 1 (confirming readout index $n = K + 1$ for the readout
  expression $\bm{W}_n \bm{L}_n + \bm{b}_n$ in Theorem 1, line 320 of
  `Formatting-Instructions-LaTeX-2025.tex`), and Section 3.2 (three-stage losses
  $\mathcal{L}_1, \mathcal{L}_2, \mathcal{L}_3$) in
  `Formatting-Instructions-LaTeX-2025.tex` (`arXiv:2503.08059v1`).
-/

public section

namespace Papers.arxiv_2503_08059

open NeuralNetwork

/-- Single Hadamard-augmented symbolic hidden layer: given an input dimension `inDim` and a
multiplication width `width`, an affine layer `affine : AffineLayer inDim (width + width)` computes
`[ψ, φ]ᵀ = W L + b` and prepends the elementwise product `ψ ⊙ φ` to `L`, yielding output
dimension `width + inDim`. -/
@[ext]
structure SymNetLayer (inDim width : ℕ) where
  /-- Joint affine map producing `[ψ, φ]ᵀ ∈ ℝ^{width + width}` from `L ∈ ℝ^{inDim}`. -/
  affine : AffineLayer inDim (width + width)

namespace SymNetLayer

/-- Left factor `ψ ∈ ℝ^{width}` extracted from the first `width` entries of `affine.eval x`. -/
def leftFactor {inDim width : ℕ} (layer : SymNetLayer inDim width)
    (x : Fin inDim → ℝ) (i : Fin width) : ℝ :=
  layer.affine.eval x (Fin.castAdd width i)

@[simp, grind =]
lemma leftFactor_apply {inDim width : ℕ} (layer : SymNetLayer inDim width)
    (x : Fin inDim → ℝ) (i : Fin width) :
    layer.leftFactor x i = layer.affine.eval x (Fin.castAdd width i) := by
  rfl

/-- Right factor `φ ∈ ℝ^{width}` extracted from the last `width` entries of `affine.eval x`. -/
def rightFactor {inDim width : ℕ} (layer : SymNetLayer inDim width)
    (x : Fin inDim → ℝ) (i : Fin width) : ℝ :=
  layer.affine.eval x (Fin.natAdd width i)

@[simp, grind =]
lemma rightFactor_apply {inDim width : ℕ} (layer : SymNetLayer inDim width)
    (x : Fin inDim → ℝ) (i : Fin width) :
    layer.rightFactor x i = layer.affine.eval x (Fin.natAdd width i) := by
  rfl

/-- Forward evaluation of a single symbolic layer:
`L_{k+1} = [ψ_k ⊙ φ_k, L_kᵀ]ᵀ ∈ ℝ^{width + inDim}`. -/
def eval {inDim width : ℕ} (layer : SymNetLayer inDim width)
    (x : Fin inDim → ℝ) : Fin (width + inDim) → ℝ :=
  Fin.append (fun i : Fin width ↦ layer.leftFactor x i * layer.rightFactor x i) x

@[simp, grind =]
lemma eval_castAdd {inDim width : ℕ} (layer : SymNetLayer inDim width)
    (x : Fin inDim → ℝ) (i : Fin width) :
    layer.eval x (Fin.castAdd inDim i) = layer.leftFactor x i * layer.rightFactor x i := by
  simp [eval]

@[simp, grind =]
lemma eval_natAdd {inDim width : ℕ} (layer : SymNetLayer inDim width)
    (x : Fin inDim → ℝ) (j : Fin inDim) :
    layer.eval x (Fin.natAdd width j) = x j := by
  simp [eval]

/-- Continuity of a single symbolic layer evaluation. -/
theorem continuous_eval {inDim width : ℕ} (layer : SymNetLayer inDim width) :
    Continuous layer.eval := by
  refine continuous_pi fun idx ↦ ?_
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
  · simp only [eval_castAdd]
    have h1 : Continuous fun x ↦ layer.affine.eval x (Fin.castAdd width i) :=
      (continuous_apply (Fin.castAdd width i)).comp layer.affine.continuous_eval
    have h2 : Continuous fun x ↦ layer.affine.eval x (Fin.natAdd width i) :=
      (continuous_apply (Fin.natAdd width i)).comp layer.affine.continuous_eval
    exact h1.mul h2
  · simp only [eval_natAdd]
    exact continuous_apply j

end SymNetLayer

/-- Inductive stack of `K` symbolic Hadamard-product layers mapping `Fin inDim → ℝ` to
`Fin outDim → ℝ`. -/
inductive SymNetChain : ℕ → ℕ → ℕ → Type
  | nil {m : ℕ} : SymNetChain 0 m m
  | snoc {k m mid w : ℕ} (prev : SymNetChain k m mid) (last : SymNetLayer mid w) :
      SymNetChain (k + 1) m (w + mid)

namespace SymNetChain

/-- Forward evaluation of a `K`-layer symbolic stack `L_1 ↦ L_{K+1}`. -/
def eval {k m n : ℕ} : SymNetChain k m n → (Fin m → ℝ) → (Fin n → ℝ)
  | .nil, x => x
  | .snoc prev last, x => last.eval (prev.eval x)

@[simp, grind =]
lemma eval_nil {m : ℕ} (x : Fin m → ℝ) : (SymNetChain.nil (m := m)).eval x = x := by
  rfl

@[simp, grind =]
lemma eval_snoc {k m mid w : ℕ} (prev : SymNetChain k m mid) (last : SymNetLayer mid w)
    (x : Fin m → ℝ) :
    (prev.snoc last).eval x = last.eval (prev.eval x) := by
  rfl

/-- Every `SymNetChain` defines a continuous map `(Fin m → ℝ) → (Fin n → ℝ)`. -/
theorem continuous_eval {k m n : ℕ} (c : SymNetChain k m n) : Continuous c.eval := by
  induction c with
  | nil => exact continuous_id
  | snoc prev last ih => exact last.continuous_eval.comp ih

end SymNetChain

/-- A complete `K`-layer Symbolic Neural Network (`SymNet`) mapping `ℝ^{inDim}` to `ℝ^{outDim}`
via `K` symbolic multiplication layers followed by an affine readout `W_{K+1} L_{K+1} + b_{K+1}`. -/
structure SymNet (inDim outDim : ℕ) where
  /-- Number `K` of symbolic multiplication layers. -/
  depth : ℕ
  /-- Dimension of the final symbolic feature layer `L_{K+1}`. -/
  topDim : ℕ
  /-- Stack of `K` Hadamard-augmented symbolic layers. -/
  layers : SymNetChain depth inDim topDim
  /-- Affine readout layer `W_{K+1} L_{K+1} + b_{K+1}`. -/
  readout : AffineLayer topDim outDim

namespace SymNet

/-- Full forward evaluation `x ↦ readout.eval (layers.eval x)` of a `SymNet`. -/
def eval {inDim outDim : ℕ} (net : SymNet inDim outDim) (x : Fin inDim → ℝ) :
    Fin outDim → ℝ :=
  net.readout.eval (net.layers.eval x)

lemma eval_def {inDim outDim : ℕ} (net : SymNet inDim outDim) (x : Fin inDim → ℝ) :
    net.eval x = net.readout.eval (net.layers.eval x) := by
  rfl

lemma eval_apply {inDim outDim : ℕ} (net : SymNet inDim outDim) (x : Fin inDim → ℝ) :
    net.eval x = net.readout.eval (net.layers.eval x) := by
  rfl

/-- Continuity of `SymNet.eval`. -/
theorem continuous_eval {inDim outDim : ℕ} (net : SymNet inDim outDim) :
    Continuous net.eval :=
  net.readout.continuous_eval.comp net.layers.continuous_eval

/-- A depth-`0` `SymNet` consisting solely of an affine readout `W_1 L_1 + b_1`. -/
def ofAffine {inDim outDim : ℕ} (A : AffineLayer inDim outDim) : SymNet inDim outDim where
  depth := 0
  topDim := inDim
  layers := .nil
  readout := A

@[simp, grind =]
lemma depth_ofAffine {inDim outDim : ℕ} (A : AffineLayer inDim outDim) :
    (ofAffine A).depth = 0 := by
  rfl

@[simp, grind =]
lemma eval_ofAffine {inDim outDim : ℕ} (A : AffineLayer inDim outDim) (x : Fin inDim → ℝ) :
    (ofAffine A).eval x = A.eval x := by
  rfl

/-- Appending one symbolic multiplication layer of width `w` to an existing `SymNet` while
preserving its output function via zero weights on the new coordinates. -/
def extendZero {inDim outDim : ℕ} (net : SymNet inDim outDim) (w : ℕ) :
    SymNet inDim outDim where
  depth := net.depth + 1
  topDim := w + net.topDim
  layers := net.layers.snoc ⟨{ weight := 0, bias := 0 }⟩
  readout := {
    weight := Matrix.of fun i j ↦
      Fin.addCases (fun _ ↦ 0) (fun j₀ ↦ net.readout.weight i j₀) j
    bias := net.readout.bias
  }

@[simp, grind =]
lemma depth_extendZero {inDim outDim : ℕ} (net : SymNet inDim outDim) (w : ℕ) :
    (net.extendZero w).depth = net.depth + 1 := by
  rfl

@[simp, grind =]
theorem eval_extendZero {inDim outDim : ℕ} (net : SymNet inDim outDim) (w : ℕ)
    (x : Fin inDim → ℝ) :
    (net.extendZero w).eval x = net.eval x := by
  ext i
  simp only [eval, extendZero, SymNetChain.eval_snoc, AffineLayer.eval_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_add, SymNetLayer.eval_castAdd,
    SymNetLayer.eval_natAdd, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right,
    zero_mul, Finset.sum_const_zero, zero_add]

end SymNet

/-- Composite SNODE vector field `\hat{F} = \hat{F}_1 + \hat{F}_2` combining a symbolic
network `symNet : SymNet inDim outDim` (`\hat{F}_1`) and a general neural network
`genNet : ANN` (`\hat{F}_2`) with activation `act : ℝ → ℝ`. -/
structure SnodeVectorField (inDim outDim : ℕ) where
  /-- Symbolic network component `\hat{F}_1`. -/
  symNet : SymNet inDim outDim
  /-- General residual network component `\hat{F}_2`. -/
  genNet : ANN
  /-- Input dimension compatibility of `genNet`. -/
  genInDim_eq : genNet.inDim = inDim
  /-- Output dimension compatibility of `genNet`. -/
  genOutDim_eq : genNet.outDim = outDim
  /-- Activation function for `genNet`. -/
  activation : ℝ → ℝ

namespace SnodeVectorField

/-- Evaluation of the composite SNODE vector field `\hat{F}(z) = \hat{F}_1(z) + \hat{F}_2(z)`. -/
def eval {inDim outDim : ℕ} (vf : SnodeVectorField inDim outDim) (z : Fin inDim → ℝ) :
    Fin outDim → ℝ :=
  vf.symNet.eval z + vf.genNet.realizeAt vf.activation vf.genInDim_eq vf.genOutDim_eq z

@[simp, grind =]
lemma eval_apply {inDim outDim : ℕ} (vf : SnodeVectorField inDim outDim)
    (z : Fin inDim → ℝ) (i : Fin outDim) :
    vf.eval z i =
      vf.symNet.eval z i +
        vf.genNet.realizeAt vf.activation vf.genInDim_eq vf.genOutDim_eq z i := by
  rfl

end SnodeVectorField

/-- Continuous-depth `ODESolve` trajectory predicate on `[t₀, t₁]`: `s` satisfies the initial
condition `s t₀ = s₀` and has time derivative `rhs (s t) (u t) t` at every `t ∈ [t₀, t₁]`. -/
def IsSnodeSolution {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (rhs : E → U → ℝ → E) (u : ℝ → U) (t₀ t₁ : ℝ) (s₀ : E) (s : ℝ → E) : Prop :=
  s t₀ = s₀ ∧ ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt s (rhs (s t) (u t) t) t

@[simp, grind =]
lemma isSnodeSolution_iff {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {rhs : E → U → ℝ → E} {u : ℝ → U} {t₀ t₁ : ℝ} {s₀ : E} {s : ℝ → E} :
    IsSnodeSolution rhs u t₀ t₁ s₀ s ↔
      s t₀ = s₀ ∧ ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt s (rhs (s t) (u t) t) t := by
  rfl

/-- Integral form of `ODESolve` (Equation `(E_ODEsolve)`): every continuous-depth SNODE solution
satisfies `s t₁ = s t₀ + ∫ t in t₀..t₁, rhs (s t) (u t) t` when the integrand is interval-integrable
on `t₀..t₁`. -/
theorem isSnodeSolution_integral {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {rhs : E → U → ℝ → E} {u : ℝ → U} {t₀ t₁ : ℝ} {s₀ : E} {s : ℝ → E}
    (ht : t₀ ≤ t₁) (hs : IsSnodeSolution rhs u t₀ t₁ s₀ s)
    (hint : IntervalIntegrable (fun t ↦ rhs (s t) (u t) t) MeasureTheory.volume t₀ t₁) :
    s t₁ = s₀ + ∫ t in t₀..t₁, rhs (s t) (u t) t := by
  have hderiv : ∀ t ∈ Set.uIcc t₀ t₁, HasDerivAt s (rhs (s t) (u t) t) t := by
    rw [Set.uIcc_of_le ht]
    exact hs.2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hs.1] at hftc
  rw [add_comm]
  exact eq_add_of_sub_eq hftc.symm

/-- Single forward Euler step `h_{n+1} = h_n + Δt • f(h_n, t_n)` used in early-stage SNODE
training (Section 2 and Section 3.2). -/
def eulerStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → ℝ → E) (t dt : ℝ) (h : E) : E :=
  h + dt • f h t

/-- Single fourth-order Runge–Kutta (`RK4`) step used in late-stage SNODE fine-tuning
(Section 3.2). -/
noncomputable def rk4Step {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → ℝ → E) (t dt : ℝ) (h : E) : E :=
  let k₁ := f h t
  let k₂ := f (h + (dt / 2) • k₁) (t + dt / 2)
  let k₃ := f (h + (dt / 2) • k₂) (t + dt / 2)
  let k₄ := f (h + dt • k₃) (t + dt)
  h + (dt / 6) • (k₁ + (2 : ℝ) • k₂ + (2 : ℝ) • k₃ + k₄)

/-- Stage-1 gradient flow matching loss `\mathcal{L}_1 = ‖\hat{s}' - \hat{F}_1‖ + α R_1`
(Section 3.2). -/
def flowMatchingLoss {E : Type*} [NormedAddCommGroup E]
    (sDotEst f1Pred : E) (alpha l1Penalty : ℝ) : ℝ :=
  ‖sDotEst - f1Pred‖ + alpha * l1Penalty

/-- Stage-2 ODE trajectory fine-tuning loss `\mathcal{L}_2 = ‖s - ODESolve(\hat{F}_1)‖ + α R_1`
(Section 3.2). -/
def odeTrajectoryLoss {E : Type*} [NormedAddCommGroup E]
    (sTrue sPredF1 : E) (alpha l1Penalty : ℝ) : ℝ :=
  ‖sTrue - sPredF1‖ + alpha * l1Penalty

/-- Stage-3 residual GeNN learning loss `\mathcal{L}_3 = ‖s - ODESolve(\hat{F}_1 + \hat{F}_2)‖`
(Section 3.2). -/
def residualTrajectoryLoss {E : Type*} [NormedAddCommGroup E]
    (sTrue sPredTotal : E) : ℝ :=
  ‖sTrue - sPredTotal‖

end Papers.arxiv_2503_08059
