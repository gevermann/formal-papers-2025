module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Auroy, Pavlos Protopapas, "One-Shot
   Transfer Learning for Nonlinear PDEs with Perturbative PINNs", arXiv:2511.11137 (v1),
   https://arxiv.org/abs/2511.11137. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2511_11137.PerturbativePDE

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Head PINN Architecture and One-Shot Transfer Learning

This module formalizes the Multi-Head Physics-Informed Neural Network (MH-PINN) architecture,
its physics-informed collocation loss functionals (for Dirichlet and general spatio-temporal
derivative traces), the closed-form linear-algebraic solution of one-shot transfer learning over a
frozen shared latent space, and recursive perturbative one-shot transfer across orders
$0 \le j \le p$ under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2511.11137».MultiHeadPINN`, `MultiHeadPINN.latentMap`, `headOutput`, and
  `MultiHeadPINN.evalHead`: multi-head architecture on `NeuralNetwork.ANN` with shared latent map
  $H(x, t) \in \mathbb{R}^r$, linear readout $u_k(x, t) = H(x, t) W_k$, $C^m$ smoothness, and
  operator-head linearity (`partialDeriv2D_headOutput`, `eval_headOutput`).
* `Papers.«arxiv-2511.11137».singleHeadDirichletLoss`,
  `Papers.«arxiv-2511.11137».multiHeadDirichletLoss`, and
  `Papers.«arxiv-2511.11137».DerivativeTraceCondition`: single-head and averaged $K$-head
  collocation losses, exact-zero characterizations, bridge to `NeuralNetwork.physicsLoss` and
  `NeuralNetwork.dirichletBoundaryLoss`, and Neumann/velocity derivative-trace conditions.
* `Papers.«arxiv-2511.11137».pdeDesignMatrix`, `Papers.«arxiv-2511.11137».icDesignMatrix`,
  `Papers.«arxiv-2511.11137».bcDesignMatrix`, `Papers.«arxiv-2511.11137».transferLoss`,
  `Papers.«arxiv-2511.11137».transferMatrix`, `Papers.«arxiv-2511.11137».transferRHS`, and
  `Papers.«arxiv-2511.11137».oneShotWeights`: matrix transfer loss, task-invariant matrix $M$,
  closed-form weights $W^* = M^{-1} b$, convexity, Fréchet derivative, normal-equation optimality,
  positive-definiteness characterization, strict global optimality, and multi-trace transfer.
* `Papers.«arxiv-2511.11137».perturbativeOneShotWeights`,
  `Papers.«arxiv-2511.11137».perturbativeOneShotSol`, and
  `Papers.«arxiv-2511.11137».exists_deep_tanh_multiHeadPINN_posDef`: recursive perturbative
  one-shot solver reusing $M^{-1}$ across orders $j \ge 0$, latent-subspace closure, exact
  hierarchy recovery, and a concrete deep `Real.tanh` `MultiHeadPINN` positive-definite witness.

## Source correspondence

* Subsection 2.2, Equation (9): `MultiHeadPINN`, `MultiHeadPINN.latentMap`, `headOutput`,
  `MultiHeadPINN.evalHead`, `eval_headOutput`.
* Subsection 2.2, Equations (10)–(11) and derivative-trace remarks: `singleHeadDirichletLoss`,
  `multiHeadDirichletLoss`, `DerivativeTraceCondition`.
* Subsection 2.3, Equations (12)–(15): `pdeDesignMatrix`, `icDesignMatrix`, `bcDesignMatrix`,
  `transferLoss`, `transferMatrix`, `transferRHS`, `oneShotWeights`, `convexOn_transferLoss`,
  `hasFDerivAt_transferLoss`, `fderiv_transferLoss_eq_zero_iff_normalEq`,
  `isMinOn_transferLoss_iff_normalEq`, `posDef_transferMatrix_iff`,
  `transferLoss_oneShotWeights_lt`, `generalTransferLoss`, `generalOneShotWeights`.
* Subsections 2.1–2.3 combined scheme: `perturbativeOneShotWeights`, `perturbativeOneShotSol`,
  `truncExpansion_perturbativeOneShotSol_eq_headOutput`,
  `perturbativeOneShotSol_eq_of_latent_hierarchy`.
-/

@[expose] public section
noncomputable section
open scoped ContDiff Matrix

namespace Papers.arxiv_2511_11137

/-! ### 1. Multi-Head PINN architecture and operator-head linearity -/

/-- Linear readout $u(x, t) = H(x, t) W$ combining $H(x, t) \in \mathbb{R}^r$ with $W$. -/
def headOutput {r : ℕ} (H : ℝ → ℝ → (Fin r → ℝ)) (W : Fin r → ℝ) (x t : ℝ) : ℝ :=
  dotProduct (H x t) W

theorem headOutput_def {r : ℕ} (H : ℝ → ℝ → (Fin r → ℝ)) (W : Fin r → ℝ) :
    headOutput H W = fun x t ↦ dotProduct (H x t) W := rfl

@[simp, grind =] theorem headOutput_apply {r : ℕ} (H : ℝ → ℝ → (Fin r → ℝ)) (W : Fin r → ℝ)
    (x t : ℝ) : headOutput H W x t = dotProduct (H x t) W := rfl

/-- Coordinate-sum expansion $u(x, t) = \sum_{q=0}^{r-1} W_q H_q(x, t)$ of `headOutput`. -/
theorem headOutput_eq_sum {r : ℕ} (H : ℝ → ℝ → (Fin r → ℝ)) (W : Fin r → ℝ) (x t : ℝ) :
    headOutput H W x t = ∑ q : Fin r, W q * H x t q := by
  simp only [headOutput_apply, dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

@[grind =] theorem headOutput_zero {r : ℕ} (H : ℝ → ℝ → (Fin r → ℝ)) (x t : ℝ) :
    headOutput H 0 x t = 0 := by simp [headOutput_apply]

@[grind =] theorem headOutput_add {r : ℕ} (H : ℝ → ℝ → (Fin r → ℝ)) (W₁ W₂ : Fin r → ℝ)
    (x t : ℝ) : headOutput H (W₁ + W₂) x t = headOutput H W₁ x t + headOutput H W₂ x t := by
  simp [headOutput_apply, dotProduct_add]

@[grind =] theorem headOutput_sub {r : ℕ} (H : ℝ → ℝ → (Fin r → ℝ)) (W₁ W₂ : Fin r → ℝ)
    (x t : ℝ) : headOutput H (W₁ - W₂) x t = headOutput H W₁ x t - headOutput H W₂ x t := by
  simp [headOutput_apply, dotProduct_sub]

@[grind =] theorem headOutput_smul {r : ℕ} (H : ℝ → ℝ → (Fin r → ℝ)) (c : ℝ)
    (W : Fin r → ℝ) (x t : ℝ) : headOutput H (c • W) x t = c * headOutput H W x t := by
  simp [headOutput_apply, dotProduct_smul, smul_eq_mul]

/-- Finite-sum linearity of `headOutput` in the weight vector $W$. -/
theorem headOutput_finset_sum {ι : Type*} {r : ℕ} (H : ℝ → ℝ → (Fin r → ℝ)) (s : Finset ι)
    (W : ι → Fin r → ℝ) (x t : ℝ) :
    headOutput H (∑ i ∈ s, W i) x t = ∑ i ∈ s, headOutput H (W i) x t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp only [Finset.sum_insert ha, headOutput_add, ih]

/-- Smoothness of `headOutput H W` on $\mathbb{R}^2$ whenever every coordinate of $H$ is $C^m$. -/
theorem contDiff_headOutput {m : ℕ∞ω} {r : ℕ} {H : ℝ → ℝ → (Fin r → ℝ)}
    (hH : ∀ q : Fin r, ContDiff ℝ m (Function.uncurry (fun x t ↦ H x t q))) (W : Fin r → ℝ) :
    ContDiff ℝ m (Function.uncurry (headOutput H W)) := by
  change ContDiff ℝ m (fun p : ℝ × ℝ ↦ ∑ q : Fin r, H p.1 p.2 q * W q)
  exact ContDiff.sum fun q _ ↦ (hH q).mul contDiff_const

/-- Commutation of $\partial^\alpha$ with $H(x, t) W$ for $|\alpha| \le n$ and $C^n$ coordinates. -/
theorem partialDeriv2D_headOutput {n r : ℕ} (α : ℕ × ℕ) {H : ℝ → ℝ → (Fin r → ℝ)}
    (hH : ∀ q : Fin r, ContDiff ℝ n (Function.uncurry (fun x t ↦ H x t q)))
    (hα : α.1 + α.2 ≤ n) (W : Fin r → ℝ) (x t : ℝ) :
    partialDeriv2D α (headOutput H W) x t =
      dotProduct (fun q ↦ partialDeriv2D α (fun y s ↦ H y s q) x t) W := by
  have hfun : headOutput H W = fun y s ↦ ∑ q : Fin r, W q * H y s q := by
    ext y s; exact headOutput_eq_sum H W y s
  rw [hfun, partialDeriv2D_finset_sum Finset.univ α (fun q y s ↦ W q * H y s q)
    (fun q _ ↦ contDiff_const.mul (hH q)) hα x t]
  simp only [partialDeriv2D_const_mul, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Operator-head linearity: evaluating $\mathcal{D}$ on $H(x, t) W$ factors through $H$. -/
theorem eval_headOutput {n r : ℕ} (D : LinearPDEOp n) {H : ℝ → ℝ → (Fin r → ℝ)}
    (hH : ∀ q : Fin r, ContDiff ℝ n (Function.uncurry (fun x t ↦ H x t q)))
    (W : Fin r → ℝ) (x t : ℝ) :
    D.eval (headOutput H W) x t = dotProduct (fun q ↦ D.eval (fun y s ↦ H y s q) x t) W := by
  have hfun : headOutput H W = fun y s ↦ ∑ q : Fin r, W q * H y s q := by
    ext y s; exact headOutput_eq_sum H W y s
  rw [hfun, D.eval_linear_comb Finset.univ W (fun q y s ↦ H y s q) (fun q _ ↦ hH q) x t]
  simp only [dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Multi-Head Physics-Informed Neural Network with `K` linear output heads over a shared
feedforward neural network body mapping $(x, t) \in \mathbb{R}^2$ to $H(x, t) \in \mathbb{R}^r$. -/
@[ext] structure MultiHeadPINN (r K : ℕ) where
  /-- Shared feedforward neural network backbone mapping $\mathbb{R}^2$ to $\mathbb{R}^r$. -/
  body : NeuralNetwork.ANN
  /-- The shared backbone takes two spatio-temporal inputs $(x, t)$. -/
  inDim_eq : body.inDim = 2
  /-- The last shared layer has latent width $r$. -/
  outDim_eq : body.outDim = r
  /-- Scalar activation function applied across hidden layers and the shared latent layer. -/
  activation : ℝ → ℝ
  /-- Head-specific linear readout weights $W_k \in \mathbb{R}^r$ for each head $k$. -/
  headWeights : Fin K → (Fin r → ℝ)

private lemma contDiff_pairVec {m : ℕ∞ω} :
    ContDiff ℝ m (fun p : ℝ × ℝ ↦ (![p.1, p.2] : Fin 2 → ℝ)) := by
  refine contDiff_pi.mpr fun i ↦ ?_; fin_cases i <;> [exact contDiff_fst; exact contDiff_snd]

namespace MultiHeadPINN

/-- Shared last-layer activated latent map $H(x, t) \in \mathbb{R}^r$ of a `MultiHeadPINN`. -/
def latentMap {r K : ℕ} (net : MultiHeadPINN r K) (x t : ℝ) : Fin r → ℝ :=
  NeuralNetwork.multidimAct net.activation
    (net.body.realizeAt net.activation net.inDim_eq net.outDim_eq ![x, t])

theorem latentMap_def {r K : ℕ} (net : MultiHeadPINN r K) : net.latentMap = fun x t ↦
    NeuralNetwork.multidimAct net.activation
      (net.body.realizeAt net.activation net.inDim_eq net.outDim_eq ![x, t]) := rfl

@[simp, grind =] theorem latentMap_apply {r K : ℕ} (net : MultiHeadPINN r K) (x t : ℝ)
    (q : Fin r) : net.latentMap x t q = net.activation
      (net.body.realizeAt net.activation net.inDim_eq net.outDim_eq ![x, t] q) := rfl

/-- Scalar realization $u_k(x, t) = H(x, t) W_k$ of the $k$-th head of a `MultiHeadPINN`. -/
def evalHead {r K : ℕ} (net : MultiHeadPINN r K) (k : Fin K) (x t : ℝ) : ℝ :=
  headOutput net.latentMap (net.headWeights k) x t

theorem evalHead_def {r K : ℕ} (net : MultiHeadPINN r K) (k : Fin K) :
    net.evalHead k = headOutput net.latentMap (net.headWeights k) := rfl

@[simp, grind =] theorem evalHead_apply {r K : ℕ} (net : MultiHeadPINN r K) (k : Fin K) (x t : ℝ) :
    net.evalHead k x t = dotProduct (net.latentMap x t) (net.headWeights k) := rfl

/-- If `net.activation` is $C^m$, then $(x, t) \mapsto H(x, t)$ is $C^m$ on $\mathbb{R}^2$. -/
theorem contDiff_latentMap {m : ℕ∞ω} {r K : ℕ} (net : MultiHeadPINN r K)
    (ha : ContDiff ℝ m net.activation) : ContDiff ℝ m (Function.uncurry net.latentMap) :=
  (NeuralNetwork.contDiff_multidimAct ha).comp
    ((net.body.contDiff_realizeAt ha net.inDim_eq net.outDim_eq).comp contDiff_pairVec)

/-- If `net.activation` is $C^m$, then each coordinate $(x, t) \mapsto H_q(x, t)$ is $C^m$. -/
theorem contDiff_latentMap_coord {m : ℕ∞ω} {r K : ℕ} (net : MultiHeadPINN r K)
    (ha : ContDiff ℝ m net.activation) (q : Fin r) :
    ContDiff ℝ m (Function.uncurry (fun x t ↦ net.latentMap x t q)) :=
  (contDiff_apply ℝ (fun _ : Fin r ↦ ℝ) q).comp (net.contDiff_latentMap ha)

/-- If `net.activation` is $C^m$, then every head output $u_k(x, t)$ is $C^m$ on $\mathbb{R}^2$. -/
theorem contDiff_evalHead {m : ℕ∞ω} {r K : ℕ} (net : MultiHeadPINN r K)
    (ha : ContDiff ℝ m net.activation) (k : Fin K) :
    ContDiff ℝ m (Function.uncurry (net.evalHead k)) :=
  contDiff_headOutput (net.contDiff_latentMap_coord ha) (net.headWeights k)

/-- Smoothness of latent coordinates for `Real.tanh`-activated `MultiHeadPINN`s. -/
theorem contDiff_latentMap_coord_of_tanh {m : ℕ∞ω} {r K : ℕ} (net : MultiHeadPINN r K)
    (htanh : net.activation = Real.tanh) (q : Fin r) :
    ContDiff ℝ m (Function.uncurry (fun x t ↦ net.latentMap x t q)) :=
  net.contDiff_latentMap_coord (htanh ▸ NeuralNetwork.contDiff_tanh) q

/-- Smoothness of head outputs for `Real.tanh`-activated `MultiHeadPINN`s. -/
theorem contDiff_evalHead_of_tanh {m : ℕ∞ω} {r K : ℕ} (net : MultiHeadPINN r K)
    (htanh : net.activation = Real.tanh) (k : Fin K) :
    ContDiff ℝ m (Function.uncurry (net.evalHead k)) :=
  net.contDiff_evalHead (htanh ▸ NeuralNetwork.contDiff_tanh) k

end MultiHeadPINN

/-! ### 2. Multi-head physics-informed collocation losses and derivative-trace extensions -/

section CollocationLoss

variable {ι_pde ι_ic ι_bcL ι_bcR : Type*}
  [Fintype ι_pde] [Fintype ι_ic] [Fintype ι_bcL] [Fintype ι_bcR]

/-- Single-head physics-informed Dirichlet collocation loss over `pts_pde`, `pts_ic`, `pts_bcL`,
and `pts_bcR`. -/
def singleHeadDirichletLoss {n : ℕ} (w_pde w_ic w_bc : ℝ) (D : LinearPDEOp n) (xL xR : ℝ)
    (pts_pde : ι_pde → ℝ × ℝ) (pts_ic : ι_ic → ℝ) (pts_bcL : ι_bcL → ℝ) (pts_bcR : ι_bcR → ℝ)
    (f : ℝ → ℝ → ℝ) (g bL bR : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : ℝ :=
  w_pde * (∑ i : ι_pde, (D.eval u (pts_pde i).1 (pts_pde i).2 -
      f (pts_pde i).1 (pts_pde i).2) ^ 2) +
    w_ic * (∑ i : ι_ic, (u (pts_ic i) 0 - g (pts_ic i)) ^ 2) +
    w_bc * ((∑ i : ι_bcL, (u xL (pts_bcL i) - bL (pts_bcL i)) ^ 2) +
      (∑ i : ι_bcR, (u xR (pts_bcR i) - bR (pts_bcR i)) ^ 2))

theorem singleHeadDirichletLoss_def {n : ℕ} (w_pde w_ic w_bc : ℝ) (D : LinearPDEOp n) (xL xR : ℝ)
    (pts_pde : ι_pde → ℝ × ℝ) (pts_ic : ι_ic → ℝ) (pts_bcL : ι_bcL → ℝ) (pts_bcR : ι_bcR → ℝ)
    (f : ℝ → ℝ → ℝ) (g bL bR : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    singleHeadDirichletLoss w_pde w_ic w_bc D xL xR pts_pde pts_ic pts_bcL pts_bcR f g bL bR u =
      w_pde * (∑ i : ι_pde, (D.eval u (pts_pde i).1 (pts_pde i).2 -
          f (pts_pde i).1 (pts_pde i).2) ^ 2) +
        w_ic * (∑ i : ι_ic, (u (pts_ic i) 0 - g (pts_ic i)) ^ 2) +
        w_bc * ((∑ i : ι_bcL, (u xL (pts_bcL i) - bL (pts_bcL i)) ^ 2) +
          (∑ i : ι_bcR, (u xR (pts_bcR i) - bR (pts_bcR i)) ^ 2)) := rfl

/-- Bridge relating the PDE collocation sum to `NeuralNetwork.physicsLoss` on nonempty grids. -/
theorem pdeResidualSum_eq_card_mul_physicsLoss [Nonempty ι_pde] {n : ℕ} (D : LinearPDEOp n)
    (pts_pde : ι_pde → ℝ × ℝ) (f u : ℝ → ℝ → ℝ) :
    (∑ i : ι_pde, (D.eval u (pts_pde i).1 (pts_pde i).2 - f (pts_pde i).1 (pts_pde i).2) ^ 2) =
      (Fintype.card ι_pde : ℝ) * NeuralNetwork.physicsLoss
        (fun v p ↦ D.eval (Function.curry v) p.1 p.2) (Function.uncurry f) pts_pde
        (Function.uncurry u) := by
  have hcard : (Fintype.card ι_pde : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [NeuralNetwork.physicsLoss_def, mul_div_cancel₀ _ hcard]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [NeuralNetwork.physicsResidual_apply, Real.norm_eq_abs, sq_abs]; rfl

/-- Bridge expressing `singleHeadDirichletLoss` via `NeuralNetwork.physicsLoss` and
`NeuralNetwork.dirichletBoundaryLoss`. -/
theorem singleHeadDirichletLoss_eq_physicsLoss_add_dirichletBoundaryLoss
    [Nonempty ι_pde] [Nonempty ι_ic] [Nonempty ι_bcL] [Nonempty ι_bcR] {n : ℕ}
    (w_pde w_ic w_bc : ℝ) (D : LinearPDEOp n) (xL xR : ℝ)
    (pts_pde : ι_pde → ℝ × ℝ) (pts_ic : ι_ic → ℝ) (pts_bcL : ι_bcL → ℝ) (pts_bcR : ι_bcR → ℝ)
    (f : ℝ → ℝ → ℝ) (g bL bR : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    singleHeadDirichletLoss w_pde w_ic w_bc D xL xR pts_pde pts_ic pts_bcL pts_bcR f g bL bR u =
      (w_pde * Fintype.card ι_pde) * NeuralNetwork.physicsLoss
        (fun v p ↦ D.eval (Function.curry v) p.1 p.2) (Function.uncurry f) pts_pde
        (Function.uncurry u) +
      (w_ic * Fintype.card ι_ic) * NeuralNetwork.dirichletBoundaryLoss (fun p : ℝ × ℝ ↦ g p.1)
        (fun i ↦ (pts_ic i, 0)) (Function.uncurry u) +
      w_bc * ((Fintype.card ι_bcL : ℝ) * NeuralNetwork.dirichletBoundaryLoss
          (fun p : ℝ × ℝ ↦ bL p.2) (fun i ↦ (xL, pts_bcL i)) (Function.uncurry u) +
        (Fintype.card ι_bcR : ℝ) * NeuralNetwork.dirichletBoundaryLoss
          (fun p : ℝ × ℝ ↦ bR p.2) (fun i ↦ (xR, pts_bcR i)) (Function.uncurry u)) := by
  have hic : (Fintype.card ι_ic : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hbL : (Fintype.card ι_bcL : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hbR : (Fintype.card ι_bcR : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [singleHeadDirichletLoss_def, pdeResidualSum_eq_card_mul_physicsLoss,
    NeuralNetwork.dirichletBoundaryLoss_eq, NeuralNetwork.dirichletBoundaryLoss_eq,
    NeuralNetwork.dirichletBoundaryLoss_eq, mul_assoc w_pde, mul_assoc w_ic,
    mul_div_cancel₀ _ hic, mul_div_cancel₀ _ hbL, mul_div_cancel₀ _ hbR]
  simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, sq_abs]

/-- Nonnegativity of `singleHeadDirichletLoss` for nonnegative weights. -/
theorem singleHeadDirichletLoss_nonneg {n : ℕ} {w_pde w_ic w_bc : ℝ} (hwp : 0 ≤ w_pde)
    (hwi : 0 ≤ w_ic) (hwb : 0 ≤ w_bc) (D : LinearPDEOp n) (xL xR : ℝ) (pts_pde : ι_pde → ℝ × ℝ)
    (pts_ic : ι_ic → ℝ) (pts_bcL : ι_bcL → ℝ) (pts_bcR : ι_bcR → ℝ) (f : ℝ → ℝ → ℝ)
    (g bL bR : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    0 ≤ singleHeadDirichletLoss w_pde w_ic w_bc D xL xR pts_pde pts_ic pts_bcL pts_bcR
      f g bL bR u := by rw [singleHeadDirichletLoss_def]; positivity

private lemma sum_sq_sub_nonneg {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    0 ≤ ∑ i : ι, (a i - b i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma sum_sq_sub_eq_zero_iff {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    (∑ i : ι, (a i - b i) ^ 2 = 0) ↔ ∀ i : ι, a i = b i := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_const, sq_eq_zero_iff, sub_eq_zero]

/-- Exact-zero characterization of `singleHeadDirichletLoss` under strictly positive weights. -/
theorem singleHeadDirichletLoss_eq_zero_iff {n : ℕ} {w_pde w_ic w_bc : ℝ} (hwp : 0 < w_pde)
    (hwi : 0 < w_ic) (hwb : 0 < w_bc) (D : LinearPDEOp n) (xL xR : ℝ) (pts_pde : ι_pde → ℝ × ℝ)
    (pts_ic : ι_ic → ℝ) (pts_bcL : ι_bcL → ℝ) (pts_bcR : ι_bcR → ℝ) (f : ℝ → ℝ → ℝ)
    (g bL bR : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    singleHeadDirichletLoss w_pde w_ic w_bc D xL xR pts_pde pts_ic pts_bcL pts_bcR f g bL bR u = 0 ↔
      (∀ i : ι_pde, D.eval u (pts_pde i).1 (pts_pde i).2 = f (pts_pde i).1 (pts_pde i).2) ∧
      (∀ i : ι_ic, u (pts_ic i) 0 = g (pts_ic i)) ∧
      (∀ i : ι_bcL, u xL (pts_bcL i) = bL (pts_bcL i)) ∧
      (∀ i : ι_bcR, u xR (pts_bcR i) = bR (pts_bcR i)) := by
  have hp_nn := sum_sq_sub_nonneg (fun i ↦ D.eval u (pts_pde i).1 (pts_pde i).2)
    (fun i ↦ f (pts_pde i).1 (pts_pde i).2)
  have hi_nn := sum_sq_sub_nonneg (fun i ↦ u (pts_ic i) 0) (fun i ↦ g (pts_ic i))
  have hbL_nn := sum_sq_sub_nonneg (fun i ↦ u xL (pts_bcL i)) (fun i ↦ bL (pts_bcL i))
  have hbR_nn := sum_sq_sub_nonneg (fun i ↦ u xR (pts_bcR i)) (fun i ↦ bR (pts_bcR i))
  rw [singleHeadDirichletLoss_def,
    add_eq_zero_iff_of_nonneg (add_nonneg (mul_nonneg hwp.le hp_nn) (mul_nonneg hwi.le hi_nn))
      (mul_nonneg hwb.le (add_nonneg hbL_nn hbR_nn)),
    add_eq_zero_iff_of_nonneg (mul_nonneg hwp.le hp_nn) (mul_nonneg hwi.le hi_nn),
    mul_eq_zero, or_iff_right hwp.ne', mul_eq_zero, or_iff_right hwi.ne',
    mul_eq_zero, or_iff_right hwb.ne', add_eq_zero_iff_of_nonneg hbL_nn hbR_nn,
    sum_sq_sub_eq_zero_iff, sum_sq_sub_eq_zero_iff, sum_sq_sub_eq_zero_iff,
    sum_sq_sub_eq_zero_iff, and_assoc]

/-- Global optimality of exact solutions for `singleHeadDirichletLoss`. -/
theorem isMinOn_singleHeadDirichletLoss_of_exact {n : ℕ} {w_pde w_ic w_bc : ℝ} (hwp : 0 ≤ w_pde)
    (hwi : 0 ≤ w_ic) (hwb : 0 ≤ w_bc) (D : LinearPDEOp n) (xL xR : ℝ) (pts_pde : ι_pde → ℝ × ℝ)
    (pts_ic : ι_ic → ℝ) (pts_bcL : ι_bcL → ℝ) (pts_bcR : ι_bcR → ℝ) (f : ℝ → ℝ → ℝ)
    (g bL bR : ℝ → ℝ) {u : ℝ → ℝ → ℝ}
    (hpde : ∀ i : ι_pde, D.eval u (pts_pde i).1 (pts_pde i).2 = f (pts_pde i).1 (pts_pde i).2)
    (hic : ∀ i : ι_ic, u (pts_ic i) 0 = g (pts_ic i))
    (hbcL : ∀ i : ι_bcL, u xL (pts_bcL i) = bL (pts_bcL i))
    (hbcR : ∀ i : ι_bcR, u xR (pts_bcR i) = bR (pts_bcR i)) :
    IsMinOn (singleHeadDirichletLoss w_pde w_ic w_bc D xL xR pts_pde pts_ic pts_bcL pts_bcR
      f g bL bR) Set.univ u := fun v _ ↦ by
  have hu0 : singleHeadDirichletLoss w_pde w_ic w_bc D xL xR pts_pde pts_ic pts_bcL pts_bcR
      f g bL bR u = 0 := by
    simp only [singleHeadDirichletLoss_def, hpde, hic, hbcL, hbcR, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero, add_zero]
  change singleHeadDirichletLoss _ _ _ _ _ _ _ _ _ _ _ _ _ _ u ≤ _
  rw [hu0]; exact singleHeadDirichletLoss_nonneg hwp hwi hwb D xL xR pts_pde pts_ic pts_bcL pts_bcR
    f g bL bR v

/-- Multi-head physics-informed Dirichlet collocation loss averaging across all `K` heads. -/
def multiHeadDirichletLoss {n r K : ℕ} (w_pde w_ic w_bc : ℝ) (D : LinearPDEOp n) (xL xR : ℝ)
    (pts_pde : ι_pde → ℝ × ℝ) (pts_ic : ι_ic → ℝ) (pts_bcL : ι_bcL → ℝ) (pts_bcR : ι_bcR → ℝ)
    (f : Fin K → ℝ → ℝ → ℝ) (g bL bR : Fin K → ℝ → ℝ) (net : MultiHeadPINN r K) : ℝ :=
  (1 / (K : ℝ)) * ∑ k : Fin K, singleHeadDirichletLoss w_pde w_ic w_bc D xL xR
    pts_pde pts_ic pts_bcL pts_bcR (f k) (g k) (bL k) (bR k) (net.evalHead k)

theorem multiHeadDirichletLoss_def {n r K : ℕ} (w_pde w_ic w_bc : ℝ) (D : LinearPDEOp n)
    (xL xR : ℝ) (pts_pde : ι_pde → ℝ × ℝ) (pts_ic : ι_ic → ℝ)
    (pts_bcL : ι_bcL → ℝ) (pts_bcR : ι_bcR → ℝ)
    (f : Fin K → ℝ → ℝ → ℝ) (g bL bR : Fin K → ℝ → ℝ) (net : MultiHeadPINN r K) :
    multiHeadDirichletLoss w_pde w_ic w_bc D xL xR pts_pde pts_ic pts_bcL pts_bcR f g bL bR net =
      (1 / (K : ℝ)) * ∑ k : Fin K, singleHeadDirichletLoss w_pde w_ic w_bc D xL xR
        pts_pde pts_ic pts_bcL pts_bcR (f k) (g k) (bL k) (bR k) (net.evalHead k) := rfl

/-- Nonnegativity of `multiHeadDirichletLoss` for nonnegative weights. -/
theorem multiHeadDirichletLoss_nonneg {n r K : ℕ} {w_pde w_ic w_bc : ℝ}
    (hwp : 0 ≤ w_pde) (hwi : 0 ≤ w_ic) (hwb : 0 ≤ w_bc) (D : LinearPDEOp n) (xL xR : ℝ)
    (pts_pde : ι_pde → ℝ × ℝ) (pts_ic : ι_ic → ℝ) (pts_bcL : ι_bcL → ℝ) (pts_bcR : ι_bcR → ℝ)
    (f : Fin K → ℝ → ℝ → ℝ) (g bL bR : Fin K → ℝ → ℝ) (net : MultiHeadPINN r K) :
    0 ≤ multiHeadDirichletLoss w_pde w_ic w_bc D xL xR
      pts_pde pts_ic pts_bcL pts_bcR f g bL bR net :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦
    singleHeadDirichletLoss_nonneg hwp hwi hwb D xL xR pts_pde pts_ic pts_bcL pts_bcR
      (f k) (g k) (bL k) (bR k) (net.evalHead k))

/-- Exact-zero characterization of `multiHeadDirichletLoss` for `K > 0` and positive weights. -/
theorem multiHeadDirichletLoss_eq_zero_iff {n r K : ℕ} [NeZero K] {w_pde w_ic w_bc : ℝ}
    (hwp : 0 < w_pde) (hwi : 0 < w_ic) (hwb : 0 < w_bc) (D : LinearPDEOp n) (xL xR : ℝ)
    (pts_pde : ι_pde → ℝ × ℝ) (pts_ic : ι_ic → ℝ) (pts_bcL : ι_bcL → ℝ) (pts_bcR : ι_bcR → ℝ)
    (f : Fin K → ℝ → ℝ → ℝ) (g bL bR : Fin K → ℝ → ℝ) (net : MultiHeadPINN r K) :
    multiHeadDirichletLoss w_pde w_ic w_bc D xL xR
        pts_pde pts_ic pts_bcL pts_bcR f g bL bR net = 0 ↔
      ∀ k : Fin K, (∀ i : ι_pde, D.eval (net.evalHead k) (pts_pde i).1 (pts_pde i).2 =
          f k (pts_pde i).1 (pts_pde i).2) ∧
        (∀ i : ι_ic, net.evalHead k (pts_ic i) 0 = g k (pts_ic i)) ∧
        (∀ i : ι_bcL, net.evalHead k xL (pts_bcL i) = bL k (pts_bcL i)) ∧
        (∀ i : ι_bcR, net.evalHead k xR (pts_bcR i) = bR k (pts_bcR i)) := by
  have hK : (1 / (K : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne K))
  rw [multiHeadDirichletLoss_def, mul_eq_zero, or_iff_right hK,
    Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      singleHeadDirichletLoss_nonneg hwp.le hwi.le hwb.le D xL xR pts_pde pts_ic pts_bcL pts_bcR
        (f k) (g k) (bL k) (bR k) (net.evalHead k)]
  simp only [Finset.mem_univ, forall_const, singleHeadDirichletLoss_eq_zero_iff hwp hwi hwb]

end CollocationLoss

/-- Sampled spatio-temporal derivative-trace condition $\partial^\alpha u(x_i, t_i) = \varphi_i$
with scalar weight, unifying Dirichlet ($\alpha = (0, 0)$), Neumann ($\alpha = (1, 0)$), and
initial-velocity ($\alpha = (0, 1)$) traces. -/
@[ext] structure DerivativeTraceCondition (ι : Type*) where
  /-- Spatio-temporal derivative multi-index $\alpha = (\alpha_1, \alpha_2)$. -/
  order : ℕ × ℕ
  /-- Penalty weight attached to the squared trace residual sum. -/
  weight : ℝ
  /-- Sampled space-time trace locations $(x_i, t_i)$. -/
  pts : ι → ℝ × ℝ
  /-- Sampled target trace values $\varphi_i$. -/
  target : ι → ℝ

namespace DerivativeTraceCondition

/-- Weighted squared residual sum of a `DerivativeTraceCondition`. -/
def loss {ι : Type*} [Fintype ι] (cond : DerivativeTraceCondition ι) (u : ℝ → ℝ → ℝ) : ℝ :=
  cond.weight * ∑ i : ι, (partialDeriv2D cond.order u (cond.pts i).1 (cond.pts i).2 -
    cond.target i) ^ 2

@[simp, grind =] theorem loss_apply {ι : Type*} [Fintype ι] (cond : DerivativeTraceCondition ι)
    (u : ℝ → ℝ → ℝ) : cond.loss u = cond.weight * ∑ i : ι,
      (partialDeriv2D cond.order u (cond.pts i).1 (cond.pts i).2 - cond.target i) ^ 2 := rfl

/-- Neumann spatial boundary condition $\partial_x u(x_\mu, t_i) = b(t_i)$ at $x_\mu$. -/
def neumannBC {ι : Type*} (w x_μ : ℝ) (pts_bc b : ι → ℝ) : DerivativeTraceCondition ι :=
  ⟨(1, 0), w, fun i ↦ (x_μ, pts_bc i), b⟩

/-- Initial velocity trace condition $\partial_t u(x_i, 0) = v_0(x_i)$ at $t = 0$. -/
def velocityIC {ι : Type*} (w : ℝ) (pts_ic v₀ : ι → ℝ) : DerivativeTraceCondition ι :=
  ⟨(0, 1), w, fun i ↦ (pts_ic i, 0), v₀⟩

@[simp, grind =] theorem velocityIC_order {ι : Type*} (w : ℝ) (pts_ic v₀ : ι → ℝ) :
    (velocityIC w pts_ic v₀).order = (0, 1) := rfl

@[simp, grind =] theorem velocityIC_weight {ι : Type*} (w : ℝ) (pts_ic v₀ : ι → ℝ) :
    (velocityIC w pts_ic v₀).weight = w := rfl

@[simp, grind =] theorem velocityIC_pts {ι : Type*} (w : ℝ) (pts_ic v₀ : ι → ℝ) :
    (velocityIC w pts_ic v₀).pts = fun i ↦ (pts_ic i, 0) := rfl

@[simp, grind =] theorem velocityIC_target {ι : Type*} (w : ℝ) (pts_ic v₀ : ι → ℝ) :
    (velocityIC w pts_ic v₀).target = v₀ := rfl

@[grind =] theorem loss_neumannBC {ι : Type*} [Fintype ι] (w x_μ : ℝ) (pts_bc b : ι → ℝ)
    (u : ℝ → ℝ → ℝ) : (neumannBC w x_μ pts_bc b).loss u =
      w * ∑ i : ι, (deriv (fun y ↦ u y (pts_bc i)) x_μ - b i) ^ 2 := by
  simp [neumannBC, partialDeriv2D_one_zero]

@[grind =] theorem loss_velocityIC {ι : Type*} [Fintype ι] (w : ℝ) (pts_ic v₀ : ι → ℝ)
    (u : ℝ → ℝ → ℝ) : (velocityIC w pts_ic v₀).loss u =
      w * ∑ i : ι, (deriv (fun s ↦ u (pts_ic i) s) 0 - v₀ i) ^ 2 := by
  simp [velocityIC, partialDeriv2D_zero_one]

/-- Nonnegativity of `DerivativeTraceCondition.loss` for nonnegative weight. -/
theorem loss_nonneg {ι : Type*} [Fintype ι] {cond : DerivativeTraceCondition ι}
    (hw : 0 ≤ cond.weight) (u : ℝ → ℝ → ℝ) : 0 ≤ cond.loss u :=
  mul_nonneg hw (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Exact-zero characterization of `DerivativeTraceCondition.loss` for strictly positive weight. -/
theorem loss_eq_zero_iff {ι : Type*} [Fintype ι] {cond : DerivativeTraceCondition ι}
    (hw : 0 < cond.weight) (u : ℝ → ℝ → ℝ) : cond.loss u = 0 ↔
      ∀ i : ι, partialDeriv2D cond.order u (cond.pts i).1 (cond.pts i).2 = cond.target i := by
  rw [loss_apply, mul_eq_zero, or_iff_right hw.ne', sum_sq_sub_eq_zero_iff]

/-- Collocation design matrix $(\partial^\alpha H_q(x_i, t_i))_{i, q}$ on a latent map $H$. -/
def designMatrix {ι : Type*} {r : ℕ} (cond : DerivativeTraceCondition ι)
    (H : ℝ → ℝ → (Fin r → ℝ)) : Matrix ι (Fin r) ℝ :=
  Matrix.of fun i q ↦ partialDeriv2D cond.order (fun x t ↦ H x t q) (cond.pts i).1 (cond.pts i).2

@[simp, grind =] theorem designMatrix_apply {ι : Type*} {r : ℕ} (cond : DerivativeTraceCondition ι)
    (H : ℝ → ℝ → (Fin r → ℝ)) (i : ι) (q : Fin r) : cond.designMatrix H i q =
      partialDeriv2D cond.order (fun x t ↦ H x t q) (cond.pts i).1 (cond.pts i).2 := rfl

/-- Evaluating `DerivativeTraceCondition.loss` on `headOutput H W` gives the quadratic form. -/
theorem loss_headOutput_eq {ι : Type*} [Fintype ι] {n r : ℕ} (cond : DerivativeTraceCondition ι)
    {H : ℝ → ℝ → (Fin r → ℝ)}
    (hH : ∀ q : Fin r, ContDiff ℝ n (Function.uncurry (fun x t ↦ H x t q)))
    (hα : cond.order.1 + cond.order.2 ≤ n) (W : Fin r → ℝ) :
    cond.loss (headOutput H W) = cond.weight * dotProduct (cond.designMatrix H *ᵥ W - cond.target)
      (cond.designMatrix H *ᵥ W - cond.target) := by
  rw [loss_apply]; congr 1; simp only [dotProduct, Pi.sub_apply, sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partialDeriv2D_headOutput cond.order hH hα W (cond.pts i).1 (cond.pts i).2]; rfl

end DerivativeTraceCondition

/-! ### 3. One-shot transfer learning closed-form solution and quadratic optimization theory -/

/-- Interior PDE design matrix $(\mathcal{D}_H)_{i, q} = (\mathcal{D} H_q)(x_i, t_i)$. -/
def pdeDesignMatrix {ι_pde : Type*} {n r : ℕ} (D : LinearPDEOp n) (H : ℝ → ℝ → (Fin r → ℝ))
    (pts_pde : ι_pde → ℝ × ℝ) : Matrix ι_pde (Fin r) ℝ :=
  Matrix.of fun i q ↦ D.eval (fun x t ↦ H x t q) (pts_pde i).1 (pts_pde i).2

theorem pdeDesignMatrix_def {ι_pde : Type*} {n r : ℕ} (D : LinearPDEOp n)
    (H : ℝ → ℝ → (Fin r → ℝ)) (pts_pde : ι_pde → ℝ × ℝ) : pdeDesignMatrix D H pts_pde =
      Matrix.of fun i q ↦ D.eval (fun x t ↦ H x t q) (pts_pde i).1 (pts_pde i).2 := rfl

@[simp, grind =] theorem pdeDesignMatrix_apply {ι_pde : Type*} {n r : ℕ} (D : LinearPDEOp n)
    (H : ℝ → ℝ → (Fin r → ℝ)) (pts_pde : ι_pde → ℝ × ℝ) (i : ι_pde) (q : Fin r) :
    pdeDesignMatrix D H pts_pde i q = D.eval (fun x t ↦ H x t q) (pts_pde i).1 (pts_pde i).2 := rfl

/-- Initial-condition collocation design matrix $(H_0)_{i, q} = H_q(x_i, 0)$. -/
def icDesignMatrix {ι_ic : Type*} {r : ℕ} (H : ℝ → ℝ → (Fin r → ℝ)) (pts_ic : ι_ic → ℝ) :
    Matrix ι_ic (Fin r) ℝ := Matrix.of fun i q ↦ H (pts_ic i) 0 q

theorem icDesignMatrix_def {ι_ic : Type*} {r : ℕ} (H : ℝ → ℝ → (Fin r → ℝ)) (pts_ic : ι_ic → ℝ) :
    icDesignMatrix H pts_ic = Matrix.of fun i q ↦ H (pts_ic i) 0 q := rfl

@[simp, grind =] theorem icDesignMatrix_apply {ι_ic : Type*} {r : ℕ} (H : ℝ → ℝ → (Fin r → ℝ))
    (pts_ic : ι_ic → ℝ) (i : ι_ic) (q : Fin r) :
    icDesignMatrix H pts_ic i q = H (pts_ic i) 0 q := rfl

/-- Dirichlet boundary collocation design matrix $(H_\mu)_{i, q} = H_q(x_\mu, t_i)$. -/
def bcDesignMatrix {ι_bc : Type*} {r : ℕ} (H : ℝ → ℝ → (Fin r → ℝ)) (x_μ : ℝ)
    (pts_bc : ι_bc → ℝ) : Matrix ι_bc (Fin r) ℝ := Matrix.of fun i q ↦ H x_μ (pts_bc i) q

theorem bcDesignMatrix_def {ι_bc : Type*} {r : ℕ} (H : ℝ → ℝ → (Fin r → ℝ)) (x_μ : ℝ)
    (pts_bc : ι_bc → ℝ) : bcDesignMatrix H x_μ pts_bc = Matrix.of fun i q ↦ H x_μ (pts_bc i) q :=
  rfl

@[simp, grind =] theorem bcDesignMatrix_apply {ι_bc : Type*} {r : ℕ} (H : ℝ → ℝ → (Fin r → ℝ))
    (x_μ : ℝ) (pts_bc : ι_bc → ℝ) (i : ι_bc) (q : Fin r) :
    bcDesignMatrix H x_μ pts_bc i q = H x_μ (pts_bc i) q := rfl

theorem pdeDesignMatrix_mulVec_apply {ι_pde : Type*} {n r : ℕ} (D : LinearPDEOp n)
    {H : ℝ → ℝ → (Fin r → ℝ)}
    (hH : ∀ q : Fin r, ContDiff ℝ n (Function.uncurry (fun x t ↦ H x t q)))
    (pts_pde : ι_pde → ℝ × ℝ) (W : Fin r → ℝ) (i : ι_pde) :
    (pdeDesignMatrix D H pts_pde *ᵥ W) i = D.eval (headOutput H W) (pts_pde i).1 (pts_pde i).2 :=
  (eval_headOutput D hH W (pts_pde i).1 (pts_pde i).2).symm

@[simp, grind =] theorem icDesignMatrix_mulVec_apply {ι_ic : Type*} {r : ℕ}
    (H : ℝ → ℝ → (Fin r → ℝ)) (pts_ic : ι_ic → ℝ) (W : Fin r → ℝ) (i : ι_ic) :
    (icDesignMatrix H pts_ic *ᵥ W) i = headOutput H W (pts_ic i) 0 := rfl

@[simp, grind =] theorem bcDesignMatrix_mulVec_apply {ι_bc : Type*} {r : ℕ}
    (H : ℝ → ℝ → (Fin r → ℝ)) (x_μ : ℝ) (pts_bc : ι_bc → ℝ) (W : Fin r → ℝ) (i : ι_bc) :
    (bcDesignMatrix H x_μ pts_bc *ᵥ W) i = headOutput H W x_μ (pts_bc i) := rfl

/-- Continuous linear functional $V \mapsto g \cdot V$ on $\mathbb{R}^r$. -/
def dotProductCLM {r : ℕ} (g : Fin r → ℝ) : (Fin r → ℝ) →L[ℝ] ℝ where
  toFun V := dotProduct g V
  map_add' U V := by exact dotProduct_add g U V
  map_smul' c V := by simp [dotProduct_smul, smul_eq_mul]
  cont := by change Continuous fun V : Fin r → ℝ ↦ ∑ q : Fin r, g q * V q; fun_prop

@[simp, grind =] theorem dotProductCLM_apply {r : ℕ} (g V : Fin r → ℝ) :
    dotProductCLM g V = dotProduct g V := rfl

private lemma dotProduct_self_nonneg_real {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    0 ≤ dotProduct v v := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma dotProduct_self_eq_zero_iff_real {ι : Type*} [Fintype ι] {v : ι → ℝ} :
    dotProduct v v = 0 ↔ v = 0 := by
  rw [dotProduct, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _]; simp [funext_iff]

private lemma isSymm_transpose_mul_self {ι : Type*} [Fintype ι] {r : ℕ} (A : Matrix ι (Fin r) ℝ) :
    (Aᵀ * A).IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma dotProduct_transpose_mul_self_mulVec {ι : Type*} [Fintype ι] {r : ℕ}
    (A : Matrix ι (Fin r) ℝ) (v : Fin r → ℝ) :
    dotProduct v ((Aᵀ * A) *ᵥ v) = dotProduct (A *ᵥ v) (A *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma posSemidef_transpose_mul_self {ι : Type*} [Fintype ι] {r : ℕ}
    (A : Matrix ι (Fin r) ℝ) : (Aᵀ * A).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by simpa using isSymm_transpose_mul_self A)
    fun x ↦ by simpa only [star_trivial, dotProduct_transpose_mul_self_mulVec] using
      dotProduct_self_nonneg_real (A *ᵥ x)

private lemma posSemidef_smul_real {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ}
    (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c) : (c • M).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hM.isHermitian])
    fun x ↦ by
      have hx : 0 ≤ dotProduct x (M *ᵥ x) := by simpa using hM.dotProduct_mulVec_nonneg x
      simpa only [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
        mul_nonneg hc hx

private lemma singleBlock_sub_eq {ι : Type*} [Fintype ι] {r : ℕ}
    (A : Matrix ι (Fin r) ℝ) (y : ι → ℝ) (W W₀ : Fin r → ℝ) :
    dotProduct (A *ᵥ W - y) (A *ᵥ W - y) - dotProduct (A *ᵥ W₀ - y) (A *ᵥ W₀ - y) =
      dotProduct (W - W₀) ((Aᵀ * A) *ᵥ (W - W₀)) +
        2 * dotProduct ((Aᵀ * A) *ᵥ W₀ - Aᵀ *ᵥ y) (W - W₀) := by
  have hsplit : A *ᵥ W - y = (A *ᵥ W₀ - y) + A *ᵥ (W - W₀) := by
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Matrix.mulVec_sub]; ring
  have hlin : dotProduct (A *ᵥ W₀ - y) (A *ᵥ (W - W₀)) =
      dotProduct ((Aᵀ * A) *ᵥ W₀ - Aᵀ *ᵥ y) (W - W₀) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_sub,
      Matrix.mulVec_mulVec]
  rw [hsplit, dotProduct_add, add_dotProduct, add_dotProduct,
    dotProduct_comm (A *ᵥ (W - W₀)) (A *ᵥ W₀ - y),
    dotProduct_transpose_mul_self_mulVec A (W - W₀), hlin]; ring

private lemma convexOn_of_quad_sub_eq {r : ℕ} {Φ : (Fin r → ℝ) → ℝ}
    {M : Matrix (Fin r) (Fin r) ℝ} {b : Fin r → ℝ} (hM : M.PosSemidef)
    (hquad : ∀ W W₀ : Fin r → ℝ,
      Φ W - Φ W₀ = dotProduct (W - W₀) (M *ᵥ (W - W₀)) + 2 * dotProduct (M *ᵥ W₀ - b) (W - W₀)) :
    ConvexOn ℝ Set.univ Φ := by
  refine ⟨convex_univ, fun x _ y _ α β hα hβ hαβ ↦ ?_⟩
  let z : Fin r → ℝ := α • x + β • y
  have hx := hquad x z; have hy := hquad y z
  have hcomb : α • (x - z) + β • (y - z) = 0 := by
    ext q; simp only [z, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul]
    calc α * (x q - (α * x q + β * y q)) + β * (y q - (α * x q + β * y q))
      _ = (1 - (α + β)) * (α * x q + β * y q) := by ring
      _ = 0 := by rw [hαβ]; ring
  have hlin : α * dotProduct (M *ᵥ z - b) (x - z) + β * dotProduct (M *ᵥ z - b) (y - z) = 0 := by
    have h1 : dotProduct (M *ᵥ z - b) (α • (x - z) + β • (y - z)) = 0 := by
      rw [hcomb, dotProduct_zero]
    simpa only [dotProduct_add, dotProduct_smul, smul_eq_mul] using h1
  have hqx : 0 ≤ dotProduct (x - z) (M *ᵥ (x - z)) := by
    simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg (x - z)
  have hqy : 0 ≤ dotProduct (y - z) (M *ᵥ (y - z)) := by
    simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg (y - z)
  have hnn := add_nonneg (mul_nonneg hα hqx) (mul_nonneg hβ hqy)
  have hsum : α * (Φ x - Φ z) + β * (Φ y - Φ z) =
      α * dotProduct (x - z) (M *ᵥ (x - z)) + β * dotProduct (y - z) (M *ᵥ (y - z)) := by
    rw [hx, hy]; linarith
  have hfz : α * Φ z + β * Φ z = Φ z := by rw [← add_mul, hαβ, one_mul]
  change Φ z ≤ α * Φ x + β * Φ y; linarith

private lemma hasFDerivAt_of_quad_sub_eq {r : ℕ} {Φ : (Fin r → ℝ) → ℝ}
    {M : Matrix (Fin r) (Fin r) ℝ} {b : Fin r → ℝ}
    (hquad : ∀ W W₀ : Fin r → ℝ,
      Φ W - Φ W₀ = dotProduct (W - W₀) (M *ᵥ (W - W₀)) + 2 * dotProduct (M *ᵥ W₀ - b) (W - W₀))
    (W : Fin r → ℝ) : HasFDerivAt Φ (2 • dotProductCLM (M *ᵥ W - b)) W := by
  let L : (Fin r → ℝ) →L[ℝ] ℝ := 2 • dotProductCLM (M *ᵥ W - b)
  let P : Fin r → (Fin r → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj
  have hsub : ∀ q : Fin r, HasFDerivAt (fun U : Fin r → ℝ ↦ P q U - W q) (P q) W :=
    fun q ↦ (P q).hasFDerivAt.sub_const (W q)
  have hinner : ∀ i : Fin r, HasFDerivAt (∑ j : Fin r, fun U : Fin r → ℝ ↦ M i j * (P j U - W j))
      (∑ j : Fin r, M i j • P j) W := fun i ↦ HasFDerivAt.sum fun j _ ↦ (hsub j).const_mul (M i j)
  have hquad_fn : HasFDerivAt (∑ i : Fin r, (fun U : Fin r → ℝ ↦ P i U - W i) *
        (∑ j : Fin r, fun U : Fin r → ℝ ↦ M i j * (P j U - W j)))
      (∑ i : Fin r, ((P i W - W i) • (∑ j : Fin r, M i j • P j) +
        ((∑ j : Fin r, fun U : Fin r → ℝ ↦ M i j * (P j U - W j)) W) • P i)) W :=
    HasFDerivAt.sum fun i _ ↦ (hsub i).mul (hinner i)
  have htot := ((hasFDerivAt_const (Φ W) W).add hquad_fn).add (L.hasFDerivAt.sub_const (L W))
  convert htot using 1
  · ext U; have hU := hquad U W
    have hLU : L U - L W = 2 * dotProduct (M *ᵥ W - b) (U - W) := by
      rw [← L.map_sub U W]; simp [L]
    have hQ : ((∑ i : Fin r, (fun V : Fin r → ℝ ↦ P i V - W i) *
        (∑ j : Fin r, fun V : Fin r → ℝ ↦ M i j * (P j V - W j))) U) =
        dotProduct (U - W) (M *ᵥ (U - W)) := by simp [P, dotProduct, Matrix.mulVec, Pi.sub_apply]
    change Φ U = (Φ W + _) + (L U - L W); rw [hQ, hLU]; linarith
  · ext V; simp [P, L, sub_dotProduct]

private lemma isMinOn_iff_normalEq_of_quad_sub_eq {r : ℕ} {Φ : (Fin r → ℝ) → ℝ}
    {M : Matrix (Fin r) (Fin r) ℝ} {b : Fin r → ℝ} (hM : M.PosSemidef)
    (hquad : ∀ W W₀ : Fin r → ℝ,
      Φ W - Φ W₀ = dotProduct (W - W₀) (M *ᵥ (W - W₀)) + 2 * dotProduct (M *ᵥ W₀ - b) (W - W₀))
    (W₀ : Fin r → ℝ) : IsMinOn Φ Set.univ W₀ ↔ M *ᵥ W₀ = b := by
  constructor
  · intro hmin; by_contra hne
    let g : Fin r → ℝ := M *ᵥ W₀ - b
    have hd_pos : 0 < dotProduct g g := lt_of_le_of_ne (dotProduct_self_nonneg_real g)
      (fun h0 ↦ sub_ne_zero.mpr hne (dotProduct_self_eq_zero_iff_real.mp h0.symm))
    have hc_nn : 0 ≤ dotProduct g (M *ᵥ g) := by simpa using hM.dotProduct_mulVec_nonneg g
    let τ : ℝ := dotProduct g g / (dotProduct g (M *ᵥ g) + 1)
    have hτ_pos : 0 < τ := div_pos hd_pos (by linarith)
    have hle : Φ W₀ ≤ Φ (W₀ - τ • g) := hmin (Set.mem_univ _)
    have hdiff := hquad (W₀ - τ • g) W₀
    have hsub_eq : W₀ - τ • g - W₀ = (-τ) • g := by ext q; simp [smul_eq_mul]
    rw [hsub_eq, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul] at hdiff
    have htc : τ * dotProduct g (M *ᵥ g) < dotProduct g g := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
    have hneg : Φ (W₀ - τ • g) - Φ W₀ < 0 := by
      calc Φ (W₀ - τ • g) - Φ W₀
        _ = τ * (τ * dotProduct g (M *ᵥ g) - 2 * dotProduct g g) := by linarith
        _ < τ * 0 := mul_lt_mul_of_pos_left (by linarith) hτ_pos
        _ = 0 := mul_zero τ
    linarith
  · intro heq W _
    have hdiff := hquad W W₀
    have hq_nn : 0 ≤ dotProduct (W - W₀) (M *ᵥ (W - W₀)) := by
      simpa using hM.dotProduct_mulVec_nonneg (W - W₀)
    rw [heq, sub_self, zero_dotProduct, mul_zero, add_zero] at hdiff
    change Φ W₀ ≤ Φ W; linarith

/-! #### Core theorems for Dirichlet one-shot transfer -/

section DirichletTransfer

variable {ι_pde ι_ic ι_bcL ι_bcR : Type*}
  [Fintype ι_pde] [Fintype ι_ic] [Fintype ι_bcL] [Fintype ι_bcR]

/-- Matrix-form one-shot transfer loss in $W \in \mathbb{R}^r$ for sampled data
$(f^*, g^*, B_L^*, B_R^*)$. -/
def transferLoss {r : ℕ} (w_pde w_ic w_bc : ℝ)
    (D_H : Matrix ι_pde (Fin r) ℝ) (H_0 : Matrix ι_ic (Fin r) ℝ)
    (H_L : Matrix ι_bcL (Fin r) ℝ) (H_R : Matrix ι_bcR (Fin r) ℝ)
    (f_vec : ι_pde → ℝ) (g_vec : ι_ic → ℝ) (bL_vec : ι_bcL → ℝ) (bR_vec : ι_bcR → ℝ)
    (W : Fin r → ℝ) : ℝ :=
  w_pde * dotProduct (D_H *ᵥ W - f_vec) (D_H *ᵥ W - f_vec) +
    w_ic * dotProduct (H_0 *ᵥ W - g_vec) (H_0 *ᵥ W - g_vec) +
    w_bc * (dotProduct (H_L *ᵥ W - bL_vec) (H_L *ᵥ W - bL_vec) +
      dotProduct (H_R *ᵥ W - bR_vec) (H_R *ᵥ W - bR_vec))

theorem transferLoss_def {r : ℕ} (w_pde w_ic w_bc : ℝ)
    (D_H : Matrix ι_pde (Fin r) ℝ) (H_0 : Matrix ι_ic (Fin r) ℝ)
    (H_L : Matrix ι_bcL (Fin r) ℝ) (H_R : Matrix ι_bcR (Fin r) ℝ)
    (f_vec : ι_pde → ℝ) (g_vec : ι_ic → ℝ) (bL_vec : ι_bcL → ℝ) (bR_vec : ι_bcR → ℝ)
    (W : Fin r → ℝ) :
    transferLoss w_pde w_ic w_bc D_H H_0 H_L H_R f_vec g_vec bL_vec bR_vec W =
      w_pde * dotProduct (D_H *ᵥ W - f_vec) (D_H *ᵥ W - f_vec) +
        w_ic * dotProduct (H_0 *ᵥ W - g_vec) (H_0 *ᵥ W - g_vec) +
        w_bc * (dotProduct (H_L *ᵥ W - bL_vec) (H_L *ᵥ W - bL_vec) +
          dotProduct (H_R *ᵥ W - bR_vec) (H_R *ᵥ W - bR_vec)) := rfl

/-- Exact equality between `transferLoss` and `singleHeadDirichletLoss` on `headOutput H W` for
$C^n$ latent coordinates. -/
theorem transferLoss_eq_singleHeadDirichletLoss {n r : ℕ}
    (w_pde w_ic w_bc : ℝ) (D : LinearPDEOp n) (xL xR : ℝ) {H : ℝ → ℝ → (Fin r → ℝ)}
    (hH : ∀ q : Fin r, ContDiff ℝ n (Function.uncurry (fun x t ↦ H x t q)))
    (pts_pde : ι_pde → ℝ × ℝ) (pts_ic : ι_ic → ℝ) (pts_bcL : ι_bcL → ℝ) (pts_bcR : ι_bcR → ℝ)
    (f : ℝ → ℝ → ℝ) (g bL bR : ℝ → ℝ) (W : Fin r → ℝ) :
    transferLoss w_pde w_ic w_bc
        (pdeDesignMatrix D H pts_pde) (icDesignMatrix H pts_ic)
        (bcDesignMatrix H xL pts_bcL) (bcDesignMatrix H xR pts_bcR)
        (fun i ↦ f (pts_pde i).1 (pts_pde i).2) (fun i ↦ g (pts_ic i))
        (fun i ↦ bL (pts_bcL i)) (fun i ↦ bR (pts_bcR i)) W =
      singleHeadDirichletLoss w_pde w_ic w_bc D xL xR pts_pde pts_ic pts_bcL pts_bcR
        f g bL bR (headOutput H W) := by
  rw [transferLoss_def, singleHeadDirichletLoss_def]
  simp only [dotProduct, Pi.sub_apply, pdeDesignMatrix_mulVec_apply D hH,
    icDesignMatrix_mulVec_apply, bcDesignMatrix_mulVec_apply, headOutput_apply, sq]

/-- Task-invariant one-shot transfer normal matrix
$M = w_{\mathrm{pde}} \mathcal{D}_H^T \mathcal{D}_H + w_{\mathrm{IC}} H_0^T H_0 +
w_{\mathrm{BC}} (H_L^T H_L + H_R^T H_R) \in \mathbb{R}^{r \times r}$, independent of
$(f^*, g^*, B_L^*, B_R^*)$. -/
def transferMatrix {r : ℕ} (w_pde w_ic w_bc : ℝ)
    (D_H : Matrix ι_pde (Fin r) ℝ) (H_0 : Matrix ι_ic (Fin r) ℝ)
    (H_L : Matrix ι_bcL (Fin r) ℝ) (H_R : Matrix ι_bcR (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  w_pde • (D_Hᵀ * D_H) + w_ic • (H_0ᵀ * H_0) + w_bc • (H_Lᵀ * H_L + H_Rᵀ * H_R)

theorem transferMatrix_def {r : ℕ} (w_pde w_ic w_bc : ℝ)
    (D_H : Matrix ι_pde (Fin r) ℝ) (H_0 : Matrix ι_ic (Fin r) ℝ)
    (H_L : Matrix ι_bcL (Fin r) ℝ) (H_R : Matrix ι_bcR (Fin r) ℝ) :
    transferMatrix w_pde w_ic w_bc D_H H_0 H_L H_R =
      w_pde • (D_Hᵀ * D_H) + w_ic • (H_0ᵀ * H_0) + w_bc • (H_Lᵀ * H_L + H_Rᵀ * H_R) := rfl

/-- Right-hand side vector
$w_{\mathrm{pde}} \mathcal{D}_H^T f^* + w_{\mathrm{IC}} H_0^T g^* +
w_{\mathrm{BC}} (H_L^T B_L^* + H_R^T B_R^*) \in \mathbb{R}^r$ of the one-shot normal equations. -/
def transferRHS {r : ℕ} (w_pde w_ic w_bc : ℝ)
    (D_H : Matrix ι_pde (Fin r) ℝ) (H_0 : Matrix ι_ic (Fin r) ℝ)
    (H_L : Matrix ι_bcL (Fin r) ℝ) (H_R : Matrix ι_bcR (Fin r) ℝ)
    (f_vec : ι_pde → ℝ) (g_vec : ι_ic → ℝ) (bL_vec : ι_bcL → ℝ) (bR_vec : ι_bcR → ℝ) :
    Fin r → ℝ :=
  w_pde • (D_Hᵀ *ᵥ f_vec) + w_ic • (H_0ᵀ *ᵥ g_vec) + w_bc • (H_Lᵀ *ᵥ bL_vec + H_Rᵀ *ᵥ bR_vec)

theorem transferRHS_def {r : ℕ} (w_pde w_ic w_bc : ℝ)
    (D_H : Matrix ι_pde (Fin r) ℝ) (H_0 : Matrix ι_ic (Fin r) ℝ)
    (H_L : Matrix ι_bcL (Fin r) ℝ) (H_R : Matrix ι_bcR (Fin r) ℝ)
    (f_vec : ι_pde → ℝ) (g_vec : ι_ic → ℝ) (bL_vec : ι_bcL → ℝ) (bR_vec : ι_bcR → ℝ) :
    transferRHS w_pde w_ic w_bc D_H H_0 H_L H_R f_vec g_vec bL_vec bR_vec =
      w_pde • (D_Hᵀ *ᵥ f_vec) + w_ic • (H_0ᵀ *ᵥ g_vec) +
        w_bc • (H_Lᵀ *ᵥ bL_vec + H_Rᵀ *ᵥ bR_vec) := rfl

/-- Closed-form one-shot transfer weight vector $W^* = M^{-1} b \in \mathbb{R}^r$. -/
def oneShotWeights {r : ℕ} (w_pde w_ic w_bc : ℝ)
    (D_H : Matrix ι_pde (Fin r) ℝ) (H_0 : Matrix ι_ic (Fin r) ℝ)
    (H_L : Matrix ι_bcL (Fin r) ℝ) (H_R : Matrix ι_bcR (Fin r) ℝ)
    (f_vec : ι_pde → ℝ) (g_vec : ι_ic → ℝ) (bL_vec : ι_bcL → ℝ) (bR_vec : ι_bcR → ℝ) :
    Fin r → ℝ :=
  (transferMatrix w_pde w_ic w_bc D_H H_0 H_L H_R)⁻¹ *ᵥ
    transferRHS w_pde w_ic w_bc D_H H_0 H_L H_R f_vec g_vec bL_vec bR_vec

theorem oneShotWeights_def {r : ℕ} (w_pde w_ic w_bc : ℝ)
    (D_H : Matrix ι_pde (Fin r) ℝ) (H_0 : Matrix ι_ic (Fin r) ℝ)
    (H_L : Matrix ι_bcL (Fin r) ℝ) (H_R : Matrix ι_bcR (Fin r) ℝ)
    (f_vec : ι_pde → ℝ) (g_vec : ι_ic → ℝ) (bL_vec : ι_bcL → ℝ) (bR_vec : ι_bcR → ℝ) :
    oneShotWeights w_pde w_ic w_bc D_H H_0 H_L H_R f_vec g_vec bL_vec bR_vec =
      (transferMatrix w_pde w_ic w_bc D_H H_0 H_L H_R)⁻¹ *ᵥ
        transferRHS w_pde w_ic w_bc D_H H_0 H_L H_R f_vec g_vec bL_vec bR_vec := rfl

/-- Nonnegativity of `transferLoss` for nonnegative weights. -/
theorem transferLoss_nonneg {r : ℕ} {w_pde w_ic w_bc : ℝ} (hwp : 0 ≤ w_pde) (hwi : 0 ≤ w_ic)
    (hwb : 0 ≤ w_bc) (D_H : Matrix ι_pde (Fin r) ℝ) (H_0 : Matrix ι_ic (Fin r) ℝ)
    (H_L : Matrix ι_bcL (Fin r) ℝ) (H_R : Matrix ι_bcR (Fin r) ℝ) (f_vec : ι_pde → ℝ)
    (g_vec : ι_ic → ℝ) (bL_vec : ι_bcL → ℝ) (bR_vec : ι_bcR → ℝ) (W : Fin r → ℝ) :
    0 ≤ transferLoss w_pde w_ic w_bc D_H H_0 H_L H_R f_vec g_vec bL_vec bR_vec W :=
  add_nonneg (add_nonneg (mul_nonneg hwp (dotProduct_self_nonneg_real _))
    (mul_nonneg hwi (dotProduct_self_nonneg_real _)))
    (mul_nonneg hwb (add_nonneg (dotProduct_self_nonneg_real _) (dotProduct_self_nonneg_real _)))

/-- Unconditional symmetry (`Mᵀ = M`) of `transferMatrix`. -/
theorem isSymm_transferMatrix {r : ℕ} (w_pde w_ic w_bc : ℝ) (D_H : Matrix ι_pde (Fin r) ℝ)
    (H_0 : Matrix ι_ic (Fin r) ℝ) (H_L : Matrix ι_bcL (Fin r) ℝ) (H_R : Matrix ι_bcR (Fin r) ℝ) :
    (transferMatrix w_pde w_ic w_bc D_H H_0 H_L H_R).IsSymm :=
  (((isSymm_transpose_mul_self D_H).smul w_pde).add ((isSymm_transpose_mul_self H_0).smul w_ic)).add
    (((isSymm_transpose_mul_self H_L).add (isSymm_transpose_mul_self H_R)).smul w_bc)

/-- Positive semidefiniteness of `transferMatrix` for nonnegative weights. -/
theorem posSemidef_transferMatrix {r : ℕ} {w_pde w_ic w_bc : ℝ} (hwp : 0 ≤ w_pde) (hwi : 0 ≤ w_ic)
    (hwb : 0 ≤ w_bc) (D_H : Matrix ι_pde (Fin r) ℝ) (H_0 : Matrix ι_ic (Fin r) ℝ)
    (H_L : Matrix ι_bcL (Fin r) ℝ) (H_R : Matrix ι_bcR (Fin r) ℝ) :
    (transferMatrix w_pde w_ic w_bc D_H H_0 H_L H_R).PosSemidef :=
  ((posSemidef_smul_real (posSemidef_transpose_mul_self D_H) hwp).add
    (posSemidef_smul_real (posSemidef_transpose_mul_self H_0) hwi)).add
    (posSemidef_smul_real ((posSemidef_transpose_mul_self H_L).add
      (posSemidef_transpose_mul_self H_R)) hwb)

/-- Quadratic form identity expanding $v^T M v$ into weighted squared residual norms. -/
theorem dotProduct_transferMatrix_mulVec {r : ℕ} (w_pde w_ic w_bc : ℝ)
    (D_H : Matrix ι_pde (Fin r) ℝ) (H_0 : Matrix ι_ic (Fin r) ℝ) (H_L : Matrix ι_bcL (Fin r) ℝ)
    (H_R : Matrix ι_bcR (Fin r) ℝ) (v : Fin r → ℝ) :
    dotProduct v (transferMatrix w_pde w_ic w_bc D_H H_0 H_L H_R *ᵥ v) =
      w_pde * dotProduct (D_H *ᵥ v) (D_H *ᵥ v) + w_ic * dotProduct (H_0 *ᵥ v) (H_0 *ᵥ v) +
        w_bc * (dotProduct (H_L *ᵥ v) (H_L *ᵥ v) + dotProduct (H_R *ᵥ v) (H_R *ᵥ v)) := by
  rw [transferMatrix_def]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    dotProduct_transpose_mul_self_mulVec]

/-- Exact second-order Taylor identity for `transferLoss` around any $W_0 \in \mathbb{R}^r$. -/
theorem transferLoss_sub_eq {r : ℕ} (w_pde w_ic w_bc : ℝ) (D_H : Matrix ι_pde (Fin r) ℝ)
    (H_0 : Matrix ι_ic (Fin r) ℝ) (H_L : Matrix ι_bcL (Fin r) ℝ) (H_R : Matrix ι_bcR (Fin r) ℝ)
    (f_vec : ι_pde → ℝ) (g_vec : ι_ic → ℝ) (bL_vec : ι_bcL → ℝ) (bR_vec : ι_bcR → ℝ)
    (W W₀ : Fin r → ℝ) :
    transferLoss w_pde w_ic w_bc D_H H_0 H_L H_R f_vec g_vec bL_vec bR_vec W -
        transferLoss w_pde w_ic w_bc D_H H_0 H_L H_R f_vec g_vec bL_vec bR_vec W₀ =
      dotProduct (W - W₀) (transferMatrix w_pde w_ic w_bc D_H H_0 H_L H_R *ᵥ (W - W₀)) +
        2 * dotProduct (transferMatrix w_pde w_ic w_bc D_H H_0 H_L H_R *ᵥ W₀ -
          transferRHS w_pde w_ic w_bc D_H H_0 H_L H_R f_vec g_vec bL_vec bR_vec) (W - W₀) := by
  have hdiff : transferLoss w_pde w_ic w_bc D_H H_0 H_L H_R f_vec g_vec bL_vec bR_vec W -
      transferLoss w_pde w_ic w_bc D_H H_0 H_L H_R f_vec g_vec bL_vec bR_vec W₀ =
      w_pde * (dotProduct (D_H *ᵥ W - f_vec) (D_H *ᵥ W - f_vec) -
        dotProduct (D_H *ᵥ W₀ - f_vec) (D_H *ᵥ W₀ - f_vec)) +
      w_ic * (dotProduct (H_0 *ᵥ W - g_vec) (H_0 *ᵥ W - g_vec) -
        dotProduct (H_0 *ᵥ W₀ - g_vec) (H_0 *ᵥ W₀ - g_vec)) +
      w_bc * ((dotProduct (H_L *ᵥ W - bL_vec) (H_L *ᵥ W - bL_vec) -
          dotProduct (H_L *ᵥ W₀ - bL_vec) (H_L *ᵥ W₀ - bL_vec)) +
        (dotProduct (H_R *ᵥ W - bR_vec) (H_R *ᵥ W - bR_vec) -
          dotProduct (H_R *ᵥ W₀ - bR_vec) (H_R *ᵥ W₀ - bR_vec))) := by
    rw [transferLoss_def, transferLoss_def]; ring
  rw [hdiff, singleBlock_sub_eq D_H, singleBlock_sub_eq H_0, singleBlock_sub_eq H_L,
    singleBlock_sub_eq H_R, transferMatrix_def, transferRHS_def]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, sub_dotProduct, add_dotProduct, smul_dotProduct,
    dotProduct_add, dotProduct_smul, smul_eq_mul]; ring

/-- Global convexity of `transferLoss` on $\mathbb{R}^r$ for nonnegative weights. -/
theorem convexOn_transferLoss {r : ℕ} {w_pde w_ic w_bc : ℝ} (hwp : 0 ≤ w_pde) (hwi : 0 ≤ w_ic)
    (hwb : 0 ≤ w_bc) (D_H : Matrix ι_pde (Fin r) ℝ) (H_0 : Matrix ι_ic (Fin r) ℝ)
    (H_L : Matrix ι_bcL (Fin r) ℝ) (H_R : Matrix ι_bcR (Fin r) ℝ) (f_vec : ι_pde → ℝ)
    (g_vec : ι_ic → ℝ) (bL_vec : ι_bcL → ℝ) (bR_vec : ι_bcR → ℝ) :
    ConvexOn ℝ Set.univ (transferLoss w_pde w_ic w_bc D_H H_0 H_L H_R f_vec g_vec bL_vec bR_vec) :=
  convexOn_of_quad_sub_eq (posSemidef_transferMatrix hwp hwi hwb D_H H_0 H_L H_R)
    (transferLoss_sub_eq w_pde w_ic w_bc D_H H_0 H_L H_R f_vec g_vec bL_vec bR_vec)

/-- Exact Fréchet derivative of `transferLoss` at any $W \in \mathbb{R}^r$. -/
theorem hasFDerivAt_transferLoss {r : ℕ} (w_pde w_ic w_bc : ℝ) (D_H : Matrix ι_pde (Fin r) ℝ)
    (H_0 : Matrix ι_ic (Fin r) ℝ) (H_L : Matrix ι_bcL (Fin r) ℝ) (H_R : Matrix ι_bcR (Fin r) ℝ)
    (f_vec : ι_pde → ℝ) (g_vec : ι_ic → ℝ) (bL_vec : ι_bcL → ℝ) (bR_vec : ι_bcR → ℝ)
    (W : Fin r → ℝ) :
    HasFDerivAt (transferLoss w_pde w_ic w_bc D_H H_0 H_L H_R f_vec g_vec bL_vec bR_vec)
      (2 • dotProductCLM (transferMatrix w_pde w_ic w_bc D_H H_0 H_L H_R *ᵥ W -
        transferRHS w_pde w_ic w_bc D_H H_0 H_L H_R f_vec g_vec bL_vec bR_vec)) W :=
  hasFDerivAt_of_quad_sub_eq
    (transferLoss_sub_eq w_pde w_ic w_bc D_H H_0 H_L H_R f_vec g_vec bL_vec bR_vec) W

/-- Pointwise evaluation formula for `fderiv ℝ (transferLoss ...) W V`. -/
@[simp, grind =] theorem fderiv_transferLoss_apply {r : ℕ} (w_pde w_ic w_bc : ℝ)
    (D_H : Matrix ι_pde (Fin r) ℝ) (H_0 : Matrix ι_ic (Fin r) ℝ) (H_L : Matrix ι_bcL (Fin r) ℝ)
    (H_R : Matrix ι_bcR (Fin r) ℝ) (f_vec : ι_pde → ℝ) (g_vec : ι_ic → ℝ)
    (bL_vec : ι_bcL → ℝ) (bR_vec : ι_bcR → ℝ) (W V : Fin r → ℝ) :
    fderiv ℝ (transferLoss w_pde w_ic w_bc D_H H_0 H_L H_R f_vec g_vec bL_vec bR_vec) W V =
      2 * dotProduct (transferMatrix w_pde w_ic w_bc D_H H_0 H_L H_R *ᵥ W -
        transferRHS w_pde w_ic w_bc D_H H_0 H_L H_R f_vec g_vec bL_vec bR_vec) V := by
  rw [(hasFDerivAt_transferLoss w_pde w_ic w_bc D_H H_0 H_L H_R f_vec g_vec bL_vec bR_vec W).fderiv]
  simp

/-- Stationarity characterization: `fderiv ℝ (transferLoss ...) W = 0` iff $M W = b$. -/
theorem fderiv_transferLoss_eq_zero_iff_normalEq {r : ℕ} (w_pde w_ic w_bc : ℝ)
    (D_H : Matrix ι_pde (Fin r) ℝ) (H_0 : Matrix ι_ic (Fin r) ℝ) (H_L : Matrix ι_bcL (Fin r) ℝ)
    (H_R : Matrix ι_bcR (Fin r) ℝ) (f_vec : ι_pde → ℝ) (g_vec : ι_ic → ℝ)
    (bL_vec : ι_bcL → ℝ) (bR_vec : ι_bcR → ℝ) (W : Fin r → ℝ) :
    fderiv ℝ (transferLoss w_pde w_ic w_bc D_H H_0 H_L H_R f_vec g_vec bL_vec bR_vec) W = 0 ↔
      transferMatrix w_pde w_ic w_bc D_H H_0 H_L H_R *ᵥ W =
        transferRHS w_pde w_ic w_bc D_H H_0 H_L H_R f_vec g_vec bL_vec bR_vec := by
  rw [ContinuousLinearMap.ext_iff]
  simp only [fderiv_transferLoss_apply, zero_apply, mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
  exact ⟨fun hall ↦ sub_eq_zero.mp (dotProduct_self_eq_zero_iff_real.mp (hall _)),
    fun heq V ↦ by rw [heq, sub_self, zero_dotProduct]⟩

/-- For nonnegative weights, $W$ globally minimizes `transferLoss` iff $M W = b$. -/
theorem isMinOn_transferLoss_iff_normalEq {r : ℕ} {w_pde w_ic w_bc : ℝ} (hwp : 0 ≤ w_pde)
    (hwi : 0 ≤ w_ic) (hwb : 0 ≤ w_bc) (D_H : Matrix ι_pde (Fin r) ℝ) (H_0 : Matrix ι_ic (Fin r) ℝ)
    (H_L : Matrix ι_bcL (Fin r) ℝ) (H_R : Matrix ι_bcR (Fin r) ℝ) (f_vec : ι_pde → ℝ)
    (g_vec : ι_ic → ℝ) (bL_vec : ι_bcL → ℝ) (bR_vec : ι_bcR → ℝ) (W : Fin r → ℝ) :
    IsMinOn (transferLoss w_pde w_ic w_bc D_H H_0 H_L H_R f_vec g_vec bL_vec bR_vec) Set.univ W ↔
      transferMatrix w_pde w_ic w_bc D_H H_0 H_L H_R *ᵥ W =
        transferRHS w_pde w_ic w_bc D_H H_0 H_L H_R f_vec g_vec bL_vec bR_vec :=
  isMinOn_iff_normalEq_of_quad_sub_eq (posSemidef_transferMatrix hwp hwi hwb D_H H_0 H_L H_R)
    (transferLoss_sub_eq w_pde w_ic w_bc D_H H_0 H_L H_R f_vec g_vec bL_vec bR_vec) W

/-- Necessary and sufficient joint-kernel characterization of `(transferMatrix ...).PosDef` under
strictly positive weights. -/
theorem posDef_transferMatrix_iff {r : ℕ} {w_pde w_ic w_bc : ℝ} (hwp : 0 < w_pde) (hwi : 0 < w_ic)
    (hwb : 0 < w_bc) (D_H : Matrix ι_pde (Fin r) ℝ) (H_0 : Matrix ι_ic (Fin r) ℝ)
    (H_L : Matrix ι_bcL (Fin r) ℝ) (H_R : Matrix ι_bcR (Fin r) ℝ) :
    (transferMatrix w_pde w_ic w_bc D_H H_0 H_L H_R).PosDef ↔
      ∀ v : Fin r → ℝ, D_H *ᵥ v = 0 → H_0 *ᵥ v = 0 → H_L *ᵥ v = 0 → H_R *ᵥ v = 0 → v = 0 := by
  have hsym : (transferMatrix w_pde w_ic w_bc D_H H_0 H_L H_R).IsHermitian := by
    simpa using isSymm_transferMatrix w_pde w_ic w_bc D_H H_0 H_L H_R
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  simp only [hsym, true_and, star_trivial, dotProduct_transferMatrix_mulVec]
  refine ⟨fun hpos v hD h0 hL hR ↦ by
      by_contra hv; have hlt := hpos hv; simp [hD, h0, hL, hR] at hlt, fun hker v hv ↦ ?_⟩
  have h1 := dotProduct_self_nonneg_real (D_H *ᵥ v)
  have h2 := dotProduct_self_nonneg_real (H_0 *ᵥ v)
  have h3 := dotProduct_self_nonneg_real (H_L *ᵥ v)
  have h4 := dotProduct_self_nonneg_real (H_R *ᵥ v)
  refine lt_of_le_of_ne (by positivity) fun hzero ↦ hv ?_
  have hsum := hzero.symm
  rw [add_eq_zero_iff_of_nonneg (add_nonneg (mul_nonneg hwp.le h1) (mul_nonneg hwi.le h2))
      (mul_nonneg hwb.le (add_nonneg h3 h4)),
    add_eq_zero_iff_of_nonneg (mul_nonneg hwp.le h1) (mul_nonneg hwi.le h2),
    mul_eq_zero, or_iff_right hwp.ne', mul_eq_zero, or_iff_right hwi.ne',
    mul_eq_zero, or_iff_right hwb.ne', add_eq_zero_iff_of_nonneg h3 h4,
    dotProduct_self_eq_zero_iff_real, dotProduct_self_eq_zero_iff_real,
    dotProduct_self_eq_zero_iff_real, dotProduct_self_eq_zero_iff_real] at hsum
  exact hker v hsum.1.1 hsum.1.2 hsum.2.1 hsum.2.2

/-- Every positive-definite `transferMatrix` has invertible determinant (`IsUnit M.det`). -/
theorem isUnit_det_transferMatrix_of_posDef {r : ℕ} {w_pde w_ic w_bc : ℝ}
    {D_H : Matrix ι_pde (Fin r) ℝ} {H_0 : Matrix ι_ic (Fin r) ℝ} {H_L : Matrix ι_bcL (Fin r) ℝ}
    {H_R : Matrix ι_bcR (Fin r) ℝ} (hM : (transferMatrix w_pde w_ic w_bc D_H H_0 H_L H_R).PosDef) :
    IsUnit (transferMatrix w_pde w_ic w_bc D_H H_0 H_L H_R).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit

/-- Whenever `transferMatrix` is nonsingular, `oneShotWeights` solves $M W^* = b$. -/
theorem transferMatrix_mulVec_oneShotWeights {r : ℕ} {w_pde w_ic w_bc : ℝ}
    {D_H : Matrix ι_pde (Fin r) ℝ} {H_0 : Matrix ι_ic (Fin r) ℝ} {H_L : Matrix ι_bcL (Fin r) ℝ}
    {H_R : Matrix ι_bcR (Fin r) ℝ}
    (hdet : IsUnit (transferMatrix w_pde w_ic w_bc D_H H_0 H_L H_R).det) (f_vec : ι_pde → ℝ)
    (g_vec : ι_ic → ℝ) (bL_vec : ι_bcL → ℝ) (bR_vec : ι_bcR → ℝ) :
    transferMatrix w_pde w_ic w_bc D_H H_0 H_L H_R *ᵥ
      oneShotWeights w_pde w_ic w_bc D_H H_0 H_L H_R f_vec g_vec bL_vec bR_vec =
      transferRHS w_pde w_ic w_bc D_H H_0 H_L H_R f_vec g_vec bL_vec bR_vec := by
  rw [oneShotWeights_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Whenever `transferMatrix` is nonsingular, `oneShotWeights` uniquely solves $M W = b$. -/
theorem eq_oneShotWeights_iff_normalEq {r : ℕ} {w_pde w_ic w_bc : ℝ}
    {D_H : Matrix ι_pde (Fin r) ℝ} {H_0 : Matrix ι_ic (Fin r) ℝ} {H_L : Matrix ι_bcL (Fin r) ℝ}
    {H_R : Matrix ι_bcR (Fin r) ℝ}
    (hdet : IsUnit (transferMatrix w_pde w_ic w_bc D_H H_0 H_L H_R).det) (f_vec : ι_pde → ℝ)
    (g_vec : ι_ic → ℝ) (bL_vec : ι_bcL → ℝ) (bR_vec : ι_bcR → ℝ) (W : Fin r → ℝ) :
    transferMatrix w_pde w_ic w_bc D_H H_0 H_L H_R *ᵥ W =
        transferRHS w_pde w_ic w_bc D_H H_0 H_L H_R f_vec g_vec bL_vec bR_vec ↔
      W = oneShotWeights w_pde w_ic w_bc D_H H_0 H_L H_R f_vec g_vec bL_vec bR_vec :=
  ⟨fun heq ↦ by rw [oneShotWeights_def, ← heq, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec],
   fun h ↦ h ▸ transferMatrix_mulVec_oneShotWeights hdet f_vec g_vec bL_vec bR_vec⟩

/-- Under `M.PosDef`, `oneShotWeights` is the unique stationary point of `transferLoss`. -/
theorem fderiv_transferLoss_eq_zero_iff_eq_oneShotWeights {r : ℕ} {w_pde w_ic w_bc : ℝ}
    {D_H : Matrix ι_pde (Fin r) ℝ} {H_0 : Matrix ι_ic (Fin r) ℝ} {H_L : Matrix ι_bcL (Fin r) ℝ}
    {H_R : Matrix ι_bcR (Fin r) ℝ} (hM : (transferMatrix w_pde w_ic w_bc D_H H_0 H_L H_R).PosDef)
    (f_vec : ι_pde → ℝ) (g_vec : ι_ic → ℝ) (bL_vec : ι_bcL → ℝ) (bR_vec : ι_bcR → ℝ)
    (W : Fin r → ℝ) :
    fderiv ℝ (transferLoss w_pde w_ic w_bc D_H H_0 H_L H_R f_vec g_vec bL_vec bR_vec) W = 0 ↔
      W = oneShotWeights w_pde w_ic w_bc D_H H_0 H_L H_R f_vec g_vec bL_vec bR_vec :=
  (fderiv_transferLoss_eq_zero_iff_normalEq w_pde w_ic w_bc D_H H_0 H_L H_R
    f_vec g_vec bL_vec bR_vec W).trans (eq_oneShotWeights_iff_normalEq
      (isUnit_det_transferMatrix_of_posDef hM) f_vec g_vec bL_vec bR_vec W)

/-- Under `M.PosDef`, `oneShotWeights` is the unique strict global minimizer of `transferLoss`. -/
theorem transferLoss_oneShotWeights_lt {r : ℕ} {w_pde w_ic w_bc : ℝ}
    {D_H : Matrix ι_pde (Fin r) ℝ} {H_0 : Matrix ι_ic (Fin r) ℝ} {H_L : Matrix ι_bcL (Fin r) ℝ}
    {H_R : Matrix ι_bcR (Fin r) ℝ} (hM : (transferMatrix w_pde w_ic w_bc D_H H_0 H_L H_R).PosDef)
    (f_vec : ι_pde → ℝ) (g_vec : ι_ic → ℝ) (bL_vec : ι_bcL → ℝ) (bR_vec : ι_bcR → ℝ)
    {W : Fin r → ℝ}
    (hne : W ≠ oneShotWeights w_pde w_ic w_bc D_H H_0 H_L H_R f_vec g_vec bL_vec bR_vec) :
    transferLoss w_pde w_ic w_bc D_H H_0 H_L H_R f_vec g_vec bL_vec bR_vec
        (oneShotWeights w_pde w_ic w_bc D_H H_0 H_L H_R f_vec g_vec bL_vec bR_vec) <
      transferLoss w_pde w_ic w_bc D_H H_0 H_L H_R f_vec g_vec bL_vec bR_vec W := by
  let W_star := oneShotWeights w_pde w_ic w_bc D_H H_0 H_L H_R f_vec g_vec bL_vec bR_vec
  have hdiff := transferLoss_sub_eq w_pde w_ic w_bc D_H H_0 H_L H_R f_vec g_vec bL_vec bR_vec
    W W_star
  have hnorm := transferMatrix_mulVec_oneShotWeights (isUnit_det_transferMatrix_of_posDef hM)
    f_vec g_vec bL_vec bR_vec
  have hpos : 0 < dotProduct (W - W_star)
      (transferMatrix w_pde w_ic w_bc D_H H_0 H_L H_R *ᵥ (W - W_star)) := by
    simpa using hM.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  rw [hnorm, sub_self, zero_dotProduct, mul_zero, add_zero] at hdiff; linarith

/-- Under `M.PosDef`, $W$ globally minimizes `transferLoss` iff $W = \mathrm{oneShotWeights}$. -/
theorem isMinOn_transferLoss_iff_eq_oneShotWeights {r : ℕ} {w_pde w_ic w_bc : ℝ}
    {D_H : Matrix ι_pde (Fin r) ℝ} {H_0 : Matrix ι_ic (Fin r) ℝ} {H_L : Matrix ι_bcL (Fin r) ℝ}
    {H_R : Matrix ι_bcR (Fin r) ℝ} (hM : (transferMatrix w_pde w_ic w_bc D_H H_0 H_L H_R).PosDef)
    (f_vec : ι_pde → ℝ) (g_vec : ι_ic → ℝ) (bL_vec : ι_bcL → ℝ) (bR_vec : ι_bcR → ℝ)
    (W : Fin r → ℝ) :
    IsMinOn (transferLoss w_pde w_ic w_bc D_H H_0 H_L H_R f_vec g_vec bL_vec bR_vec) Set.univ W ↔
      W = oneShotWeights w_pde w_ic w_bc D_H H_0 H_L H_R f_vec g_vec bL_vec bR_vec :=
  (isMinOn_iff_normalEq_of_quad_sub_eq hM.posSemidef
    (transferLoss_sub_eq w_pde w_ic w_bc D_H H_0 H_L H_R f_vec g_vec bL_vec bR_vec) W).trans
    (eq_oneShotWeights_iff_normalEq (isUnit_det_transferMatrix_of_posDef hM)
      f_vec g_vec bL_vec bR_vec W)

end DirichletTransfer

/-! #### General multi-trace one-shot transfer (Neumann and initial-velocity traces) -/

section GeneralTraceTransfer

variable {ι_pde σ : Type*} {ι_tr : σ → Type*} [Fintype ι_pde] [Fintype σ] [∀ s, Fintype (ι_tr s)]

/-- General one-shot transfer loss combining `D_H` with a finite family `T_H` of trace matrices. -/
def generalTransferLoss {r : ℕ} (w_pde : ℝ) (w_tr : σ → ℝ) (D_H : Matrix ι_pde (Fin r) ℝ)
    (T_H : ∀ s, Matrix (ι_tr s) (Fin r) ℝ) (f_vec : ι_pde → ℝ) (y_tr : ∀ s, ι_tr s → ℝ)
    (W : Fin r → ℝ) : ℝ :=
  w_pde * dotProduct (D_H *ᵥ W - f_vec) (D_H *ᵥ W - f_vec) +
    ∑ s : σ, w_tr s * dotProduct (T_H s *ᵥ W - y_tr s) (T_H s *ᵥ W - y_tr s)

theorem generalTransferLoss_apply {r : ℕ} (w_pde : ℝ) (w_tr : σ → ℝ)
    (D_H : Matrix ι_pde (Fin r) ℝ) (T_H : ∀ s, Matrix (ι_tr s) (Fin r) ℝ)
    (f_vec : ι_pde → ℝ) (y_tr : ∀ s, ι_tr s → ℝ) (W : Fin r → ℝ) :
    generalTransferLoss w_pde w_tr D_H T_H f_vec y_tr W =
      w_pde * dotProduct (D_H *ᵥ W - f_vec) (D_H *ᵥ W - f_vec) +
        ∑ s : σ, w_tr s * dotProduct (T_H s *ᵥ W - y_tr s) (T_H s *ᵥ W - y_tr s) := rfl

/-- Task-invariant normal matrix
$M_{\mathrm{gen}} = w_{\mathrm{pde}} \mathcal{D}_H^T \mathcal{D}_H + \sum_s w_s T_s^T T_s$. -/
def generalTransferMatrix {r : ℕ} (w_pde : ℝ) (w_tr : σ → ℝ) (D_H : Matrix ι_pde (Fin r) ℝ)
    (T_H : ∀ s, Matrix (ι_tr s) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  w_pde • (D_Hᵀ * D_H) + ∑ s : σ, w_tr s • ((T_H s)ᵀ * T_H s)

/-- Right-hand side vector $w_{\mathrm{pde}} \mathcal{D}_H^T f^* + \sum_s w_s T_s^T y_s^*$. -/
def generalTransferRHS {r : ℕ} (w_pde : ℝ) (w_tr : σ → ℝ) (D_H : Matrix ι_pde (Fin r) ℝ)
    (T_H : ∀ s, Matrix (ι_tr s) (Fin r) ℝ) (f_vec : ι_pde → ℝ) (y_tr : ∀ s, ι_tr s → ℝ) :
    Fin r → ℝ := w_pde • (D_Hᵀ *ᵥ f_vec) + ∑ s : σ, w_tr s • ((T_H s)ᵀ *ᵥ y_tr s)

/-- Closed-form one-shot weights $W^* = M_{\mathrm{gen}}^{-1} b_{\mathrm{gen}}$. -/
def generalOneShotWeights {r : ℕ} (w_pde : ℝ) (w_tr : σ → ℝ) (D_H : Matrix ι_pde (Fin r) ℝ)
    (T_H : ∀ s, Matrix (ι_tr s) (Fin r) ℝ) (f_vec : ι_pde → ℝ) (y_tr : ∀ s, ι_tr s → ℝ) :
    Fin r → ℝ :=
  (generalTransferMatrix w_pde w_tr D_H T_H)⁻¹ *ᵥ generalTransferRHS w_pde w_tr D_H T_H f_vec y_tr

/-- Bridge from `DerivativeTraceCondition`s on `headOutput H W` to `generalTransferLoss`. -/
theorem generalTransferLoss_eq_pde_add_trace_losses {n r : ℕ} (w_pde : ℝ) (D : LinearPDEOp n)
    {H : ℝ → ℝ → (Fin r → ℝ)}
    (hH : ∀ q : Fin r, ContDiff ℝ n (Function.uncurry (fun x t ↦ H x t q)))
    (pts_pde : ι_pde → ℝ × ℝ) (f : ℝ → ℝ → ℝ) (cond : ∀ s : σ, DerivativeTraceCondition (ι_tr s))
    (hord : ∀ s : σ, (cond s).order.1 + (cond s).order.2 ≤ n) (W : Fin r → ℝ) :
    generalTransferLoss w_pde (fun s ↦ (cond s).weight) (pdeDesignMatrix D H pts_pde)
        (fun s ↦ (cond s).designMatrix H) (fun i ↦ f (pts_pde i).1 (pts_pde i).2)
        (fun s ↦ (cond s).target) W =
      w_pde * (∑ i : ι_pde, (D.eval (headOutput H W) (pts_pde i).1 (pts_pde i).2 -
          f (pts_pde i).1 (pts_pde i).2) ^ 2) + ∑ s : σ, (cond s).loss (headOutput H W) := by
  unfold generalTransferLoss; congr 1
  · congr 1; simp only [dotProduct, Pi.sub_apply, pdeDesignMatrix_mulVec_apply D hH, sq]
  · exact Finset.sum_congr rfl fun s _ ↦ ((cond s).loss_headOutput_eq hH (hord s) W).symm

/-- Symmetry of `generalTransferMatrix`. -/
theorem isSymm_generalTransferMatrix {r : ℕ} (w_pde : ℝ) (w_tr : σ → ℝ)
    (D_H : Matrix ι_pde (Fin r) ℝ) (T_H : ∀ s, Matrix (ι_tr s) (Fin r) ℝ) :
    (generalTransferMatrix w_pde w_tr D_H T_H).IsSymm := by
  unfold generalTransferMatrix; refine ((isSymm_transpose_mul_self D_H).smul w_pde).add ?_
  rw [Matrix.IsSymm, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun s _ ↦ (isSymm_transpose_mul_self (T_H s)).smul (w_tr s)

/-- Positive semidefiniteness of `generalTransferMatrix` for nonnegative weights. -/
theorem posSemidef_generalTransferMatrix {r : ℕ} {w_pde : ℝ} {w_tr : σ → ℝ} (hwp : 0 ≤ w_pde)
    (hwtr : ∀ s, 0 ≤ w_tr s) (D_H : Matrix ι_pde (Fin r) ℝ)
    (T_H : ∀ s, Matrix (ι_tr s) (Fin r) ℝ) :
    (generalTransferMatrix w_pde w_tr D_H T_H).PosSemidef :=
  (posSemidef_smul_real (posSemidef_transpose_mul_self D_H) hwp).add
    (Matrix.posSemidef_sum Finset.univ fun s _ ↦
      posSemidef_smul_real (posSemidef_transpose_mul_self (T_H s)) (hwtr s))

private lemma sum_matrix_mulVec {r : ℕ} (M_s : σ → Matrix (Fin r) (Fin r) ℝ) (v : Fin r → ℝ) :
    (∑ s : σ, M_s s) *ᵥ v = ∑ s : σ, M_s s *ᵥ v := by
  ext q; simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

private lemma dotProduct_finset_sum_left {r : ℕ} (u_s : σ → Fin r → ℝ) (v : Fin r → ℝ) :
    dotProduct (∑ s : σ, u_s s) v = ∑ s : σ, dotProduct (u_s s) v := by
  simp only [dotProduct, Finset.sum_apply, Finset.sum_mul]; exact Finset.sum_comm

private lemma dotProduct_finset_sum_right {r : ℕ} (u : Fin r → ℝ) (v_s : σ → Fin r → ℝ) :
    dotProduct u (∑ s : σ, v_s s) = ∑ s : σ, dotProduct u (v_s s) := by
  simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]; exact Finset.sum_comm

/-- Exact second-order Taylor identity for `generalTransferLoss`. -/
theorem generalTransferLoss_sub_eq {r : ℕ} (w_pde : ℝ) (w_tr : σ → ℝ)
    (D_H : Matrix ι_pde (Fin r) ℝ) (T_H : ∀ s, Matrix (ι_tr s) (Fin r) ℝ)
    (f_vec : ι_pde → ℝ) (y_tr : ∀ s, ι_tr s → ℝ) (W W₀ : Fin r → ℝ) :
    generalTransferLoss w_pde w_tr D_H T_H f_vec y_tr W -
        generalTransferLoss w_pde w_tr D_H T_H f_vec y_tr W₀ =
      dotProduct (W - W₀) (generalTransferMatrix w_pde w_tr D_H T_H *ᵥ (W - W₀)) +
        2 * dotProduct (generalTransferMatrix w_pde w_tr D_H T_H *ᵥ W₀ -
          generalTransferRHS w_pde w_tr D_H T_H f_vec y_tr) (W - W₀) := by
  unfold generalTransferLoss generalTransferMatrix generalTransferRHS; let Δ : Fin r → ℝ := W - W₀
  have hpde : dotProduct (D_H *ᵥ W - f_vec) (D_H *ᵥ W - f_vec) -
      dotProduct (D_H *ᵥ W₀ - f_vec) (D_H *ᵥ W₀ - f_vec) =
      dotProduct Δ ((D_Hᵀ * D_H) *ᵥ Δ) + 2 * dotProduct ((D_Hᵀ * D_H) *ᵥ W₀ - D_Hᵀ *ᵥ f_vec) Δ :=
    singleBlock_sub_eq D_H f_vec W W₀
  have htr : (∑ s : σ, w_tr s * dotProduct (T_H s *ᵥ W - y_tr s) (T_H s *ᵥ W - y_tr s)) -
      (∑ s : σ, w_tr s * dotProduct (T_H s *ᵥ W₀ - y_tr s) (T_H s *ᵥ W₀ - y_tr s)) =
      (∑ s : σ, w_tr s * dotProduct Δ (((T_H s)ᵀ * T_H s) *ᵥ Δ)) +
        2 * ((∑ s : σ, w_tr s * dotProduct (((T_H s)ᵀ * T_H s) *ᵥ W₀) Δ) -
          ∑ s : σ, w_tr s * dotProduct ((T_H s)ᵀ *ᵥ y_tr s) Δ) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hs : dotProduct (T_H s *ᵥ W - y_tr s) (T_H s *ᵥ W - y_tr s) -
        dotProduct (T_H s *ᵥ W₀ - y_tr s) (T_H s *ᵥ W₀ - y_tr s) =
        dotProduct Δ (((T_H s)ᵀ * T_H s) *ᵥ Δ) +
          2 * dotProduct (((T_H s)ᵀ * T_H s) *ᵥ W₀ - (T_H s)ᵀ *ᵥ y_tr s) Δ :=
      singleBlock_sub_eq (T_H s) (y_tr s) W W₀
    rw [← mul_sub, hs, sub_dotProduct (((T_H s)ᵀ * T_H s) *ᵥ W₀) ((T_H s)ᵀ *ᵥ y_tr s) Δ]; ring
  change (w_pde * _ + _) - (w_pde * _ + _) = dotProduct Δ (_ *ᵥ Δ) + 2 * dotProduct (_ *ᵥ W₀ - _) Δ
  have hsplit : (w_pde * dotProduct (D_H *ᵥ W - f_vec) (D_H *ᵥ W - f_vec) +
        ∑ s : σ, w_tr s * dotProduct (T_H s *ᵥ W - y_tr s) (T_H s *ᵥ W - y_tr s)) -
      (w_pde * dotProduct (D_H *ᵥ W₀ - f_vec) (D_H *ᵥ W₀ - f_vec) +
        ∑ s : σ, w_tr s * dotProduct (T_H s *ᵥ W₀ - y_tr s) (T_H s *ᵥ W₀ - y_tr s)) =
      w_pde * (dotProduct (D_H *ᵥ W - f_vec) (D_H *ᵥ W - f_vec) -
        dotProduct (D_H *ᵥ W₀ - f_vec) (D_H *ᵥ W₀ - f_vec)) +
      ((∑ s : σ, w_tr s * dotProduct (T_H s *ᵥ W - y_tr s) (T_H s *ᵥ W - y_tr s)) -
        ∑ s : σ, w_tr s * dotProduct (T_H s *ᵥ W₀ - y_tr s) (T_H s *ᵥ W₀ - y_tr s)) := by ring
  rw [hsplit, hpde, htr]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, sum_matrix_mulVec, sub_dotProduct,
    add_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul,
    dotProduct_finset_sum_left, dotProduct_finset_sum_right, smul_eq_mul]; ring

/-- Convexity of `generalTransferLoss` for nonnegative weights. -/
theorem convexOn_generalTransferLoss {r : ℕ} {w_pde : ℝ} {w_tr : σ → ℝ} (hwp : 0 ≤ w_pde)
    (hwtr : ∀ s, 0 ≤ w_tr s) (D_H : Matrix ι_pde (Fin r) ℝ) (T_H : ∀ s, Matrix (ι_tr s) (Fin r) ℝ)
    (f_vec : ι_pde → ℝ) (y_tr : ∀ s, ι_tr s → ℝ) :
    ConvexOn ℝ Set.univ (generalTransferLoss w_pde w_tr D_H T_H f_vec y_tr) :=
  convexOn_of_quad_sub_eq (posSemidef_generalTransferMatrix hwp hwtr D_H T_H)
    (generalTransferLoss_sub_eq w_pde w_tr D_H T_H f_vec y_tr)

/-- Exact Fréchet derivative of `generalTransferLoss`. -/
theorem hasFDerivAt_generalTransferLoss {r : ℕ} (w_pde : ℝ) (w_tr : σ → ℝ)
    (D_H : Matrix ι_pde (Fin r) ℝ) (T_H : ∀ s, Matrix (ι_tr s) (Fin r) ℝ)
    (f_vec : ι_pde → ℝ) (y_tr : ∀ s, ι_tr s → ℝ) (W : Fin r → ℝ) :
    HasFDerivAt (generalTransferLoss w_pde w_tr D_H T_H f_vec y_tr)
      (2 • dotProductCLM (generalTransferMatrix w_pde w_tr D_H T_H *ᵥ W -
        generalTransferRHS w_pde w_tr D_H T_H f_vec y_tr)) W :=
  hasFDerivAt_of_quad_sub_eq (generalTransferLoss_sub_eq w_pde w_tr D_H T_H f_vec y_tr) W

/-- Normal-equation characterization of global minimizers for `generalTransferLoss`. -/
theorem isMinOn_generalTransferLoss_iff_normalEq {r : ℕ} {w_pde : ℝ} {w_tr : σ → ℝ}
    (hwp : 0 ≤ w_pde) (hwtr : ∀ s, 0 ≤ w_tr s) (D_H : Matrix ι_pde (Fin r) ℝ)
    (T_H : ∀ s, Matrix (ι_tr s) (Fin r) ℝ) (f_vec : ι_pde → ℝ) (y_tr : ∀ s, ι_tr s → ℝ)
    (W : Fin r → ℝ) : IsMinOn (generalTransferLoss w_pde w_tr D_H T_H f_vec y_tr) Set.univ W ↔
      generalTransferMatrix w_pde w_tr D_H T_H *ᵥ W =
        generalTransferRHS w_pde w_tr D_H T_H f_vec y_tr :=
  isMinOn_iff_normalEq_of_quad_sub_eq (posSemidef_generalTransferMatrix hwp hwtr D_H T_H)
    (generalTransferLoss_sub_eq w_pde w_tr D_H T_H f_vec y_tr) W

/-- Positive-definiteness characterization for `generalTransferMatrix` under positive weights. -/
theorem posDef_generalTransferMatrix_iff {r : ℕ} {w_pde : ℝ} {w_tr : σ → ℝ} (hwp : 0 < w_pde)
    (hwtr : ∀ s, 0 < w_tr s) (D_H : Matrix ι_pde (Fin r) ℝ) (T_H : ∀ s, Matrix (ι_tr s) (Fin r) ℝ) :
    (generalTransferMatrix w_pde w_tr D_H T_H).PosDef ↔
      ∀ v : Fin r → ℝ, D_H *ᵥ v = 0 → (∀ s : σ, T_H s *ᵥ v = 0) → v = 0 := by
  have hsym : (generalTransferMatrix w_pde w_tr D_H T_H).IsHermitian := by
    simpa using isSymm_generalTransferMatrix w_pde w_tr D_H T_H
  have hquad : ∀ v : Fin r → ℝ, dotProduct v (generalTransferMatrix w_pde w_tr D_H T_H *ᵥ v) =
      w_pde * dotProduct (D_H *ᵥ v) (D_H *ᵥ v) +
        ∑ s : σ, w_tr s * dotProduct (T_H s *ᵥ v) (T_H s *ᵥ v) := fun v ↦ by
    unfold generalTransferMatrix
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, sum_matrix_mulVec, dotProduct_add, dotProduct_smul,
      dotProduct_finset_sum_right, smul_eq_mul, dotProduct_transpose_mul_self_mulVec]; congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_transpose_mul_self_mulVec]
  rw [Matrix.posDef_iff_dotProduct_mulVec]; simp only [hsym, true_and, star_trivial, hquad]
  refine ⟨fun hpos v hD hT ↦ by by_contra hv; have hlt := hpos hv; simp [hD, hT] at hlt,
    fun hker v hv ↦ ?_⟩
  have h1 := mul_nonneg hwp.le (dotProduct_self_nonneg_real (D_H *ᵥ v))
  have h2 : 0 ≤ ∑ s : σ, w_tr s * dotProduct (T_H s *ᵥ v) (T_H s *ᵥ v) :=
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (hwtr s).le (dotProduct_self_nonneg_real _)
  refine lt_of_le_of_ne (add_nonneg h1 h2) fun hzero ↦ hv ?_
  have hsum := hzero.symm
  rw [add_eq_zero_iff_of_nonneg h1 h2, mul_eq_zero, or_iff_right hwp.ne',
    dotProduct_self_eq_zero_iff_real, Finset.sum_eq_zero_iff_of_nonneg
      fun s _ ↦ mul_nonneg (hwtr s).le (dotProduct_self_nonneg_real _)] at hsum
  refine hker v hsum.1 fun s ↦ ?_
  have hs := hsum.2 s (Finset.mem_univ s)
  rwa [mul_eq_zero, or_iff_right (hwtr s).ne', dotProduct_self_eq_zero_iff_real] at hs

/-- Under `(generalTransferMatrix ...).PosDef`, `generalOneShotWeights` is the unique strict global
minimizer of `generalTransferLoss`. -/
theorem generalTransferLoss_generalOneShotWeights_lt {r : ℕ} {w_pde : ℝ} {w_tr : σ → ℝ}
    {D_H : Matrix ι_pde (Fin r) ℝ} {T_H : ∀ s, Matrix (ι_tr s) (Fin r) ℝ}
    (hM : (generalTransferMatrix w_pde w_tr D_H T_H).PosDef) (f_vec : ι_pde → ℝ)
    (y_tr : ∀ s, ι_tr s → ℝ) {W : Fin r → ℝ}
    (hne : W ≠ generalOneShotWeights w_pde w_tr D_H T_H f_vec y_tr) :
    generalTransferLoss w_pde w_tr D_H T_H f_vec y_tr
        (generalOneShotWeights w_pde w_tr D_H T_H f_vec y_tr) <
      generalTransferLoss w_pde w_tr D_H T_H f_vec y_tr W := by
  let W_star := generalOneShotWeights w_pde w_tr D_H T_H f_vec y_tr
  have hdet : IsUnit (generalTransferMatrix w_pde w_tr D_H T_H).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit
  have hnorm : generalTransferMatrix w_pde w_tr D_H T_H *ᵥ W_star =
      generalTransferRHS w_pde w_tr D_H T_H f_vec y_tr := by
    change generalTransferMatrix w_pde w_tr D_H T_H *ᵥ
      ((generalTransferMatrix w_pde w_tr D_H T_H)⁻¹ *ᵥ _) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hdiff := generalTransferLoss_sub_eq w_pde w_tr D_H T_H f_vec y_tr W W_star
  have hpos : 0 < dotProduct (W - W_star)
      (generalTransferMatrix w_pde w_tr D_H T_H *ᵥ (W - W_star)) := by
    simpa using hM.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  rw [hnorm, sub_self, zero_dotProduct, mul_zero, add_zero] at hdiff; linarith

end GeneralTraceTransfer

/-! ### 4. Recursive perturbative one-shot transfer and deep `Real.tanh` witness -/

section PerturbativeTransfer

variable {ι_pde ι_ic ι_bcL ι_bcR : Type*}
  [Fintype ι_pde] [Fintype ι_ic] [Fintype ι_bcL] [Fintype ι_bcR]

/-- Recursive sequence of perturbative one-shot weight vectors $W_j^* \in \mathbb{R}^r$:
order $0$ solves $(f, g, b_L, b_R)$ via $M^{-1}$, and each order $j \ge 1$ solves the homogeneous
IC/BC problem with polynomial forcing $f_j(u_0^*, \ldots, u_{j-1}^*)$ reusing $M^{-1}$. -/
def perturbativeOneShotWeights {n r : ℕ} (w_pde w_ic w_bc : ℝ) (D : LinearPDEOp n)
    (m : ℕ) (P : ℕ → ℝ) (xL xR : ℝ) (H : ℝ → ℝ → (Fin r → ℝ))
    (pts_pde : ι_pde → ℝ × ℝ) (pts_ic : ι_ic → ℝ) (pts_bcL : ι_bcL → ℝ) (pts_bcR : ι_bcR → ℝ)
    (f : ℝ → ℝ → ℝ) (g bL bR : ℝ → ℝ) : ℕ → (Fin r → ℝ)
  | 0 => oneShotWeights w_pde w_ic w_bc (pdeDesignMatrix D H pts_pde) (icDesignMatrix H pts_ic)
      (bcDesignMatrix H xL pts_bcL) (bcDesignMatrix H xR pts_bcR)
      (fun i ↦ f (pts_pde i).1 (pts_pde i).2) (fun i ↦ g (pts_ic i))
      (fun i ↦ bL (pts_bcL i)) (fun i ↦ bR (pts_bcR i))
  | k + 1 =>
      let prevSol : ℕ → ℝ → ℝ → ℝ := fun i x t ↦ if i < k + 1 then
        headOutput H (perturbativeOneShotWeights w_pde w_ic w_bc D m P xL xR H
          pts_pde pts_ic pts_bcL pts_bcR f g bL bR i) x t else 0
      w_pde • ((transferMatrix w_pde w_ic w_bc (pdeDesignMatrix D H pts_pde)
          (icDesignMatrix H pts_ic) (bcDesignMatrix H xL pts_bcL)
          (bcDesignMatrix H xR pts_bcR))⁻¹ *ᵥ
        ((pdeDesignMatrix D H pts_pde)ᵀ *ᵥ fun i ↦
          pertForcing m (k + 1) (k + 1) P prevSol (pts_pde i).1 (pts_pde i).2))
termination_by j => j

/-- Mode functions $u_j^*(x, t) = H(x, t) W_j^*$ generated by perturbative one-shot transfer. -/
def perturbativeOneShotSol {n r : ℕ} (w_pde w_ic w_bc : ℝ) (D : LinearPDEOp n)
    (m : ℕ) (P : ℕ → ℝ) (xL xR : ℝ) (H : ℝ → ℝ → (Fin r → ℝ))
    (pts_pde : ι_pde → ℝ × ℝ) (pts_ic : ι_ic → ℝ) (pts_bcL : ι_bcL → ℝ) (pts_bcR : ι_bcR → ℝ)
    (f : ℝ → ℝ → ℝ) (g bL bR : ℝ → ℝ) (j : ℕ) (x t : ℝ) : ℝ :=
  headOutput H (perturbativeOneShotWeights w_pde w_ic w_bc D m P xL xR H
    pts_pde pts_ic pts_bcL pts_bcR f g bL bR j) x t

@[simp, grind =] theorem perturbativeOneShotWeights_zero {n r : ℕ}
    (w_pde w_ic w_bc : ℝ) (D : LinearPDEOp n) (m : ℕ) (P : ℕ → ℝ) (xL xR : ℝ)
    (H : ℝ → ℝ → (Fin r → ℝ)) (pts_pde : ι_pde → ℝ × ℝ) (pts_ic : ι_ic → ℝ)
    (pts_bcL : ι_bcL → ℝ) (pts_bcR : ι_bcR → ℝ) (f : ℝ → ℝ → ℝ) (g bL bR : ℝ → ℝ) :
    perturbativeOneShotWeights w_pde w_ic w_bc D m P xL xR H
        pts_pde pts_ic pts_bcL pts_bcR f g bL bR 0 =
      oneShotWeights w_pde w_ic w_bc (pdeDesignMatrix D H pts_pde) (icDesignMatrix H pts_ic)
        (bcDesignMatrix H xL pts_bcL) (bcDesignMatrix H xR pts_bcR)
        (fun i ↦ f (pts_pde i).1 (pts_pde i).2) (fun i ↦ g (pts_ic i))
        (fun i ↦ bL (pts_bcL i)) (fun i ↦ bR (pts_bcR i)) := by rw [perturbativeOneShotWeights]

/-- For $1 \le j \le p$, `perturbativeOneShotWeights` at order $j$ coincides with `oneShotWeights`
for the homogeneous IC/BC problem $(f_j, 0, 0, 0)$ computed from `pertForcing m p j`. -/
theorem perturbativeOneShotWeights_eq_oneShotWeights_of_pos {n r : ℕ}
    (w_pde w_ic w_bc : ℝ) (D : LinearPDEOp n) (m p : ℕ) (P : ℕ → ℝ) (xL xR : ℝ)
    (H : ℝ → ℝ → (Fin r → ℝ)) (pts_pde : ι_pde → ℝ × ℝ) (pts_ic : ι_ic → ℝ)
    (pts_bcL : ι_bcL → ℝ) (pts_bcR : ι_bcR → ℝ) (f : ℝ → ℝ → ℝ) (g bL bR : ℝ → ℝ)
    {j : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ p) :
    perturbativeOneShotWeights w_pde w_ic w_bc D m P xL xR H
        pts_pde pts_ic pts_bcL pts_bcR f g bL bR j =
      oneShotWeights w_pde w_ic w_bc (pdeDesignMatrix D H pts_pde) (icDesignMatrix H pts_ic)
        (bcDesignMatrix H xL pts_bcL) (bcDesignMatrix H xR pts_bcR)
        (fun i ↦ pertForcing m p j P (perturbativeOneShotSol w_pde w_ic w_bc D m P xL xR H
          pts_pde pts_ic pts_bcL pts_bcR f g bL bR) (pts_pde i).1 (pts_pde i).2) 0 0 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [perturbativeOneShotWeights]
  have hforce : (fun i ↦ pertForcing m (k + 1) (k + 1) P
      (fun r_idx x t ↦ if r_idx < k + 1 then headOutput H (perturbativeOneShotWeights
        w_pde w_ic w_bc D m P xL xR H pts_pde pts_ic pts_bcL pts_bcR f g bL bR r_idx) x t else 0)
      (pts_pde i).1 (pts_pde i).2) = fun i ↦ pertForcing m p (k + 1) P (perturbativeOneShotSol
        w_pde w_ic w_bc D m P xL xR H pts_pde pts_ic pts_bcL pts_bcR f g bL bR)
        (pts_pde i).1 (pts_pde i).2 := by
    ext i; rw [pertForcing_congr_lt hj1 P (v := perturbativeOneShotSol w_pde w_ic w_bc D m P xL xR
      H pts_pde pts_ic pts_bcL pts_bcR f g bL bR) (fun r_idx hr ↦ ite_eq_left hr),
      pertForcing_indep_of_truncOrder hj1 le_rfl hjp]
  rw [hforce, oneShotWeights_def, transferRHS_def]; simp [Matrix.mulVec_zero, Matrix.mulVec_smul]

/-- Stagewise strict optimality of `perturbativeOneShotWeights` at order $0$ under `M.PosDef`. -/
theorem transferLoss_perturbativeOneShotWeights_zero_lt {n r : ℕ} {w_pde w_ic w_bc : ℝ}
    {D : LinearPDEOp n} (m : ℕ) (P : ℕ → ℝ) {xL xR : ℝ} {H : ℝ → ℝ → (Fin r → ℝ)}
    {pts_pde : ι_pde → ℝ × ℝ} {pts_ic : ι_ic → ℝ} {pts_bcL : ι_bcL → ℝ} {pts_bcR : ι_bcR → ℝ}
    (hM : (transferMatrix w_pde w_ic w_bc (pdeDesignMatrix D H pts_pde) (icDesignMatrix H pts_ic)
      (bcDesignMatrix H xL pts_bcL) (bcDesignMatrix H xR pts_bcR)).PosDef)
    (f : ℝ → ℝ → ℝ) (g bL bR : ℝ → ℝ) {W : Fin r → ℝ}
    (hne : W ≠ perturbativeOneShotWeights w_pde w_ic w_bc D m P xL xR H
      pts_pde pts_ic pts_bcL pts_bcR f g bL bR 0) :
    transferLoss w_pde w_ic w_bc (pdeDesignMatrix D H pts_pde) (icDesignMatrix H pts_ic)
        (bcDesignMatrix H xL pts_bcL) (bcDesignMatrix H xR pts_bcR)
        (fun i ↦ f (pts_pde i).1 (pts_pde i).2) (fun i ↦ g (pts_ic i))
        (fun i ↦ bL (pts_bcL i)) (fun i ↦ bR (pts_bcR i))
        (perturbativeOneShotWeights w_pde w_ic w_bc D m P xL xR H
          pts_pde pts_ic pts_bcL pts_bcR f g bL bR 0) <
      transferLoss w_pde w_ic w_bc (pdeDesignMatrix D H pts_pde) (icDesignMatrix H pts_ic)
        (bcDesignMatrix H xL pts_bcL) (bcDesignMatrix H xR pts_bcR)
        (fun i ↦ f (pts_pde i).1 (pts_pde i).2) (fun i ↦ g (pts_ic i))
        (fun i ↦ bL (pts_bcL i)) (fun i ↦ bR (pts_bcR i)) W := by
  rw [perturbativeOneShotWeights_zero] at hne ⊢; exact transferLoss_oneShotWeights_lt hM _ _ _ _ hne

/-- Stagewise strict optimality of `perturbativeOneShotWeights` at every order $1 \le j \le p$. -/
theorem transferLoss_perturbativeOneShotWeights_lt_of_pos {n r : ℕ} {w_pde w_ic w_bc : ℝ}
    {D : LinearPDEOp n} (m p : ℕ) (P : ℕ → ℝ) {xL xR : ℝ} {H : ℝ → ℝ → (Fin r → ℝ)}
    {pts_pde : ι_pde → ℝ × ℝ} {pts_ic : ι_ic → ℝ} {pts_bcL : ι_bcL → ℝ} {pts_bcR : ι_bcR → ℝ}
    (hM : (transferMatrix w_pde w_ic w_bc (pdeDesignMatrix D H pts_pde) (icDesignMatrix H pts_ic)
      (bcDesignMatrix H xL pts_bcL) (bcDesignMatrix H xR pts_bcR)).PosDef)
    (f : ℝ → ℝ → ℝ) (g bL bR : ℝ → ℝ) {j : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ p) {W : Fin r → ℝ}
    (hne : W ≠ perturbativeOneShotWeights w_pde w_ic w_bc D m P xL xR H
      pts_pde pts_ic pts_bcL pts_bcR f g bL bR j) :
    let f_j : ι_pde → ℝ := fun i ↦ pertForcing m p j P (perturbativeOneShotSol w_pde w_ic w_bc D
      m P xL xR H pts_pde pts_ic pts_bcL pts_bcR f g bL bR) (pts_pde i).1 (pts_pde i).2
    transferLoss w_pde w_ic w_bc (pdeDesignMatrix D H pts_pde) (icDesignMatrix H pts_ic)
        (bcDesignMatrix H xL pts_bcL) (bcDesignMatrix H xR pts_bcR) f_j 0 0 0
        (perturbativeOneShotWeights w_pde w_ic w_bc D m P xL xR H
          pts_pde pts_ic pts_bcL pts_bcR f g bL bR j) <
      transferLoss w_pde w_ic w_bc (pdeDesignMatrix D H pts_pde) (icDesignMatrix H pts_ic)
        (bcDesignMatrix H xL pts_bcL) (bcDesignMatrix H xR pts_bcR) f_j 0 0 0 W := by
  intro f_j; rw [perturbativeOneShotWeights_eq_oneShotWeights_of_pos w_pde w_ic w_bc D m p P xL xR
    H pts_pde pts_ic pts_bcL pts_bcR f g bL bR hj1 hjp] at hne ⊢
  exact transferLoss_oneShotWeights_lt hM f_j 0 0 0 hne

/-- Latent-subspace closure: the order-$p$ truncated expansion collapses to a single linear readout
$H(x, t) \left(\sum_{j=0}^p \varepsilon^j W_j^*\right)$. -/
theorem truncExpansion_perturbativeOneShotSol_eq_headOutput {n r : ℕ}
    (w_pde w_ic w_bc : ℝ) (D : LinearPDEOp n) (m p : ℕ) (P : ℕ → ℝ) (ε xL xR : ℝ)
    (H : ℝ → ℝ → (Fin r → ℝ)) (pts_pde : ι_pde → ℝ × ℝ) (pts_ic : ι_ic → ℝ)
    (pts_bcL : ι_bcL → ℝ) (pts_bcR : ι_bcR → ℝ) (f : ℝ → ℝ → ℝ) (g bL bR : ℝ → ℝ) (x t : ℝ) :
    truncExpansion p ε (perturbativeOneShotSol w_pde w_ic w_bc D m P xL xR H
        pts_pde pts_ic pts_bcL pts_bcR f g bL bR) x t =
      headOutput H (∑ j ∈ Finset.range (p + 1), ε ^ j • perturbativeOneShotWeights
        w_pde w_ic w_bc D m P xL xR H pts_pde pts_ic pts_bcL pts_bcR f g bL bR j) x t := by
  rw [truncExpansion_apply, headOutput_finset_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (headOutput_smul _ _ _ _ _).symm

/-- Exact latent-span recovery: if an exact $C^n$ perturbative hierarchy solution
$(u_0, \ldots, u_p)$ with zeroth-order data $(g, b_L, b_R)$ and homogeneous higher-order IC/BCs
lies in the span of a $C^n$ latent map $H$ with positive-definite `transferMatrix`, then
`perturbativeOneShotSol` recovers every mode $u_j$ ($0 \le j \le p$) on $\mathbb{R}^2$. -/
theorem perturbativeOneShotSol_eq_of_latent_hierarchy {n r : ℕ}
    {w_pde w_ic w_bc : ℝ} (hwp : 0 ≤ w_pde) (hwi : 0 ≤ w_ic) (hwb : 0 ≤ w_bc)
    {D : LinearPDEOp n} {m p : ℕ} {P : ℕ → ℝ} {xL xR : ℝ} {H : ℝ → ℝ → (Fin r → ℝ)}
    (hH : ∀ q : Fin r, ContDiff ℝ n (Function.uncurry (fun x t ↦ H x t q)))
    {pts_pde : ι_pde → ℝ × ℝ} {pts_ic : ι_ic → ℝ} {pts_bcL : ι_bcL → ℝ} {pts_bcR : ι_bcR → ℝ}
    (hM : (transferMatrix w_pde w_ic w_bc (pdeDesignMatrix D H pts_pde) (icDesignMatrix H pts_ic)
      (bcDesignMatrix H xL pts_bcL) (bcDesignMatrix H xR pts_bcR)).PosDef)
    {f : ℝ → ℝ → ℝ} {g bL bR : ℝ → ℝ} {u : ℕ → ℝ → ℝ → ℝ}
    (hsol : IsPerturbativeHierarchySol D m p P f u Set.univ)
    (hic0 : ∀ i : ι_ic, u 0 (pts_ic i) 0 = g (pts_ic i))
    (hbcL0 : ∀ i : ι_bcL, u 0 xL (pts_bcL i) = bL (pts_bcL i))
    (hbcR0 : ∀ i : ι_bcR, u 0 xR (pts_bcR i) = bR (pts_bcR i))
    (hhi : ∀ j, 1 ≤ j → j ≤ p → (∀ i : ι_ic, u j (pts_ic i) 0 = 0) ∧
      (∀ i : ι_bcL, u j xL (pts_bcL i) = 0) ∧ (∀ i : ι_bcR, u j xR (pts_bcR i) = 0))
    (hspan : ∀ j ≤ p, ∃ W_j : Fin r → ℝ, u j = headOutput H W_j) :
    ∀ j ≤ p, perturbativeOneShotSol w_pde w_ic w_bc D m P xL xR H
        pts_pde pts_ic pts_bcL pts_bcR f g bL bR j = u j := by
  rcases isPerturbativeHierarchySol_iff.mp hsol with ⟨_, hpde0, hpdej⟩
  let D_H := pdeDesignMatrix D H pts_pde; let H_0 := icDesignMatrix H pts_ic
  let H_L := bcDesignMatrix H xL pts_bcL; let H_R := bcDesignMatrix H xR pts_bcR
  let u_os := perturbativeOneShotSol w_pde w_ic w_bc D m P xL xR H
    pts_pde pts_ic pts_bcL pts_bcR f g bL bR
  intro j; induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hjp; obtain ⟨W_j, hu_j⟩ := hspan j hjp
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · have hp0 : ∀ i : ι_pde, D.eval (u 0) (pts_pde i).1 (pts_pde i).2 =
          f (pts_pde i).1 (pts_pde i).2 := fun i ↦ hpde0 _ _ (Set.mem_univ _)
      have hloss0 : transferLoss w_pde w_ic w_bc D_H H_0 H_L H_R
          (fun i ↦ f (pts_pde i).1 (pts_pde i).2) (fun i ↦ g (pts_ic i))
          (fun i ↦ bL (pts_bcL i)) (fun i ↦ bR (pts_bcR i)) W_j = 0 := by
        rw [transferLoss_eq_singleHeadDirichletLoss w_pde w_ic w_bc D xL xR hH, ← hu_j]
        simp only [singleHeadDirichletLoss_def, hp0, hic0, hbcL0, hbcR0, sub_self, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero,
          add_zero]
      have hmin : IsMinOn (transferLoss w_pde w_ic w_bc D_H H_0 H_L H_R
          (fun i ↦ f (pts_pde i).1 (pts_pde i).2) (fun i ↦ g (pts_ic i))
          (fun i ↦ bL (pts_bcL i)) (fun i ↦ bR (pts_bcR i))) Set.univ W_j := fun V _ ↦ by
        change transferLoss _ _ _ _ _ _ _ _ _ _ _ W_j ≤ _; rw [hloss0]
        exact transferLoss_nonneg hwp hwi hwb _ _ _ _ _ _ _ _ V
      have hW_eq := (isMinOn_transferLoss_iff_eq_oneShotWeights hM _ _ _ _ W_j).mp hmin
      ext x t; change headOutput H (perturbativeOneShotWeights w_pde w_ic w_bc D m P xL xR H
        pts_pde pts_ic pts_bcL pts_bcR f g bL bR 0) x t = u 0 x t
      rw [perturbativeOneShotWeights_zero, ← hW_eq, hu_j]
    · have hforce_eq : ∀ x t : ℝ, pertForcing m p j P u_os x t = pertForcing m p j P u x t :=
        fun x t ↦ pertForcing_congr_lt hj1 P fun i hij ↦
          congrFun (congrFun (ih i hij (by omega)) x) t
      have hp_j : ∀ i : ι_pde, D.eval (u j) (pts_pde i).1 (pts_pde i).2 =
          pertForcing m p j P u_os (pts_pde i).1 (pts_pde i).2 :=
        fun i ↦ (hpdej j hj1 hjp _ _ (Set.mem_univ _)).trans (hforce_eq _ _).symm
      rcases hhi j hj1 hjp with ⟨hic_j, hbcL_j, hbcR_j⟩
      have hlossj : transferLoss w_pde w_ic w_bc D_H H_0 H_L H_R
          (fun i ↦ pertForcing m p j P u_os (pts_pde i).1 (pts_pde i).2) 0 0 0 W_j = 0 := by
        have htr := transferLoss_eq_singleHeadDirichletLoss w_pde w_ic w_bc D xL xR hH
          pts_pde pts_ic pts_bcL pts_bcR (pertForcing m p j P u_os)
          (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) W_j
        change transferLoss w_pde w_ic w_bc D_H H_0 H_L H_R
          (fun i ↦ pertForcing m p j P u_os (pts_pde i).1 (pts_pde i).2)
          (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) W_j = 0
        rw [htr, ← hu_j]
        simp only [singleHeadDirichletLoss_def, hp_j, hic_j, hbcL_j, hbcR_j, sub_self, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero,
          add_zero]
      have hmin : IsMinOn (transferLoss w_pde w_ic w_bc D_H H_0 H_L H_R
          (fun i ↦ pertForcing m p j P u_os (pts_pde i).1 (pts_pde i).2) 0 0 0)
          Set.univ W_j := fun V _ ↦ by
        change transferLoss _ _ _ _ _ _ _ _ _ _ _ W_j ≤ _; rw [hlossj]
        exact transferLoss_nonneg hwp hwi hwb _ _ _ _ _ _ _ _ V
      have hW_eq := (isMinOn_transferLoss_iff_eq_oneShotWeights hM _ 0 0 0 W_j).mp hmin
      have hpert_eq := perturbativeOneShotWeights_eq_oneShotWeights_of_pos w_pde w_ic w_bc D m p P
        xL xR H pts_pde pts_ic pts_bcL pts_bcR f g bL bR hj1 hjp
      ext x t; change headOutput H (perturbativeOneShotWeights w_pde w_ic w_bc D m P xL xR H
        pts_pde pts_ic pts_bcL pts_bcR f g bL bR j) x t = u j x t
      rw [hpert_eq, ← hW_eq, hu_j]

end PerturbativeTransfer

/-! #### Concrete deep `Real.tanh` `MultiHeadPINN` positive-definiteness witness -/

private lemma tanh_pos_of_pos {z : ℝ} (hz : 0 < z) : 0 < Real.tanh z := by
  rw [Real.tanh_eq_sinh_div_cosh]; refine div_pos ?_ (Real.cosh_pos z)
  rw [Real.sinh_eq]; have hexp := Real.exp_lt_exp.mpr (by linarith : -z < z); linarith

/-- Concrete 2-layer `Real.tanh`-activated `MultiHeadPINN 2 K` (`hiddenLength = 1`, width-`2`
hidden layer, positive dimensions) whose `transferMatrix` on `pts_ic = ![0, 1]` is unconditionally
positive definite and nonsingular for every linear PDE operator `D : LinearPDEOp n`. -/
def canonicalDeepTanhPINN (K : ℕ) : MultiHeadPINN 2 K where
  body :=
    { inDim := 2, outDim := 2
      chain := NeuralNetwork.ANNChain.cons (⟨1, 0⟩ : NeuralNetwork.AffineLayer 2 2)
        (NeuralNetwork.ANNChain.single (⟨1, ![0, 1]⟩ : NeuralNetwork.AffineLayer 2 2)) }
  inDim_eq := by rfl
  outDim_eq := by rfl
  activation := Real.tanh
  headWeights := fun _ ↦ 0

/-- Unconditional positive-definiteness and invertibility witness for `canonicalDeepTanhPINN K`:
the network has `hiddenLength = 1` and `HasPosDims`, and for every operator `D : LinearPDEOp n`,
interior/boundary grids, and positive weights, its `transferMatrix` with `pts_ic = ![0, 1]`
satisfies `M.PosDef` and `IsUnit M.det`. -/
theorem exists_deep_tanh_multiHeadPINN_posDef (K : ℕ) :
    ∃ (net : MultiHeadPINN 2 K) (pts_ic : Fin 2 → ℝ),
      net.activation = Real.tanh ∧ net.body.hiddenLength = 1 ∧ net.body.HasPosDims ∧
      ∀ {ι_pde ι_bcL ι_bcR : Type*} [Fintype ι_pde] [Fintype ι_bcL] [Fintype ι_bcR]
        {n : ℕ} (D : LinearPDEOp n) (xL xR : ℝ)
        (pts_pde : ι_pde → ℝ × ℝ) (pts_bcL : ι_bcL → ℝ) (pts_bcR : ι_bcR → ℝ)
        {w_pde w_ic w_bc : ℝ}, 0 < w_pde → 0 < w_ic → 0 < w_bc →
        let M := transferMatrix w_pde w_ic w_bc (pdeDesignMatrix D net.latentMap pts_pde)
          (icDesignMatrix net.latentMap pts_ic) (bcDesignMatrix net.latentMap xL pts_bcL)
          (bcDesignMatrix net.latentMap xR pts_bcR)
        M.PosDef ∧ IsUnit M.det := by
  refine ⟨canonicalDeepTanhPINN K, ![0, 1], rfl, by simp [canonicalDeepTanhPINN],
    by simp [canonicalDeepTanhPINN], ?_⟩
  intro ι_pde ι_bcL ι_bcR _ _ _ n D xL xR pts_pde pts_bcL pts_bcR w_pde w_ic w_bc hwp hwi hwb
  have hlat : ∀ x : ℝ, (canonicalDeepTanhPINN K).latentMap x 0 =
      ![Real.tanh (Real.tanh x), Real.tanh 1] := fun x ↦ by
    ext q
    simp only [canonicalDeepTanhPINN, MultiHeadPINN.latentMap_apply,
      NeuralNetwork.ANN.realizeAt_rfl, NeuralNetwork.ANN.realize_mk,
      NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single,
      NeuralNetwork.AffineLayer.eval_apply, Matrix.one_mulVec]
    fin_cases q <;> simp [Real.tanh_zero]
  have ht1 : (0 : ℝ) < Real.tanh 1 := tanh_pos_of_pos zero_lt_one
  have htt1 : (0 : ℝ) < Real.tanh (Real.tanh 1) := tanh_pos_of_pos ht1
  have hpd : (transferMatrix w_pde w_ic w_bc
      (pdeDesignMatrix D (canonicalDeepTanhPINN K).latentMap pts_pde)
      (icDesignMatrix (canonicalDeepTanhPINN K).latentMap ![0, 1])
      (bcDesignMatrix (canonicalDeepTanhPINN K).latentMap xL pts_bcL)
      (bcDesignMatrix (canonicalDeepTanhPINN K).latentMap xR pts_bcR)).PosDef := by
    rw [posDef_transferMatrix_iff hwp hwi hwb]; intro v _ h0 _ _
    have hr0 := congrFun h0 0; have hr1 := congrFun h0 1
    simp only [icDesignMatrix_mulVec_apply, headOutput_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, hlat, Fin.sum_univ_two, dotProduct, Pi.zero_apply,
      Real.tanh_zero, zero_mul, zero_add] at hr0 hr1
    have hv1 : v 1 = 0 := (mul_eq_zero.mp hr0).resolve_left ht1.ne'
    rw [hv1, mul_zero, add_zero] at hr1
    have hv0 : v 0 = 0 := (mul_eq_zero.mp hr1).resolve_left htt1.ne'
    ext q; fin_cases q <;> [exact hv0; exact hv1]
  exact ⟨hpd, isUnit_det_transferMatrix_of_posDef hpd⟩

end Papers.arxiv_2511_11137
