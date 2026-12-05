module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jerry Liu, Yasa Baig, Denise Hui Jean Lee, Rajat Vadiraj Dwaraknath, Atri Rudra, and Chris Ré,
"BWLer: Barycentric Weight Layer Elucidates a Precision-Conditioning Tradeoff for PINNs",
arXiv:2506.23024 (v1), https://arxiv.org/abs/2506.23024v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.GridError
public import PaperLib.NumericalAnalysis.Approximation.RelativeL2Error
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Papers.arxiv_2506_23024.FourierAndDomain
public import Papers.arxiv_2506_23024.Spectral

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# BWLer Architecture, Tensor-Product Extensions, PINN Loss, and Benchmark PDEs

This module formalizes the Explicit BWLer and Implicit BWLer-hatted MLP architectures, PINN
composite loss and discrete $\ell^2$ relative error functionals, multivariate tensor-product BWLer
interpolation and mixed partial differentiation, benchmark PDE exact solutions and irregular
punctured-square Poisson domain, and concrete `N = 3` non-degenerate witnesses from Liu, Baig, Lee,
Dwaraknath, Rudra, and Ré,
*"BWLer: Barycentric Weight Layer Elucidates a Precision-Conditioning Tradeoff for PINNs"*
(`arXiv:2506.23024v1`, Sections 2.1, 4.1, Appendix B.1.5, Appendix B.2, and Appendix C.2.1–C.2.2).

## Main declarations

* **Explicit BWLer and BWLer-hatted MLP**:
  `ExplicitBWLer`, `ExplicitBWLer.eval`, `ExplicitBWLer.derivNode`,
  `ExplicitBWLer.derivEval`, `ExplicitBWLer.iteratedDerivEval`,
  `ExplicitBWLer.eval_exact_poly`, `ExplicitBWLer.iteratedDerivEval_exact_poly`,
  `ExplicitBWLer.iteratedDerivEval_eq_iteratedDeriv`,
  `HattedMLP`, `HattedMLP.mlpEval`, `HattedMLP.contDiff_mlpEval`,
  `HattedMLP.nodeValues`, `HattedMLP.eval`, `HattedMLP.derivEval`,
  `HattedMLP.iteratedDerivEval`, `HattedMLP.forwardOnlyDeriv`,
  `HattedMLP.derivOnlyEval`.
* **PINN composite loss and discrete $\ell^2$ relative error**:
  `pinnCompositeLoss`, `pinnCompositeLoss_def`, `pinnCompositeLoss_nonneg`,
  `pinnCompositeLoss_eq_zero_iff`, `isMinOn_pinnCompositeLoss_of_exact`,
  `l2RelativeError`, `l2RelativeError_eq_sqrt_div`,
  `l2RelativeError_eq_rootMeanSquareError_div`.
* **Multivariate tensor-product BWLer**:
  `tensorCGLNode`, `tensorProductEval`, `tensorProductEval_node`,
  `barycentricBasisDeriv`, `tensorProductPartialDeriv`,
  `mvIteratedPartialDeriv`, `tensorProductPartialDeriv_exact_mvPoly`,
  `tensorProductEval_exact_mvPoly`, `tensorProductPartialDeriv_single_exact_mvPoly`.
* **Benchmark PDE exact solutions and irregular Poisson domain**:
  `convectionExact`, `convectionExact_pde`, `reactionInitial`,
  `reactionExact`, `reactionExact_pde`, `waveExact`, `waveExact_pde`,
  `burgersInitial`, `poissonSquare`, `poissonHole`, `poissonDomain`,
  `poissonHole_pairwise_disjoint`, `poissonHole_subset_openSquare`,
  `poissonHole_disjoint_boundary`, `zero_mem_poissonDomain`.
* **Non-degenerate `N = 3` witnesses**:
  `explicitBWLer3Witness`, `explicitBWLer3Witness_spec`,
  `hattedMLP3Witness`, `hattedMLP3Witness_spec`.

## Source correspondence

* `sections/background.tex`: Eqs. (2a)–(2c),
  Definition 2.1 / Eq. (3).
* `sections/method.tex`: Section 4.1, Algorithm 1.
* `sections/appendix/method.tex`: Appendix B.1.5, Eq. (7).
* `sections/appendix/experiments.tex`: Appendix C.2.1–C.2.2.

## Formalization notes

* For the cotangent Fourier differentiation matrix `D_N` (`fourierDiffMatrix`, Eq. (6),
  Algorithm 5), skew-symmetry `D_Nᵀ = -D_N` holds for all `N`, whereas zero row-sums
  `D_N *ᵥ 1 = 0` and trigonometric derivative exactness hold specifically for even `N` (witnessed
  at `N = 3` by `fourierDiffMatrix_three_mulVec_const_ne_zero`).
* Salzer's scaled weights `salzerWeight` match
  `Polynomial.Chebyshev.clenshawCurtisBarycentricWeight N j` for `1 ≤ N`, differing from
  `Lagrange.barycentricWeight Finset.univ (cglNode N) j` by `2^(N - 1) / N`.
-/

@[expose] public section

namespace Papers.arxiv_2506_23024

open scoped Polynomial Matrix

/-! ### Explicit BWLer, BWLer-Hatted MLP, PINN Loss, and L2 Relative Error -/

section ModelsAndLosses

/-- Explicit BWLer model (Section 4.1), parameterized directly by its
trainable function values `nodeValues : Fin (N + 1) → ℝ` at the `N + 1` CGL nodes. -/
@[ext]
structure ExplicitBWLer (N : ℕ) where
  /-- Function values `θ_j = f(x_j)` at the `N + 1` Chebyshev–Gauss–Lobatto nodes. -/
  nodeValues : Fin (N + 1) → ℝ

namespace ExplicitBWLer

/-- Forward evaluation `f_θ(x) = BaryInterp(x, {f_j})` of an explicit BWLer model. -/
noncomputable def eval {N : ℕ} (m : ExplicitBWLer N) (x : ℝ) : ℝ :=
  barycentricEval N m.nodeValues x

/-- Nodal first-derivative vector `d = ChebFFTDerivative(nodeValues)` at the CGL nodes. -/
noncomputable def derivNode {N : ℕ} (m : ExplicitBWLer N) : Fin (N + 1) → ℝ :=
  chebFFTDerivative N m.nodeValues

/-- First-derivative evaluation `BaryInterp(x, {d_j})` of an explicit BWLer model. -/
noncomputable def derivEval {N : ℕ} (m : ExplicitBWLer N) (x : ℝ) : ℝ :=
  barycentricEval N m.derivNode x

/-- Iterated `k`-th derivative evaluation `BaryInterp(x, {d_j^{(k)}})` (Algorithm 1). -/
noncomputable def iteratedDerivEval {N : ℕ} (m : ExplicitBWLer N) (k : ℕ) (x : ℝ) : ℝ :=
  barycentricEval N ((chebFFTDerivative N)^[k] m.nodeValues) x

@[simp]
theorem iteratedDerivEval_zero {N : ℕ} (m : ExplicitBWLer N) (x : ℝ) :
    m.iteratedDerivEval 0 x = m.eval x := rfl

@[simp]
theorem iteratedDerivEval_one {N : ℕ} (m : ExplicitBWLer N) (x : ℝ) :
    m.iteratedDerivEval 1 x = m.derivEval x := rfl

/-- Exact nodal interpolation for `ExplicitBWLer.eval`. -/
@[simp]
theorem eval_node {N : ℕ} (m : ExplicitBWLer N) (j : Fin (N + 1)) :
    m.eval (cglNode N j) = m.nodeValues j :=
  barycentricEval_node N m.nodeValues j

/-- Exact polynomial reproduction for `ExplicitBWLer` when `nodeValues` samples a polynomial
`p : ℝ[X]` of degree at most `N`. -/
theorem eval_exact_poly {N : ℕ} (m : ExplicitBWLer N) {p : ℝ[X]} (hp : p.natDegree ≤ N)
    (hm : m.nodeValues = fun j ↦ p.eval (cglNode N j)) (x : ℝ) :
    m.eval x = p.eval x := by
  rw [eval, hm]; exact barycentricEval_exact_poly N hp x

/-- Exact nodal derivative reproduction for `ExplicitBWLer.derivNode`. -/
theorem derivNode_exact_poly {N : ℕ} (m : ExplicitBWLer N) {p : ℝ[X]} (hp : p.natDegree ≤ N)
    (hm : m.nodeValues = fun j ↦ p.eval (cglNode N j)) (j : Fin (N + 1)) :
    m.derivNode j = (Polynomial.derivative p).eval (cglNode N j) := by
  rw [derivNode, hm]; exact chebFFTDerivative_eq_deriv_poly_all N hp j

/-- Exact first-derivative reproduction for `ExplicitBWLer.derivEval`. -/
theorem derivEval_exact_poly {N : ℕ} (m : ExplicitBWLer N) {p : ℝ[X]} (hp : p.natDegree ≤ N)
    (hm : m.nodeValues = fun j ↦ p.eval (cglNode N j)) (x : ℝ) :
    m.derivEval x = (Polynomial.derivative p).eval x := by
  have hd_deg : (Polynomial.derivative p).natDegree ≤ N := by
    have := Polynomial.natDegree_derivative_le p; omega
  rw [derivEval, show m.derivNode = fun j ↦ (Polynomial.derivative p).eval (cglNode N j) from
    _root_.funext (m.derivNode_exact_poly hp hm)]
  exact barycentricEval_exact_poly N hd_deg x

/-- Exact `k`-th iterated derivative reproduction for `ExplicitBWLer.iteratedDerivEval`. -/
theorem iteratedDerivEval_exact_poly {N : ℕ} (m : ExplicitBWLer N) {p : ℝ[X]} (hp : p.natDegree ≤ N)
    (hm : m.nodeValues = fun j ↦ p.eval (cglNode N j)) (k : ℕ) (x : ℝ) :
    m.iteratedDerivEval k x = (Polynomial.derivative^[k] p).eval x := by
  have hdeg_iter : ∀ r : ℕ, (Polynomial.derivative^[r] p).natDegree ≤ N := fun r ↦ by
    induction r with
    | zero => simpa using hp
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      have := Polynomial.natDegree_derivative_le (Polynomial.derivative^[r] p)
      omega
  have hnode_iter : (chebFFTDerivative N)^[k] m.nodeValues =
      fun j ↦ (Polynomial.derivative^[k] p).eval (cglNode N j) := by
    induction k with
    | zero => simpa using hm
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      exact _root_.funext (chebFFTDerivative_eq_deriv_poly_all N (hdeg_iter k))
  rw [iteratedDerivEval, hnode_iter]
  exact barycentricEval_exact_poly N (hdeg_iter k) x

private lemma exists_poly_natDegree_le_of_barycentricEval {N : ℕ} (hN : 1 ≤ N)
    (u : Fin (N + 1) → ℝ) :
    ∃ p : ℝ[X], p.natDegree ≤ N ∧ (∀ x : ℝ, barycentricEval N u x = p.eval x) := by
  let p : ℝ[X] := Lagrange.interpolate Finset.univ (cglNode N) u
  have hdeg_lt : p.degree < (Finset.univ : Finset (Fin (N + 1))).card :=
    Lagrange.degree_interpolate_lt u (injective_cglNode N).injOn
  rw [Finset.card_univ, Fintype.card_fin] at hdeg_lt
  have hnat : p.natDegree ≤ N := by
    by_cases hp0 : p = 0
    · simp [hp0]
    · rw [Polynomial.degree_eq_natDegree hp0] at hdeg_lt
      exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hdeg_lt)
  refine ⟨p, hnat, fun x ↦ ?_⟩
  dsimp only [p]
  rw [barycentricEval_def,
    show cglNode N = Polynomial.Chebyshev.clenshawCurtisNode N from
      _root_.funext (cglNode_eq_clenshawCurtisNode N),
    show salzerWeight N = Polynomial.Chebyshev.clenshawCurtisBarycentricWeight N from
      _root_.funext (salzerWeight_eq_clenshawCurtisBarycentricWeight hN)]
  rw [← Polynomial.Chebyshev.barycentricInterpolate_clenshawCurtisNode_eq_eval_interpolate hN u x]

/-- For `1 ≤ N`, `m.iteratedDerivEval k` agrees everywhere with `iteratedDeriv k m.eval`. -/
theorem iteratedDerivEval_eq_iteratedDeriv {N : ℕ} (hN : 1 ≤ N) (m : ExplicitBWLer N)
    (k : ℕ) (x : ℝ) :
    m.iteratedDerivEval k x = iteratedDeriv k m.eval x := by
  obtain ⟨p, hp, hpeval⟩ := exists_poly_natDegree_le_of_barycentricEval hN m.nodeValues
  have hm_node : m.nodeValues = fun j ↦ p.eval (cglNode N j) := by
    ext j; rw [← m.eval_node j, eval, hpeval]
  have hm_fun : m.eval = fun y ↦ p.eval y := _root_.funext hpeval
  rw [m.iteratedDerivEval_exact_poly hp hm_node k x, hm_fun, Polynomial.iteratedDeriv_eval]

/-- For `1 ≤ N`, `m.derivEval` agrees everywhere with the analytic derivative `deriv m.eval`. -/
theorem derivEval_eq_deriv {N : ℕ} (hN : 1 ≤ N) (m : ExplicitBWLer N) (x : ℝ) :
    m.derivEval x = deriv m.eval x := by
  simpa only [iteratedDerivEval_one, iteratedDeriv_one] using
    m.iteratedDerivEval_eq_iteratedDeriv hN 1 x

end ExplicitBWLer

/-- Implicit BWLer-hatted MLP (Section 4.1, Algorithm 1), wrapping a
feedforward `NeuralNetwork.ANN` (`inDim = 1`, `outDim = 1`), a `C^∞` scalar activation `act`,
and CGL degree `N`. -/
structure HattedMLP (N : ℕ) where
  /-- Underlying feedforward artificial neural network (`inDim = 1`, `outDim = 1`). -/
  net : NeuralNetwork.ANN
  /-- Input dimension equality `net.inDim = 1`. -/
  inDim_eq : net.inDim = 1
  /-- Output dimension equality `net.outDim = 1`. -/
  outDim_eq : net.outDim = 1
  /-- Smooth scalar activation function `act : ℝ → ℝ`. -/
  act : ℝ → ℝ
  /-- Smoothness (`C^∞`) of the scalar activation function `act`. -/
  smooth_act : ContDiff ℝ ⊤ act

namespace HattedMLP

/-- Underlying 1-D scalar forward pass `MLP_θ(x)` of a `HattedMLP`. -/
def mlpEval {N : ℕ} (m : HattedMLP N) (x : ℝ) : ℝ :=
  m.net.realizeAt m.act m.inDim_eq m.outDim_eq (fun _ ↦ x) 0

/-- Smoothness (`C^∞`) of the underlying MLP forward pass `m.mlpEval`. -/
theorem contDiff_mlpEval {N : ℕ} (m : HattedMLP N) (n : WithTop ℕ∞) :
    ContDiff ℝ n m.mlpEval := by
  have hnet : ContDiff ℝ n (m.net.realizeAt m.act m.inDim_eq m.outDim_eq) :=
    m.net.contDiff_realizeAt (m.smooth_act.of_le le_top) m.inDim_eq m.outDim_eq
  exact (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp
    (hnet.comp (contDiff_pi.mpr fun _ ↦ contDiff_id))

/-- Nodal grid values `f_j = MLP_θ(x_j)` evaluated at the `N + 1` CGL nodes (Algorithm 1). -/
noncomputable def nodeValues {N : ℕ} (m : HattedMLP N) : Fin (N + 1) → ℝ :=
  fun j ↦ m.mlpEval (cglNode N j)

/-- Associated explicit BWLer interpolant determined by the MLP's CGL node values. -/
noncomputable def toExplicitBWLer {N : ℕ} (m : HattedMLP N) : ExplicitBWLer N :=
  ⟨m.nodeValues⟩

/-- Full BWLer-hatted evaluation `BaryInterp(x, {MLP_θ(x_j)})` (Algorithm 1, Evaluate). -/
noncomputable def eval {N : ℕ} (m : HattedMLP N) (x : ℝ) : ℝ :=
  m.toExplicitBWLer.eval x

/-- Nodal spectral derivative vector `SpectralDeriv({MLP_θ(x_j)})` (Algorithm 1). -/
noncomputable def derivNode {N : ℕ} (m : HattedMLP N) : Fin (N + 1) → ℝ :=
  m.toExplicitBWLer.derivNode

/-- Full BWLer-hatted first derivative (Algorithm 1, Differentiate). -/
noncomputable def derivEval {N : ℕ} (m : HattedMLP N) (x : ℝ) : ℝ :=
  m.toExplicitBWLer.derivEval x

/-- Full BWLer-hatted `k`-th derivative evaluation (Algorithm 1, Differentiate). -/
noncomputable def iteratedDerivEval {N : ℕ} (m : HattedMLP N) (k : ℕ) (x : ℝ) : ℝ :=
  m.toExplicitBWLer.iteratedDerivEval k x

/-- Forward-only ablation derivative (Appendix C.2.2): uses BWLer interpolation
for evaluation and auto-differentiation of the MLP (`deriv m.mlpEval`) for PDE derivatives. -/
noncomputable def forwardOnlyDeriv {N : ℕ} (m : HattedMLP N) (x : ℝ) : ℝ :=
  deriv m.mlpEval x

/-- Forward-only ablation `k`-th derivative (`iteratedDeriv k m.mlpEval`). -/
noncomputable def forwardOnlyIteratedDeriv {N : ℕ} (m : HattedMLP N) (k : ℕ) (x : ℝ) : ℝ :=
  iteratedDeriv k m.mlpEval x

/-- Derivative-only ablation evaluation (Appendix C.2.2): uses the raw MLP
forward pass (`m.mlpEval`) for evaluation and BWLer spectral derivatives for PDE derivatives. -/
def derivOnlyEval {N : ℕ} (m : HattedMLP N) (x : ℝ) : ℝ :=
  m.mlpEval x

/-- Exact nodal interpolation: `m.eval` matches `m.mlpEval` at every CGL node. -/
@[simp]
theorem eval_node {N : ℕ} (m : HattedMLP N) (j : Fin (N + 1)) :
    m.eval (cglNode N j) = m.mlpEval (cglNode N j) :=
  m.toExplicitBWLer.eval_node j

/-- Exact polynomial reproduction for `HattedMLP.eval` when `m.mlpEval` agrees with `p`
on CGL nodes. -/
theorem eval_exact_poly {N : ℕ} (m : HattedMLP N) {p : ℝ[X]} (hp : p.natDegree ≤ N)
    (hm : ∀ j : Fin (N + 1), m.mlpEval (cglNode N j) = p.eval (cglNode N j)) (x : ℝ) :
    m.eval x = p.eval x :=
  m.toExplicitBWLer.eval_exact_poly hp (_root_.funext hm) x

/-- Exact first-derivative polynomial reproduction for `HattedMLP.derivEval`. -/
theorem derivEval_exact_poly {N : ℕ} (m : HattedMLP N) {p : ℝ[X]} (hp : p.natDegree ≤ N)
    (hm : ∀ j : Fin (N + 1), m.mlpEval (cglNode N j) = p.eval (cglNode N j)) (x : ℝ) :
    m.derivEval x = (Polynomial.derivative p).eval x :=
  m.toExplicitBWLer.derivEval_exact_poly hp (_root_.funext hm) x

/-- Exact `k`-th derivative polynomial reproduction for `HattedMLP.iteratedDerivEval`. -/
theorem iteratedDerivEval_exact_poly {N : ℕ} (m : HattedMLP N) {p : ℝ[X]} (hp : p.natDegree ≤ N)
    (hm : ∀ j : Fin (N + 1), m.mlpEval (cglNode N j) = p.eval (cglNode N j)) (k : ℕ) (x : ℝ) :
    m.iteratedDerivEval k x = (Polynomial.derivative^[k] p).eval x :=
  m.toExplicitBWLer.iteratedDerivEval_exact_poly hp (_root_.funext hm) k x

/-- For `1 ≤ N`, `m.derivEval` equals the analytic derivative `deriv m.eval` everywhere. -/
theorem derivEval_eq_deriv {N : ℕ} (hN : 1 ≤ N) (m : HattedMLP N) (x : ℝ) :
    m.derivEval x = deriv m.eval x :=
  m.toExplicitBWLer.derivEval_eq_deriv hN x

end HattedMLP

/-- Composite PINN collocation loss `L(u) = L_PDE(u) + λ_IBC L_IBC(u)` (Eqs. (2a)–(2c)),
bridged directly to `NeuralNetwork.pinnLoss`. -/
noncomputable def pinnCompositeLoss {X : Type*} {ι_p ι_b : Type*} [Fintype ι_p] [Fintype ι_b]
    (lambdaIBC : ℝ) (pdeOp : (X → ℝ) → X → ℝ) (u0 : X → ℝ)
    (ptsPDE : ι_p → X) (ptsIBC : ι_b → X) (u : X → ℝ) : ℝ :=
  NeuralNetwork.pinnLoss 1 lambdaIBC pdeOp (fun _ ↦ 0) id u0 ptsPDE ptsIBC u

/-- Explicit empirical-expectation expansion of `pinnCompositeLoss`. -/
theorem pinnCompositeLoss_def {X : Type*} {ι_p ι_b : Type*} [Fintype ι_p] [Fintype ι_b]
    (lambdaIBC : ℝ) (pdeOp : (X → ℝ) → X → ℝ) (u0 : X → ℝ)
    (ptsPDE : ι_p → X) (ptsIBC : ι_b → X) (u : X → ℝ) :
    pinnCompositeLoss lambdaIBC pdeOp u0 ptsPDE ptsIBC u =
      (∑ i : ι_p, (pdeOp u (ptsPDE i)) ^ 2) / (Fintype.card ι_p : ℝ) +
        lambdaIBC * ((∑ j : ι_b, (u (ptsIBC j) - u0 (ptsIBC j)) ^ 2) /
          (Fintype.card ι_b : ℝ)) := by
  rw [pinnCompositeLoss, NeuralNetwork.pinnLoss_def, NeuralNetwork.physicsLoss_def,
    NeuralNetwork.boundaryLoss_def, one_mul]
  simp only [NeuralNetwork.physicsResidual_apply, sub_zero, Real.norm_eq_abs, sq_abs]
  rfl

/-- Nonnegativity of `pinnCompositeLoss` for `0 ≤ lambdaIBC`. -/
theorem pinnCompositeLoss_nonneg {X : Type*} {ι_p ι_b : Type*} [Fintype ι_p] [Fintype ι_b]
    {lambdaIBC : ℝ} (hlam : 0 ≤ lambdaIBC) (pdeOp : (X → ℝ) → X → ℝ) (u0 : X → ℝ)
    (ptsPDE : ι_p → X) (ptsIBC : ι_b → X) (u : X → ℝ) :
    0 ≤ pinnCompositeLoss lambdaIBC pdeOp u0 ptsPDE ptsIBC u :=
  NeuralNetwork.pinnLoss_nonneg zero_le_one hlam pdeOp (fun _ ↦ 0) id u0 ptsPDE ptsIBC u

/-- Zero-loss characterization of `pinnCompositeLoss` for `0 < lambdaIBC` on nonempty
collocation and boundary grids. -/
theorem pinnCompositeLoss_eq_zero_iff {X : Type*} {ι_p ι_b : Type*} [Fintype ι_p] [Fintype ι_b]
    [Nonempty ι_p] [Nonempty ι_b] {lambdaIBC : ℝ} (hlam : 0 < lambdaIBC)
    (pdeOp : (X → ℝ) → X → ℝ) (u0 : X → ℝ) (ptsPDE : ι_p → X) (ptsIBC : ι_b → X) (u : X → ℝ) :
    pinnCompositeLoss lambdaIBC pdeOp u0 ptsPDE ptsIBC u = 0 ↔
      (∀ i, pdeOp u (ptsPDE i) = 0) ∧ (∀ j, u (ptsIBC j) = u0 (ptsIBC j)) :=
  NeuralNetwork.pinnLoss_eq_zero_iff zero_lt_one hlam pdeOp (fun _ ↦ 0) id u0 ptsPDE ptsIBC u

/-- Global minimality (`IsMinOn`) of any exact collocation/boundary solution for
`pinnCompositeLoss`. -/
theorem isMinOn_pinnCompositeLoss_of_exact {X : Type*} {ι_p ι_b : Type*} [Fintype ι_p]
    [Fintype ι_b] {lambdaIBC : ℝ} (hlam : 0 ≤ lambdaIBC) (pdeOp : (X → ℝ) → X → ℝ) (u0 : X → ℝ)
    (ptsPDE : ι_p → X) (ptsIBC : ι_b → X) {u : X → ℝ}
    (hp : ∀ i, pdeOp u (ptsPDE i) = 0) (hb : ∀ j, u (ptsIBC j) = u0 (ptsIBC j)) :
    IsMinOn (pinnCompositeLoss lambdaIBC pdeOp u0 ptsPDE ptsIBC) Set.univ u :=
  NeuralNetwork.isMinOn_pinnLoss_of_exact zero_le_one hlam pdeOp (fun _ ↦ 0) id u0 ptsPDE ptsIBC
    hp hb

/-- Discrete $\ell^2$ relative error `L2RE(fModel, fTrue)` on test grid `pts : ι → X`
(Eq. (7)), defined via canonical `NumericalAnalysis.relativeL2Error` as
`‖fModel - fTrue‖₂ / ‖fTrue‖₂`. -/
noncomputable def l2RelativeError {X : Type*} {ι : Type*} [Fintype ι]
    (pts : ι → X) (fModel fTrue : X → ℝ) : ℝ :=
  NumericalAnalysis.relativeL2Error (fun i ↦ fTrue (pts i)) (fun i ↦ fModel (pts i))

/-- Definitional expansion of `l2RelativeError` via `NumericalAnalysis.relativeL2Error`. -/
theorem l2RelativeError_def {X : Type*} {ι : Type*} [Fintype ι]
    (pts : ι → X) (fModel fTrue : X → ℝ) :
    l2RelativeError pts fModel fTrue =
      NumericalAnalysis.relativeL2Error (fun i ↦ fTrue (pts i)) (fun i ↦ fModel (pts i)) := rfl

/-- Square-root ratio formula `√(∑ (fModel(x_i) - fTrue(x_i))^2 / ∑ fTrue(x_i)^2)` for
`l2RelativeError` (Eq. (7)). -/
theorem l2RelativeError_eq_sqrt_div {X : Type*} {ι : Type*} [Fintype ι]
    (pts : ι → X) (fModel fTrue : X → ℝ) :
    l2RelativeError pts fModel fTrue =
      Real.sqrt ((∑ i : ι, (fModel (pts i) - fTrue (pts i)) ^ 2) /
        ∑ i : ι, (fTrue (pts i)) ^ 2) := by
  rw [l2RelativeError_def, NumericalAnalysis.relativeL2Error_def, NumericalAnalysis.l2GridNorm_def,
    NumericalAnalysis.l2GridNorm_def, ← Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.sub_apply]; ring

/-- Bridge identifying `l2RelativeError` on any nonempty finite grid with the ratio of
`NumericalAnalysis.rootMeanSquareError` values. -/
theorem l2RelativeError_eq_rootMeanSquareError_div {X : Type*} {ι : Type*} [Fintype ι] [Nonempty ι]
    (pts : ι → X) (fModel fTrue : X → ℝ) :
    l2RelativeError pts fModel fTrue =
      NumericalAnalysis.rootMeanSquareError (fun i ↦ fModel (pts i)) (fun i ↦ fTrue (pts i)) /
        NumericalAnalysis.rootMeanSquareError (fun i ↦ fTrue (pts i)) 0 :=
  NumericalAnalysis.relativeL2Error_eq_rootMeanSquareError_div (fun i ↦ fTrue (pts i))
    (fun i ↦ fModel (pts i))

/-- Nonnegativity of `l2RelativeError`. -/
theorem l2RelativeError_nonneg {X : Type*} {ι : Type*} [Fintype ι]
    (pts : ι → X) (fModel fTrue : X → ℝ) :
    0 ≤ l2RelativeError pts fModel fTrue :=
  NumericalAnalysis.relativeL2Error_nonneg _ _

/-- Zero relative error when `fModel = fTrue`. -/
@[simp]
theorem l2RelativeError_self {X : Type*} {ι : Type*} [Fintype ι]
    (pts : ι → X) (f : X → ℝ) :
    l2RelativeError pts f f = 0 :=
  NumericalAnalysis.relativeL2Error_self _

end ModelsAndLosses

/-! ### Multivariate Tensor-Product BWLer (`sections/appendix/method.tex`) -/

section TensorProductBWLer

/-- Multivariate tensor-product CGL grid point `(x_{j_1}^{(1)}, ..., x_{j_d}^{(d)})`. -/
noncomputable def tensorCGLNode {d : ℕ} (N : Fin d → ℕ)
    (j : ∀ ℓ : Fin d, Fin (N ℓ + 1)) (ℓ : Fin d) : ℝ :=
  cglNode (N ℓ) (j ℓ)

/-- Multivariate tensor-product barycentric evaluation (`sections/appendix/method.tex`):
`f(x) = ∑_{j_1,...,j_d} f_{j_1,...,j_d} ∏_{ℓ=1}^d φ^{(ℓ)}_{j_ℓ}(x_ℓ)`. -/
noncomputable def tensorProductEval {d : ℕ} (N : Fin d → ℕ)
    (f : (∀ ℓ : Fin d, Fin (N ℓ + 1)) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ j : ∀ ℓ : Fin d, Fin (N ℓ + 1),
    f j * ∏ ℓ : Fin d, barycentricBasis (N ℓ) (j ℓ) (x ℓ)

/-- Exact nodal interpolation for `tensorProductEval` at every tensor-product CGL grid node. -/
@[simp]
theorem tensorProductEval_node {d : ℕ} (N : Fin d → ℕ)
    (f : (∀ ℓ : Fin d, Fin (N ℓ + 1)) → ℝ) (i : ∀ ℓ : Fin d, Fin (N ℓ + 1)) :
    tensorProductEval N f (tensorCGLNode N i) = f i := by
  rw [tensorProductEval]
  have hcongr : ∀ j : ∀ ℓ : Fin d, Fin (N ℓ + 1),
      f j * ∏ ℓ : Fin d, barycentricBasis (N ℓ) (j ℓ) (tensorCGLNode N i ℓ) =
        if j = i then f j else 0 := by
    intro j
    by_cases hji : j = i
    · subst hji; simp [tensorCGLNode]
    · obtain ⟨ℓ₀, hℓ₀⟩ := not_forall.mp (fun h ↦ hji (funext h))
      have hprod0 : (∏ ℓ : Fin d, barycentricBasis (N ℓ) (j ℓ) (tensorCGLNode N i ℓ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ ℓ₀) (by simp [tensorCGLNode, hℓ₀])
      simp [hji, hprod0]
  rw [Finset.sum_congr rfl fun j _ ↦ hcongr j, Finset.sum_ite_eq']
  simp [Finset.mem_univ]

/-- `k`-th spectral derivative of the `m`-th 1-D barycentric basis function. -/
noncomputable def barycentricBasisDeriv (N k : ℕ) (m : Fin (N + 1)) (x : ℝ) : ℝ :=
  barycentricEval N ((chebFFTDerivative N)^[k] (fun r ↦ if r = m then (1 : ℝ) else 0)) x

@[simp]
theorem barycentricBasisDeriv_zero (N : ℕ) (m : Fin (N + 1)) (x : ℝ) :
    barycentricBasisDeriv N 0 m x = barycentricBasis N m x := by
  rw [barycentricBasisDeriv, Function.iterate_zero_apply, barycentricEval_eq_sum]
  simp [mul_ite]

/-- Multivariate tensor-product mixed partial derivative operator (`sections/appendix/method.tex`):
`∂_{x_1}^{k_1} ⋯ ∂_{x_d}^{k_d} f(x) = ∑_j f_j ∏_ℓ (φ^{(ℓ)}_{j_ℓ})^{(k_ℓ)}(x_ℓ)`. -/
noncomputable def tensorProductPartialDeriv {d : ℕ} (N k : Fin d → ℕ)
    (f : (∀ ℓ : Fin d, Fin (N ℓ + 1)) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ j : ∀ ℓ : Fin d, Fin (N ℓ + 1),
    f j * ∏ ℓ : Fin d, barycentricBasisDeriv (N ℓ) (k ℓ) (j ℓ) (x ℓ)

/-- Zeroth-order `tensorProductPartialDeriv N 0` coincides with `tensorProductEval N`. -/
@[simp]
theorem tensorProductPartialDeriv_zero_eq_eval {d : ℕ} (N : Fin d → ℕ)
    (f : (∀ ℓ : Fin d, Fin (N ℓ + 1)) → ℝ) (x : Fin d → ℝ) :
    tensorProductPartialDeriv N 0 f x = tensorProductEval N f x := by
  simp [tensorProductPartialDeriv, tensorProductEval]

/-- Mixed algebraic partial derivative of `p : MvPolynomial (Fin d) ℝ`. -/
noncomputable def mvIteratedPartialDeriv {d : ℕ} (k : Fin d → ℕ)
    (p : MvPolynomial (Fin d) ℝ) : MvPolynomial (Fin d) ℝ :=
  (List.finRange d).foldr (fun ℓ q ↦ (MvPolynomial.pderiv ℓ)^[k ℓ] q) p

private lemma barycentricBasisDeriv_linear_comb (N k : ℕ) (g : Fin (N + 1) → ℝ) (x : ℝ) :
    ∑ m : Fin (N + 1), g m * barycentricBasisDeriv N k m x =
      barycentricEval N ((chebFFTDerivative N)^[k] g) x := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · cases k with
    | zero =>
      simp only [barycentricBasisDeriv_zero, Function.iterate_zero_apply, barycentricEval_eq_sum]
      exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
    | succ k' =>
      have h0 : ∀ u : Fin 1 → ℝ, (chebFFTDerivative 0)^[k' + 1] u = fun _ ↦ 0 := fun u ↦ by
        rw [Function.iterate_succ_apply', chebFFTDerivative_zero]
      simp [barycentricBasisDeriv, h0, barycentricEval_eq_sum]
  · have hiter_sum : ∀ (r : ℕ) (u : Fin (N + 1) → ℝ),
        (chebFFTDerivative N)^[r] u =
          fun s ↦ ∑ m : Fin (N + 1), u m *
            ((chebFFTDerivative N)^[r] (fun q ↦ if q = m then (1 : ℝ) else 0)) s := by
      intro r u
      induction r with
      | zero => ext s; simp
      | succ r ih =>
        ext s
        rw [Function.iterate_succ_apply', ih, chebFFTDerivative_sum hN]
        simp only [Function.iterate_succ_apply']
    rw [hiter_sum k g]
    simp only [barycentricBasisDeriv, barycentricEval_eq_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

private lemma iterate_pderiv_monomial {d : ℕ} (ℓ : Fin d) (m : ℕ) (s : Fin d →₀ ℕ) (c : ℝ) :
    (MvPolynomial.pderiv ℓ)^[m] (MvPolynomial.monomial s c) =
      MvPolynomial.monomial (s - Finsupp.single ℓ m) (c * ((s ℓ).descFactorial m : ℝ)) := by
  induction m generalizing s c with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, MvPolynomial.pderiv_monomial, Finsupp.tsub_apply,
      Finsupp.single_eq_same, ← tsub_add_eq_tsub_tsub, ← Finsupp.single_add,
      Nat.descFactorial_succ, Nat.cast_mul]
    by_cases hm : m ≤ s ℓ
    · congr 1; rw [Nat.cast_sub hm]; ring
    · have h0 : (s ℓ).descFactorial m = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [h0]

/-- Exact mixed partial derivative reproduction for `tensorProductPartialDeriv` on
`MvPolynomial (Fin d) ℝ`. -/
theorem tensorProductPartialDeriv_exact_mvPoly {d : ℕ} (N : Fin d → ℕ)
    {p : MvPolynomial (Fin d) ℝ} (hp : ∀ ℓ : Fin d, p.degreeOf ℓ ≤ N ℓ)
    (k : Fin d → ℕ) (x : Fin d → ℝ) :
    tensorProductPartialDeriv N k (fun j ↦ MvPolynomial.eval (tensorCGLNode N j) p) x =
      MvPolynomial.eval x (mvIteratedPartialDeriv k p) := by
  have hp_sum : p = ∑ s ∈ p.support, MvPolynomial.monomial s (p.coeff s) :=
    p.as_sum
  have hfold_sum : ∀ (L : List (Fin d)) (t : Finset (Fin d →₀ ℕ))
      (g : (Fin d →₀ ℕ) → MvPolynomial (Fin d) ℝ),
      L.foldr (fun ℓ u ↦ (MvPolynomial.pderiv ℓ)^[k ℓ] u) (∑ i ∈ t, g i) =
        ∑ i ∈ t, L.foldr (fun ℓ u ↦ (MvPolynomial.pderiv ℓ)^[k ℓ] u) (g i) := by
    intro L t g
    induction L with
    | nil => rfl
    | cons a L ih =>
      simp only [List.foldr_cons, ih]
      generalize (k a) = m
      induction m with
      | zero => rfl
      | succ m ihm => simp only [Function.iterate_succ_apply', ihm, map_sum]
  have hmon : ∀ s ∈ p.support,
      tensorProductPartialDeriv N k
          (fun j ↦ MvPolynomial.eval (tensorCGLNode N j) (MvPolynomial.monomial s (p.coeff s))) x =
        MvPolynomial.eval x (mvIteratedPartialDeriv k (MvPolynomial.monomial s (p.coeff s))) := by
    intro s hs
    have hs_deg : ∀ ℓ : Fin d, (Polynomial.X ^ (s ℓ) : ℝ[X]).natDegree ≤ N ℓ := fun ℓ ↦ by
      have hle : s ℓ ≤ p.degreeOf ℓ := by
        rw [MvPolynomial.degreeOf_eq_sup]
        exact Finset.le_sup (f := fun m : Fin d →₀ ℕ ↦ m ℓ) hs
      rw [Polynomial.natDegree_X_pow]
      exact hle.trans (hp ℓ)
    have hlhs_eval : ∀ j : ∀ ℓ : Fin d, Fin (N ℓ + 1),
        MvPolynomial.eval (tensorCGLNode N j) (MvPolynomial.monomial s (p.coeff s)) =
          p.coeff s * ∏ ℓ : Fin d, (cglNode (N ℓ) (j ℓ)) ^ (s ℓ) := fun j ↦ by
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      rfl
    rw [tensorProductPartialDeriv]
    have hfact : (∑ j : ∀ ℓ : Fin d, Fin (N ℓ + 1),
        (p.coeff s * ∏ ℓ : Fin d, (cglNode (N ℓ) (j ℓ)) ^ (s ℓ)) *
          ∏ ℓ : Fin d, barycentricBasisDeriv (N ℓ) (k ℓ) (j ℓ) (x ℓ)) =
        p.coeff s * ∏ ℓ : Fin d, ∑ m : Fin (N ℓ + 1),
          (cglNode (N ℓ) m) ^ (s ℓ) * barycentricBasisDeriv (N ℓ) (k ℓ) m (x ℓ) := by
      rw [Fintype.prod_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_assoc, ← Finset.prod_mul_distrib]
    rw [Finset.sum_congr rfl fun j _ ↦ by rw [hlhs_eval j], hfact]
    have h1d : ∀ ℓ : Fin d,
        (∑ m : Fin (N ℓ + 1), (cglNode (N ℓ) m) ^ (s ℓ) *
          barycentricBasisDeriv (N ℓ) (k ℓ) m (x ℓ)) =
          ((s ℓ).descFactorial (k ℓ) : ℝ) * (x ℓ) ^ (s ℓ - k ℓ) := fun ℓ ↦ by
      rw [barycentricBasisDeriv_linear_comb]
      let m1 : ExplicitBWLer (N ℓ) :=
        ⟨fun m ↦ (Polynomial.X ^ (s ℓ) : ℝ[X]).eval (cglNode (N ℓ) m)⟩
      have hex := m1.iteratedDerivEval_exact_poly (hs_deg ℓ) rfl (k ℓ) (x ℓ)
      simp only [ExplicitBWLer.iteratedDerivEval, m1, Polynomial.eval_pow, Polynomial.eval_X] at hex
      rw [hex, Polynomial.iterate_derivative_X_pow_eq_C_mul]
      simp
    rw [Finset.prod_congr rfl fun ℓ _ ↦ h1d ℓ]
    have hfold_mon : ∀ (L : List (Fin d)) (hL : L.Nodup),
        L.foldr (fun ℓ u ↦ (MvPolynomial.pderiv ℓ)^[k ℓ] u) (MvPolynomial.monomial s (p.coeff s)) =
          MvPolynomial.monomial (s - ∑ ℓ ∈ L.toFinset, Finsupp.single ℓ (k ℓ))
            (p.coeff s * ∏ ℓ ∈ L.toFinset, ((s ℓ).descFactorial (k ℓ) : ℝ)) := by
      intro L hL
      induction L with
      | nil => simp
      | cons a L ih =>
        obtain ⟨haL, hL'⟩ := List.nodup_cons.mp hL
        have ha_mem : a ∉ L.toFinset := List.mem_toFinset.not.mpr haL
        have hsum_zero : ∀ s : Finset (Fin d), a ∉ s →
            (∑ ℓ ∈ s, Finsupp.single ℓ (k ℓ)) a = 0 := fun s hs ↦ by
          induction s using Finset.induction_on with
          | empty => simp
          | @insert x s hx ihs =>
            rw [Finset.sum_insert hx, Finsupp.add_apply,
              Finsupp.single_eq_of_ne (fun h ↦ hs (by subst h; exact Finset.mem_insert_self a s)),
              zero_add]
            exact ihs (fun h ↦ hs (Finset.mem_insert_of_mem h))
        have hsum0 := hsum_zero L.toFinset ha_mem
        rw [List.foldr_cons, ih hL', iterate_pderiv_monomial, Finsupp.tsub_apply, hsum0,
          tsub_zero, ← tsub_add_eq_tsub_tsub, add_comm (∑ ℓ ∈ L.toFinset, _),
          List.toFinset_cons, Finset.sum_insert ha_mem, Finset.prod_insert ha_mem, mul_assoc,
          mul_comm (∏ ℓ ∈ L.toFinset, _)]
    rw [mvIteratedPartialDeriv, hfold_mon (List.finRange d) (List.nodup_finRange d),
      List.toFinset_finRange, MvPolynomial.eval_monomial,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Finset.prod_mul_distrib, mul_assoc]
    congr 1; congr 1
    refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
    simp [Finsupp.tsub_apply, Finset.sum_apply, Finsupp.single_apply]
  have hlhs_sum : tensorProductPartialDeriv N k
      (fun j ↦ MvPolynomial.eval (tensorCGLNode N j) p) x =
      ∑ s ∈ p.support, tensorProductPartialDeriv N k
        (fun j ↦ MvPolynomial.eval (tensorCGLNode N j)
          (MvPolynomial.monomial s (p.coeff s))) x := by
    conv_lhs => rw [hp_sum]
    simp only [tensorProductPartialDeriv, map_sum, Finset.sum_mul]
    exact Finset.sum_comm
  have hrhs_sum : MvPolynomial.eval x (mvIteratedPartialDeriv k p) =
      ∑ s ∈ p.support,
        MvPolynomial.eval x (mvIteratedPartialDeriv k (MvPolynomial.monomial s (p.coeff s))) := by
    conv_lhs => rw [hp_sum]
    rw [mvIteratedPartialDeriv, hfold_sum (List.finRange d) p.support, map_sum]
    rfl
  rw [hlhs_sum, hrhs_sum]
  exact Finset.sum_congr rfl hmon

/-- Exact multivariate polynomial reproduction for `tensorProductEval`. -/
theorem tensorProductEval_exact_mvPoly {d : ℕ} (N : Fin d → ℕ)
    {p : MvPolynomial (Fin d) ℝ} (hp : ∀ ℓ : Fin d, p.degreeOf ℓ ≤ N ℓ) (x : Fin d → ℝ) :
    tensorProductEval N (fun j ↦ MvPolynomial.eval (tensorCGLNode N j) p) x =
      MvPolynomial.eval x p := by
  have h := tensorProductPartialDeriv_exact_mvPoly N hp 0 x
  rw [tensorProductPartialDeriv_zero_eq_eval] at h
  have hmv0 : mvIteratedPartialDeriv (0 : Fin d → ℕ) p = p := by
    rw [mvIteratedPartialDeriv]
    induction (List.finRange d) with
    | nil => rfl
    | cons a L ih =>
      simp only [List.foldr_cons, Pi.zero_apply, Function.iterate_zero, id_eq]
      exact ih
  rwa [hmv0] at h

/-- Exact first-order partial derivative reproduction for `tensorProductPartialDeriv`. -/
theorem tensorProductPartialDeriv_single_exact_mvPoly {d : ℕ} (N : Fin d → ℕ)
    {p : MvPolynomial (Fin d) ℝ} (hp : ∀ i : Fin d, p.degreeOf i ≤ N i)
    (ℓ : Fin d) (x : Fin d → ℝ) :
    tensorProductPartialDeriv N (Pi.single ℓ 1)
        (fun j ↦ MvPolynomial.eval (tensorCGLNode N j) p) x =
      MvPolynomial.eval x (MvPolynomial.pderiv ℓ p) := by
  rw [tensorProductPartialDeriv_exact_mvPoly N hp (Pi.single ℓ 1) x]
  congr 1
  have hfold : ∀ (L : List (Fin d)) (hL : L.Nodup),
      L.foldr (fun i q ↦ (MvPolynomial.pderiv i)^[(Pi.single ℓ 1 : Fin d → ℕ) i] q) p =
        if ℓ ∈ L then MvPolynomial.pderiv ℓ p else p := by
    intro L hL
    induction L with
    | nil => simp
    | cons a L ih =>
      obtain ⟨haL, hL'⟩ := List.nodup_cons.mp hL
      rw [List.foldr_cons, ih hL']
      by_cases ha : a = ℓ
      · subst ha; simp [haL]
      · simp [ha, Ne.symm ha]
  simpa [mvIteratedPartialDeriv, List.mem_finRange] using
    hfold (List.finRange d) (List.nodup_finRange d)

end TensorProductBWLer

/-! ### Benchmark PDE Exact Solutions & Irregular Poisson Domain (Appendix C.2.1) -/

section BenchmarkPDEs

/-- Exact analytical solution `u(x, t) = sin(x - c t)` of the 1-D convection equation. -/
noncomputable def convectionExact (c x t : ℝ) : ℝ :=
  Real.sin (x - c * t)

/-- Exact PDE verification for Convection: `∂_t u + c ∂_x u = 0` everywhere on `ℝ^2`. -/
theorem convectionExact_pde (c x t : ℝ) :
    deriv (fun s ↦ convectionExact c x s) t +
      c * deriv (fun y ↦ convectionExact c y t) x = 0 := by
  have ht : HasDerivAt (fun s ↦ convectionExact c x s)
      (Real.cos (x - c * t) * (-c)) t :=
    ((Real.hasDerivAt_sin (x - c * t)).comp t
      ((hasDerivAt_id t).const_mul c |>.const_sub x)).congr_deriv (by ring)
  have hx : HasDerivAt (fun y ↦ convectionExact c y t)
      (Real.cos (x - c * t) * 1) x :=
    ((Real.hasDerivAt_sin (x - c * t)).comp x
      ((hasDerivAt_id x).sub_const (c * t))).congr_deriv (by ring)
  rw [ht.deriv, hx.deriv]
  ring

/-- Initial condition verification for Convection: `u(x, 0) = sin(x)`. -/
@[simp]
theorem convectionExact_ic (c x : ℝ) : convectionExact c x 0 = Real.sin x := by
  simp [convectionExact]

/-- Periodic boundary condition verification for Convection: `u(0, t) = u(2π, t)`. -/
theorem convectionExact_bc (c t : ℝ) :
    convectionExact c 0 t = convectionExact c (2 * Real.pi) t := by
  rw [convectionExact, convectionExact,
    show 0 - c * t = (2 * Real.pi - c * t) - 2 * Real.pi by ring, Real.sin_sub_two_pi]

/-- Initial condition profile `h(x) = exp(-(x - π)^2 / (2 (π / 4)^2))` of the 1-D reaction
equation. -/
noncomputable def reactionInitial (x : ℝ) : ℝ :=
  Real.exp (-((x - Real.pi) ^ 2) / (2 * (Real.pi / 4) ^ 2))

/-- Exact analytical solution `u(x, t) = h(x) e^{ρ t} / (h(x) e^{ρ t} + 1 - h(x))` of the 1-D
reaction equation. -/
noncomputable def reactionExact (ρ : ℝ) (h : ℝ → ℝ) (x t : ℝ) : ℝ :=
  h x * Real.exp (ρ * t) / (h x * Real.exp (ρ * t) + 1 - h x)

private lemma reactionDenominator_pos (ρ x t : ℝ) :
    0 < reactionInitial x * Real.exp (ρ * t) + 1 - reactionInitial x := by
  have hpos : 0 < reactionInitial x := Real.exp_pos _
  have hle1 : reactionInitial x ≤ 1 := by
    rw [reactionInitial, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have hexp : 0 < reactionInitial x * Real.exp (ρ * t) := mul_pos hpos (Real.exp_pos _)
  linarith

/-- Exact PDE verification for Reaction: `∂_t u - ρ u (1 - u) = 0` on `ℝ^2` for
`h = reactionInitial`. -/
theorem reactionExact_pde (ρ x t : ℝ) :
    deriv (fun s ↦ reactionExact ρ reactionInitial x s) t -
      ρ * reactionExact ρ reactionInitial x t *
        (1 - reactionExact ρ reactionInitial x t) = 0 := by
  set h0 : ℝ := reactionInitial x
  have hden_ne : h0 * Real.exp (ρ * t) + 1 - h0 ≠ 0 :=
    (reactionDenominator_pos ρ x t).ne'
  have hE : HasDerivAt (fun s ↦ h0 * Real.exp (ρ * s))
      (h0 * (Real.exp (ρ * t) * ρ)) t :=
    ((Real.hasDerivAt_exp (ρ * t)).comp t
      (by simpa using (hasDerivAt_id t).const_mul ρ)).const_mul h0
  have hD : HasDerivAt (fun s ↦ h0 * Real.exp (ρ * s) + 1 - h0)
      (h0 * (Real.exp (ρ * t) * ρ)) t := by
    simpa using (hE.add_const 1).sub_const h0
  have hderiv : deriv (fun s ↦ reactionExact ρ reactionInitial x s) t =
      (h0 * (Real.exp (ρ * t) * ρ) * (h0 * Real.exp (ρ * t) + 1 - h0) -
        h0 * Real.exp (ρ * t) * (h0 * (Real.exp (ρ * t) * ρ))) /
        (h0 * Real.exp (ρ * t) + 1 - h0) ^ 2 := (hE.div hD hden_ne).deriv
  rw [hderiv, reactionExact]
  change (h0 * (Real.exp (ρ * t) * ρ) * (h0 * Real.exp (ρ * t) + 1 - h0) -
      h0 * Real.exp (ρ * t) * (h0 * (Real.exp (ρ * t) * ρ))) /
      (h0 * Real.exp (ρ * t) + 1 - h0) ^ 2 -
    ρ * (h0 * Real.exp (ρ * t) / (h0 * Real.exp (ρ * t) + 1 - h0)) *
      (1 - h0 * Real.exp (ρ * t) / (h0 * Real.exp (ρ * t) + 1 - h0)) = 0
  field_simp [hden_ne]
  ring

/-- Initial condition verification for Reaction: `u(x, 0) = reactionInitial x`. -/
@[simp]
theorem reactionExact_ic (ρ x : ℝ) :
    reactionExact ρ reactionInitial x 0 = reactionInitial x := by
  rw [reactionExact]; simp

/-- Periodic boundary condition verification for Reaction: `u(0, t) = u(2π, t)`. -/
theorem reactionExact_bc (ρ t : ℝ) :
    reactionExact ρ reactionInitial 0 t = reactionExact ρ reactionInitial (2 * Real.pi) t := by
  have h02pi : reactionInitial 0 = reactionInitial (2 * Real.pi) := by
    rw [reactionInitial, reactionInitial]; congr 2; ring
  rw [reactionExact, reactionExact, h02pi]

/-- Exact analytical solution `u(x, t) = sin(π x) cos(2π t) + (1 / 2) sin(β π x) cos(2 β π t)`
of the 1-D wave equation. -/
noncomputable def waveExact (β x t : ℝ) : ℝ :=
  Real.sin (Real.pi * x) * Real.cos (2 * Real.pi * t) +
    (1 / 2 : ℝ) * Real.sin (β * Real.pi * x) * Real.cos (2 * β * Real.pi * t)

private lemma second_deriv_cos_mul (ω t : ℝ) :
    iteratedDeriv 2 (fun s ↦ Real.cos (ω * s)) t = -(ω ^ 2) * Real.cos (ω * t) := by
  have h1 : ∀ s : ℝ, deriv (fun r ↦ Real.cos (ω * r)) s = -ω * Real.sin (ω * s) := fun s ↦
    ((Real.hasDerivAt_cos (ω * s)).comp s
      (by simpa using (hasDerivAt_id s).const_mul ω)).deriv.trans (by ring)
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext h1]
  exact (((Real.hasDerivAt_sin (ω * t)).comp t
    (by simpa using (hasDerivAt_id t).const_mul ω)).const_mul (-ω)).deriv.trans (by ring)

private lemma second_deriv_sin_mul (ω x : ℝ) :
    iteratedDeriv 2 (fun y ↦ Real.sin (ω * y)) x = -(ω ^ 2) * Real.sin (ω * x) := by
  have h1 : ∀ y : ℝ, deriv (fun r ↦ Real.sin (ω * r)) y = ω * Real.cos (ω * y) := fun y ↦
    ((Real.hasDerivAt_sin (ω * y)).comp y
      (by simpa using (hasDerivAt_id y).const_mul ω)).deriv.trans (by ring)
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext h1]
  exact (((Real.hasDerivAt_cos (ω * x)).comp x
    (by simpa using (hasDerivAt_id x).const_mul ω)).const_mul ω).deriv.trans (by ring)

/-- Exact PDE verification for Wave: `∂_t^2 u - 4 ∂_x^2 u = 0` everywhere on `ℝ^2`. -/
theorem waveExact_pde (β x t : ℝ) :
    iteratedDeriv 2 (fun s ↦ waveExact β x s) t -
      4 * iteratedDeriv 2 (fun y ↦ waveExact β y t) x = 0 := by
  have ht_fun : (fun s ↦ waveExact β x s) =
      (fun s ↦ Real.sin (Real.pi * x) * Real.cos (2 * Real.pi * s)) +
      (fun s ↦ ((1 / 2 : ℝ) * Real.sin (β * Real.pi * x)) * Real.cos (2 * β * Real.pi * s)) :=
    rfl
  have hx_fun : (fun y ↦ waveExact β y t) =
      (fun y ↦ Real.cos (2 * Real.pi * t) * Real.sin (Real.pi * y)) +
      (fun y ↦ ((1 / 2 : ℝ) * Real.cos (2 * β * Real.pi * t)) * Real.sin (β * Real.pi * y)) := by
    ext y; simp only [waveExact, Pi.add_apply]; ring
  have ht1 : iteratedDeriv 2 (fun s ↦ Real.sin (Real.pi * x) * Real.cos (2 * Real.pi * s)) t =
      Real.sin (Real.pi * x) * (-((2 * Real.pi) ^ 2) * Real.cos (2 * Real.pi * t)) := by
    rw [iteratedDeriv_const_mul_field, second_deriv_cos_mul]
  have ht2 : iteratedDeriv 2 (fun s ↦ ((1 / 2 : ℝ) * Real.sin (β * Real.pi * x)) *
      Real.cos (2 * β * Real.pi * s)) t =
      ((1 / 2 : ℝ) * Real.sin (β * Real.pi * x)) *
        (-((2 * β * Real.pi) ^ 2) * Real.cos (2 * β * Real.pi * t)) := by
    rw [iteratedDeriv_const_mul_field, second_deriv_cos_mul]
  have hx1 : iteratedDeriv 2 (fun y ↦ Real.cos (2 * Real.pi * t) * Real.sin (Real.pi * y)) x =
      Real.cos (2 * Real.pi * t) * (-(Real.pi ^ 2) * Real.sin (Real.pi * x)) := by
    rw [iteratedDeriv_const_mul_field, second_deriv_sin_mul]
  have hx2 : iteratedDeriv 2 (fun y ↦ ((1 / 2 : ℝ) * Real.cos (2 * β * Real.pi * t)) *
      Real.sin (β * Real.pi * y)) x =
      ((1 / 2 : ℝ) * Real.cos (2 * β * Real.pi * t)) *
        (-((β * Real.pi) ^ 2) * Real.sin (β * Real.pi * x)) := by
    rw [iteratedDeriv_const_mul_field, second_deriv_sin_mul]
  rw [ht_fun, iteratedDeriv_add (by fun_prop) (by fun_prop), ht1, ht2,
    hx_fun, iteratedDeriv_add (by fun_prop) (by fun_prop), hx1, hx2]
  ring

/-- Initial position verification for Wave: `u(x, 0) = sin(π x) + (1 / 2) sin(β π x)`. -/
@[simp]
theorem waveExact_ic_val (β x : ℝ) :
    waveExact β x 0 = Real.sin (Real.pi * x) + (1 / 2 : ℝ) * Real.sin (β * Real.pi * x) := by
  simp [waveExact]

/-- Initial velocity verification for Wave: `∂_t u(x, 0) = 0`. -/
@[simp]
theorem waveExact_ic_deriv (β x : ℝ) :
    deriv (fun s ↦ waveExact β x s) 0 = 0 := by
  have hsum : (fun s ↦ waveExact β x s) =
      (fun s ↦ Real.sin (Real.pi * x) * Real.cos (2 * Real.pi * s)) +
      (fun s ↦ ((1 / 2 : ℝ) * Real.sin (β * Real.pi * x)) * Real.cos (2 * β * Real.pi * s)) :=
    rfl
  have h1 : HasDerivAt (fun s ↦ Real.sin (Real.pi * x) * Real.cos (2 * Real.pi * s))
      (Real.sin (Real.pi * x) * (-Real.sin (2 * Real.pi * 0) * (2 * Real.pi))) 0 :=
    ((Real.hasDerivAt_cos (2 * Real.pi * 0)).comp 0
      (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi))).const_mul _
  have h2 : HasDerivAt (fun s ↦ ((1 / 2 : ℝ) * Real.sin (β * Real.pi * x)) *
      Real.cos (2 * β * Real.pi * s))
      (((1 / 2 : ℝ) * Real.sin (β * Real.pi * x)) *
        (-Real.sin (2 * β * Real.pi * 0) * (2 * β * Real.pi))) 0 :=
    ((Real.hasDerivAt_cos (2 * β * Real.pi * 0)).comp 0
      (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * β * Real.pi))).const_mul _
  rw [hsum, (h1.add h2).deriv]
  simp

/-- Left Dirichlet boundary condition for Wave: `u(0, t) = 0`. -/
@[simp]
theorem waveExact_bc_left (β t : ℝ) : waveExact β 0 t = 0 := by
  simp [waveExact]

/-- Right Dirichlet boundary condition for Wave: `u(1, t) = 0` for any integer mode `β = k : ℤ`
(including `β = 5` in Appendix C.2.1). -/
@[simp]
theorem waveExact_bc_right (k : ℤ) (t : ℝ) : waveExact (k : ℝ) 1 t = 0 := by
  simp [waveExact, Real.sin_int_mul_pi]

/-- Initial condition `u(x, 0) = -sin(π x)` of the 1-D viscous Burgers' equation. -/
noncomputable def burgersInitial (x : ℝ) : ℝ :=
  -Real.sin (Real.pi * x)

/-- Compatibility of Burgers' initial condition with homogeneous Dirichlet boundary conditions
`u(-1, 0) = 0` and `u(1, 0) = 0`. -/
theorem burgersInitial_bc : burgersInitial (-1) = 0 ∧ burgersInitial 1 = 0 := by
  simp [burgersInitial]

/-- Outer square domain `Ω_rec = [-0.5, 0.5]^2` of the 2-D punctured-square Poisson problem. -/
def poissonSquare : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∧ p.2 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)}

/-- Open interior `(-0.5, 0.5)^2` of `poissonSquare`. -/
def poissonOpenSquare : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) ∧ p.2 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)}

/-- Center `(±0.3, ±0.3)` of the `i`-th circular hole (`i : Fin 4`) in the Poisson domain. -/
noncomputable def poissonHoleCenter (i : Fin 4) : ℝ × ℝ :=
  match i with
  | 0 => (3 / 10, 3 / 10)
  | 1 => (-3 / 10, 3 / 10)
  | 2 => (3 / 10, -3 / 10)
  | 3 => (-3 / 10, -3 / 10)

/-- Circular hole `R_i = {(x, y) | (x - cx_i)^2 + (y - cy_i)^2 ≤ (0.1)^2}` (`i : Fin 4`). -/
noncomputable def poissonHole (i : Fin 4) : Set (ℝ × ℝ) :=
  {p | (p.1 - (poissonHoleCenter i).1) ^ 2 + (p.2 - (poissonHoleCenter i).2) ^ 2 ≤
    (1 / 10 : ℝ) ^ 2}

/-- Irregular punctured-square Poisson domain `Ω = Ω_rec \ ⋃_{i=0}^3 R_i`. -/
noncomputable def poissonDomain : Set (ℝ × ℝ) :=
  poissonSquare \ ⋃ i : Fin 4, poissonHole i

/-- Pairwise disjointness of the four circular holes `R_1, ..., R_4`. -/
theorem poissonHole_pairwise_disjoint :
    Pairwise fun i j ↦ Disjoint (poissonHole i) (poissonHole j) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro p hpi hpj
  simp only [poissonHole, Set.mem_ofPred_eq] at hpi hpj
  fin_cases i <;> fin_cases j <;> simp_all [poissonHoleCenter] <;> nlinarith

/-- Strict containment of every circular hole `R_i` inside the open square `(-0.5, 0.5)^2`. -/
theorem poissonHole_subset_openSquare (i : Fin 4) : poissonHole i ⊆ poissonOpenSquare := by
  intro p hp
  simp only [poissonHole, Set.mem_ofPred_eq] at hp
  simp only [poissonOpenSquare, Set.mem_ofPred_eq, Set.mem_Ioo]
  fin_cases i <;> simp [poissonHoleCenter] at hp <;> constructor <;> constructor <;> nlinarith

/-- Every circular hole `R_i` is disjoint from the outer boundary `∂Ω_rec = Ω_rec \ Ω_rec°`. -/
theorem poissonHole_disjoint_boundary (i : Fin 4) :
    Disjoint (poissonHole i) (poissonSquare \ poissonOpenSquare) := by
  rw [Set.disjoint_left]
  intro p hpi hpb
  exact hpb.2 (poissonHole_subset_openSquare i hpi)

/-- Non-emptiness witness: the origin `(0, 0)` lies in `poissonDomain`. -/
theorem zero_mem_poissonDomain : (0, 0) ∈ poissonDomain := by
  refine ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, ?_⟩
  simp only [Set.mem_iUnion, poissonHole, Set.mem_ofPred_eq, not_exists]
  intro i
  fin_cases i <;> simp [poissonHoleCenter] <;> norm_num

end BenchmarkPDEs

/-! ### Non-Degenerate Witnesses (`N = 3`) -/

section Witnesses

/-- Exact CGL nodes at `N = 3`: `(1, 1/2, -1/2, -1)`. -/
theorem cglNode_three_values :
    cglNode 3 0 = 1 ∧ cglNode 3 1 = 1 / 2 ∧ cglNode 3 2 = -1 / 2 ∧ cglNode 3 3 = -1 := by
  refine ⟨cglNode_zero 3, ?_, ?_, cglNode_last (by omega)⟩
  · rw [cglNode_def,
      show ((1 : Fin 4) : ℝ) * Real.pi / ((3 : ℕ) : ℝ) = Real.pi / 3 by norm_num]
    exact Real.cos_pi_div_three
  · rw [cglNode_def]
    rw [show ((2 : Fin 4) : ℝ) * Real.pi / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 by norm_num; ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
    ring

/-- Exact Salzer weights at `N = 3`: `(1/2, -1, 1, -1/2)`. -/
theorem salzerWeight_three_values :
    salzerWeight 3 0 = 1 / 2 ∧ salzerWeight 3 1 = -1 ∧
      salzerWeight 3 2 = 1 ∧ salzerWeight 3 3 = -1 / 2 := by
  simp [salzerWeight_def]; norm_num

/-- Non-degenerate `ExplicitBWLer 3` witness sampling `T_3(x) = 4 x^3 - 3 x` on `cglNode 3`. -/
noncomputable def explicitBWLer3Witness : ExplicitBWLer 3 where
  nodeValues := fun j ↦ (Polynomial.Chebyshev.T ℝ 3).eval (cglNode 3 j)

/-- Exact polynomial and spectral-derivative verification for `explicitBWLer3Witness`. -/
theorem explicitBWLer3Witness_spec :
    (∀ x : ℝ, explicitBWLer3Witness.eval x = 4 * x ^ 3 - 3 * x) ∧
      (∀ x : ℝ, explicitBWLer3Witness.derivEval x = 12 * x ^ 2 - 3) ∧
      explicitBWLer3Witness.derivNode 0 = 9 ∧
      explicitBWLer3Witness.derivNode 1 = 0 := by
  have hdeg : (Polynomial.Chebyshev.T ℝ 3).natDegree ≤ 3 :=
    Polynomial.natDegree_le_of_degree_le (Polynomial.Chebyshev.degree_T_le 3)
  have hT3_poly : Polynomial.Chebyshev.T ℝ 3 = 4 * Polynomial.X ^ 3 - 3 * Polynomial.X := by
    rw [show Polynomial.Chebyshev.T ℝ 3 = Polynomial.Chebyshev.T ℝ (1 + 2) by rfl,
      Polynomial.Chebyshev.T_add_two ℝ 1,
      show Polynomial.Chebyshev.T ℝ (1 + 1) = Polynomial.Chebyshev.T ℝ 2 by rfl,
      Polynomial.Chebyshev.T_two, Polynomial.Chebyshev.T_one]
    ring
  have hT3 : ∀ x : ℝ, (Polynomial.Chebyshev.T ℝ 3).eval x = 4 * x ^ 3 - 3 * x := fun x ↦ by
    rw [hT3_poly]; simp
  have hdT3 : ∀ x : ℝ, (Polynomial.derivative (Polynomial.Chebyshev.T ℝ 3)).eval x =
      12 * x ^ 2 - 3 := fun x ↦ by
    rw [hT3_poly]; simp; ring
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, ?_, ?_⟩
  · rw [explicitBWLer3Witness.eval_exact_poly hdeg rfl x, hT3]
  · rw [explicitBWLer3Witness.derivEval_exact_poly hdeg rfl x, hdT3]
  · rw [explicitBWLer3Witness.derivNode_exact_poly hdeg rfl 0, hdT3, cglNode_three_values.1]
    norm_num
  · rw [explicitBWLer3Witness.derivNode_exact_poly hdeg rfl 1, hdT3, cglNode_three_values.2.1]
    norm_num

/-- Non-degenerate 2-layer `NeuralNetwork.ANN` (`1 → 2 → 1`) for the `N = 3` `tanh`-hatted MLP. -/
def hattedMLP3Net : NeuralNetwork.ANN where
  inDim := 1
  outDim := 1
  chain :=
    NeuralNetwork.ANNChain.cons
      ⟨Matrix.of fun (i : Fin 2) _ ↦ if i = 0 then (1 : ℝ) else -1,
        fun (i : Fin 2) ↦ if i = 0 then 0 else 1⟩
      (NeuralNetwork.ANNChain.single
        ⟨Matrix.of fun _ (j : Fin 2) ↦ if j = 0 then (2 : ℝ) else 1, fun _ ↦ 0⟩)

/-- Non-degenerate `HattedMLP 3` witness using `Real.tanh` activation
(`NeuralNetwork.contDiff_tanh`). -/
noncomputable def hattedMLP3Witness : HattedMLP 3 where
  net := hattedMLP3Net
  inDim_eq := by rfl
  outDim_eq := by rfl
  act := Real.tanh
  smooth_act := NeuralNetwork.contDiff_tanh

/-- Verification of nodal agreement, nontrivial `tanh` evaluation, and spectral derivative
consistency for `hattedMLP3Witness`. -/
theorem hattedMLP3Witness_spec :
    hattedMLP3Witness.net.HasPosDims ∧
      (∀ j : Fin 4, hattedMLP3Witness.eval (cglNode 3 j) =
        hattedMLP3Witness.mlpEval (cglNode 3 j)) ∧
      hattedMLP3Witness.nodeValues 0 = 2 * Real.tanh 1 ∧
      hattedMLP3Witness.nodeValues 3 = 2 * Real.tanh (-1) + Real.tanh 2 ∧
      (∀ x : ℝ, hattedMLP3Witness.derivEval x = deriv hattedMLP3Witness.eval x) := by
  refine ⟨?_, fun j ↦ hattedMLP3Witness.eval_node j,
    ?_, ?_, fun x ↦ hattedMLP3Witness.derivEval_eq_deriv (by omega) x⟩
  · simp [hattedMLP3Witness, hattedMLP3Net, NeuralNetwork.ANN.hasPosDims_mk,
      NeuralNetwork.ANNChain.hasPosDims_cons, NeuralNetwork.ANNChain.hasPosDims_single]
  · simp [HattedMLP.nodeValues, HattedMLP.mlpEval, hattedMLP3Witness, hattedMLP3Net,
      NeuralNetwork.ANN.realizeAt_apply, NeuralNetwork.ANN.realize_mk,
      NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single,
      NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct, cglNode_three_values.1]
  · simp [HattedMLP.nodeValues, HattedMLP.mlpEval, hattedMLP3Witness, hattedMLP3Net,
      NeuralNetwork.ANN.realizeAt_apply, NeuralNetwork.ANN.realize_mk,
      NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single,
      NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      cglNode_three_values.2.2.2]
    norm_num

end Witnesses

end Papers.arxiv_2506_23024
