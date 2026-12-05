module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brooks Kinch, Benjamin Shaffer, Elizabeth
   Armstrong, Michael Meehan, John Hewson, Nathaniel Trask, "Structure-Preserving Digital Twins
   via Conditional Neural Whitney Forms", arXiv:2508.06981 (v1),
   https://arxiv.org/abs/2508.06981. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import PaperLib.NumericalAnalysis.FiniteElement.WhitneyForm
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.Transformer.Architecture
public import PaperLib.NumericalAnalysis.Transformer.Attention
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Core Definitions for Conditional Neural Whitney Forms (`arXiv:2508.06981v1`)

Foundational objects, operators, and neural architectures for the structure-preserving reduced
finite element exterior calculus (FEEC) framework of Kinch, Shaffer, Armstrong, Meehan, Hewson,
and Trask (`arXiv:2508.06981v1`).

## Main declarations

- `Papers.arxiv_2508_06981.IsPartitionOfUnityOn`, `IsStrictlyPositivePOUOn`, `HasZeroGradSum`:
  partition-of-unity and zero-gradient-sum predicates for nodal shape functions.
- `whitneyGen0`, `whitneyGen1`, `whitneyGen2`, `whitneyGen3`: low-order Whitney 0-, 1-, 2-, and
  3-form generators (`whitneyspaces`).
- `whitneySpace0`, `whitneySpace1`, `whitneySpace2`, `whitneySpace3`: linear spans $\mathcal{W}_0$,
  $\mathcal{W}_1$, $\mathcal{W}_2$, and $\mathcal{W}_3$.
- `partialDeriv3`, `grad3`, `curl3`, `div3`: classical three-dimensional differential operators
  $\nabla$, $\nabla \times$, and $\nabla \cdot$ on `EuclideanSpace ℝ (Fin 3)`.
- `expandW0`, `expandGradW0`, `expandW1`, `pairwiseFlux`, `graphGrad`, `graphGradMat`,
  `orientedGraphGradMat`, `gramMassMatrix`, `massMatrix0`, `massMatrix1`, `hodgeLaplacian0`:
  basis expansions, antisymmetric pairwise discrete fluxes, graph gradient $\delta$, mass matrices
  $\mathbf{M}_0, \mathbf{M}_1$, and discrete Hodge 0-Laplacian
  $\mathbf{L} = \delta^\top \mathbf{M}_1 \delta$.
- `coarseBasis0`, `coarseGrad0`, `coarsenMass0`, `coarsenMass1`, `IsPositiveColStochastic`,
  `IsNonnegColStochastic`, `dirichletBlockMatrix`, `dirichletLiftCoeffs`, `dirichletLiftField`:
  coarse-grained Whitney 0-forms $\psi^0_i = \sum_a W_{ia} \lambda_a$, Kronecker mass-matrix
  coarsening, and block-diagonal Dirichlet boundary lift.
- `perturbedLinearLHS`, `tauParam`, `IsPoincareCoercive`, `discreteMixedBalanceEq`,
  `discreteMixedFluxEq`, `discreteSteadyOp`, `discreteMultiFieldBalanceEq`,
  `discreteMultiFieldFluxEq`, `discreteMultiFieldSteadyOp`, `discreteSteadyResidual`,
  `constrainedQPLagrangian`: perturbed nonlinear system, scalar and coupled $N$-component
  discretized conservation dynamics, and equality-constrained quadratic training objective.
- `CrossAttnBlock`, `CrossAttnTransformer`, `ShapeFunctionModel`, `PairwiseFluxModel`:
  cross-attention-only conditional transformer backbone and resolution-independent Whitney shape
  and pairwise flux parameterizations (`PairwiseFluxModel.edgeFluxOp`).

## Source correspondence

- `overview.tex` lines 74–128 (`whitneyspaces`, `eq:W0`,
  `antisymmflux`): `IsPartitionOfUnityOn`, `whitneyGen0`–`whitneyGen3`, `whitneySpace0`–
  `whitneySpace3`, `grad3`, `curl3`, `div3`, `pairwiseFlux`.
- `overview.tex` lines 132–190 (`gustythm`, `wellposedprob`,
  `convexpouthm`): `perturbedLinearLHS`, `tauParam`, `IsPoincareCoercive`, `graphGrad`,
  `graphGradMat`, `massMatrix0`, `massMatrix1`, `hodgeLaplacian0`, `coarseBasis0`,
  `IsPositiveColStochastic`, `IsNonnegColStochastic`.
- `method.tex` lines 18–102 (`eq:WeakForm`, `eq:discreteWeakForm`,
  `nonlinearity`, `eq:discrete3`, `eq:forwardadjoint`, `liftingsection`):
  `discreteMixedBalanceEq`, `discreteMixedFluxEq`, `discreteSteadyOp`,
  `discreteMultiFieldBalanceEq`, `discreteMultiFieldFluxEq`, `discreteMultiFieldSteadyOp`,
  `discreteSteadyResidual`, `constrainedQPLagrangian`, `coarsenMass0`, `coarsenMass1`,
  `dirichletBlockMatrix`, `dirichletLiftCoeffs`, `dirichletLiftField`.
- `method.tex` lines 104–162 (`fig:diagrams_grouped`,
  `fig:architecture_diagrams`): `CrossAttnBlock`, `CrossAttnTransformer`, `ShapeFunctionModel`,
  `PairwiseFluxModel`.

## Formalization notes

See `README.md#formalization-notes` for documented source statement discrepancies in
`overview.tex` lines 124 and 159–169 and `method.tex` lines 30–41, 59, and 71–80
(`arXiv:2508.06981v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_06981

open Matrix
open scoped BigOperators Kronecker MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

/-! ### 1. Partition of Unity and Low-Order Whitney Forms (`overview.tex` §2.1) -/

section WhitneyForms

variable {ι X : Type*}

/-- A finite family of scalar functions $\lambda : \iota \to X \to \mathbb{R}$ forms a partition
of unity on a subset $s \subseteq X$ when $\lambda_i(x) \ge 0$ and $\sum_i \lambda_i(x) = 1$ for
every $x \in s$. -/
def IsPartitionOfUnityOn [Fintype ι] (s : Set X) (lam : ι → X → ℝ) : Prop :=
  (∀ i : ι, ∀ x ∈ s, 0 ≤ lam i x) ∧ ∀ x ∈ s, ∑ i : ι, lam i x = 1

lemma isPartitionOfUnityOn_def [Fintype ι] (s : Set X) (lam : ι → X → ℝ) :
    IsPartitionOfUnityOn s lam =
      ((∀ i : ι, ∀ x ∈ s, 0 ≤ lam i x) ∧ ∀ x ∈ s, ∑ i : ι, lam i x = 1) := by
  rw [IsPartitionOfUnityOn]

@[simp, grind =]
lemma isPartitionOfUnityOn_iff [Fintype ι] {s : Set X} {lam : ι → X → ℝ} :
    IsPartitionOfUnityOn s lam ↔
      (∀ i : ι, ∀ x ∈ s, 0 ≤ lam i x) ∧ ∀ x ∈ s, ∑ i : ι, lam i x = 1 := by
  rw [IsPartitionOfUnityOn]

/-- Strict positivity variant of a partition of unity on $s \subseteq X$: $\lambda_i(x) > 0$ and
$\sum_i \lambda_i(x) = 1$ for every $x \in s$. -/
def IsStrictlyPositivePOUOn [Fintype ι] (s : Set X) (lam : ι → X → ℝ) : Prop :=
  (∀ i : ι, ∀ x ∈ s, 0 < lam i x) ∧ ∀ x ∈ s, ∑ i : ι, lam i x = 1

lemma isStrictlyPositivePOUOn_def [Fintype ι] (s : Set X) (lam : ι → X → ℝ) :
    IsStrictlyPositivePOUOn s lam =
      ((∀ i : ι, ∀ x ∈ s, 0 < lam i x) ∧ ∀ x ∈ s, ∑ i : ι, lam i x = 1) := by
  rw [IsStrictlyPositivePOUOn]

@[simp, grind =]
lemma isStrictlyPositivePOUOn_iff [Fintype ι] {s : Set X} {lam : ι → X → ℝ} :
    IsStrictlyPositivePOUOn s lam ↔
      (∀ i : ι, ∀ x ∈ s, 0 < lam i x) ∧ ∀ x ∈ s, ∑ i : ι, lam i x = 1 := by
  rw [IsStrictlyPositivePOUOn]

/-- A family of vector-valued gradient fields $g : \iota \to X \to V$ has zero sum on $s$ when
$\sum_i g_i(x) = 0$ for all $x \in s$. -/
def HasZeroGradSum [Fintype ι] {V : Type*} [AddCommMonoid V] (s : Set X) (grad : ι → X → V) :
    Prop :=
  ∀ x ∈ s, ∑ i : ι, grad i x = 0

lemma hasZeroGradSum_def [Fintype ι] {V : Type*} [AddCommMonoid V] (s : Set X)
    (grad : ι → X → V) :
    HasZeroGradSum s grad = ∀ x ∈ s, ∑ i : ι, grad i x = 0 := by
  rw [HasZeroGradSum]

@[simp, grind =]
lemma hasZeroGradSum_iff [Fintype ι] {V : Type*} [AddCommMonoid V] {s : Set X}
    {grad : ι → X → V} :
    HasZeroGradSum s grad ↔ ∀ x ∈ s, ∑ i : ι, grad i x = 0 := by
  rw [HasZeroGradSum]

/-- Low-order Whitney 0-form generator $\psi^0_i = \lambda_i$ (`eq:W0`). -/
def whitneyGen0 (lam : ι → X → ℝ) (i : ι) (x : X) : ℝ :=
  lam i x

@[simp, grind =]
lemma whitneyGen0_apply (lam : ι → X → ℝ) (i : ι) (x : X) :
    whitneyGen0 lam i x = lam i x := by
  rw [whitneyGen0]

lemma whitneyGen0_def (lam : ι → X → ℝ) (i : ι) :
    whitneyGen0 lam i = lam i := by
  ext x; rw [whitneyGen0]

/-- Low-order Whitney 1-form generator $\psi^1_{ij}(x) = \lambda_i(x)\nabla\lambda_j(x) -
\lambda_j(x)\nabla\lambda_i(x)$ valued in an $\mathbb{R}$-module $V$ (`whitneyspaces`). -/
def whitneyGen1 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (lam : ι → X → ℝ) (grad : ι → X → V) (i j : ι) (x : X) : V :=
  lam i x • grad j x - lam j x • grad i x

@[simp, grind =]
lemma whitneyGen1_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (lam : ι → X → ℝ) (grad : ι → X → V) (i j : ι) (x : X) :
    whitneyGen1 lam grad i j x = lam i x • grad j x - lam j x • grad i x := by
  rw [whitneyGen1]

lemma whitneyGen1_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (lam : ι → X → ℝ) (grad : ι → X → V) (i j : ι) :
    whitneyGen1 lam grad i j = fun x ↦ lam i x • grad j x - lam j x • grad i x := by
  ext x; rw [whitneyGen1]

/-- Bridge identifying three-dimensional `whitneyGen1` with
`FiniteElement.whitneyEdgeField`. -/
lemma whitneyGen1_eq_whitneyEdgeField (lam : ι → X → ℝ) (grad : ι → X → (Fin 3 → ℝ))
    (i j : ι) (x : X) :
    whitneyGen1 lam grad i j x = FiniteElement.whitneyEdgeField lam grad i j x := by
  rw [whitneyGen1, FiniteElement.whitneyEdgeField_def]

/-- Low-order Whitney 2-form generator in $\mathbb{R}^3$ (`whitneyspaces`, eq. 1c):
$\psi^2_{ijk} = \lambda_i (\nabla\lambda_j \times \nabla\lambda_k)
  + \lambda_j (\nabla\lambda_k \times \nabla\lambda_i)
  + \lambda_k (\nabla\lambda_i \times \nabla\lambda_j)$. -/
def whitneyGen2 (lam : ι → X → ℝ) (grad : ι → X → (Fin 3 → ℝ)) (i j k : ι) (x : X) :
    Fin 3 → ℝ :=
  lam i x • (grad j x ⨯₃ grad k x) +
    lam j x • (grad k x ⨯₃ grad i x) +
    lam k x • (grad i x ⨯₃ grad j x)

@[simp, grind =]
lemma whitneyGen2_apply (lam : ι → X → ℝ) (grad : ι → X → (Fin 3 → ℝ))
    (i j k : ι) (x : X) (c : Fin 3) :
    whitneyGen2 lam grad i j k x c =
      lam i x * (grad j x ⨯₃ grad k x) c +
        lam j x * (grad k x ⨯₃ grad i x) c +
        lam k x * (grad i x ⨯₃ grad j x) c := by
  simp [whitneyGen2]

lemma whitneyGen2_def (lam : ι → X → ℝ) (grad : ι → X → (Fin 3 → ℝ)) (i j k : ι) (x : X) :
    whitneyGen2 lam grad i j k x =
      lam i x • (grad j x ⨯₃ grad k x) +
        lam j x • (grad k x ⨯₃ grad i x) +
        lam k x • (grad i x ⨯₃ grad j x) := by
  rw [whitneyGen2]

/-- Bridge relating `whitneyGen2` to `FiniteElement.whitneyFaceField` (which carries the factor
$2$ so that $\nabla \times \psi^1_{pq} = \sum_r W_{pqr}$). -/
lemma two_smul_whitneyGen2_eq_whitneyFaceField (lam : ι → X → ℝ) (grad : ι → X → (Fin 3 → ℝ))
    (i j k : ι) (x : X) :
    (2 : ℝ) • whitneyGen2 lam grad i j k x = FiniteElement.whitneyFaceField lam grad i j k x := by
  rw [whitneyGen2, FiniteElement.whitneyFaceField_def]

/-- Low-order Whitney 3-form generator in $\mathbb{R}^3$ (`whitneyspaces`, eq. 1d):
$\psi^3_{ijkl} = \lambda_i \nabla\lambda_j \cdot (\nabla\lambda_k \times \nabla\lambda_l)
  - \lambda_j \nabla\lambda_i \cdot (\nabla\lambda_k \times \nabla\lambda_l)
  + \lambda_k \nabla\lambda_i \cdot (\nabla\lambda_j \times \nabla\lambda_l)
  - \lambda_l \nabla\lambda_i \cdot (\nabla\lambda_j \times \nabla\lambda_k)$. -/
def whitneyGen3 (lam : ι → X → ℝ) (grad : ι → X → (Fin 3 → ℝ)) (i j k l : ι) (x : X) : ℝ :=
  lam i x * (grad j x ⬝ᵥ (grad k x ⨯₃ grad l x)) -
    lam j x * (grad i x ⬝ᵥ (grad k x ⨯₃ grad l x)) +
    lam k x * (grad i x ⬝ᵥ (grad j x ⨯₃ grad l x)) -
    lam l x * (grad i x ⬝ᵥ (grad j x ⨯₃ grad k x))

@[simp, grind =]
lemma whitneyGen3_apply (lam : ι → X → ℝ) (grad : ι → X → (Fin 3 → ℝ))
    (i j k l : ι) (x : X) :
    whitneyGen3 lam grad i j k l x =
      lam i x * (grad j x ⬝ᵥ (grad k x ⨯₃ grad l x)) -
        lam j x * (grad i x ⬝ᵥ (grad k x ⨯₃ grad l x)) +
        lam k x * (grad i x ⬝ᵥ (grad j x ⨯₃ grad l x)) -
        lam l x * (grad i x ⬝ᵥ (grad j x ⨯₃ grad k x)) := by
  rw [whitneyGen3]

lemma whitneyGen3_def (lam : ι → X → ℝ) (grad : ι → X → (Fin 3 → ℝ)) (i j k l : ι) :
    whitneyGen3 lam grad i j k l = fun x ↦
      lam i x * (grad j x ⬝ᵥ (grad k x ⨯₃ grad l x)) -
        lam j x * (grad i x ⬝ᵥ (grad k x ⨯₃ grad l x)) +
        lam k x * (grad i x ⬝ᵥ (grad j x ⨯₃ grad l x)) -
        lam l x * (grad i x ⬝ᵥ (grad j x ⨯₃ grad k x)) := by
  ext x; rw [whitneyGen3]

/-- The Whitney 0-form space $\mathcal{W}_0 = \mathrm{span}\{\lambda_i\}$ (`eq:W0`). -/
def whitneySpace0 (lam : ι → X → ℝ) : Submodule ℝ (X → ℝ) :=
  Submodule.span ℝ (Set.range (whitneyGen0 lam))

lemma whitneySpace0_def (lam : ι → X → ℝ) :
    whitneySpace0 lam = Submodule.span ℝ (Set.range (whitneyGen0 lam)) := by
  rw [whitneySpace0]

/-- The Whitney 1-form space $\mathcal{W}_1 = \mathrm{span}\{\lambda_i \nabla\lambda_j -
\lambda_j \nabla\lambda_i\}$ (`whitneyspaces`). -/
def whitneySpace1 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (lam : ι → X → ℝ) (grad : ι → X → V) : Submodule ℝ (X → V) :=
  Submodule.span ℝ (Set.range fun p : ι × ι ↦ whitneyGen1 lam grad p.1 p.2)

lemma whitneySpace1_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (lam : ι → X → ℝ) (grad : ι → X → V) :
    whitneySpace1 lam grad =
      Submodule.span ℝ (Set.range fun p : ι × ι ↦ whitneyGen1 lam grad p.1 p.2) := by
  rw [whitneySpace1]

/-- The Whitney 2-form space $\mathcal{W}_2 = \mathrm{span}\{\psi^2_{ijk}\}$ in $\mathbb{R}^3$. -/
def whitneySpace2 (lam : ι → X → ℝ) (grad : ι → X → (Fin 3 → ℝ)) :
    Submodule ℝ (X → (Fin 3 → ℝ)) :=
  Submodule.span ℝ (Set.range fun t : ι × ι × ι ↦ whitneyGen2 lam grad t.1 t.2.1 t.2.2)

lemma whitneySpace2_def (lam : ι → X → ℝ) (grad : ι → X → (Fin 3 → ℝ)) :
    whitneySpace2 lam grad =
      Submodule.span ℝ (Set.range fun t : ι × ι × ι ↦ whitneyGen2 lam grad t.1 t.2.1 t.2.2) := by
  rw [whitneySpace2]

/-- The Whitney 3-form space $\mathcal{W}_3 = \mathrm{span}\{\psi^3_{ijkl}\}$ in $\mathbb{R}^3$. -/
def whitneySpace3 (lam : ι → X → ℝ) (grad : ι → X → (Fin 3 → ℝ)) : Submodule ℝ (X → ℝ) :=
  Submodule.span ℝ
    (Set.range fun q : ι × ι × ι × ι ↦ whitneyGen3 lam grad q.1 q.2.1 q.2.2.1 q.2.2.2)

lemma whitneySpace3_def (lam : ι → X → ℝ) (grad : ι → X → (Fin 3 → ℝ)) :
    whitneySpace3 lam grad =
      Submodule.span ℝ
        (Set.range fun q : ι × ι × ι × ι ↦ whitneyGen3 lam grad q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  rw [whitneySpace3]

/-- Basis expansion $u(x) = \sum_i \hat{u}_i \lambda_i(x)$ in $\mathcal{W}_0$. -/
def expandW0 [Fintype ι] (lam : ι → X → ℝ) (uHat : ι → ℝ) (x : X) : ℝ :=
  ∑ i : ι, uHat i * lam i x

@[simp, grind =]
lemma expandW0_apply [Fintype ι] (lam : ι → X → ℝ) (uHat : ι → ℝ) (x : X) :
    expandW0 lam uHat x = ∑ i : ι, uHat i * lam i x := by
  rw [expandW0]

lemma expandW0_def [Fintype ι] (lam : ι → X → ℝ) (uHat : ι → ℝ) :
    expandW0 lam uHat = ∑ i : ι, uHat i • lam i := by
  ext x; simp [expandW0_apply, Finset.sum_apply, smul_eq_mul]

/-- Formal gradient expansion $\sum_i \hat{u}_i \nabla\lambda_i(x)$ associated with a 0-form
coefficient vector $\hat{u}$. -/
def expandGradW0 [Fintype ι] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (grad : ι → X → V) (uHat : ι → ℝ) (x : X) : V :=
  ∑ i : ι, uHat i • grad i x

@[simp, grind =]
lemma expandGradW0_apply [Fintype ι] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (grad : ι → X → V) (uHat : ι → ℝ) (x : X) :
    expandGradW0 grad uHat x = ∑ i : ι, uHat i • grad i x := by
  rw [expandGradW0]

lemma expandGradW0_def [Fintype ι] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (grad : ι → X → V) (uHat : ι → ℝ) :
    expandGradW0 grad uHat = ∑ i : ι, uHat i • grad i := by
  ext x; simp [expandGradW0_apply, Finset.sum_apply]

/-- Basis expansion $v = \sum_{e} \hat{v}_e \psi^1_e$ in $\mathcal{W}_1$ over an arbitrary finite
edge index set $E$. -/
def expandW1 {E V : Type*} [Fintype E] [AddCommGroup V] [Module ℝ V]
    (psi1 : E → V) (vHat : E → ℝ) : V :=
  ∑ e : E, vHat e • psi1 e

@[simp, grind =]
lemma expandW1_def {E V : Type*} [Fintype E] [AddCommGroup V] [Module ℝ V]
    (psi1 : E → V) (vHat : E → ℝ) :
    expandW1 psi1 vHat = ∑ e : E, vHat e • psi1 e := by
  rw [expandW1]

/-- Pairwise discrete flux $\Phi_{ij}(J) = \langle \psi^1_{ij}, J \rangle$ exchanged between
partition $i$ and partition $j$ under an abstract $L^2$-type bilinear inner product `ip`
(`antisymmflux`, `overview.tex` lines 123–127). -/
def pairwiseFlux {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ip : (X → V) →ₗ[ℝ] (X → V) →ₗ[ℝ] ℝ)
    (lam : ι → X → ℝ) (grad : ι → X → V) (J : X → V) (i j : ι) : ℝ :=
  ip (whitneyGen1 lam grad i j) J

@[simp, grind =]
lemma pairwiseFlux_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ip : (X → V) →ₗ[ℝ] (X → V) →ₗ[ℝ] ℝ)
    (lam : ι → X → ℝ) (grad : ι → X → V) (J : X → V) (i j : ι) :
    pairwiseFlux ip lam grad J i j = ip (whitneyGen1 lam grad i j) J := by
  rw [pairwiseFlux]

end WhitneyForms

/-! ### 2. 3D Vector Calculus Operators for the de Rham Complex (`overview.tex` §2.1) -/

section VectorCalculus3D

/-- Euclidean directional partial derivative $\partial_c \varphi(x)$ on
`EuclideanSpace ℝ (Fin 3)`. -/
def partialDeriv3 (c : Fin 3) (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single c 1)

@[simp, grind =]
lemma partialDeriv3_apply (c : Fin 3) (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    partialDeriv3 c φ x = fderiv ℝ φ x (EuclideanSpace.single c 1) := by
  rw [partialDeriv3]

lemma partialDeriv3_def (c : Fin 3) (φ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    partialDeriv3 c φ = fun x ↦ fderiv ℝ φ x (EuclideanSpace.single c 1) := by
  ext x; rw [partialDeriv3]

/-- Classical gradient $\nabla \varphi : \mathbb{R}^3 \to (\mathrm{Fin}\ 3 \to \mathbb{R})$ of a
scalar field on `EuclideanSpace ℝ (Fin 3)`. -/
def grad3 (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ :=
  fun c ↦ partialDeriv3 c φ x

@[simp, grind =]
lemma grad3_apply (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (c : Fin 3) :
    grad3 φ x c = partialDeriv3 c φ x := by
  rw [grad3]

lemma grad3_def (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    grad3 φ x = fun c ↦ partialDeriv3 c φ x := by
  ext c; rw [grad3]

/-- Classical curl $(\nabla \times \mathbf{u})(x)$ of a vector field
$\mathbf{u} : \mathbb{R}^3 \to (\mathrm{Fin}\ 3 \to \mathbb{R})$. -/
def curl3 (u : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ))
    (x : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ :=
  ![partialDeriv3 1 (fun y ↦ u y 2) x - partialDeriv3 2 (fun y ↦ u y 1) x,
    partialDeriv3 2 (fun y ↦ u y 0) x - partialDeriv3 0 (fun y ↦ u y 2) x,
    partialDeriv3 0 (fun y ↦ u y 1) x - partialDeriv3 1 (fun y ↦ u y 0) x]

lemma curl3_def (u : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ))
    (x : EuclideanSpace ℝ (Fin 3)) :
    curl3 u x =
      ![partialDeriv3 1 (fun y ↦ u y 2) x - partialDeriv3 2 (fun y ↦ u y 1) x,
        partialDeriv3 2 (fun y ↦ u y 0) x - partialDeriv3 0 (fun y ↦ u y 2) x,
        partialDeriv3 0 (fun y ↦ u y 1) x - partialDeriv3 1 (fun y ↦ u y 0) x] := by
  rw [curl3]

@[simp, grind =]
lemma curl3_apply_zero (u : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ))
    (x : EuclideanSpace ℝ (Fin 3)) :
    curl3 u x 0 = partialDeriv3 1 (fun y ↦ u y 2) x - partialDeriv3 2 (fun y ↦ u y 1) x := by
  simp [curl3]

@[simp, grind =]
lemma curl3_apply_one (u : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ))
    (x : EuclideanSpace ℝ (Fin 3)) :
    curl3 u x 1 = partialDeriv3 2 (fun y ↦ u y 0) x - partialDeriv3 0 (fun y ↦ u y 2) x := by
  simp [curl3]

@[simp, grind =]
lemma curl3_apply_two (u : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ))
    (x : EuclideanSpace ℝ (Fin 3)) :
    curl3 u x 2 = partialDeriv3 0 (fun y ↦ u y 1) x - partialDeriv3 1 (fun y ↦ u y 0) x := by
  simp [curl3]

/-- Classical divergence $(\nabla \cdot \mathbf{u})(x) = \sum_{c=0}^2 \partial_c u_c(x)$ of a
vector field $\mathbf{u} : \mathbb{R}^3 \to (\mathrm{Fin}\ 3 \to \mathbb{R})$. -/
def div3 (u : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ c : Fin 3, partialDeriv3 c (fun y ↦ u y c) x

@[simp, grind =]
lemma div3_apply (u : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ))
    (x : EuclideanSpace ℝ (Fin 3)) :
    div3 u x = ∑ c : Fin 3, partialDeriv3 c (fun y ↦ u y c) x := by
  rw [div3]

lemma div3_def (u : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ)) :
    div3 u = fun x ↦ ∑ c : Fin 3, partialDeriv3 c (fun y ↦ u y c) x := by
  ext x; rw [div3]

end VectorCalculus3D

/-! ### 3. Perturbed Linear Systems & Discrete Hodge Laplacian (`overview.tex` §2.3) -/

section WellPosednessAndHodge

/-- Left-hand side $\mathbf{A} x + \epsilon \mathbf{F}(x)$ of the nonlinear perturbed system
`wellposedprob` (`overview.tex` eq. 6) on `EuclideanSpace ℝ n`. -/
def perturbedLinearLHS {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (eps : ℝ)
    (F : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  A.toEuclideanLin x + eps • F x

@[simp, grind =]
lemma perturbedLinearLHS_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (eps : ℝ)
    (F : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (x : EuclideanSpace ℝ n) :
    perturbedLinearLHS A eps F x = A.toEuclideanLin x + eps • F x := by
  rw [perturbedLinearLHS]

lemma perturbedLinearLHS_def {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (eps : ℝ)
    (F : EuclideanSpace ℝ n → EuclideanSpace ℝ n) :
    perturbedLinearLHS A eps F = fun x ↦ A.toEuclideanLin x + eps • F x := by
  ext x; rw [perturbedLinearLHS]

/-- Contraction parameter $\tau = \epsilon C_L \|\mathbf{A}^{-1}\|_2$ in Gustafsson's theorem
(`gustythm`, `overview.tex` line 139), using the canonical Euclidean operator norm on
`Matrix n n ℝ` (`Matrix.Norms.L2Operator`). -/
def tauParam {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (eps CL : ℝ) : ℝ :=
  eps * CL * ‖A⁻¹‖

@[simp, grind =]
lemma tauParam_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (eps CL : ℝ) :
    tauParam A eps CL = eps * CL * ‖A⁻¹‖ := by
  rw [tauParam]

/-- Poincaré-like coercivity inequality $\|x\|_2^2 \le C_p x^\top \mathbf{A} x$ on
`EuclideanSpace ℝ n` (`overview.tex` eq. 7). -/
def IsPoincareCoercive {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (Cp : ℝ) : Prop :=
  ∀ x : EuclideanSpace ℝ n, ‖x‖ ^ 2 ≤ Cp * ⟪x, A.toEuclideanLin x⟫_ℝ

@[simp, grind =]
lemma isPoincareCoercive_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {Cp : ℝ} :
    IsPoincareCoercive A Cp ↔
      ∀ x : EuclideanSpace ℝ n, ‖x‖ ^ 2 ≤ Cp * ⟪x, A.toEuclideanLin x⟫_ℝ := by
  rw [IsPoincareCoercive]

/-- Graph gradient operator $\delta : (\iota \to \mathbb{R}) \to (\iota \times \iota \to
\mathbb{R})$ mapping $\hat{u}$ to $(\delta \hat{u})_{(k, j)} = \hat{u}_j - \hat{u}_k$, matching
$\nabla(\sum_j \hat{u}_j \lambda_j) = \sum_{k, j} \psi^1_{kj} (\hat{u}_j - \hat{u}_k)$ in the
proof on `overview.tex` line 171. -/
def graphGrad {ι : Type*} (uHat : ι → ℝ) (e : ι × ι) : ℝ :=
  uHat e.2 - uHat e.1

@[simp, grind =]
lemma graphGrad_apply {ι : Type*} (uHat : ι → ℝ) (e : ι × ι) :
    graphGrad uHat e = uHat e.2 - uHat e.1 := by
  rw [graphGrad]

lemma graphGrad_def {ι : Type*} (uHat : ι → ℝ) :
    graphGrad uHat = fun e : ι × ι ↦ uHat e.2 - uHat e.1 := by
  ext e; rw [graphGrad]

/-- Matrix representation $\delta \in \mathbb{R}^{(\iota \times \iota) \times \iota}$ of the full
ordered-pair graph gradient with entry $\delta_{(k,j), i} = \delta_{ij} - \delta_{ik}$
(`overview.tex` line 160 & line 171). -/
def graphGradMat (ι : Type*) [DecidableEq ι] : Matrix (ι × ι) ι ℝ :=
  Matrix.of fun e i ↦ (if i = e.2 then 1 else 0) - (if i = e.1 then 1 else 0)

@[simp, grind =]
lemma graphGradMat_apply {ι : Type*} [DecidableEq ι] (e : ι × ι) (i : ι) :
    graphGradMat ι e i = (if i = e.2 then 1 else 0) - (if i = e.1 then 1 else 0) := by
  rw [graphGradMat, Matrix.of_apply]

/-- Oriented-edge incidence/gradient matrix $\delta_E \in \mathbb{R}^{E \times \iota}$ for a general
collection of oriented edges `endpoints : E → ι × ι`, with entry
$(\delta_E)_{e, i} = \delta_{i, e_2} - \delta_{i, e_1}$ so that
$(\delta_E \hat{u})_e = \hat{u}_{e_2} - \hat{u}_{e_1}$. -/
def orientedGraphGradMat {ι E : Type*} [DecidableEq ι] (endpoints : E → ι × ι) :
    Matrix E ι ℝ :=
  Matrix.of fun e i ↦
    (if i = (endpoints e).2 then 1 else 0) - (if i = (endpoints e).1 then 1 else 0)

@[simp, grind =]
lemma orientedGraphGradMat_apply {ι E : Type*} [DecidableEq ι] (endpoints : E → ι × ι)
    (e : E) (i : ι) :
    orientedGraphGradMat endpoints e i =
      (if i = (endpoints e).2 then 1 else 0) - (if i = (endpoints e).1 then 1 else 0) := by
  rw [orientedGraphGradMat, Matrix.of_apply]

/-- Gram / mass matrix $\mathbf{M}_{ij} = \langle b_i, b_j \rangle$ of an indexed family $b$ in a
real inner product space $H$ (`overview.tex` line 160). -/
def gramMassMatrix {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : I → H) : Matrix I I ℝ :=
  Matrix.of fun i j ↦ ⟪b i, b j⟫_ℝ

@[simp, grind =]
lemma gramMassMatrix_apply {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : I → H) (i j : I) :
    gramMassMatrix b i j = ⟪b i, b j⟫_ℝ := by
  rw [gramMassMatrix, Matrix.of_apply]

lemma gramMassMatrix_def {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : I → H) :
    gramMassMatrix b = Matrix.of fun i j ↦ ⟪b i, b j⟫_ℝ := by
  rw [gramMassMatrix]

/-- Mass matrix $\mathbf{M}_0$ of 0-forms $\psi^0_i$ under a general symmetric bilinear inner
product `ip0`. -/
def massMatrix0 {ι U : Type*} [AddCommGroup U] [Module ℝ U]
    (ip0 : U →ₗ[ℝ] U →ₗ[ℝ] ℝ) (psi0 : ι → U) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ip0 (psi0 i) (psi0 j)

@[simp, grind =]
lemma massMatrix0_apply {ι U : Type*} [AddCommGroup U] [Module ℝ U]
    (ip0 : U →ₗ[ℝ] U →ₗ[ℝ] ℝ) (psi0 : ι → U) (i j : ι) :
    massMatrix0 ip0 psi0 i j = ip0 (psi0 i) (psi0 j) := by
  rw [massMatrix0, Matrix.of_apply]

/-- Mass matrix $\mathbf{M}_1$ of 1-forms $\psi^1_e$ under a general bilinear inner product
`ip1`. -/
def massMatrix1 {E W : Type*} [AddCommGroup W] [Module ℝ W]
    (ip1 : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (psi1 : E → W) : Matrix E E ℝ :=
  Matrix.of fun e₁ e₂ ↦ ip1 (psi1 e₁) (psi1 e₂)

@[simp, grind =]
lemma massMatrix1_apply {E W : Type*} [AddCommGroup W] [Module ℝ W]
    (ip1 : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (psi1 : E → W) (e₁ e₂ : E) :
    massMatrix1 ip1 psi1 e₁ e₂ = ip1 (psi1 e₁) (psi1 e₂) := by
  rw [massMatrix1, Matrix.of_apply]

/-- Discrete Hodge 0-Laplacian stiffness matrix $\mathbf{L} = \delta^\top \mathbf{M}_1 \delta$
(`overview.tex` eq. on line 167). -/
def hodgeLaplacian0 {ι E : Type*} [Fintype E]
    (delta : Matrix E ι ℝ) (M1 : Matrix E E ℝ) : Matrix ι ι ℝ :=
  deltaᵀ * M1 * delta

@[simp, grind =]
lemma hodgeLaplacian0_def {ι E : Type*} [Fintype E]
    (delta : Matrix E ι ℝ) (M1 : Matrix E E ℝ) :
    hodgeLaplacian0 delta M1 = deltaᵀ * M1 * delta := by
  rw [hodgeLaplacian0]

end WellPosednessAndHodge

/-! ### 4. Coarse-Grained Whitney Forms, Kronecker Coarsening & Dirichlet Lift
(`overview.tex` §2.4, `method.tex` Remark 3.2 & §3.1) -/

section CoarseGraining

variable {κ ι X : Type*}

/-- Column-unity non-negative convex-combination matrix $W \in \mathbb{R}^{\kappa \times \iota}$:
$W_{ia} \ge 0$ for all $(i, a)$ and $\sum_i W_{ia} = 1$ for every fine node $a$
(`convexpouthm`, `overview.tex` lines 180–186). -/
def IsNonnegColStochastic [Fintype κ] (W : Matrix κ ι ℝ) : Prop :=
  (∀ i a, 0 ≤ W i a) ∧ ∀ a, ∑ i : κ, W i a = 1

@[simp, grind =]
lemma isNonnegColStochastic_iff [Fintype κ] {W : Matrix κ ι ℝ} :
    IsNonnegColStochastic W ↔ (∀ i a, 0 ≤ W i a) ∧ ∀ a, ∑ i : κ, W i a = 1 := by
  rw [IsNonnegColStochastic]

/-- Strictly positive column-unity convex-combination matrix
$W \in \mathbb{R}^{\kappa \times \iota}$: $W_{ia} > 0$ for all $(i, a)$ and $\sum_i W_{ia} = 1$ for
every fine node $a$ (`convexpouthm`, `overview.tex` line 185). -/
def IsPositiveColStochastic [Fintype κ] (W : Matrix κ ι ℝ) : Prop :=
  (∀ i a, 0 < W i a) ∧ ∀ a, ∑ i : κ, W i a = 1

@[simp, grind =]
lemma isPositiveColStochastic_iff [Fintype κ] {W : Matrix κ ι ℝ} :
    IsPositiveColStochastic W ↔ (∀ i a, 0 < W i a) ∧ ∀ a, ∑ i : κ, W i a = 1 := by
  rw [IsPositiveColStochastic]

/-- Coarse-scale Whitney 0-form basis $\psi^0_i(x) = \sum_a W_{ia} \lambda_a(x)$
(`convexpouthm`, `overview.tex` eq. 9). -/
def coarseBasis0 [Fintype ι] (W : Matrix κ ι ℝ) (lam : ι → X → ℝ) (i : κ) (x : X) : ℝ :=
  ∑ a : ι, W i a * lam a x

@[simp, grind =]
lemma coarseBasis0_apply [Fintype ι] (W : Matrix κ ι ℝ) (lam : ι → X → ℝ) (i : κ) (x : X) :
    coarseBasis0 W lam i x = ∑ a : ι, W i a * lam a x := by
  rw [coarseBasis0]

lemma coarseBasis0_def [Fintype ι] (W : Matrix κ ι ℝ) (lam : ι → X → ℝ) (i : κ) :
    coarseBasis0 W lam i = fun x ↦ ∑ a : ι, W i a * lam a x := by
  ext x; rw [coarseBasis0]

/-- Coarse-scale gradient field $\nabla \psi^0_i(x) = \sum_a W_{ia} \nabla\lambda_a(x)$. -/
def coarseGrad0 [Fintype ι] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (W : Matrix κ ι ℝ) (grad : ι → X → V) (i : κ) (x : X) : V :=
  ∑ a : ι, W i a • grad a x

@[simp, grind =]
lemma coarseGrad0_apply [Fintype ι] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (W : Matrix κ ι ℝ) (grad : ι → X → V) (i : κ) (x : X) :
    coarseGrad0 W grad i x = ∑ a : ι, W i a • grad a x := by
  rw [coarseGrad0]

/-- Non-invasive coarse 0-form mass matrix contraction $W \mathbf{M}_{P_1} W^\top$ matching
$(\mathbf{M}_0)_{ij} = W_{ia} M_{ab} W_{jb}$ (`method.tex` line 74). -/
def coarsenMass0 [Fintype ι] (W : Matrix κ ι ℝ) (MP1 : Matrix ι ι ℝ) : Matrix κ κ ℝ :=
  W * MP1 * Wᵀ

@[simp, grind =]
lemma coarsenMass0_def [Fintype ι] (W : Matrix κ ι ℝ) (MP1 : Matrix ι ι ℝ) :
    coarsenMass0 W MP1 = W * MP1 * Wᵀ := by
  rw [coarsenMass0]

/-- Non-invasive coarse 1-form mass matrix contraction
$(W \otimes W) \mathbf{M}_{\mathrm{Ned}} (W \otimes W)^\top$ matching
$(W \otimes W)_{(p,q),(a,b)} = W_{pa} W_{qb}$ (`method.tex` lines 80–85). -/
def coarsenMass1 [Fintype ι] (W : Matrix κ ι ℝ) (MNed : Matrix (ι × ι) (ι × ι) ℝ) :
    Matrix (κ × κ) (κ × κ) ℝ :=
  (W ⊗ₖ W) * MNed * (W ⊗ₖ W)ᵀ

@[simp, grind =]
lemma coarsenMass1_def [Fintype ι] (W : Matrix κ ι ℝ) (MNed : Matrix (ι × ι) (ι × ι) ℝ) :
    coarsenMass1 W MNed = (W ⊗ₖ W) * MNed * (W ⊗ₖ W)ᵀ := by
  rw [coarsenMass1]

/-- Block-diagonal coarse-graining matrix
$W = \begin{bmatrix} W^{\mathrm{int}} & 0 \\ 0 & W^{\mathrm{bnd}} \end{bmatrix}$
partitioning internal and boundary degrees of freedom (`liftingsection`, `method.tex` eq. 18). -/
def dirichletBlockMatrix {κInt κBnd ιInt ιBnd : Type*}
    (WInt : Matrix κInt ιInt ℝ) (WBnd : Matrix κBnd ιBnd ℝ) :
    Matrix (κInt ⊕ κBnd) (ιInt ⊕ ιBnd) ℝ :=
  Matrix.fromBlocks WInt 0 0 WBnd

@[simp, grind =]
lemma dirichletBlockMatrix_def {κInt κBnd ιInt ιBnd : Type*}
    (WInt : Matrix κInt ιInt ℝ) (WBnd : Matrix κBnd ιBnd ℝ) :
    dirichletBlockMatrix WInt WBnd = Matrix.fromBlocks WInt 0 0 WBnd := by
  rw [dirichletBlockMatrix]

/-- Combined coarse coefficient vector $\hat{u} = (\hat{u}_0, \hat{u}_D)$ on `κInt ⊕ κBnd`. -/
def dirichletLiftCoeffs {κInt κBnd : Type*} (u0 : κInt → ℝ) (uD : κBnd → ℝ) :
    κInt ⊕ κBnd → ℝ :=
  Sum.elim u0 uD

@[simp, grind =]
lemma dirichletLiftCoeffs_inl {κInt κBnd : Type*} (u0 : κInt → ℝ) (uD : κBnd → ℝ) (i : κInt) :
    dirichletLiftCoeffs u0 uD (Sum.inl i) = u0 i := by
  simp [dirichletLiftCoeffs]

@[simp, grind =]
lemma dirichletLiftCoeffs_inr {κInt κBnd : Type*} (u0 : κInt → ℝ) (uD : κBnd → ℝ) (j : κBnd) :
    dirichletLiftCoeffs u0 uD (Sum.inr j) = uD j := by
  simp [dirichletLiftCoeffs]

/-- Reconstructed lifted field $u(x) = u_0(x) + u_D(x)$ from `dirichletBlockMatrix`
(`liftingsection`, `method.tex` lines 97–102). -/
def dirichletLiftField {κInt κBnd ιInt ιBnd : Type*}
    [Fintype κInt] [Fintype κBnd] [Fintype ιInt] [Fintype ιBnd]
    (WInt : Matrix κInt ιInt ℝ) (WBnd : Matrix κBnd ιBnd ℝ)
    (lam : ιInt ⊕ ιBnd → X → ℝ)
    (u0 : κInt → ℝ) (uD : κBnd → ℝ) (x : X) : ℝ :=
  expandW0 (coarseBasis0 (dirichletBlockMatrix WInt WBnd) lam) (dirichletLiftCoeffs u0 uD) x

@[simp, grind =]
lemma dirichletLiftField_apply {κInt κBnd ιInt ιBnd : Type*}
    [Fintype κInt] [Fintype κBnd] [Fintype ιInt] [Fintype ιBnd]
    (WInt : Matrix κInt ιInt ℝ) (WBnd : Matrix κBnd ιBnd ℝ)
    (lam : ιInt ⊕ ιBnd → X → ℝ)
    (u0 : κInt → ℝ) (uD : κBnd → ℝ) (x : X) :
    dirichletLiftField WInt WBnd lam u0 uD x =
      expandW0 (coarseBasis0 (dirichletBlockMatrix WInt WBnd) lam) (dirichletLiftCoeffs u0 uD) x :=
  by rw [dirichletLiftField]

end CoarseGraining

/-! ### 5. Discretized Conservation Dynamics & Constrained QP Learning Problem
(`method.tex` §3, `eq:discreteWeakForm`, `eq:discrete3`, `eq:forwardadjoint`) -/

section LearningProblemDefs

/-- Semidiscrete conservation balance equation
$\mathbf{M}_0 \dot{\hat{u}} + \delta_0^\top \mathbf{M}_1 \hat{F} = \mathbf{f}_\theta$
(`eq:discreteWeakForm1`, `method.tex` line 30). -/
def discreteMixedBalanceEq {κ E : Type*} [Fintype κ] [Fintype E]
    (M0 : Matrix κ κ ℝ) (delta0 : Matrix E κ ℝ) (M1 : Matrix E E ℝ)
    (duDt : κ → ℝ) (FHat : E → ℝ) (fTheta : κ → ℝ) : Prop :=
  M0 *ᵥ duDt + (delta0ᵀ * M1) *ᵥ FHat = fTheta

@[simp, grind =]
lemma discreteMixedBalanceEq_iff {κ E : Type*} [Fintype κ] [Fintype E]
    {M0 : Matrix κ κ ℝ} {delta0 : Matrix E κ ℝ} {M1 : Matrix E E ℝ}
    {duDt : κ → ℝ} {FHat : E → ℝ} {fTheta : κ → ℝ} :
    discreteMixedBalanceEq M0 delta0 M1 duDt FHat fTheta ↔
      M0 *ᵥ duDt + (delta0ᵀ * M1) *ᵥ FHat = fTheta := by
  rw [discreteMixedBalanceEq]

/-- Discrete constitutive flux equation
$\mathbf{M}_1 \hat{F} + \mathbf{M}_1 \delta_0 \hat{u} + \mathbf{M}_1 \mathcal{NN}[\hat{u}] = 0$
(`eq:discreteWeakForm2`, `method.tex` line 31). -/
def discreteMixedFluxEq {κ E : Type*} [Fintype κ] [Fintype E]
    (delta0 : Matrix E κ ℝ) (M1 : Matrix E E ℝ)
    (nnOp : (κ → ℝ) → (E → ℝ)) (uHat : κ → ℝ) (FHat : E → ℝ) : Prop :=
  M1 *ᵥ FHat + M1 *ᵥ (delta0 *ᵥ uHat) + M1 *ᵥ nnOp uHat = 0

@[simp, grind =]
lemma discreteMixedFluxEq_iff {κ E : Type*} [Fintype κ] [Fintype E]
    {delta0 : Matrix E κ ℝ} {M1 : Matrix E E ℝ}
    {nnOp : (κ → ℝ) → (E → ℝ)} {uHat : κ → ℝ} {FHat : E → ℝ} :
    discreteMixedFluxEq delta0 M1 nnOp uHat FHat ↔
      M1 *ᵥ FHat + M1 *ᵥ (delta0 *ᵥ uHat) + M1 *ᵥ nnOp uHat = 0 := by
  rw [discreteMixedFluxEq]

/-- Eliminated nonlinear discrete operator
$\mathcal{F}(\hat{u}) := \delta_0^\top \mathbf{M}_1 \delta_0 \hat{u} +
\delta_0^\top \mathbf{M}_1 \mathcal{NN}[\hat{u}]$ (`eq:discrete3`, `method.tex` line 41). -/
def discreteSteadyOp {κ E : Type*} [Fintype κ] [Fintype E]
    (delta0 : Matrix E κ ℝ) (M1 : Matrix E E ℝ)
    (nnOp : (κ → ℝ) → (E → ℝ)) (uHat : κ → ℝ) : κ → ℝ :=
  (delta0ᵀ * M1 * delta0) *ᵥ uHat + (delta0ᵀ * M1) *ᵥ nnOp uHat

@[simp, grind =]
lemma discreteSteadyOp_apply {κ E : Type*} [Fintype κ] [Fintype E]
    (delta0 : Matrix E κ ℝ) (M1 : Matrix E E ℝ)
    (nnOp : (κ → ℝ) → (E → ℝ)) (uHat : κ → ℝ) (i : κ) :
    discreteSteadyOp delta0 M1 nnOp uHat i =
      ((delta0ᵀ * M1 * delta0) *ᵥ uHat) i + ((delta0ᵀ * M1) *ᵥ nnOp uHat) i := by
  simp [discreteSteadyOp]

lemma discreteSteadyOp_def {κ E : Type*} [Fintype κ] [Fintype E]
    (delta0 : Matrix E κ ℝ) (M1 : Matrix E E ℝ)
    (nnOp : (κ → ℝ) → (E → ℝ)) (uHat : κ → ℝ) :
    discreteSteadyOp delta0 M1 nnOp uHat =
      (delta0ᵀ * M1 * delta0) *ᵥ uHat + (delta0ᵀ * M1) *ᵥ nnOp uHat := by
  rw [discreteSteadyOp]

/-- Coupled $N$-field semidiscrete conservation balance equation (`method.tex` lines 8 & 30,
`eq:discreteWeakForm1`): for each conserved component $f \in \mathrm{Fin}\,N$,
$\mathbf{M}_0 \dot{\hat{u}}_{(\cdot, f)} + \delta_0^\top \mathbf{M}_1 \hat{F}_{(\cdot, f)} =
\mathbf{f}_{\theta, (\cdot, f)}$. -/
def discreteMultiFieldBalanceEq {κ E : Type*} {N : ℕ} [Fintype κ] [Fintype E]
    (M0 : Matrix κ κ ℝ) (delta0 : Matrix E κ ℝ) (M1 : Matrix E E ℝ)
    (duDt : κ → Fin N → ℝ) (FHat : E → Fin N → ℝ) (fTheta : κ → Fin N → ℝ) : Prop :=
  ∀ f : Fin N,
    discreteMixedBalanceEq M0 delta0 M1 (fun i ↦ duDt i f) (fun e ↦ FHat e f)
      (fun i ↦ fTheta i f)

@[simp, grind =]
lemma discreteMultiFieldBalanceEq_iff {κ E : Type*} {N : ℕ} [Fintype κ] [Fintype E]
    {M0 : Matrix κ κ ℝ} {delta0 : Matrix E κ ℝ} {M1 : Matrix E E ℝ}
    {duDt : κ → Fin N → ℝ} {FHat : E → Fin N → ℝ} {fTheta : κ → Fin N → ℝ} :
    discreteMultiFieldBalanceEq M0 delta0 M1 duDt FHat fTheta ↔
      ∀ f : Fin N,
        discreteMixedBalanceEq M0 delta0 M1 (fun i ↦ duDt i f) (fun e ↦ FHat e f)
          (fun i ↦ fTheta i f) := by
  rw [discreteMultiFieldBalanceEq]

/-- Coupled $N$-field discrete constitutive flux equation (`method.tex` lines 31 & 37,
`eq:discreteWeakForm2` and `nonlinearity`): for $\mathcal{NN} : \mathbb{R}^{\dim(\mathcal{W}_0)
\times N} \to \mathbb{R}^{\dim(\mathcal{W}_1) \times N}$ coupling all $N$ conserved state fields,
$\mathbf{M}_1 \hat{F}_{(\cdot, f)} + \mathbf{M}_1 \delta_0 \hat{u}_{(\cdot, f)} +
\mathbf{M}_1 (\mathcal{NN}[\hat{u}])_{(\cdot, f)} = 0$ for every $f \in \mathrm{Fin}\,N$. -/
def discreteMultiFieldFluxEq {κ E : Type*} {N : ℕ} [Fintype κ] [Fintype E]
    (delta0 : Matrix E κ ℝ) (M1 : Matrix E E ℝ)
    (nnOp : (κ → Fin N → ℝ) → (E → Fin N → ℝ))
    (uHat : κ → Fin N → ℝ) (FHat : E → Fin N → ℝ) : Prop :=
  ∀ f : Fin N,
    M1 *ᵥ (fun e ↦ FHat e f) + M1 *ᵥ (delta0 *ᵥ fun i ↦ uHat i f) +
      M1 *ᵥ (fun e ↦ nnOp uHat e f) = 0

@[simp, grind =]
lemma discreteMultiFieldFluxEq_iff {κ E : Type*} {N : ℕ} [Fintype κ] [Fintype E]
    {delta0 : Matrix E κ ℝ} {M1 : Matrix E E ℝ}
    {nnOp : (κ → Fin N → ℝ) → (E → Fin N → ℝ)}
    {uHat : κ → Fin N → ℝ} {FHat : E → Fin N → ℝ} :
    discreteMultiFieldFluxEq delta0 M1 nnOp uHat FHat ↔
      ∀ f : Fin N,
        M1 *ᵥ (fun e ↦ FHat e f) + M1 *ᵥ (delta0 *ᵥ fun i ↦ uHat i f) +
          M1 *ᵥ (fun e ↦ nnOp uHat e f) = 0 := by
  rw [discreteMultiFieldFluxEq]

/-- Coupled $N$-field eliminated discrete steady operator (`method.tex` lines 37 & 41,
`nonlinearity` & `eq:discrete3`):
$\mathcal{F}(\hat{u})_{i, f} = (\delta_0^\top \mathbf{M}_1 \delta_0 \hat{u}_{(\cdot, f)})_i +
(\delta_0^\top \mathbf{M}_1 (\mathcal{NN}[\hat{u}])_{(\cdot, f)})_i$. -/
def discreteMultiFieldSteadyOp {κ E : Type*} {N : ℕ} [Fintype κ] [Fintype E]
    (delta0 : Matrix E κ ℝ) (M1 : Matrix E E ℝ)
    (nnOp : (κ → Fin N → ℝ) → (E → Fin N → ℝ))
    (uHat : κ → Fin N → ℝ) (i : κ) (f : Fin N) : ℝ :=
  ((delta0ᵀ * M1 * delta0) *ᵥ fun j ↦ uHat j f) i +
    ((delta0ᵀ * M1) *ᵥ fun e ↦ nnOp uHat e f) i

@[simp, grind =]
lemma discreteMultiFieldSteadyOp_apply {κ E : Type*} {N : ℕ} [Fintype κ] [Fintype E]
    (delta0 : Matrix E κ ℝ) (M1 : Matrix E E ℝ)
    (nnOp : (κ → Fin N → ℝ) → (E → Fin N → ℝ))
    (uHat : κ → Fin N → ℝ) (i : κ) (f : Fin N) :
    discreteMultiFieldSteadyOp delta0 M1 nnOp uHat i f =
      ((delta0ᵀ * M1 * delta0) *ᵥ fun j ↦ uHat j f) i +
        ((delta0ᵀ * M1) *ᵥ fun e ↦ nnOp uHat e f) i := by
  rw [discreteMultiFieldSteadyOp]

lemma discreteMultiFieldSteadyOp_def {κ E : Type*} {N : ℕ} [Fintype κ] [Fintype E]
    (delta0 : Matrix E κ ℝ) (M1 : Matrix E E ℝ)
    (nnOp : (κ → Fin N → ℝ) → (E → Fin N → ℝ))
    (uHat : κ → Fin N → ℝ) :
    discreteMultiFieldSteadyOp delta0 M1 nnOp uHat = fun i f ↦
      ((delta0ᵀ * M1 * delta0) *ᵥ fun j ↦ uHat j f) i +
        ((delta0ᵀ * M1) *ᵥ fun e ↦ nnOp uHat e f) i := by
  ext i f; rw [discreteMultiFieldSteadyOp]

/-- Constraint residual $\mathcal{F}(\hat{u}; \theta, Z) - \mathbf{f}_\theta$ on
`EuclideanSpace ℝ κ` (`method.tex` eq. 14). -/
def discreteSteadyResidual {κ : Type*}
    (FOp : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
    (fTheta : EuclideanSpace ℝ κ)
    (uHat : EuclideanSpace ℝ κ) : EuclideanSpace ℝ κ :=
  FOp uHat - fTheta

@[simp, grind =]
lemma discreteSteadyResidual_apply {κ : Type*}
    (FOp : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
    (fTheta uHat : EuclideanSpace ℝ κ) :
    discreteSteadyResidual FOp fTheta uHat = FOp uHat - fTheta := by
  rw [discreteSteadyResidual]

/-- Equality-constrained quadratic program Lagrangian on a point cloud $\{x_d\}_{d \in D}$
(`method.tex` eq. 14, line 46):
$\mathcal{L}(\hat{u}, \lambda, \theta) = \frac{1}{2} \sum_{d \in D}
  (\hat{u} \cdot \psi_0(x_d) - u^{\mathrm{target}}(x_d))^2 +
  \langle \lambda, \mathcal{F}(\hat{u}; \theta, z) - \mathbf{f}_\theta \rangle$. -/
def constrainedQPLagrangian {κ D Θ : Type*} [Fintype κ] [Fintype D]
    (psi0 : Θ → D → EuclideanSpace ℝ κ)
    (uTarget : D → ℝ)
    (FOp : Θ → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
    (fTheta : Θ → EuclideanSpace ℝ κ)
    (uHat lam : EuclideanSpace ℝ κ) (theta : Θ) : ℝ :=
  (1 / 2 : ℝ) * ∑ d : D, (⟪uHat, psi0 theta d⟫_ℝ - uTarget d) ^ 2 +
    ⟪lam, FOp theta uHat - fTheta theta⟫_ℝ

@[simp, grind =]
lemma constrainedQPLagrangian_apply {κ D Θ : Type*} [Fintype κ] [Fintype D]
    (psi0 : Θ → D → EuclideanSpace ℝ κ)
    (uTarget : D → ℝ)
    (FOp : Θ → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
    (fTheta : Θ → EuclideanSpace ℝ κ)
    (uHat lam : EuclideanSpace ℝ κ) (theta : Θ) :
    constrainedQPLagrangian psi0 uTarget FOp fTheta uHat lam theta =
      (1 / 2 : ℝ) * ∑ d : D, (⟪uHat, psi0 theta d⟫_ℝ - uTarget d) ^ 2 +
        ⟪lam, FOp theta uHat - fTheta theta⟫_ℝ := by
  rw [constrainedQPLagrangian]

end LearningProblemDefs

/-! ### 6. Cross-Attention Transformer, `ShapeFunctionModel`, and `PairwiseFluxModel`
(`method.tex` §4, `fig:diagrams_grouped`, `fig:architecture_diagrams`) -/

section ConditionalTransformer

/-- A single cross-attention-only transformer block (`CrossAttnTransformer` layer in
`fig:diagrams_grouped`, `method.tex` lines 106–122): a decoder-style block with **no**
self-attention sublayer, consisting of unmasked multi-head cross-attention conditioned on latent
tokens $Z$, per-token layer normalization, and a two-layer feedforward network expanding and
contracting the embedding dimension (`d_ff = 2 * d_model` in the baseline). -/
@[ext]
structure CrossAttnBlock (h d_model d_k d_v d_ff : ℕ) where
  /-- Multi-head cross-attention sublayer attending from query tokens to conditioning tokens $Z$. -/
  crossAttn : NeuralNetwork.MultiHeadAttention h d_model d_k d_v
  /-- Two-layer feedforward sublayer (`d_model → d_ff → d_model`). -/
  ffn : NeuralNetwork.FeedForwardSublayer d_model d_ff
  /-- Layer normalization following the cross-attention residual connection. -/
  norm1 : NeuralNetwork.LayerNormAffine d_model
  /-- Layer normalization following the feedforward residual connection. -/
  norm2 : NeuralNetwork.LayerNormAffine d_model

namespace CrossAttnBlock

variable {h d_model d_k d_v d_ff : ℕ}

/-- Cross-attention residual sublayer `norm1 (Q + crossAttn (fullMask m n_z) Q Z)`. -/
def attnSublayer (B : CrossAttnBlock h d_model d_k d_v d_ff) (eps : ℝ) {m n_z : ℕ}
    (Z : Fin n_z → Fin d_model → ℝ) (Q : Fin m → Fin d_model → ℝ) :
    Fin m → Fin d_model → ℝ :=
  NeuralNetwork.residualSublayerSeq B.norm1 eps Q
    (B.crossAttn.eval (NeuralNetwork.fullMask m n_z) Q Z)

@[simp, grind =]
lemma attnSublayer_apply (B : CrossAttnBlock h d_model d_k d_v d_ff) (eps : ℝ) {m n_z : ℕ}
    (Z : Fin n_z → Fin d_model → ℝ) (Q : Fin m → Fin d_model → ℝ) (i : Fin m) :
    B.attnSublayer eps Z Q i =
      NeuralNetwork.residualSublayer B.norm1 eps (Q i)
        (B.crossAttn.eval (NeuralNetwork.fullMask m n_z) Q Z i) := by
  simp [attnSublayer]

/-- Evaluate one `CrossAttnBlock` on conditioning tokens `Z` and query tokens `Q`. -/
def eval (B : CrossAttnBlock h d_model d_k d_v d_ff) (act : ℝ → ℝ) (eps : ℝ) {m n_z : ℕ}
    (Z : Fin n_z → Fin d_model → ℝ) (Q : Fin m → Fin d_model → ℝ) :
    Fin m → Fin d_model → ℝ :=
  let h1 := B.attnSublayer eps Z Q
  NeuralNetwork.residualSublayerSeq B.norm2 eps h1 (B.ffn.evalSeq act h1)

@[simp, grind =]
lemma eval_apply (B : CrossAttnBlock h d_model d_k d_v d_ff) (act : ℝ → ℝ) (eps : ℝ) {m n_z : ℕ}
    (Z : Fin n_z → Fin d_model → ℝ) (Q : Fin m → Fin d_model → ℝ) (i : Fin m) :
    B.eval act eps Z Q i =
      NeuralNetwork.residualSublayer B.norm2 eps (B.attnSublayer eps Z Q i)
        (B.ffn.eval act (B.attnSublayer eps Z Q i)) := by
  simp [eval]

/-- Sequential evaluation of $N_{\mathrm{blocks}}$ stacked `CrossAttnBlock` layers, each
conditioned on the same embedded $Z$ (`fig:diagrams_grouped`, `method.tex` line 120). -/
def evalStack : List (CrossAttnBlock h d_model d_k d_v d_ff) → (ℝ → ℝ) → ℝ →
    {m n_z : ℕ} → (Fin n_z → Fin d_model → ℝ) → (Fin m → Fin d_model → ℝ) →
    Fin m → Fin d_model → ℝ
  | [], _, _, _, _, _, Q => Q
  | B :: rest, act, eps, _, _, Z, Q => evalStack rest act eps Z (B.eval act eps Z Q)

@[simp, grind =]
lemma evalStack_nil (act : ℝ → ℝ) (eps : ℝ) {m n_z : ℕ}
    (Z : Fin n_z → Fin d_model → ℝ) (Q : Fin m → Fin d_model → ℝ) :
    evalStack ([] : List (CrossAttnBlock h d_model d_k d_v d_ff)) act eps Z Q = Q := by
  rw [evalStack]

@[simp, grind =]
lemma evalStack_cons (B : CrossAttnBlock h d_model d_k d_v d_ff)
    (rest : List (CrossAttnBlock h d_model d_k d_v d_ff))
    (act : ℝ → ℝ) (eps : ℝ) {m n_z : ℕ}
    (Z : Fin n_z → Fin d_model → ℝ) (Q : Fin m → Fin d_model → ℝ) :
    evalStack (B :: rest) act eps Z Q = evalStack rest act eps Z (B.eval act eps Z Q) := by
  rw [evalStack]

end CrossAttnBlock

/-- Stacked cross-attention transformer backbone (`CrossAttnTransformer`, `fig:diagrams_grouped`)
mapping $m$ query tokens in $\mathbb{R}^{d_{\mathrm{in}}}$ and $n_z$ conditioning tokens in
$\mathbb{R}^{d_z}$ to $\mathbb{R}^{d_{\mathrm{out}}}$ without self-attention, so each query token
is decoded independently in $\mathcal{O}(m \cdot n_z)$ operations (`method.tex` line 108). -/
@[ext]
structure CrossAttnTransformer (d_in d_z d_out d_model h d_k d_v d_ff : ℕ) where
  /-- Affine input embedding for query tokens. -/
  queryEmbed : NeuralNetwork.AffineLayer d_in d_model
  /-- Affine embedding for conditioning tokens $Z$. -/
  condEmbed : NeuralNetwork.AffineLayer d_z d_model
  /-- Stack of $N_{\mathrm{blocks}}$ cross-attention-only blocks. -/
  blocks : List (CrossAttnBlock h d_model d_k d_v d_ff)
  /-- Final affine output projection. -/
  outProj : NeuralNetwork.AffineLayer d_model d_out

namespace CrossAttnTransformer

variable {d_in d_z d_out d_model h d_k d_v d_ff : ℕ}

/-- Evaluate a `CrossAttnTransformer` on a batch of $m$ query vectors and $n_z$ conditioning
tokens. -/
def evalBatch (T : CrossAttnTransformer d_in d_z d_out d_model h d_k d_v d_ff)
    (act : ℝ → ℝ) (eps : ℝ) {m n_z : ℕ}
    (Z : Fin n_z → Fin d_z → ℝ) (X : Fin m → Fin d_in → ℝ) :
    Fin m → Fin d_out → ℝ :=
  let ZEmb : Fin n_z → Fin d_model → ℝ := fun j ↦ T.condEmbed.eval (Z j)
  let QEmb : Fin m → Fin d_model → ℝ := fun i ↦ T.queryEmbed.eval (X i)
  let H := CrossAttnBlock.evalStack T.blocks act eps ZEmb QEmb
  fun i ↦ T.outProj.eval (H i)

lemma evalBatch_def (T : CrossAttnTransformer d_in d_z d_out d_model h d_k d_v d_ff)
    (act : ℝ → ℝ) (eps : ℝ) {m n_z : ℕ}
    (Z : Fin n_z → Fin d_z → ℝ) (X : Fin m → Fin d_in → ℝ) :
    T.evalBatch act eps Z X =
      fun i ↦ T.outProj.eval
        (CrossAttnBlock.evalStack T.blocks act eps
          (fun j ↦ T.condEmbed.eval (Z j))
          (fun k ↦ T.queryEmbed.eval (X k)) i) := by
  rw [evalBatch]

/-- Single-point evaluation of `CrossAttnTransformer` on one query vector `x : Fin d_in → ℝ`,
conditioned on `Z : Fin n_z → Fin d_z → ℝ`. -/
def evalPoint (T : CrossAttnTransformer d_in d_z d_out d_model h d_k d_v d_ff)
    (act : ℝ → ℝ) (eps : ℝ) {n_z : ℕ}
    (Z : Fin n_z → Fin d_z → ℝ) (x : Fin d_in → ℝ) :
    Fin d_out → ℝ :=
  T.evalBatch act eps Z (fun _ : Fin 1 ↦ x) 0

lemma evalPoint_def (T : CrossAttnTransformer d_in d_z d_out d_model h d_k d_v d_ff)
    (act : ℝ → ℝ) (eps : ℝ) {n_z : ℕ}
    (Z : Fin n_z → Fin d_z → ℝ) (x : Fin d_in → ℝ) :
    T.evalPoint act eps Z x = T.evalBatch act eps Z (fun _ : Fin 1 ↦ x) 0 := by
  rw [evalPoint]

end CrossAttnTransformer

/-- `ShapeFunctionModel` (`fig:architecture_diagrams` left, `method.tex` lines 131–160):
decodes a spatial coordinate $x \in \mathbb{R}^{d_x}$ conditioned on $Z$ via a
`CrossAttnTransformer` followed by a per-point `Finset.univ.softmax` layer so that the
$N_{\mathrm{POU}}$ coarse shape functions satisfy $\psi^0_i(x; Z) > 0$ and
$\sum_i \psi^0_i(x; Z) = 1$ by construction at every spatial coordinate $x$. -/
@[ext]
structure ShapeFunctionModel (d_x d_z n_pou d_model h d_k d_v : ℕ) where
  /-- Cross-attention transformer with standard $2 \cdot d_{\mathrm{model}}$ expansion. -/
  backbone : CrossAttnTransformer d_x d_z n_pou d_model h d_k d_v (2 * d_model)

namespace ShapeFunctionModel

variable {d_x d_z n_pou d_model h d_k d_v : ℕ}

/-- Evaluate `ShapeFunctionModel` continuously at spatial point `x : Fin d_x → ℝ` given
conditioning tokens `Z`, returning the $N_{\mathrm{POU}}$ shape function values
$\psi^0_i(x; Z)$ via softmax normalization. -/
def eval (M : ShapeFunctionModel d_x d_z n_pou d_model h d_k d_v)
    (act : ℝ → ℝ) (eps : ℝ) {n_z : ℕ}
    (Z : Fin n_z → Fin d_z → ℝ) (x : Fin d_x → ℝ) (i : Fin n_pou) : ℝ :=
  Finset.univ.softmax (M.backbone.evalPoint act eps Z x) i

@[simp, grind =]
lemma eval_apply (M : ShapeFunctionModel d_x d_z n_pou d_model h d_k d_v)
    (act : ℝ → ℝ) (eps : ℝ) {n_z : ℕ}
    (Z : Fin n_z → Fin d_z → ℝ) (x : Fin d_x → ℝ) (i : Fin n_pou) :
    M.eval act eps Z x i = Finset.univ.softmax (M.backbone.evalPoint act eps Z x) i := by
  rw [eval]

/-- Transformation matrix $W_{ia} = \mathrm{ShapeFunctionModel}_i(x_a; Z)$ obtained by evaluating
`ShapeFunctionModel` on the nodes $\{x_a\}_{a \in \iota}$ of any fine mesh (`method.tex`
lines 131 & 159). -/
def weightMatrix (M : ShapeFunctionModel d_x d_z n_pou d_model h d_k d_v)
    (act : ℝ → ℝ) (eps : ℝ) {n_z : ℕ} {ι : Type*}
    (Z : Fin n_z → Fin d_z → ℝ) (nodes : ι → (Fin d_x → ℝ)) :
    Matrix (Fin n_pou) ι ℝ :=
  Matrix.of fun i a ↦ M.eval act eps Z (nodes a) i

@[simp, grind =]
lemma weightMatrix_apply (M : ShapeFunctionModel d_x d_z n_pou d_model h d_k d_v)
    (act : ℝ → ℝ) (eps : ℝ) {n_z : ℕ} {ι : Type*}
    (Z : Fin n_z → Fin d_z → ℝ) (nodes : ι → (Fin d_x → ℝ))
    (i : Fin n_pou) (a : ι) :
    M.weightMatrix act eps Z nodes i a = M.eval act eps Z (nodes a) i := by
  rw [weightMatrix, Matrix.of_apply]

end ShapeFunctionModel

/-- `PairwiseFluxModel` (`fig:architecture_diagrams` right, `method.tex` lines 131 & 161–162):
encodes each partition state $\hat{u}_i \in \mathbb{R}^{n_{\mathrm{fields}}}$, pairs the latent
representations of $(\hat{u}_i, \hat{u}_j)$ with a directed interface area measure
$a_{ij} \in \mathbb{R}^{d_{\mathrm{area}}}$, and decodes the weight-shared token via a
`CrossAttnTransformer` conditioned on $Z$. Skew-symmetrization across $(i, j)$ guarantees
antisymmetric inter-partition flux coefficients $\hat{F}_{ij} = -\hat{F}_{ji}$ on unordered
interfaces. -/
@[ext]
structure PairwiseFluxModel (n_fields d_lat d_area d_z d_model h d_k d_v : ℕ) where
  /-- Per-partition state encoder mapping $\hat{u}_i \in \mathbb{R}^{n_{\mathrm{fields}}}$ to
  $\mathbb{R}^{d_{\mathrm{lat}}}$. -/
  stateEncoder : NeuralNetwork.AffineLayer n_fields d_lat
  /-- Weight-shared cross-attention transformer decoding paired state + area tokens. -/
  backbone : CrossAttnTransformer (d_lat + d_lat + d_area) d_z n_fields
    d_model h d_k d_v (2 * d_model)

namespace PairwiseFluxModel

variable {n_fields d_lat d_area d_z d_model h d_k d_v : ℕ}

/-- Assemble the interface token $[\mathrm{enc}(\hat{u}_i); \mathrm{enc}(\hat{u}_j); a_{ij}]$ in
`Fin (d_lat + d_lat + d_area) → ℝ`. -/
def pairToken (P : PairwiseFluxModel n_fields d_lat d_area d_z d_model h d_k d_v)
    (ui uj : Fin n_fields → ℝ) (area : Fin d_area → ℝ) :
    Fin (d_lat + d_lat + d_area) → ℝ :=
  Fin.append (Fin.append (P.stateEncoder.eval ui) (P.stateEncoder.eval uj)) area

lemma pairToken_def (P : PairwiseFluxModel n_fields d_lat d_area d_z d_model h d_k d_v)
    (ui uj : Fin n_fields → ℝ) (area : Fin d_area → ℝ) :
    P.pairToken ui uj area =
      Fin.append (Fin.append (P.stateEncoder.eval ui) (P.stateEncoder.eval uj)) area := by
  rw [pairToken]

/-- Raw directional flux prediction on interface $(i, j)$ before antisymmetrization. -/
def rawFlux (P : PairwiseFluxModel n_fields d_lat d_area d_z d_model h d_k d_v)
    (act : ℝ → ℝ) (eps : ℝ) {n_z : ℕ}
    (Z : Fin n_z → Fin d_z → ℝ)
    (ui uj : Fin n_fields → ℝ) (area : Fin d_area → ℝ) :
    Fin n_fields → ℝ :=
  P.backbone.evalPoint act eps Z (P.pairToken ui uj area)

lemma rawFlux_def (P : PairwiseFluxModel n_fields d_lat d_area d_z d_model h d_k d_v)
    (act : ℝ → ℝ) (eps : ℝ) {n_z : ℕ}
    (Z : Fin n_z → Fin d_z → ℝ)
    (ui uj : Fin n_fields → ℝ) (area : Fin d_area → ℝ) :
    P.rawFlux act eps Z ui uj area =
      P.backbone.evalPoint act eps Z (P.pairToken ui uj area) := by
  rw [rawFlux]

/-- Antisymmetrized weight-shared interface flux coefficient
$\hat{F}_{ij} = \frac{1}{2}(\mathrm{raw}(\hat{u}_i, \hat{u}_j, a_{ij}) -
\mathrm{raw}(\hat{u}_j, \hat{u}_i, a_{ji}))$ across partitions $i$ and $j$. -/
def evalAntisymm (P : PairwiseFluxModel n_fields d_lat d_area d_z d_model h d_k d_v)
    (act : ℝ → ℝ) (eps : ℝ) {n_z : ℕ} {κ : Type*}
    (Z : Fin n_z → Fin d_z → ℝ)
    (uHat : κ → Fin n_fields → ℝ)
    (dirArea : κ → κ → Fin d_area → ℝ)
    (i j : κ) : Fin n_fields → ℝ :=
  (1 / 2 : ℝ) • (P.rawFlux act eps Z (uHat i) (uHat j) (dirArea i j) -
    P.rawFlux act eps Z (uHat j) (uHat i) (dirArea j i))

@[simp, grind =]
lemma evalAntisymm_apply (P : PairwiseFluxModel n_fields d_lat d_area d_z d_model h d_k d_v)
    (act : ℝ → ℝ) (eps : ℝ) {n_z : ℕ} {κ : Type*}
    (Z : Fin n_z → Fin d_z → ℝ)
    (uHat : κ → Fin n_fields → ℝ)
    (dirArea : κ → κ → Fin d_area → ℝ)
    (i j : κ) (f : Fin n_fields) :
    P.evalAntisymm act eps Z uHat dirArea i j f =
      (1 / 2 : ℝ) * (P.rawFlux act eps Z (uHat i) (uHat j) (dirArea i j) f -
        P.rawFlux act eps Z (uHat j) (uHat i) (dirArea j i) f) := by
  simp [evalAntisymm]

/-- Induced coupled $N$-field discrete 1-form neural operator
$\mathcal{NN}_P : (\kappa \to \mathrm{Fin}\,n_{\mathrm{fields}} \to \mathbb{R}) \to
(E \to \mathrm{Fin}\,n_{\mathrm{fields}} \to \mathbb{R})$ mapping partition states to antisymmetric
flux coefficients along oriented interfaces `endpoints : E → κ × κ` (`method.tex` eq. 13c,
`nonlinearity`). -/
def edgeFluxOp (P : PairwiseFluxModel n_fields d_lat d_area d_z d_model h d_k d_v)
    (act : ℝ → ℝ) (eps : ℝ) {n_z : ℕ} {κ E : Type*}
    (Z : Fin n_z → Fin d_z → ℝ)
    (dirArea : κ → κ → Fin d_area → ℝ)
    (endpoints : E → κ × κ)
    (uHat : κ → Fin n_fields → ℝ) (e : E) : Fin n_fields → ℝ :=
  P.evalAntisymm act eps Z uHat dirArea (endpoints e).1 (endpoints e).2

@[simp, grind =]
lemma edgeFluxOp_apply (P : PairwiseFluxModel n_fields d_lat d_area d_z d_model h d_k d_v)
    (act : ℝ → ℝ) (eps : ℝ) {n_z : ℕ} {κ E : Type*}
    (Z : Fin n_z → Fin d_z → ℝ)
    (dirArea : κ → κ → Fin d_area → ℝ)
    (endpoints : E → κ × κ)
    (uHat : κ → Fin n_fields → ℝ) (e : E) (f : Fin n_fields) :
    P.edgeFluxOp act eps Z dirArea endpoints uHat e f =
      P.evalAntisymm act eps Z uHat dirArea (endpoints e).1 (endpoints e).2 f := by
  rw [edgeFluxOp]

/-- Scalar-field (`n_fields = 1`) specialization of `PairwiseFluxModel.edgeFluxOp` mapping
`uHat : κ → ℝ` to `E → ℝ` for direct substitution into `discreteSteadyOp` and
`perturbedLinearLHS`. -/
def scalarFluxOp (P : PairwiseFluxModel 1 d_lat d_area d_z d_model h d_k d_v)
    (act : ℝ → ℝ) (eps : ℝ) {n_z : ℕ} {κ E : Type*}
    (Z : Fin n_z → Fin d_z → ℝ)
    (dirArea : κ → κ → Fin d_area → ℝ)
    (endpoints : E → κ × κ)
    (uHat : κ → ℝ) (e : E) : ℝ :=
  P.evalAntisymm act eps Z (fun i _ ↦ uHat i) dirArea (endpoints e).1 (endpoints e).2 0

@[simp, grind =]
lemma scalarFluxOp_apply (P : PairwiseFluxModel 1 d_lat d_area d_z d_model h d_k d_v)
    (act : ℝ → ℝ) (eps : ℝ) {n_z : ℕ} {κ E : Type*}
    (Z : Fin n_z → Fin d_z → ℝ)
    (dirArea : κ → κ → Fin d_area → ℝ)
    (endpoints : E → κ × κ)
    (uHat : κ → ℝ) (e : E) :
    P.scalarFluxOp act eps Z dirArea endpoints uHat e =
      P.evalAntisymm act eps Z (fun i _ ↦ uHat i) dirArea (endpoints e).1 (endpoints e).2 0 := by
  rw [scalarFluxOp]

end PairwiseFluxModel

end ConditionalTransformer

end Papers.arxiv_2508_06981
