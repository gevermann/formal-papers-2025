module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Manuilov, "Paths in graphs: bounded
   geometry and property A", arXiv:2511.15855, https://arxiv.org/abs/2511.15855. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.Graph.Subgraph
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Topology.MetricSpace.Basic
public import PaperLib.Combinatorics.Graph.Degree
public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Basic
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Decomposition

/-!
# Shared Definitions for `arXiv:2511.15855`

Core definitions and carrier interfaces for V. Manuilov, *Paths in graphs: bounded geometry and
property A* (`arXiv:2511.15855`):

1. **Coarse geometry preliminaries (§1)**:
   * `openBall`: open metric ball $B_r(x) = \{y \in X : d_X(x, y) < r\}$.
   * `IsUniformlyDiscrete`: uniform discreteness $\inf_{x \neq y} d_X(x, y) > 0$.
   * `HasBoundedGeometry`: uniform cardinality bound $|B_r(x)| \le C_r$ for every radius $r > 0$.
   * `IsPropertyAWitness`, `HasPropertyA`, `HasWeightFreePropertyA`: Yu's property $\mathrm{A}$
     and its weight-free characterization.
   * `IsHigsonRoeWitness`, `SatisfiesHigsonRoe`: the Higson–Roe condition in $\ell_2(X)$.
   * `CoarseDisjointUnionData`, `CoarseDisjointUnion`: the coarse disjoint union $\bigsqcup_n X_n$
     with fixed basepoints $x_n \in X_n$ and separation matrix $\alpha_{nm} \to \infty$.
2. **Graph paths and controlled cycles (§2–§4)**:
   * `RootedSimplePath` ($S(\Gamma)$) and `EndpointSimplePath` ($P_v(\Gamma)$) on a loopless
     undirected multigraph `G : Graph V E`.
   * `IsCactusGraph`: connected graphs in which any two distinct cycles share at most one vertex.
   * `IsCycleEdgeFinset`, `PathIntersectsCycle`, `PathsDivergeOnCycle`, `cycleSwitch` ($\gamma_C$).
   * `NotDivergeAbove` ($\gamma \sim_n \delta$) and `HasControlledCycles` (Definition 3).
   * `ThetaSubgraph`: $\Theta$-shaped subgraphs consisting of three pairwise internally and
     edge-disjoint simple paths between two distinct vertices $v_1, v_2$.
-/

public section

namespace Papers.arxiv_2511_15855

open scoped symmDiff ENNReal Graph

/-! ## Section 1: Coarse Geometry Definitions -/

section CoarseGeometryDefs

/-- The open ball $B_r(x) = \{y \in X : d_X(x, y) < r\}$ centered at $x \in X$ (Section 1, p. 2).
Note that $d_X(x, y) = d_X(y, x)$, so this coincides with `Metric.ball x r`. -/
def openBall {X : Type*} [PseudoMetricSpace X] (r : ℝ) (x : X) : Set X :=
  {y : X | dist x y < r}

theorem openBall_def {X : Type*} [PseudoMetricSpace X] (r : ℝ) (x : X) :
    openBall r x = {y : X | dist x y < r} := by rfl

@[simp]
theorem mem_openBall_iff {X : Type*} [PseudoMetricSpace X] {r : ℝ} {x y : X} :
    y ∈ openBall r x ↔ dist x y < r := by rfl

theorem openBall_eq_metricBall {X : Type*} [PseudoMetricSpace X] (r : ℝ) (x : X) :
    openBall r x = Metric.ball x r := by
  ext y
  simp [openBall, Metric.mem_ball, dist_comm]

theorem self_mem_openBall {X : Type*} [PseudoMetricSpace X] {r : ℝ} (hr : 0 < r) (x : X) :
    x ∈ openBall r x := by
  simp [hr]

/-- A metric space $X$ is *uniformly discrete* if $\inf_{x \neq y} d_X(x, y) > 0$, i.e., there
exists $\delta > 0$ such that $d_X(x, y) \ge \delta$ for all $x \neq y$ (Section 1, p. 2). -/
def IsUniformlyDiscrete (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x y : X, x ≠ y → δ ≤ dist x y

theorem isUniformlyDiscrete_def (X : Type*) [PseudoMetricSpace X] :
    IsUniformlyDiscrete X = (∃ δ : ℝ, 0 < δ ∧ ∀ x y : X, x ≠ y → δ ≤ dist x y) := by rfl

@[simp]
theorem isUniformlyDiscrete_iff {X : Type*} [PseudoMetricSpace X] :
    IsUniformlyDiscrete X ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ x y : X, x ≠ y → δ ≤ dist x y := by rfl

/-- A discrete metric space $X$ has *bounded geometry* if for any $r > 0$ there exists
$C_r \in \mathbb{N}$ such that $|B_r(x)| \le C_r$ (and $B_r(x)$ is finite) for all $x \in X$
(Section 1, p. 2). -/
def HasBoundedGeometry (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ r : ℝ, 0 < r → ∃ C : ℕ, ∀ x : X, (openBall r x).Finite ∧ (openBall r x).ncard ≤ C

theorem hasBoundedGeometry_def (X : Type*) [PseudoMetricSpace X] :
    HasBoundedGeometry X =
      (∀ r : ℝ, 0 < r → ∃ C : ℕ, ∀ x : X, (openBall r x).Finite ∧ (openBall r x).ncard ≤ C) := by
  rfl

@[simp]
theorem hasBoundedGeometry_iff {X : Type*} [PseudoMetricSpace X] :
    HasBoundedGeometry X ↔
      ∀ r : ℝ, 0 < r → ∃ C : ℕ, ∀ x : X, (openBall r x).Finite ∧ (openBall r x).ncard ≤ C := by
  rfl

/-- Witness predicate for Yu's property $\mathrm{A}$ at scale $R > 0$, tolerance $\varepsilon > 0$,
and localization radius $S > 0$: a family of finite nonempty subsets
$A_x \subset X \times \mathbb{N}$ satisfying:
1. $|A_x \Delta A_y| / |A_x \cap A_y| < \varepsilon$ (with $A_x \cap A_y \neq \emptyset$ so the
   denominator is strictly positive) whenever $d_X(x, y) \le R$;
2. $A_x \subset B_S(x) \times \mathbb{N}$ for all $x \in X$ (Section 1, p. 2). -/
def IsPropertyAWitness {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (R ε S : ℝ) (A : X → Finset (X × ℕ)) : Prop :=
  (∀ x : X, (A x).Nonempty) ∧
    (∀ x y : X, dist x y ≤ R →
      (A x ∩ A y).Nonempty ∧
        (((A x ∆ A y).card : ℝ) / ((A x ∩ A y).card : ℝ) < ε)) ∧
    (∀ x : X, ∀ p ∈ A x, p.1 ∈ openBall S x)

theorem isPropertyAWitness_def {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (R ε S : ℝ) (A : X → Finset (X × ℕ)) :
    IsPropertyAWitness R ε S A =
      ((∀ x : X, (A x).Nonempty) ∧
        (∀ x y : X, dist x y ≤ R →
          (A x ∩ A y).Nonempty ∧
            (((A x ∆ A y).card : ℝ) / ((A x ∩ A y).card : ℝ) < ε)) ∧
        (∀ x : X, ∀ p ∈ A x, p.1 ∈ openBall S x)) := by rfl

@[simp]
theorem isPropertyAWitness_iff {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    {R ε S : ℝ} {A : X → Finset (X × ℕ)} :
    IsPropertyAWitness R ε S A ↔
      (∀ x : X, (A x).Nonempty) ∧
        (∀ x y : X, dist x y ≤ R →
          (A x ∩ A y).Nonempty ∧
            (((A x ∆ A y).card : ℝ) / ((A x ∩ A y).card : ℝ) < ε)) ∧
        (∀ x : X, ∀ p ∈ A x, p.1 ∈ openBall S x) := by rfl

/-- Yu's *property $\mathrm{A}$* for a metric space $X$: for every $R > 0$ and $\varepsilon > 0$
there exist $S > 0$ and finite subsets $\{A_x \subset X \times \mathbb{N} : x \in X\}$ forming a
property $\mathrm{A}$ witness (Section 1, p. 2). -/
def HasPropertyA (X : Type*) [PseudoMetricSpace X] [DecidableEq X] : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε →
    ∃ S : ℝ, 0 < S ∧ ∃ A : X → Finset (X × ℕ), IsPropertyAWitness R ε S A

theorem hasPropertyA_def (X : Type*) [PseudoMetricSpace X] [DecidableEq X] :
    HasPropertyA X =
      (∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε →
        ∃ S : ℝ, 0 < S ∧ ∃ A : X → Finset (X × ℕ), IsPropertyAWitness R ε S A) := by rfl

@[simp]
theorem hasPropertyA_iff {X : Type*} [PseudoMetricSpace X] [DecidableEq X] :
    HasPropertyA X ↔
      ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε →
        ∃ S : ℝ, 0 < S ∧ ∃ A : X → Finset (X × ℕ), IsPropertyAWitness R ε S A := by rfl

/-- Weight-free property $\mathrm{A}$ using finite subsets $A_x \subset X$ without the factor
$\mathbb{N}$ (Section 1, p. 2, citing Zhang–Zhu \cite{Zhu}). -/
def HasWeightFreePropertyA (X : Type*) [PseudoMetricSpace X] [DecidableEq X] : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε →
    ∃ S : ℝ, 0 < S ∧ ∃ A : X → Finset X,
      (∀ x : X, (A x).Nonempty) ∧
        (∀ x y : X, dist x y ≤ R →
          (A x ∩ A y).Nonempty ∧
            (((A x ∆ A y).card : ℝ) / ((A x ∩ A y).card : ℝ) < ε)) ∧
        (∀ x : X, ∀ z ∈ A x, z ∈ openBall S x)

theorem hasWeightFreePropertyA_def (X : Type*) [PseudoMetricSpace X] [DecidableEq X] :
    HasWeightFreePropertyA X =
      (∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε →
        ∃ S : ℝ, 0 < S ∧ ∃ A : X → Finset X,
          (∀ x : X, (A x).Nonempty) ∧
            (∀ x y : X, dist x y ≤ R →
              (A x ∩ A y).Nonempty ∧
                (((A x ∆ A y).card : ℝ) / ((A x ∩ A y).card : ℝ) < ε)) ∧
            (∀ x : X, ∀ z ∈ A x, z ∈ openBall S x)) := by rfl

@[simp]
theorem hasWeightFreePropertyA_iff {X : Type*} [PseudoMetricSpace X] [DecidableEq X] :
    HasWeightFreePropertyA X ↔
      ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε →
        ∃ S : ℝ, 0 < S ∧ ∃ A : X → Finset X,
          (∀ x : X, (A x).Nonempty) ∧
            (∀ x y : X, dist x y ≤ R →
              (A x ∩ A y).Nonempty ∧
                (((A x ∆ A y).card : ℝ) / ((A x ∩ A y).card : ℝ) < ε)) ∧
            (∀ x : X, ∀ z ∈ A x, z ∈ openBall S x) := by rfl

/-- Witness predicate for the *Higson–Roe condition* at scale $R > 0$, tolerance $\varepsilon > 0$,
and support radius $S > 0$: a map $\xi : X \to \ell_2(X)$ such that:
0. $\|\xi(x)\| = 1$ for all $x \in X$;
1. $\|\xi(x) - \xi(y)\| < \varepsilon$ whenever $d_X(x, y) \le R$;
2. $\mathrm{supp}\ \xi(x) \subset B_S(x)$ for all $x \in X$ (Section 1, p. 2). -/
def IsHigsonRoeWitness {X : Type*} [PseudoMetricSpace X]
    (R ε S : ℝ) (ξ : X → lp (fun _ : X ↦ ℝ) 2) : Prop :=
  (∀ x : X, ‖ξ x‖ = 1) ∧
    (∀ x y : X, dist x y ≤ R → ‖ξ x - ξ y‖ < ε) ∧
    (∀ x : X, Function.support (fun z : X ↦ (ξ x : X → ℝ) z) ⊆ openBall S x)

theorem isHigsonRoeWitness_def {X : Type*} [PseudoMetricSpace X]
    (R ε S : ℝ) (ξ : X → lp (fun _ : X ↦ ℝ) 2) :
    IsHigsonRoeWitness R ε S ξ =
      ((∀ x : X, ‖ξ x‖ = 1) ∧
        (∀ x y : X, dist x y ≤ R → ‖ξ x - ξ y‖ < ε) ∧
        (∀ x : X, Function.support (fun z : X ↦ (ξ x : X → ℝ) z) ⊆ openBall S x)) := by rfl

@[simp]
theorem isHigsonRoeWitness_iff {X : Type*} [PseudoMetricSpace X]
    {R ε S : ℝ} {ξ : X → lp (fun _ : X ↦ ℝ) 2} :
    IsHigsonRoeWitness R ε S ξ ↔
      (∀ x : X, ‖ξ x‖ = 1) ∧
        (∀ x y : X, dist x y ≤ R → ‖ξ x - ξ y‖ < ε) ∧
        (∀ x : X, Function.support (fun z : X ↦ (ξ x : X → ℝ) z) ⊆ openBall S x) := by rfl

/-- A metric space $X$ satisfies the *Higson–Roe condition* if for every $R > 0$ and
$\varepsilon > 0$ there exist $S > 0$ and $\xi : X \to \ell_2(X)$ forming a Higson–Roe witness
(Section 1, p. 2). -/
def SatisfiesHigsonRoe (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε →
    ∃ S : ℝ, 0 < S ∧ ∃ ξ : X → lp (fun _ : X ↦ ℝ) 2, IsHigsonRoeWitness R ε S ξ

theorem satisfiesHigsonRoe_def (X : Type*) [PseudoMetricSpace X] :
    SatisfiesHigsonRoe X =
      (∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε →
        ∃ S : ℝ, 0 < S ∧ ∃ ξ : X → lp (fun _ : X ↦ ℝ) 2, IsHigsonRoeWitness R ε S ξ) := by rfl

@[simp]
theorem satisfiesHigsonRoe_iff {X : Type*} [PseudoMetricSpace X] :
    SatisfiesHigsonRoe X ↔
      ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε →
        ∃ S : ℝ, 0 < S ∧ ∃ ξ : X → lp (fun _ : X ↦ ℝ) 2, IsHigsonRoeWitness R ε S ξ := by rfl

/-- A map $f : X \to Y$ between metric spaces is a *coarse equivalence* in the sense of Section 1
(p. 2) if there exists a self-homeomorphism $\varphi$ of $[0, \infty)$ such that
$\varphi^{-1}(d_X(x, x')) < d_Y(f(x), f(x')) < \varphi(d_X(x, x'))$ for all distinct
$x, x' \in X$. (At $x = x'$ both distances vanish while $\varphi(0) = 0$, so strict inequalities
are quantified over $x \neq x'$.) -/
def IsCoarseEquivalence {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) : Prop :=
  ∃ φ : NNReal ≃ₜ NNReal,
    ∀ x x' : X, x ≠ x' →
      ((φ.symm ⟨dist x x', dist_nonneg⟩ : NNReal) : ℝ) < dist (f x) (f x') ∧
        dist (f x) (f x') < ((φ ⟨dist x x', dist_nonneg⟩ : NNReal) : ℝ)

theorem isCoarseEquivalence_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) :
    IsCoarseEquivalence f =
      (∃ φ : NNReal ≃ₜ NNReal,
        ∀ x x' : X, x ≠ x' →
          ((φ.symm ⟨dist x x', dist_nonneg⟩ : NNReal) : ℝ) < dist (f x) (f x') ∧
            dist (f x) (f x') < ((φ ⟨dist x x', dist_nonneg⟩ : NNReal) : ℝ)) := by rfl

@[simp]
theorem isCoarseEquivalence_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} :
    IsCoarseEquivalence f ↔
      ∃ φ : NNReal ≃ₜ NNReal,
        ∀ x x' : X, x ≠ x' →
          ((φ.symm ⟨dist x x', dist_nonneg⟩ : NNReal) : ℝ) < dist (f x) (f x') ∧
            dist (f x) (f x') < ((φ ⟨dist x x', dist_nonneg⟩ : NNReal) : ℝ) := by rfl

/-- Data specifying a *coarse disjoint union* $\bigsqcup_{i \in \iota} X_i$ of a family of metric
spaces $(X_i, d_i)$ with chosen basepoints $x_i \in X_i$ and separation numbers $\alpha_{ij}$
satisfying $\lim_{i, j \to \infty,\, i \neq j} \alpha_{ij} = \infty$ (Section 1, eq. (1), p. 2),
together with the metric axioms ($\alpha_{ij} > 0$ for $i \neq j$ and the triangle inequality)
required for the disjoint-union distance to be a metric. -/
structure CoarseDisjointUnionData (ι : Type*) (X : ι → Type*) [∀ i, PseudoMetricSpace (X i)] where
  /-- Fixed basepoint $x_i \in X_i$ in each component. -/
  basepoint : ∀ i, X i
  /-- Off-diagonal separation parameter $\alpha_{ij}$. -/
  sep : ι → ι → ℝ
  /-- On-diagonal separation is zero. -/
  sep_self : ∀ i, sep i i = 0
  /-- Separation is symmetric: $\alpha_{ij} = \alpha_{ji}$. -/
  sep_comm : ∀ i j, sep i j = sep j i
  /-- Separation is non-negative: $\alpha_{ij} \ge 0$. -/
  sep_nonneg : ∀ i j, 0 ≤ sep i j
  /-- Separation is strictly positive between distinct components:
  $\alpha_{ij} > 0$ for $i \neq j$. -/
  sep_pos : ∀ i j, i ≠ j → 0 < sep i j
  /-- Separation satisfies the triangle inequality: $\alpha_{ik} \le \alpha_{ij} + \alpha_{jk}$. -/
  sep_triangle : ∀ i j k, sep i k ≤ sep i j + sep j k
  /-- Properness condition (eq. (1)): $\lim_{i, j \to \infty,\, i \neq j} \alpha_{ij} = \infty$,
  formulated as finiteness of $\{ (i, j) : i \neq j \wedge \alpha_{ij} \le M \}$ for all
  $M \in \mathbb{R}$. -/
  finite_le : ∀ M : ℝ, {p : ι × ι | p.1 ≠ p.2 ∧ sep p.1 p.2 ≤ M}.Finite

/-- Carrier type of the coarse disjoint union $\bigsqcup_{i \in \iota} X_i$ associated to
`D : CoarseDisjointUnionData ι X`. -/
abbrev CoarseDisjointUnion {ι : Type*} {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)]
    (_D : CoarseDisjointUnionData ι X) : Type _ :=
  Σ i : ι, X i

/-- Point constructor $\iota_i(y) = \langle i, y \rangle$ in `CoarseDisjointUnion D`. -/
abbrev CoarseDisjointUnion.mk {ι : Type*} {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)]
    (D : CoarseDisjointUnionData ι X) (i : ι) (y : X i) : CoarseDisjointUnion D :=
  ⟨i, y⟩

/-- The coarse disjoint union distance function (Section 1, p. 2):
$$d(y_n, y_m) = \begin{cases}
  d_n(y_n, y'_n) & \text{if } n = m, \\
  d_n(y_n, x_n) + d_m(y_m, x_m) + \alpha_{nm} & \text{if } n \neq m.
\end{cases}$$ -/
noncomputable def coarseDisjointUnionDist {ι : Type*} {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] (D : CoarseDisjointUnionData ι X)
    (a b : CoarseDisjointUnion D) : ℝ := by
  classical
  exact if h : a.1 = b.1 then
    dist (cast (congrArg X h) a.2) b.2
  else
    dist a.2 (D.basepoint a.1) + dist b.2 (D.basepoint b.1) + D.sep a.1 b.1

@[simp]
theorem coarseDisjointUnionDist_same {ι : Type*} {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] (D : CoarseDisjointUnionData ι X)
    (i : ι) (y z : X i) :
    coarseDisjointUnionDist D ⟨i, y⟩ ⟨i, z⟩ = dist y z := by
  unfold coarseDisjointUnionDist
  simp

theorem coarseDisjointUnionDist_ne {ι : Type*} {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] (D : CoarseDisjointUnionData ι X)
    {i j : ι} (hij : i ≠ j) (yi : X i) (yj : X j) :
    coarseDisjointUnionDist D ⟨i, yi⟩ ⟨j, yj⟩ =
      dist yi (D.basepoint i) + dist yj (D.basepoint j) + D.sep i j := by
  unfold coarseDisjointUnionDist
  simp [hij]

end CoarseGeometryDefs

/-! ## Section 2 & 3: Graph Paths and Controlled Cycles Definitions -/

section GraphDefs

variable {V E : Type*}

/-- The finset of edges traversed by a walk `p : G.Walk u v`. -/
def walkEdgeFinset [DecidableEq E] {G : Graph V E} {u v : V} (p : G.Walk u v) : Finset E :=
  p.edges.toFinset

theorem walkEdgeFinset_def [DecidableEq E] {G : Graph V E} {u v : V} (p : G.Walk u v) :
    walkEdgeFinset p = p.edges.toFinset := by rfl

@[simp]
theorem mem_walkEdgeFinset_iff [DecidableEq E] {G : Graph V E} {u v : V}
    {p : G.Walk u v} {e : E} :
    e ∈ walkEdgeFinset p ↔ e ∈ p.edges := by
  exact List.mem_toFinset

/-- The set of edges traversed by a walk `p : G.Walk u v`. -/
def walkEdgeSet {G : Graph V E} {u v : V} (p : G.Walk u v) : Set E :=
  {e : E | e ∈ p.edges}

theorem walkEdgeSet_def {G : Graph V E} {u v : V} (p : G.Walk u v) :
    walkEdgeSet p = {e : E | e ∈ p.edges} := by rfl

@[simp]
theorem mem_walkEdgeSet_iff {G : Graph V E} {u v : V} {p : G.Walk u v} {e : E} :
    e ∈ walkEdgeSet p ↔ e ∈ p.edges := by rfl

/-- $S(\Gamma)$: the type of all simple paths in $\Gamma$ starting at the root $v_0$
(Section 2, p. 3). -/
abbrev RootedSimplePath (G : Graph V E) (v₀ : V) : Type _ :=
  {p : Σ v : V, G.Walk v₀ v // p.2.IsPath}

/-- $P_v(\Gamma)$: the type of all simple paths in $\Gamma$ starting at the root $v_0$ and ending
at $v$ (Section 2, p. 3). -/
abbrev EndpointSimplePath (G : Graph V E) (v₀ v : V) : Type _ :=
  {p : G.Walk v₀ v // p.IsPath}

/-- Canonical inclusion $P_v(\Gamma) \hookrightarrow S(\Gamma)$. -/
abbrev EndpointSimplePath.toRooted {G : Graph V E} {v₀ v : V}
    (γ : EndpointSimplePath G v₀ v) : RootedSimplePath G v₀ :=
  ⟨⟨v, γ.1⟩, γ.2⟩

/-- Edge finset of a rooted simple path $\gamma \in S(\Gamma)$. -/
def RootedSimplePath.edgeFinset [DecidableEq E] {G : Graph V E} {v₀ : V}
    (γ : RootedSimplePath G v₀) : Finset E :=
  walkEdgeFinset γ.1.2

@[simp]
theorem RootedSimplePath.mem_edgeFinset_iff [DecidableEq E] {G : Graph V E} {v₀ : V}
    (γ : RootedSimplePath G v₀) (e : E) :
    e ∈ γ.edgeFinset ↔ e ∈ γ.1.2.edges := by
  exact List.mem_toFinset

/-- Edge finset of an endpoint-fixed simple path $\gamma \in P_v(\Gamma)$. -/
def EndpointSimplePath.edgeFinset [DecidableEq E] {G : Graph V E} {v₀ v : V}
    (γ : EndpointSimplePath G v₀ v) : Finset E :=
  walkEdgeFinset γ.1

@[simp]
theorem EndpointSimplePath.mem_edgeFinset_iff [DecidableEq E] {G : Graph V E} {v₀ v : V}
    (γ : EndpointSimplePath G v₀ v) (e : E) :
    e ∈ γ.edgeFinset ↔ e ∈ γ.1.edges := by
  exact List.mem_toFinset

@[simp]
theorem EndpointSimplePath.toRooted_edgeFinset [DecidableEq E] {G : Graph V E} {v₀ v : V}
    (γ : EndpointSimplePath G v₀ v) :
    γ.toRooted.edgeFinset = γ.edgeFinset := by rfl

/-- A finset of edges $C \subset E(\Gamma)$ is the edge set of a cycle in $\Gamma$
(Section 2–3, p. 3). -/
def IsCycleEdgeFinset [DecidableEq E] (G : Graph V E) (C : Finset E) : Prop :=
  ∃ u ∈ G.vertexSet, ∃ c : G.Walk u u, c.IsCycle ∧ walkEdgeFinset c = C

theorem isCycleEdgeFinset_def [DecidableEq E] (G : Graph V E) (C : Finset E) :
    IsCycleEdgeFinset G C =
      (∃ u ∈ G.vertexSet, ∃ c : G.Walk u u, c.IsCycle ∧ walkEdgeFinset c = C) := by rfl

@[simp]
theorem isCycleEdgeFinset_iff [DecidableEq E] {G : Graph V E} {C : Finset E} :
    IsCycleEdgeFinset G C ↔
      ∃ u ∈ G.vertexSet, ∃ c : G.Walk u u, c.IsCycle ∧ walkEdgeFinset c = C := by rfl

/-- A path $\gamma$ *intersects* a cycle $C$ if they share at least one edge,
$\gamma \cap C \neq \emptyset$ (Section 3, p. 3). -/
def PathIntersectsCycle [DecidableEq E] (γ C : Finset E) : Prop :=
  (γ ∩ C).Nonempty

theorem pathIntersectsCycle_def [DecidableEq E] (γ C : Finset E) :
    PathIntersectsCycle γ C = (γ ∩ C).Nonempty := by rfl

@[simp]
theorem pathIntersectsCycle_iff [DecidableEq E] {γ C : Finset E} :
    PathIntersectsCycle γ C ↔ (γ ∩ C).Nonempty := by rfl

/-- Two paths $\gamma$ and $\delta$ *diverge on a cycle $C$* if they both intersect $C$ and
$(\gamma \cap C) \sqcup (\delta \cap C) = C$ (Section 3, p. 3). -/
def PathsDivergeOnCycle [DecidableEq E] (γ δ C : Finset E) : Prop :=
  PathIntersectsCycle γ C ∧
    PathIntersectsCycle δ C ∧
    Disjoint (γ ∩ C) (δ ∩ C) ∧
    (γ ∩ C) ∪ (δ ∩ C) = C

theorem pathsDivergeOnCycle_def [DecidableEq E] (γ δ C : Finset E) :
    PathsDivergeOnCycle γ δ C =
      (PathIntersectsCycle γ C ∧
        PathIntersectsCycle δ C ∧
        Disjoint (γ ∩ C) (δ ∩ C) ∧
        (γ ∩ C) ∪ (δ ∩ C) = C) := by rfl

@[simp]
theorem pathsDivergeOnCycle_iff [DecidableEq E] {γ δ C : Finset E} :
    PathsDivergeOnCycle γ δ C ↔
      PathIntersectsCycle γ C ∧
        PathIntersectsCycle δ C ∧
        Disjoint (γ ∩ C) (δ ∩ C) ∧
        (γ ∩ C) ∪ (δ ∩ C) = C := by rfl

/-- The edge set $\gamma_C = (\gamma \setminus C) \cup (C \setminus \gamma) = \gamma \Delta C$
that coincides with $\gamma$ on $\gamma \setminus C$ and goes through $C \setminus \gamma$
instead of $C \cap \gamma$ (Section 3, p. 3). -/
def cycleSwitch [DecidableEq E] (γ C : Finset E) : Finset E :=
  γ ∆ C

theorem cycleSwitch_def [DecidableEq E] (γ C : Finset E) :
    cycleSwitch γ C = γ ∆ C := by rfl

theorem cycleSwitch_eq_sdiff_union_sdiff [DecidableEq E] (γ C : Finset E) :
    cycleSwitch γ C = (γ \ C) ∪ (C \ γ) :=
  Finset.symmDiff_def γ C

/-- Relation $\gamma \sim_n \delta$: $\gamma$ and $\delta$ do not diverge on any cycle of $\Gamma$
of length $> n$. -/
def NotDivergeAbove [DecidableEq E] (G : Graph V E) (n : ℕ) (γ δ : Finset E) : Prop :=
  ∀ C : Finset E, IsCycleEdgeFinset G C → n < C.card → ¬ PathsDivergeOnCycle γ δ C

theorem notDivergeAbove_def [DecidableEq E] (G : Graph V E) (n : ℕ) (γ δ : Finset E) :
    NotDivergeAbove G n γ δ =
      (∀ C : Finset E, IsCycleEdgeFinset G C → n < C.card → ¬ PathsDivergeOnCycle γ δ C) := by rfl

@[simp]
theorem notDivergeAbove_iff [DecidableEq E] {G : Graph V E} {n : ℕ} {γ δ : Finset E} :
    NotDivergeAbove G n γ δ ↔
      ∀ C : Finset E, IsCycleEdgeFinset G C → n < C.card → ¬ PathsDivergeOnCycle γ δ C := by rfl

/-- Relation $\gamma \sim_n \delta$ on simple paths with fixed endpoints $u, v \in V(\Gamma)$. -/
def PathEquivAtLevel [DecidableEq E] (G : Graph V E) (n : ℕ) {u v : V}
    (γ δ : EndpointSimplePath G u v) : Prop :=
  NotDivergeAbove G n γ.edgeFinset δ.edgeFinset

theorem pathEquivAtLevel_def [DecidableEq E] (G : Graph V E) (n : ℕ) {u v : V}
    (γ δ : EndpointSimplePath G u v) :
    PathEquivAtLevel G n γ δ = NotDivergeAbove G n γ.edgeFinset δ.edgeFinset := by rfl

@[simp]
theorem pathEquivAtLevel_iff [DecidableEq E] {G : Graph V E} {n : ℕ} {u v : V}
    {γ δ : EndpointSimplePath G u v} :
    PathEquivAtLevel G n γ δ ↔ NotDivergeAbove G n γ.edgeFinset δ.edgeFinset := by rfl

/-- A connected graph $\Gamma$ is a *graph with controlled cycles* if $\sim_n$
(`PathEquivAtLevel G n`) is an equivalence relation on the set of simple paths of $\Gamma$ with
fixed endpoints for every $n \in \mathbb{N}$. -/
def HasControlledCycles [DecidableEq E] (G : Graph V E) : Prop :=
  G.Connected ∧ ∀ (u v : V) (n : ℕ), Equivalence (@PathEquivAtLevel V E _ G n u v)

theorem hasControlledCycles_def [DecidableEq E] (G : Graph V E) :
    HasControlledCycles G =
      (G.Connected ∧ ∀ (u v : V) (n : ℕ), Equivalence (@PathEquivAtLevel V E _ G n u v)) := by rfl

@[simp]
theorem hasControlledCycles_iff [DecidableEq E] {G : Graph V E} :
    HasControlledCycles G ↔
      G.Connected ∧ ∀ (u v : V) (n : ℕ), Equivalence (@PathEquivAtLevel V E _ G n u v) := by rfl

/-- A connected graph $\Gamma$ is a *cactus graph* if any two cycles (with distinct edge sets)
have no more than one common vertex, and hence no common edges (Section 2, p. 3). -/
def IsCactusGraph [DecidableEq E] (G : Graph V E) : Prop :=
  G.Connected ∧
    ∀ ⦃u₁ u₂ : V⦄ (c₁ : G.Walk u₁ u₁) (c₂ : G.Walk u₂ u₂),
      c₁.IsCycle → c₂.IsCycle → walkEdgeFinset c₁ ≠ walkEdgeFinset c₂ →
        ({w : V | w ∈ c₁.support} ∩ {w : V | w ∈ c₂.support}).Subsingleton

theorem isCactusGraph_def [DecidableEq E] (G : Graph V E) :
    IsCactusGraph G =
      (G.Connected ∧
        ∀ ⦃u₁ u₂ : V⦄ (c₁ : G.Walk u₁ u₁) (c₂ : G.Walk u₂ u₂),
          c₁.IsCycle → c₂.IsCycle → walkEdgeFinset c₁ ≠ walkEdgeFinset c₂ →
            ({w : V | w ∈ c₁.support} ∩ {w : V | w ∈ c₂.support}).Subsingleton) := by rfl

@[simp]
theorem isCactusGraph_iff [DecidableEq E] {G : Graph V E} :
    IsCactusGraph G ↔
      G.Connected ∧
        ∀ ⦃u₁ u₂ : V⦄ (c₁ : G.Walk u₁ u₁) (c₂ : G.Walk u₂ u₂),
          c₁.IsCycle → c₂.IsCycle → walkEdgeFinset c₁ ≠ walkEdgeFinset c₂ →
            ({w : V | w ∈ c₁.support} ∩ {w : V | w ∈ c₂.support}).Subsingleton := by rfl

/-- A *$\Theta$-shaped subgraph* of $\Gamma$ consists of two distinct vertices
$v_1, v_2 \in V(\Gamma)$ and three simple paths $\gamma_1, \gamma_2, \gamma_3$ connecting $v_1$
with $v_2$ such that any two of these paths have no common vertices except $v_1$ and $v_2$ and no
common edges (Section 3, p. 8). -/
structure ThetaSubgraph (G : Graph V E) where
  /-- First pole $v_1 \in V(\Gamma)$. -/
  v₁ : V
  /-- Second pole $v_2 \in V(\Gamma)$. -/
  v₂ : V
  /-- First pole is a vertex of $\Gamma$. -/
  v₁_mem : v₁ ∈ G.vertexSet
  /-- Second pole is a vertex of $\Gamma$. -/
  v₂_mem : v₂ ∈ G.vertexSet
  /-- The two poles are distinct. -/
  ne_poles : v₁ ≠ v₂
  /-- First simple path connecting $v_1$ and $v_2$. -/
  γ₁ : G.Walk v₁ v₂
  /-- Second simple path connecting $v_1$ and $v_2$. -/
  γ₂ : G.Walk v₁ v₂
  /-- Third simple path connecting $v_1$ and $v_2$. -/
  γ₃ : G.Walk v₁ v₂
  /-- $\gamma_1$ is a simple path. -/
  isPath₁ : γ₁.IsPath
  /-- $\gamma_2$ is a simple path. -/
  isPath₂ : γ₂.IsPath
  /-- $\gamma_3$ is a simple path. -/
  isPath₃ : γ₃.IsPath
  /-- $\gamma_1$ and $\gamma_2$ share no vertices other than $v_1$ and $v_2$. -/
  internallyDisjoint₁₂ : γ₁.InternallyDisjoint γ₂
  /-- $\gamma_2$ and $\gamma_3$ share no vertices other than $v_1$ and $v_2$. -/
  internallyDisjoint₂₃ : γ₂.InternallyDisjoint γ₃
  /-- $\gamma_1$ and $\gamma_3$ share no vertices other than $v_1$ and $v_2$. -/
  internallyDisjoint₁₃ : γ₁.InternallyDisjoint γ₃
  /-- $\gamma_1$ and $\gamma_2$ are edge-disjoint. -/
  disjoint_edges₁₂ : γ₁.edges.Disjoint γ₂.edges
  /-- $\gamma_2$ and $\gamma_3$ are edge-disjoint. -/
  disjoint_edges₂₃ : γ₂.edges.Disjoint γ₃.edges
  /-- $\gamma_1$ and $\gamma_3$ are edge-disjoint. -/
  disjoint_edges₁₃ : γ₁.edges.Disjoint γ₃.edges

/-- A graph $\Gamma$ has *uniformly bounded degrees* if there exists $D \in \mathbb{N}$ such that
the extended degree `G.eDegree v` of every vertex $v \in V(\Gamma)$ is at most $D$. Using
`G.eDegree` in `ℕ∞` avoids the junk value `G.degree v = 0` for infinite-degree vertices. -/
def HasUniformlyBoundedDegree (G : Graph V E) : Prop :=
  ∃ D : ℕ, ∀ v ∈ G.vertexSet, G.eDegree v ≤ (D : ℕ∞)

theorem hasUniformlyBoundedDegree_def (G : Graph V E) :
    HasUniformlyBoundedDegree G = (∃ D : ℕ, ∀ v ∈ G.vertexSet, G.eDegree v ≤ (D : ℕ∞)) := by rfl

@[simp]
theorem hasUniformlyBoundedDegree_iff {G : Graph V E} :
    HasUniformlyBoundedDegree G ↔ ∃ D : ℕ, ∀ v ∈ G.vertexSet, G.eDegree v ≤ (D : ℕ∞) := by rfl

end GraphDefs

end Papers.arxiv_2511_15855
