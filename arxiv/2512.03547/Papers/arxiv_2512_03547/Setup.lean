module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Clarke, Bartolomeo Stellato,
   "Learning-Based Hierarchical Approach for Fast Mixed-Integer Optimization", arXiv:2512.03547,
   https://arxiv.org/abs/2512.03547. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Unbundled.Basic

/-!
# Hierarchical Mixed-Integer Optimization: Production Example and Problem Setup

Formalizes Section 1.2 (motivational multi-factory production problem) and Section 2 (parametric
two-level hierarchical optimization framework, decomposable lower problems, recursive feasibility,
upper/lower policies, and suboptimality loss) from Clarke and Stellato (arXiv:2512.03547).

## Main declarations

- `FactoryProblem`, `ProductionProblem`, `ProductionProblem.toDecomposableProgram`,
  `ProductionProblem.toHierarchicalProgram`: per-factory MIP (`\eqref{eq:fac1}`), coupled company
  MIP (`\eqref{eq: bigproduct}`), upper approximation (`\eqref{eq:smallproduct}`), and embeddings.
- `HierarchicalProgram`, `DecomposableProgram`, `DecomposableProgram.toHierarchicalProgram`:
  parametric two-level optimization problems (`\eqref{eq:master}`, `\eqref{eq:decomp}`).
- `HierarchicalProgram.RecursiveFeasible`: recursive feasibility (`Assumption 2.1`).
- `HierarchicalProgram.masterValue`, `HierarchicalProgram.trueCost`, `upperMinimizers`,
  `HierarchicalProgram.lowerMinimizers`: optimal values (`\eqref{eq:master}`, `\eqref{eq:truecost}`)
  and policy/lower-level minimizers (`\eqref{eq:costform1}`, `\eqref{eq:lowerprob}`).
- `suboptimalityLoss`, `expectedSuboptimalityLoss`, `expectedSuboptimalityLoss_nonneg`:
  suboptimality loss and expected risk (`\eqref{eq:subloss}`).
- `HierarchicalProgram.masterValue_eq_sInf_trueCost`,
  `HierarchicalProgram.isMinOn_trueCost_of_masterOptimal`,
  `DecomposableProgram.toHierarchicalProgram_trueCost_eq`,
  `hierarchical_suboptimality_bound`: core reduction, separability, and suboptimality bounds.

## Source correspondence

Read against `main_arxiv.tex` (`arXiv:2512.03547`):
- Section 1.2 (`\label{sec:product}`, lines 352–411): `\eqref{eq:fac1}`, `\eqref{eq: bigproduct}`,
  `\eqref{eq:smallproduct}`.
- Section 2 (`\label{sec:setup}`, lines 412–552): `\eqref{eq:master}`, `\eqref{eq:decomp}`,
  `Assumption 2.1`, `\eqref{eq:truecost}`, `\eqref{eq:costform1}`,
  `\eqref{eq:lowerprob}`, `\eqref{eq:subloss}`.

## Formalization Notes

None for Sections 1.2 and 2.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2512_03547

open MeasureTheory Set

/-! ### Section 1.2: Motivational Production Problem -/

section ProductionExample

/-- Per-factory integer program parameters for `\eqref{eq:fac1}`: production costs `c`,
shortfall penalty `p`, constraint matrix `A`, production demand coefficient vector `a`, and
resource-to-capacity map `h : (s → ℝ) → (m → ℝ)` (matching `h(rᵢ)` for `rᵢ ∈ ℝ^s`). -/
structure FactoryProblem (m nᵢ s : Type*) [Fintype nᵢ] [Fintype s] where
  /-- Production cost vector `cᵢ`. -/
  c : nᵢ → ℝ
  /-- Shortfall penalty `pᵢ`. -/
  p : ℝ
  /-- Factory constraint matrix `Aᵢ`. -/
  A : Matrix m nᵢ ℝ
  /-- Output demand coefficient vector `aᵢ`. -/
  a : m → ℝ
  /-- Resource-to-capacity map `h(rᵢ)`. -/
  h : (s → ℝ) → (m → ℝ)

/-- Feasible set for the per-factory MIP `\eqref{eq:fac1}` given resource allocation `rᵢ`:
`{(ηᵢ, dᵢ) | Aᵢ *ᵥ ηᵢ + dᵢ • aᵢ ≤ h rᵢ, 0 ≤ dᵢ, dᵢ ∈ ℤ, ηᵢ ∈ ℤ^{nᵢ}}`. -/
def FactoryProblem.feasibleSet {m nᵢ s : Type*} [Fintype nᵢ] [Fintype s]
    (F : FactoryProblem m nᵢ s) (rᵢ : s → ℝ) : Set ((nᵢ → ℝ) × ℝ) :=
  {q | Matrix.mulVec F.A q.1 + q.2 • F.a ≤ F.h rᵢ ∧ 0 ≤ q.2 ∧ (∃ z : ℤ, (z : ℝ) = q.2) ∧
    q.1 ∈ intPoints nᵢ}

/-- Unfolding lemma for `FactoryProblem.feasibleSet`. -/
lemma FactoryProblem.feasibleSet_def {m nᵢ s : Type*} [Fintype nᵢ] [Fintype s]
    (F : FactoryProblem m nᵢ s) (rᵢ : s → ℝ) :
    F.feasibleSet rᵢ =
      {q | Matrix.mulVec F.A q.1 + q.2 • F.a ≤ F.h rᵢ ∧ 0 ≤ q.2 ∧ (∃ z : ℤ, (z : ℝ) = q.2) ∧
        q.1 ∈ intPoints nᵢ} :=
  rfl

/-- Membership characterization for `FactoryProblem.feasibleSet`. -/
@[simp, grind =]
lemma FactoryProblem.mem_feasibleSet_iff {m nᵢ s : Type*} [Fintype nᵢ] [Fintype s]
    (F : FactoryProblem m nᵢ s) {rᵢ : s → ℝ} {ηᵢ : nᵢ → ℝ} {dᵢ : ℝ} :
    (ηᵢ, dᵢ) ∈ F.feasibleSet rᵢ ↔
      Matrix.mulVec F.A ηᵢ + dᵢ • F.a ≤ F.h rᵢ ∧ 0 ≤ dᵢ ∧ (∃ z : ℤ, (z : ℝ) = dᵢ) ∧
        ηᵢ ∈ intPoints nᵢ :=
  Iff.rfl

/-- Objective function of the per-factory MIP `\eqref{eq:fac1}` given order target `dBar`:
`cᵢ ⬝ᵥ ηᵢ + pᵢ * max (dBar - dᵢ) 0`. -/
def FactoryProblem.objective {m nᵢ s : Type*} [Fintype nᵢ] [Fintype s]
    (F : FactoryProblem m nᵢ s) (dBar : ℝ) (ηᵢ : nᵢ → ℝ) (dᵢ : ℝ) : ℝ :=
  F.c ⬝ᵥ ηᵢ + F.p * max (dBar - dᵢ) 0

/-- Unfolding lemma for `FactoryProblem.objective`. -/
lemma FactoryProblem.objective_def {m nᵢ s : Type*} [Fintype nᵢ] [Fintype s]
    (F : FactoryProblem m nᵢ s) (dBar : ℝ) (ηᵢ : nᵢ → ℝ) (dᵢ : ℝ) :
    F.objective dBar ηᵢ dᵢ = F.c ⬝ᵥ ηᵢ + F.p * max (dBar - dᵢ) 0 :=
  rfl

/-- Zero production `(0, 0)` is feasible for factory `F` whenever `0 ≤ F.h rᵢ`. -/
lemma FactoryProblem.zero_mem_feasibleSet {m nᵢ s : Type*} [Fintype nᵢ] [Fintype s]
    (F : FactoryProblem m nᵢ s) {rᵢ : s → ℝ} (hnonneg : 0 ≤ F.h rᵢ) :
    ((0 : nᵢ → ℝ), (0 : ℝ)) ∈ F.feasibleSet rᵢ := by
  rw [F.mem_feasibleSet_iff]
  refine ⟨?_, le_rfl, ⟨0, Int.cast_zero⟩, zero_mem_intPoints⟩
  simpa only [Matrix.mulVec_zero, zero_smul, add_zero] using hnonneg

/-- Coupled company-wide multi-factory production MIP `\eqref{eq: bigproduct}` over factories
`f`, resource constraints `A r ≤ b`, and per-factory subproblems. -/
structure ProductionProblem (f q m s : Type*) (nᵢ : f → Type*)
    [Fintype f] [Fintype s] [∀ i, Fintype (nᵢ i)] where
  /-- Per-factory problem specification. -/
  factory : ∀ i : f, FactoryProblem m (nᵢ i) s
  /-- Per-unit delivery cost `eᵢ` from factory `i`. -/
  e : f → ℝ
  /-- Penalty coefficient `g` for unmet company demand. -/
  g : ℝ
  /-- Resource purchase cost vector `h`. -/
  hCost : s → ℝ
  /-- Polyhedral resource constraint matrix `A`. -/
  A : Matrix q (f × s) ℝ
  /-- Polyhedral resource right-hand side `b`. -/
  b : q → ℝ

/-- Feasible set for the full production MIP `\eqref{eq: bigproduct}` over `(r, η, d)`. -/
def ProductionProblem.feasibleSet {f q m s : Type*} {nᵢ : f → Type*}
    [Fintype f] [Fintype s] [∀ i, Fintype (nᵢ i)]
    (P : ProductionProblem f q m s nᵢ) :
    Set ((f × s → ℝ) × (∀ i, nᵢ i → ℝ) × (f → ℝ)) :=
  {w | w.1 ∈ P.A.halfspacePolyhedron P.b ∩ intPoints (f × s) ∧
    ∀ i : f, (w.2.1 i, w.2.2 i) ∈ (P.factory i).feasibleSet (fun j ↦ w.1 (i, j))}

/-- Unfolding lemma for `ProductionProblem.feasibleSet`. -/
lemma ProductionProblem.feasibleSet_def {f q m s : Type*} {nᵢ : f → Type*}
    [Fintype f] [Fintype s] [∀ i, Fintype (nᵢ i)]
    (P : ProductionProblem f q m s nᵢ) :
    P.feasibleSet =
      {w | w.1 ∈ P.A.halfspacePolyhedron P.b ∩ intPoints (f × s) ∧
        ∀ i : f, (w.2.1 i, w.2.2 i) ∈ (P.factory i).feasibleSet (fun j ↦ w.1 (i, j))} :=
  rfl

/-- Objective function for the full production MIP `\eqref{eq: bigproduct}` with demand `p`. -/
def ProductionProblem.objective {f q m s : Type*} {nᵢ : f → Type*}
    [Fintype f] [Fintype s] [∀ i, Fintype (nᵢ i)]
    (P : ProductionProblem f q m s nᵢ) (p : ℝ)
    (r : f × s → ℝ) (η : ∀ i, nᵢ i → ℝ) (d : f → ℝ) : ℝ :=
  P.g * max (p - ∑ i : f, d i) 0 +
    ∑ i : f, ((P.factory i).c ⬝ᵥ η i + P.e i * d i + P.hCost ⬝ᵥ fun j ↦ r (i, j))

/-- Unfolding lemma for `ProductionProblem.objective`. -/
lemma ProductionProblem.objective_def {f q m s : Type*} {nᵢ : f → Type*}
    [Fintype f] [Fintype s] [∀ i, Fintype (nᵢ i)]
    (P : ProductionProblem f q m s nᵢ) (p : ℝ)
    (r : f × s → ℝ) (η : ∀ i, nᵢ i → ℝ) (d : f → ℝ) :
    P.objective p r η d =
      P.g * max (p - ∑ i : f, d i) 0 +
        ∑ i : f, ((P.factory i).c ⬝ᵥ η i + P.e i * d i + P.hCost ⬝ᵥ fun j ↦ r (i, j)) :=
  rfl

/-- Upper-level feasible set for `\eqref{eq:smallproduct}` over `(dBar, r)`. -/
def ProductionProblem.upperFeasibleSet {f q m s : Type*} {nᵢ : f → Type*}
    [Fintype f] [Fintype s] [∀ i, Fintype (nᵢ i)]
    (P : ProductionProblem f q m s nᵢ) :
    Set ((f → ℝ) × (f × s → ℝ)) :=
  {u | u.1 ∈ intPoints f ∧ u.2 ∈ P.A.halfspacePolyhedron P.b ∩ intPoints (f × s)}

/-- Membership characterization for `ProductionProblem.upperFeasibleSet`. -/
@[simp, grind =]
lemma ProductionProblem.mem_upperFeasibleSet_iff {f q m s : Type*} {nᵢ : f → Type*}
    [Fintype f] [Fintype s] [∀ i, Fintype (nᵢ i)]
    (P : ProductionProblem f q m s nᵢ) {dBar : f → ℝ} {r : f × s → ℝ} :
    (dBar, r) ∈ P.upperFeasibleSet ↔
      dBar ∈ intPoints f ∧ r ∈ P.A.halfspacePolyhedron P.b ∩ intPoints (f × s) :=
  Iff.rfl

/-- Objective function for the upper-level approximation `\eqref{eq:smallproduct}`. -/
def ProductionProblem.upperObjective {f q m s : Type*} {nᵢ : f → Type*}
    [Fintype f] [Fintype s] [∀ i, Fintype (nᵢ i)]
    (_ : ProductionProblem f q m s nᵢ)
    (gHat : ℝ) (eHat : f → ℝ) (hHat : f → s → ℝ) (p : ℝ)
    (dBar : f → ℝ) (r : f × s → ℝ) : ℝ :=
  gHat * max (p - ∑ i : f, dBar i) 0 +
    ∑ i : f, (eHat i * dBar i + hHat i ⬝ᵥ fun j ↦ r (i, j))

/-- Every upper-level solution `(dBar, r)` to `\eqref{eq:smallproduct}` lifts to a feasible solution
of the full production MIP `\eqref{eq: bigproduct}` whenever each factory has a non-negative
capacity vector `0 ≤ (P.factory i).h (fun j ↦ r (i, j))`. -/
theorem ProductionProblem.upperFeasible_lifts_to_full {f q m s : Type*} {nᵢ : f → Type*}
    [Fintype f] [Fintype s] [∀ i, Fintype (nᵢ i)]
    (P : ProductionProblem f q m s nᵢ) {dBar : f → ℝ} {r : f × s → ℝ}
    (hu : (dBar, r) ∈ P.upperFeasibleSet)
    (hcap : ∀ i : f, 0 ≤ (P.factory i).h fun j ↦ r (i, j)) :
    (r, (fun _ _ ↦ (0 : ℝ)), (fun _ ↦ (0 : ℝ))) ∈ P.feasibleSet :=
  ⟨hu.2, fun i ↦ (P.factory i).zero_mem_feasibleSet (hcap i)⟩

end ProductionExample

/-! ### Section 2: General Parametric Two-Level Optimization Framework -/

section HierarchicalFramework

/-- Parametric two-level hierarchical optimization problem `\eqref{eq:master}` with parameter
support `paramSpace ⊆ Θ`, upper decision set `X θ ⊆ ℝ^{n₁}`, lower decision set
`Y x θ ⊆ ℝ^{n₂}`, and linear cost vectors `c θ` and `d θ`. -/
structure HierarchicalProgram (Θ n₁ n₂ : Type*) [Fintype n₁] [Fintype n₂] where
  /-- Support set `Θ` of admissible parameters `θ`. -/
  paramSpace : Set Θ
  /-- Upper-level feasible decision set `X(θ)`. -/
  X : Θ → Set (n₁ → ℝ)
  /-- Lower-level feasible decision set `Y(x, θ)`. -/
  Y : (n₁ → ℝ) → Θ → Set (n₂ → ℝ)
  /-- Upper-level linear objective vector `c(θ)`. -/
  c : Θ → (n₁ → ℝ)
  /-- Lower-level linear objective vector `d(θ)`. -/
  d : Θ → (n₂ → ℝ)

/-- Joint feasible set `{(x, y) | x ∈ X(θ) ∧ y ∈ Y(x, θ)}` of `\eqref{eq:master}`. -/
def HierarchicalProgram.masterFeasible {Θ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (P : HierarchicalProgram Θ n₁ n₂) (θ : Θ) : Set ((n₁ → ℝ) × (n₂ → ℝ)) :=
  {p | p.1 ∈ P.X θ ∧ p.2 ∈ P.Y p.1 θ}

/-- Membership characterization for `HierarchicalProgram.masterFeasible`. -/
@[simp, grind =]
lemma HierarchicalProgram.mem_masterFeasible_iff {Θ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (P : HierarchicalProgram Θ n₁ n₂) {θ : Θ} {x : n₁ → ℝ} {y : n₂ → ℝ} :
    (x, y) ∈ P.masterFeasible θ ↔ x ∈ P.X θ ∧ y ∈ P.Y x θ :=
  Iff.rfl

/-- Joint linear objective `c(θ) ⬝ᵥ x + d(θ) ⬝ᵥ y` of `\eqref{eq:master}`. -/
def HierarchicalProgram.masterCost {Θ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (P : HierarchicalProgram Θ n₁ n₂) (θ : Θ) (x : n₁ → ℝ) (y : n₂ → ℝ) : ℝ :=
  P.c θ ⬝ᵥ x + P.d θ ⬝ᵥ y

/-- Unfolding lemma for `HierarchicalProgram.masterCost`. -/
lemma HierarchicalProgram.masterCost_def {Θ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (P : HierarchicalProgram Θ n₁ n₂) (θ : Θ) (x : n₁ → ℝ) (y : n₂ → ℝ) :
    P.masterCost θ x y = P.c θ ⬝ᵥ x + P.d θ ⬝ᵥ y :=
  rfl

/-- Optimal value `z(θ)` of the master problem `\eqref{eq:master}`. -/
def HierarchicalProgram.masterValue {Θ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (P : HierarchicalProgram Θ n₁ n₂) (θ : Θ) : ℝ :=
  sInf ((fun p : (n₁ → ℝ) × (n₂ → ℝ) ↦ P.masterCost θ p.1 p.2) '' P.masterFeasible θ)

/-- Unfolding lemma for `HierarchicalProgram.masterValue`. -/
lemma HierarchicalProgram.masterValue_def {Θ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (P : HierarchicalProgram Θ n₁ n₂) (θ : Θ) :
    P.masterValue θ =
      sInf ((fun p : (n₁ → ℝ) × (n₂ → ℝ) ↦ P.masterCost θ p.1 p.2) '' P.masterFeasible θ) :=
  rfl

/-- Recursive feasibility (`Assumption 2.1`): `Y(x, θ)` is nonempty for every `θ ∈ Θ` and
`x ∈ X(θ)`. -/
def HierarchicalProgram.RecursiveFeasible {Θ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (P : HierarchicalProgram Θ n₁ n₂) : Prop :=
  ∀ θ ∈ P.paramSpace, ∀ x ∈ P.X θ, (P.Y x θ).Nonempty

/-- Logical characterization of `HierarchicalProgram.RecursiveFeasible`. -/
@[simp, grind =]
lemma HierarchicalProgram.recursiveFeasible_iff {Θ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (P : HierarchicalProgram Θ n₁ n₂) :
    P.RecursiveFeasible ↔ ∀ θ ∈ P.paramSpace, ∀ x ∈ P.X θ, (P.Y x θ).Nonempty :=
  Iff.rfl

/-- True upper-level cost function `f_θ(x) = c(θ) ⬝ᵥ x + inf_{y ∈ Y(x, θ)} d(θ) ⬝ᵥ y`
from `\eqref{eq:truecost}`. -/
def HierarchicalProgram.trueCost {Θ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (P : HierarchicalProgram Θ n₁ n₂) (θ : Θ) (x : n₁ → ℝ) : ℝ :=
  P.c θ ⬝ᵥ x + sInf ((fun y ↦ P.d θ ⬝ᵥ y) '' P.Y x θ)

/-- Unfolding lemma for `HierarchicalProgram.trueCost`. -/
lemma HierarchicalProgram.trueCost_def {Θ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (P : HierarchicalProgram Θ n₁ n₂) (θ : Θ) (x : n₁ → ℝ) :
    P.trueCost θ x = P.c θ ⬝ᵥ x + sInf ((fun y ↦ P.d θ ⬝ᵥ y) '' P.Y x θ) :=
  rfl

/-- Set of optimal upper-level decisions `X^\star(cHat)` minimizing `x ↦ cHat ⬝ᵥ x` over `X`
from `\eqref{eq:costform1}`. -/
def upperMinimizers {n : Type*} [Fintype n] (X : Set (n → ℝ)) (cHat : n → ℝ) : Set (n → ℝ) :=
  {x ∈ X | IsMinOn (fun z ↦ cHat ⬝ᵥ z) X x}

/-- Unfolding lemma for `upperMinimizers`. -/
lemma upperMinimizers_def {n : Type*} [Fintype n] (X : Set (n → ℝ)) (cHat : n → ℝ) :
    upperMinimizers X cHat = {x ∈ X | IsMinOn (fun z ↦ cHat ⬝ᵥ z) X x} :=
  rfl

/-- Membership characterization for `upperMinimizers`. -/
@[simp, grind =]
lemma mem_upperMinimizers_iff {n : Type*} [Fintype n] {X : Set (n → ℝ)} {cHat x : n → ℝ} :
    x ∈ upperMinimizers X cHat ↔ x ∈ X ∧ IsMinOn (fun z ↦ cHat ⬝ᵥ z) X x :=
  Iff.rfl

/-- Set of optimal lower-level decisions for `\eqref{eq:lowerprob}` given `x` and `θ`. -/
def HierarchicalProgram.lowerMinimizers {Θ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (P : HierarchicalProgram Θ n₁ n₂) (θ : Θ) (x : n₁ → ℝ) : Set (n₂ → ℝ) :=
  {y ∈ P.Y x θ | IsMinOn (fun w ↦ P.d θ ⬝ᵥ w) (P.Y x θ) y}

/-- Membership characterization for `HierarchicalProgram.lowerMinimizers`. -/
@[simp, grind =]
lemma HierarchicalProgram.mem_lowerMinimizers_iff {Θ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (P : HierarchicalProgram Θ n₁ n₂) {θ : Θ} {x : n₁ → ℝ} {y : n₂ → ℝ} :
    y ∈ P.lowerMinimizers θ x ↔ y ∈ P.Y x θ ∧ IsMinOn (fun w ↦ P.d θ ⬝ᵥ w) (P.Y x θ) y :=
  Iff.rfl

/-- Suboptimality loss `\ell_{SUB}(cHat) = sup_{x ∈ X^\star(cHat)} f(x) - f(xStar)` from
`\eqref{eq:subloss}`. -/
def suboptimalityLoss {n : Type*} [Fintype n]
    (X : Set (n → ℝ)) (f : (n → ℝ) → ℝ) (xStar cHat : n → ℝ) : ℝ :=
  sSup (f '' upperMinimizers X cHat) - f xStar

/-- Unfolding lemma for `suboptimalityLoss`. -/
lemma suboptimalityLoss_def {n : Type*} [Fintype n]
    (X : Set (n → ℝ)) (f : (n → ℝ) → ℝ) (xStar cHat : n → ℝ) :
    suboptimalityLoss X f xStar cHat = sSup (f '' upperMinimizers X cHat) - f xStar :=
  rfl

/-- Expected suboptimality risk `\mathcal{L}_{SUB}` from `\eqref{eq:subloss}` with respect to
a random parameter `θRV : Ω → Θ` on `(Ω, μ)`. -/
def expectedSuboptimalityLoss {Ω Θ n₁ n₂ : Type*} [MeasurableSpace Ω]
    [Fintype n₁] [Fintype n₂]
    (P : HierarchicalProgram Θ n₁ n₂) (μ : Measure Ω) (θRV : Ω → Θ)
    (xStar : Θ → n₁ → ℝ) (cHat : Θ → n₁ → ℝ) : ℝ :=
  ∫ ω, suboptimalityLoss (P.X (θRV ω)) (P.trueCost (θRV ω)) (xStar (θRV ω)) (cHat (θRV ω)) ∂μ

/-- Unfolding lemma for `expectedSuboptimalityLoss`. -/
lemma expectedSuboptimalityLoss_def {Ω Θ n₁ n₂ : Type*} [MeasurableSpace Ω]
    [Fintype n₁] [Fintype n₂]
    (P : HierarchicalProgram Θ n₁ n₂) (μ : Measure Ω) (θRV : Ω → Θ)
    (xStar : Θ → n₁ → ℝ) (cHat : Θ → n₁ → ℝ) :
    expectedSuboptimalityLoss P μ θRV xStar cHat =
      ∫ ω, suboptimalityLoss (P.X (θRV ω)) (P.trueCost (θRV ω)) (xStar (θRV ω)) (cHat (θRV ω))
        ∂μ :=
  rfl

/-! ### Master / True-Cost / Suboptimality Equivalence Theorems -/

/-- For any feasible lower variable `y ∈ Y(x, θ)`, the true cost `f_θ(x)` bounds `masterCost`
from below, provided the lower objective is bounded below on `Y(x, θ)`. -/
theorem HierarchicalProgram.trueCost_le_masterCost {Θ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (P : HierarchicalProgram Θ n₁ n₂) {θ : Θ} {x : n₁ → ℝ} {y : n₂ → ℝ}
    (hy : y ∈ P.Y x θ) (hbdd : BddBelow ((fun w ↦ P.d θ ⬝ᵥ w) '' P.Y x θ)) :
    P.trueCost θ x ≤ P.masterCost θ x y := by
  rw [trueCost_def, masterCost_def]
  exact add_le_add_right (csInf_le hbdd (mem_image_of_mem _ hy)) _

/-- Under recursive feasibility and boundedness of `masterCost`, any fixed `x ∈ X(θ)` admits a
bounded-below lower problem. -/
lemma HierarchicalProgram.bddBelow_lower_of_bddBelow_master {Θ n₁ n₂ : Type*}
    [Fintype n₁] [Fintype n₂] (P : HierarchicalProgram Θ n₁ n₂) {θ : Θ} {x : n₁ → ℝ}
    (hx : x ∈ P.X θ)
    (hbdd : BddBelow
      ((fun p : (n₁ → ℝ) × (n₂ → ℝ) ↦ P.masterCost θ p.1 p.2) '' P.masterFeasible θ)) :
    BddBelow ((fun y ↦ P.d θ ⬝ᵥ y) '' P.Y x θ) := by
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨M - P.c θ ⬝ᵥ x, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hmem : P.masterCost θ x y ∈
      (fun p : (n₁ → ℝ) × (n₂ → ℝ) ↦ P.masterCost θ p.1 p.2) '' P.masterFeasible θ :=
    ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  have := hM hmem
  rw [masterCost_def] at this
  linarith

/-- Under recursive feasibility (`Assumption 2.1`), `z(θ)` in `\eqref{eq:master}` equals the
infimum of `f_θ(x)` over `x ∈ X(θ)` whenever the master feasible region is nonempty and the master
cost is bounded below. -/
theorem HierarchicalProgram.masterValue_eq_sInf_trueCost {Θ n₁ n₂ : Type*}
    [Fintype n₁] [Fintype n₂] (P : HierarchicalProgram Θ n₁ n₂)
    (hrec : P.RecursiveFeasible) {θ : Θ} (hθ : θ ∈ P.paramSpace)
    (hneX : (P.X θ).Nonempty)
    (hbdd : BddBelow
      ((fun p : (n₁ → ℝ) × (n₂ → ℝ) ↦ P.masterCost θ p.1 p.2) '' P.masterFeasible θ)) :
    P.masterValue θ = sInf (P.trueCost θ '' P.X θ) := by
  have hneMaster : (P.masterFeasible θ).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hneX
    obtain ⟨y₀, hy₀⟩ := hrec θ hθ x₀ hx₀
    exact ⟨(x₀, y₀), hx₀, hy₀⟩
  have hbddTrue : BddBelow (P.trueCost θ '' P.X θ) := by
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨M, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [trueCost_def]
    have hy : (P.Y x θ).Nonempty := hrec θ hθ x hx
    have hle : M - P.c θ ⬝ᵥ x ≤ sInf ((fun y ↦ P.d θ ⬝ᵥ y) '' P.Y x θ) := by
      refine le_csInf (hy.image _) ?_
      rintro _ ⟨y, hyx, rfl⟩
      have hMxy : M ≤ P.masterCost θ x y := hM ⟨(x, y), ⟨hx, hyx⟩, rfl⟩
      rw [masterCost_def] at hMxy
      linarith
    linarith
  refine le_antisymm ?_ ?_
  · refine le_csInf (hneX.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [trueCost_def]
    have hy : (P.Y x θ).Nonempty := hrec θ hθ x hx
    have hlow : P.masterValue θ - P.c θ ⬝ᵥ x ≤ sInf ((fun y ↦ P.d θ ⬝ᵥ y) '' P.Y x θ) := by
      refine le_csInf (hy.image _) ?_
      rintro _ ⟨y, hyx, rfl⟩
      have hle : P.masterValue θ ≤ P.masterCost θ x y := by
        rw [masterValue_def]
        exact csInf_le hbdd ⟨(x, y), ⟨hx, hyx⟩, rfl⟩
      rw [masterCost_def] at hle
      linarith
    linarith
  · refine le_csInf (hneMaster.image _) ?_
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    have hbdY := P.bddBelow_lower_of_bddBelow_master hx hbdd
    exact (csInf_le hbddTrue (mem_image_of_mem _ hx)).trans (P.trueCost_le_masterCost hy hbdY)

/-- Any optimal pair `(xStar, yStar)` for `\eqref{eq:master}` induces an optimal upper decision
`xStar` for `f_θ` on `X(θ)` and an optimal lower decision `yStar ∈ lowerMinimizers P θ xStar`,
with `f_θ(xStar) = c(θ) ⬝ᵥ xStar + d(θ) ⬝ᵥ yStar = z(θ)`. -/
theorem HierarchicalProgram.isMinOn_trueCost_of_masterOptimal {Θ n₁ n₂ : Type*}
    [Fintype n₁] [Fintype n₂] (P : HierarchicalProgram Θ n₁ n₂) {θ : Θ}
    {xStar : n₁ → ℝ} {yStar : n₂ → ℝ}
    (hopt : (xStar, yStar) ∈ P.masterFeasible θ ∧
      IsMinOn (fun p : (n₁ → ℝ) × (n₂ → ℝ) ↦ P.masterCost θ p.1 p.2)
        (P.masterFeasible θ) (xStar, yStar))
    (hrec : ∀ x ∈ P.X θ, (P.Y x θ).Nonempty) :
    xStar ∈ P.X θ ∧
      yStar ∈ P.lowerMinimizers θ xStar ∧
      IsMinOn (P.trueCost θ) (P.X θ) xStar ∧
      P.trueCost θ xStar = P.masterCost θ xStar yStar ∧
      P.masterCost θ xStar yStar = P.masterValue θ := by
  rcases hopt with ⟨hmem, hmin⟩
  obtain ⟨hxStar, hyStar⟩ := P.mem_masterFeasible_iff.mp hmem
  have hbddMaster :
      BddBelow ((fun p : (n₁ → ℝ) × (n₂ → ℝ) ↦ P.masterCost θ p.1 p.2) '' P.masterFeasible θ) := by
    refine ⟨P.masterCost θ xStar yStar, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact hmin hp
  have hyStarMin : IsMinOn (fun w ↦ P.d θ ⬝ᵥ w) (P.Y xStar θ) yStar := by
    intro y hy
    change P.d θ ⬝ᵥ yStar ≤ P.d θ ⬝ᵥ y
    have hle : P.masterCost θ xStar yStar ≤ P.masterCost θ xStar y :=
      hmin (P.mem_masterFeasible_iff.mpr ⟨hxStar, hy⟩)
    simp only [masterCost_def] at hle
    linarith
  have htrueEq : P.trueCost θ xStar = P.masterCost θ xStar yStar := by
    rw [trueCost_def, masterCost_def]
    have hinf : sInf ((fun y ↦ P.d θ ⬝ᵥ y) '' P.Y xStar θ) = P.d θ ⬝ᵥ yStar := by
      refine le_antisymm (csInf_le (P.bddBelow_lower_of_bddBelow_master hxStar hbddMaster)
        (mem_image_of_mem _ hyStar)) ?_
      refine le_csInf (Set.Nonempty.image _ ⟨yStar, hyStar⟩) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hyStarMin hy
    rw [hinf]
  have hmasterEq : P.masterCost θ xStar yStar = P.masterValue θ := by
    rw [masterValue_def]
    refine le_antisymm ?_ (csInf_le hbddMaster ⟨(xStar, yStar), hmem, rfl⟩)
    refine le_csInf (Set.Nonempty.image _ ⟨(xStar, yStar), hmem⟩) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact hmin hp
  have hxMin : IsMinOn (P.trueCost θ) (P.X θ) xStar := by
    intro x hx
    change P.trueCost θ xStar ≤ P.trueCost θ x
    rw [htrueEq, trueCost_def]
    obtain ⟨y₀, hy₀⟩ := hrec x hx
    have hleInf : P.masterCost θ xStar yStar - P.c θ ⬝ᵥ x ≤
        sInf ((fun y ↦ P.d θ ⬝ᵥ y) '' P.Y x θ) := by
      refine le_csInf (Set.Nonempty.image _ ⟨y₀, hy₀⟩) ?_
      rintro _ ⟨y, hy, rfl⟩
      dsimp only
      have hxy : P.masterCost θ xStar yStar ≤ P.masterCost θ x y :=
        hmin (P.mem_masterFeasible_iff.mpr ⟨hx, hy⟩)
      simp only [masterCost_def] at hxy ⊢
      linarith
    linarith
  exact ⟨hxStar, ⟨hyStar, hyStarMin⟩, hxMin, htrueEq, hmasterEq⟩

/-- Solving the upper policy `\eqref{eq:costform1}` and lower problem `\eqref{eq:lowerprob}`
sequentially yields a feasible point `(xHat, yHat)` of `\eqref{eq:master}` whose objective value
equals `f_θ(xHat)` and upper-bounds `z(θ)`. -/
theorem HierarchicalProgram.masterCost_lowerOptimal_eq_trueCost {Θ n₁ n₂ : Type*}
    [Fintype n₁] [Fintype n₂] (P : HierarchicalProgram Θ n₁ n₂) {θ : Θ}
    {xHat : n₁ → ℝ} {yHat : n₂ → ℝ} (hx : xHat ∈ P.X θ) (hy : yHat ∈ P.lowerMinimizers θ xHat)
    (hbdd : BddBelow
      ((fun p : (n₁ → ℝ) × (n₂ → ℝ) ↦ P.masterCost θ p.1 p.2) '' P.masterFeasible θ)) :
    (xHat, yHat) ∈ P.masterFeasible θ ∧
      P.masterCost θ xHat yHat = P.trueCost θ xHat ∧
      P.masterValue θ ≤ P.masterCost θ xHat yHat := by
  rcases hy with ⟨hyY, hyMin⟩
  have hfeas : (xHat, yHat) ∈ P.masterFeasible θ := ⟨hx, hyY⟩
  have hbdY := P.bddBelow_lower_of_bddBelow_master hx hbdd
  have hinf : sInf ((fun y ↦ P.d θ ⬝ᵥ y) '' P.Y xHat θ) = P.d θ ⬝ᵥ yHat := by
    refine le_antisymm (csInf_le hbdY (mem_image_of_mem _ hyY)) ?_
    refine le_csInf (Set.Nonempty.image _ ⟨yHat, hyY⟩) ?_
    rintro _ ⟨y, hy', rfl⟩
    exact hyMin hy'
  refine ⟨hfeas, ?_, csInf_le hbdd ⟨(xHat, yHat), hfeas, rfl⟩⟩
  rw [masterCost_def, trueCost_def, hinf]

/-- Whenever `xStar` minimizes `f` on `X`, `X^\star(cHat)` is nonempty, and `f` is bounded above
on `X^\star(cHat)`, the suboptimality loss `\ell_{SUB}(cHat)` is nonnegative. -/
theorem suboptimalityLoss_nonneg {n : Type*} [Fintype n] {X : Set (n → ℝ)} {f : (n → ℝ) → ℝ}
    {xStar cHat : n → ℝ} (hmin : IsMinOn f X xStar)
    (hne : (upperMinimizers X cHat).Nonempty)
    (hbdd : BddAbove (f '' upperMinimizers X cHat)) :
    0 ≤ suboptimalityLoss X f xStar cHat := by
  obtain ⟨x₀, hx₀⟩ := hne
  have h1 : f xStar ≤ f x₀ := hmin hx₀.1
  have h2 : f x₀ ≤ sSup (f '' upperMinimizers X cHat) := le_csSup hbdd (mem_image_of_mem _ hx₀)
  rw [suboptimalityLoss_def]
  linarith

/-- Whenever the realized suboptimality loss is integrable and optimality, nonemptiness of
`upperMinimizers`, and upper-boundedness hold `μ`-a.e., expected suboptimality loss is `≥ 0`. -/
theorem expectedSuboptimalityLoss_nonneg {Ω Θ n₁ n₂ : Type*} [MeasurableSpace Ω]
    [Fintype n₁] [Fintype n₂] (P : HierarchicalProgram Θ n₁ n₂) (μ : Measure Ω) (θRV : Ω → Θ)
    (xStar cHat : Θ → n₁ → ℝ)
    (hint : Integrable (fun ω ↦ suboptimalityLoss (P.X (θRV ω)) (P.trueCost (θRV ω))
      (xStar (θRV ω)) (cHat (θRV ω))) μ)
    (hmin : ∀ᵐ ω ∂μ, IsMinOn (P.trueCost (θRV ω)) (P.X (θRV ω)) (xStar (θRV ω)))
    (hne : ∀ᵐ ω ∂μ, (upperMinimizers (P.X (θRV ω)) (cHat (θRV ω))).Nonempty)
    (hbdd : ∀ᵐ ω ∂μ,
      BddAbove (P.trueCost (θRV ω) '' upperMinimizers (P.X (θRV ω)) (cHat (θRV ω)))) :
    0 ≤ expectedSuboptimalityLoss P μ θRV xStar cHat := by
  rw [expectedSuboptimalityLoss_def]
  have hae : (0 : Ω → ℝ) ≤ᵐ[μ] fun ω ↦ suboptimalityLoss
      (P.X (θRV ω)) (P.trueCost (θRV ω)) (xStar (θRV ω)) (cHat (θRV ω)) := by
    filter_upwards [hmin, hne, hbdd] with ω h1 h2 h3
    exact suboptimalityLoss_nonneg h1 h2 h3
  simpa using integral_mono_ae (integrable_zero Ω ℝ μ) hint hae

/-- If `xStar ∈ upperMinimizers X cHat` and `f` is constant `= f xStar` on `upperMinimizers X cHat`,
then `\ell_{SUB}(cHat) = 0`. -/
theorem suboptimalityLoss_eq_zero_of_isMinOn {n : Type*} [Fintype n]
    {X : Set (n → ℝ)} {f : (n → ℝ) → ℝ} {xStar cHat : n → ℝ}
    (hne : (upperMinimizers X cHat).Nonempty)
    (hconst : ∀ x ∈ upperMinimizers X cHat, f x = f xStar) :
    suboptimalityLoss X f xStar cHat = 0 := by
  rw [suboptimalityLoss_def]
  obtain ⟨x₀, hx₀⟩ := hne
  have himg : f '' upperMinimizers X cHat = {f xStar} := by
    ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact hconst x hx
    · intro hy
      rw [mem_singleton_iff] at hy
      exact ⟨x₀, hx₀, by rw [hy, hconst x₀ hx₀]⟩
  rw [himg, csSup_singleton, sub_self]

/-- The realized optimality gap `masterCost θ xHat yHat - f_θ(xStar)` of any hierarchical
solution `(xHat, yHat)` with `xHat ∈ X^\star(cHat)` and `yHat ∈ lowerMinimizers P θ xHat` is
bounded above by the suboptimality loss `\ell_{SUB}(cHat)`. -/
theorem hierarchical_suboptimality_bound {Θ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (P : HierarchicalProgram Θ n₁ n₂) {θ : Θ} {xStar xHat cHat : n₁ → ℝ} {yHat : n₂ → ℝ}
    (hxHat : xHat ∈ upperMinimizers (P.X θ) cHat)
    (hyHat : yHat ∈ P.lowerMinimizers θ xHat)
    (hbddMaster :
      BddBelow ((fun p : (n₁ → ℝ) × (n₂ → ℝ) ↦ P.masterCost θ p.1 p.2) '' P.masterFeasible θ))
    (hbddSub : BddAbove (P.trueCost θ '' upperMinimizers (P.X θ) cHat)) :
    P.masterCost θ xHat yHat - P.trueCost θ xStar ≤
      suboptimalityLoss (P.X θ) (P.trueCost θ) xStar cHat := by
  have hcost := (P.masterCost_lowerOptimal_eq_trueCost hxHat.1 hyHat hbddMaster).2.1
  rw [hcost, suboptimalityLoss_def]
  exact sub_le_sub_right (le_csSup hbddSub (mem_image_of_mem _ hxHat)) _

/-! ### Decomposable Lower-Level Problems -/

/-- Decomposable two-level hierarchical program `\eqref{eq:decomp}` in which the lower problem
splits into `k` independent subproblems `Yᵢ(x, θ)` with linear objectives `dᵢ(θ) ⬝ᵥ yᵢ`. -/
structure DecomposableProgram (Θ n₁ k : Type*) (m : k → Type*)
    [Fintype n₁] [Fintype k] [∀ i, Fintype (m i)] where
  /-- Support set `Θ` of admissible parameters `θ`. -/
  paramSpace : Set Θ
  /-- Upper-level feasible decision set `X(θ)`. -/
  X : Θ → Set (n₁ → ℝ)
  /-- Per-block lower-level feasible set `Yᵢ(x, θ)`. -/
  Y : (i : k) → (n₁ → ℝ) → Θ → Set (m i → ℝ)
  /-- Upper-level linear objective vector `c(θ)`. -/
  c : Θ → (n₁ → ℝ)
  /-- Per-block lower-level linear objective vector `dᵢ(θ)`. -/
  d : (i : k) → Θ → (m i → ℝ)

/-- Embed a `DecomposableProgram` into `HierarchicalProgram` with lower coordinate type
`Sigma m`. -/
def DecomposableProgram.toHierarchicalProgram {Θ n₁ k : Type*} {m : k → Type*}
    [Fintype n₁] [Fintype k] [∀ i, Fintype (m i)]
    (P : DecomposableProgram Θ n₁ k m) :
    HierarchicalProgram Θ n₁ (Sigma m) where
  paramSpace := P.paramSpace
  X := P.X
  Y x θ := {y | ∀ i : k, (fun j ↦ y ⟨i, j⟩) ∈ P.Y i x θ}
  c := P.c
  d θ p := P.d p.1 θ p.2

/-- Lower-level dot product on `Sigma m` decomposes as the sum of block dot products. -/
lemma DecomposableProgram.dotProduct_sigma_eq_sum {Θ n₁ k : Type*} {m : k → Type*}
    [Fintype n₁] [Fintype k] [∀ i, Fintype (m i)]
    (P : DecomposableProgram Θ n₁ k m) (θ : Θ) (y : Sigma m → ℝ) :
    P.toHierarchicalProgram.d θ ⬝ᵥ y = ∑ i : k, P.d i θ ⬝ᵥ fun j ↦ y ⟨i, j⟩ := by
  simp only [dotProduct, toHierarchicalProgram, Fintype.sum_sigma]

/-- A decomposable program satisfies `RecursiveFeasible` iff every block `Yᵢ(x, θ)` is nonempty
for all `θ ∈ paramSpace` and `x ∈ X(θ)`. -/
theorem DecomposableProgram.toHierarchicalProgram_recursiveFeasible_iff {Θ n₁ k : Type*}
    {m : k → Type*} [Fintype n₁] [Fintype k] [∀ i, Fintype (m i)]
    (P : DecomposableProgram Θ n₁ k m) :
    P.toHierarchicalProgram.RecursiveFeasible ↔
      ∀ θ ∈ P.paramSpace, ∀ x ∈ P.X θ, ∀ i : k, (P.Y i x θ).Nonempty := by
  refine ⟨fun h θ hθ x hx i ↦ ?_, fun h θ hθ x hx ↦ ?_⟩
  · obtain ⟨y, hy⟩ := h θ hθ x hx
    exact ⟨fun j ↦ y ⟨i, j⟩, hy i⟩
  · choose y hy using fun i ↦ h θ hθ x hx i
    exact ⟨fun p ↦ y p.1 p.2, fun i ↦ hy i⟩

/-- Under nonemptiness and lower boundedness of each block `i : k`, the true cost `trueCost` of
`P.toHierarchicalProgram` decomposes additively across the `k` blocks as in `\eqref{eq:decomp}`. -/
theorem DecomposableProgram.toHierarchicalProgram_trueCost_eq {Θ n₁ k : Type*}
    {m : k → Type*} [Fintype n₁] [Fintype k] [∀ i, Fintype (m i)]
    (P : DecomposableProgram Θ n₁ k m) {θ : Θ} {x : n₁ → ℝ}
    (hne : ∀ i : k, (P.Y i x θ).Nonempty)
    (hbdd : ∀ i : k, BddBelow ((fun yᵢ ↦ P.d i θ ⬝ᵥ yᵢ) '' P.Y i x θ)) :
    P.toHierarchicalProgram.trueCost θ x =
      P.c θ ⬝ᵥ x + ∑ i : k, sInf ((fun yᵢ ↦ P.d i θ ⬝ᵥ yᵢ) '' P.Y i x θ) := by
  rw [HierarchicalProgram.trueCost_def]
  change P.c θ ⬝ᵥ x + sInf ((fun y ↦ P.toHierarchicalProgram.d θ ⬝ᵥ y) ''
      P.toHierarchicalProgram.Y x θ) =
    P.c θ ⬝ᵥ x + ∑ i : k, sInf ((fun yᵢ ↦ P.d i θ ⬝ᵥ yᵢ) '' P.Y i x θ)
  congr 1
  choose y₀ hy₀ using hne
  let yFlat₀ : Sigma m → ℝ := fun p ↦ y₀ p.1 p.2
  have hyFlat₀ : yFlat₀ ∈ P.toHierarchicalProgram.Y x θ := fun i ↦ hy₀ i
  have himgNe : ((fun y ↦ P.toHierarchicalProgram.d θ ⬝ᵥ y) ''
      P.toHierarchicalProgram.Y x θ).Nonempty :=
    ⟨P.toHierarchicalProgram.d θ ⬝ᵥ yFlat₀, yFlat₀, hyFlat₀, rfl⟩
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    classical
    by_cases hk : (Finset.univ : Finset k).Nonempty
    · have hcardPos : (0 : ℝ) < (Fintype.card k : ℝ) := by
        exact_mod_cast Finset.Nonempty.card_pos hk
      have heps : ∀ i : k, ∃ yᵢ ∈ P.Y i x θ,
          P.d i θ ⬝ᵥ yᵢ < sInf ((fun w ↦ P.d i θ ⬝ᵥ w) '' P.Y i x θ) + ε / Fintype.card k := by
        intro i
        have hlt : sInf ((fun w ↦ P.d i θ ⬝ᵥ w) '' P.Y i x θ) <
            sInf ((fun w ↦ P.d i θ ⬝ᵥ w) '' P.Y i x θ) + ε / Fintype.card k := by
          linarith [div_pos hε hcardPos]
        obtain ⟨_, ⟨yᵢ, hyᵢ, rfl⟩, hle⟩ :=
          exists_lt_of_csInf_lt (Set.Nonempty.image _ ⟨y₀ i, hy₀ i⟩) hlt
        exact ⟨yᵢ, hyᵢ, hle⟩
      choose yEps hyEps hltEps using heps
      let yFlatEps : Sigma m → ℝ := fun p ↦ yEps p.1 p.2
      have hfeasEps : yFlatEps ∈ P.toHierarchicalProgram.Y x θ := fun i ↦ hyEps i
      have hsumBdd : BddBelow ((fun y ↦ P.toHierarchicalProgram.d θ ⬝ᵥ y) ''
          P.toHierarchicalProgram.Y x θ) := by
        refine ⟨∑ i : k, sInf ((fun w ↦ P.d i θ ⬝ᵥ w) '' P.Y i x θ), ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        dsimp only
        rw [P.dotProduct_sigma_eq_sum]
        exact Finset.sum_le_sum fun i _ ↦ csInf_le (hbdd i) ⟨_, hy i, rfl⟩
      have h1 : sInf ((fun y ↦ P.toHierarchicalProgram.d θ ⬝ᵥ y) ''
          P.toHierarchicalProgram.Y x θ) ≤ P.toHierarchicalProgram.d θ ⬝ᵥ yFlatEps :=
        csInf_le hsumBdd ⟨yFlatEps, hfeasEps, rfl⟩
      have h2 : P.toHierarchicalProgram.d θ ⬝ᵥ yFlatEps ≤
          ∑ i : k, (sInf ((fun w ↦ P.d i θ ⬝ᵥ w) '' P.Y i x θ) + ε / Fintype.card k) := by
        rw [P.dotProduct_sigma_eq_sum]
        exact Finset.sum_le_sum fun i _ ↦ (hltEps i).le
      have h3 : (∑ i : k, (sInf ((fun w ↦ P.d i θ ⬝ᵥ w) '' P.Y i x θ) + ε / Fintype.card k)) =
          (∑ i : k, sInf ((fun w ↦ P.d i θ ⬝ᵥ w) '' P.Y i x θ)) + ε := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_div_cancel₀ _ hcardPos.ne']
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hk
      have huniq : IsEmpty k := ⟨fun i ↦ by
        have : i ∈ (Finset.univ : Finset k) := Finset.mem_univ i
        rw [hk] at this
        exact Finset.notMem_empty i this⟩
      have heq0 : ∀ y : Sigma m → ℝ, P.toHierarchicalProgram.d θ ⬝ᵥ y = 0 := fun y ↦ by
        rw [P.dotProduct_sigma_eq_sum, Finset.sum_eq_zero]
        intro i
        exact huniq.elim i
      have himg0 : ((fun y ↦ P.toHierarchicalProgram.d θ ⬝ᵥ y) ''
          P.toHierarchicalProgram.Y x θ) = {0} := by
        ext z
        refine ⟨?_, ?_⟩
        · rintro ⟨y, _, rfl⟩; exact heq0 y
        · intro hz
          rw [mem_singleton_iff] at hz
          refine ⟨yFlat₀, hyFlat₀, ?_⟩
          dsimp only
          rw [heq0, hz]
      rw [himg0, csInf_singleton, Finset.sum_eq_zero (fun i _ ↦ huniq.elim i)]
      linarith
  · refine le_csInf himgNe ?_
    rintro _ ⟨y, hy, rfl⟩
    dsimp only
    rw [P.dotProduct_sigma_eq_sum]
    exact Finset.sum_le_sum fun i _ ↦ csInf_le (hbdd i) ⟨_, hy i, rfl⟩

/-- A combined vector `y : Sigma m → ℝ` minimizes the lower-level objective of
`P.toHierarchicalProgram` iff every block `(fun j ↦ y ⟨i, j⟩)` minimizes the `i`-th block
objective on `P.Y i x θ`. -/
theorem DecomposableProgram.mem_lowerMinimizers_iff {Θ n₁ k : Type*} {m : k → Type*}
    [Fintype n₁] [Fintype k] [∀ i, Fintype (m i)]
    (P : DecomposableProgram Θ n₁ k m) {θ : Θ} {x : n₁ → ℝ} {y : Sigma m → ℝ} :
    y ∈ P.toHierarchicalProgram.lowerMinimizers θ x ↔
      ∀ i : k, (fun j ↦ y ⟨i, j⟩) ∈
        {w ∈ P.Y i x θ | IsMinOn (fun z ↦ P.d i θ ⬝ᵥ z) (P.Y i x θ) w} := by
  classical
  refine ⟨fun ⟨hy, hyMin⟩ i ↦ ⟨hy i, fun w hw ↦ ?_⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun w hw ↦ ?_⟩⟩
  · let yAlt : Sigma m → ℝ := fun p ↦ if hpi : p.1 = i then w (hpi ▸ p.2) else y p
    have hyAlt : yAlt ∈ P.toHierarchicalProgram.Y x θ := by
      intro i'
      by_cases hi' : i' = i
      · subst hi'
        simpa [yAlt] using hw
      · simpa [yAlt, hi'] using hy i'
    have hle : P.toHierarchicalProgram.d θ ⬝ᵥ y ≤ P.toHierarchicalProgram.d θ ⬝ᵥ yAlt :=
      hyMin hyAlt
    rw [P.dotProduct_sigma_eq_sum, P.dotProduct_sigma_eq_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hle
    have her :
        (∑ i' ∈ Finset.univ.erase i, P.d i' θ ⬝ᵥ fun j ↦ yAlt ⟨i', j⟩) =
          ∑ i' ∈ Finset.univ.erase i, P.d i' θ ⬝ᵥ fun j ↦ y ⟨i', j⟩ :=
      Finset.sum_congr rfl fun i' hi' ↦ by
        simp [yAlt, Finset.ne_of_mem_erase hi']
    have hself : (fun j ↦ yAlt ⟨i, j⟩) = w := by ext j; simp [yAlt]
    rw [her, hself] at hle
    exact le_of_add_le_add_right hle
  · change P.toHierarchicalProgram.d θ ⬝ᵥ y ≤ P.toHierarchicalProgram.d θ ⬝ᵥ w
    rw [P.dotProduct_sigma_eq_sum, P.dotProduct_sigma_eq_sum]
    exact Finset.sum_le_sum fun i _ ↦ (h i).2 (hw i)

end HierarchicalFramework

/-! ### Production Problem Bridge to Decomposable and Hierarchical Programs -/

section ProductionBridge

/-- Embed a `ProductionProblem` into `DecomposableProgram` with upper variable
`u = (dBar, r) : f ⊕ (f × s) → ℝ` and lower variable `vᵢ = (ηᵢ, dᵢ) : nᵢ i ⊕ Unit → ℝ`. -/
def ProductionProblem.toDecomposableProgram {f q m s : Type*} {nᵢ : f → Type*}
    [Fintype f] [Fintype s] [∀ i, Fintype (nᵢ i)] (P : ProductionProblem f q m s nᵢ) :
    DecomposableProgram Unit (f ⊕ (f × s)) f (fun i ↦ nᵢ i ⊕ Unit) where
  paramSpace := Set.univ
  X _ := {u | ((fun i ↦ u (.inl i)), (fun r ↦ u (.inr r))) ∈ P.upperFeasibleSet}
  Y i u _ := {v | ((fun j ↦ v (.inl j)), v (.inr ())) ∈
    (P.factory i).feasibleSet (fun j ↦ u (.inr (i, j)))}
  c _ := Sum.elim (fun _ ↦ 0) (fun r ↦ P.hCost r.2)
  d i _ := Sum.elim (P.factory i).c (fun _ ↦ P.e i)

/-- Master feasibility in `P.toDecomposableProgram` matches `P.feasibleSet` plus `dBar ∈ ℤ^f`. -/
theorem ProductionProblem.mem_toDecomposableProgram_masterFeasible_iff
    {f q m s : Type*} {nᵢ : f → Type*} [Fintype f] [Fintype s] [∀ i, Fintype (nᵢ i)]
    (P : ProductionProblem f q m s nᵢ) {u : f ⊕ (f × s) → ℝ}
    {v : (Σ i : f, nᵢ i ⊕ Unit) → ℝ} :
    (u, v) ∈ P.toDecomposableProgram.toHierarchicalProgram.masterFeasible () ↔
      ((fun r ↦ u (.inr r)), (fun i j ↦ v ⟨i, .inl j⟩), (fun i ↦ v ⟨i, .inr ()⟩)) ∈
          P.feasibleSet ∧ (fun i ↦ u (.inl i)) ∈ intPoints f := by
  simp only [HierarchicalProgram.mem_masterFeasible_iff, DecomposableProgram.toHierarchicalProgram,
    toDecomposableProgram, mem_upperFeasibleSet_iff, feasibleSet_def, mem_ofPred_eq]; tauto

/-- Adding `P.g * max (p - ∑ i, dᵢ) 0` to `toDecomposableProgram` cost gives `P.objective`. -/
theorem ProductionProblem.toDecomposableProgram_masterCost_add_shortfall
    {f q m s : Type*} {nᵢ : f → Type*} [Fintype f] [Fintype s] [∀ i, Fintype (nᵢ i)]
    (P : ProductionProblem f q m s nᵢ) (p : ℝ)
    (u : f ⊕ (f × s) → ℝ) (v : (Σ i : f, nᵢ i ⊕ Unit) → ℝ) :
    P.toDecomposableProgram.toHierarchicalProgram.masterCost () u v +
        P.g * max (p - ∑ i : f, v ⟨i, .inr ()⟩) 0 =
      P.objective p (fun r ↦ u (.inr r)) (fun i j ↦ v ⟨i, .inl j⟩) (fun i ↦ v ⟨i, .inr ()⟩) := by
  rw [HierarchicalProgram.masterCost_def, DecomposableProgram.dotProduct_sigma_eq_sum,
    objective_def]
  simp only [DecomposableProgram.toHierarchicalProgram, toDecomposableProgram, dotProduct,
    Fintype.sum_sum_type, Sum.elim_inl, zero_mul, Finset.sum_const_zero, Sum.elim_inr,
    zero_add, Fintype.sum_prod_type, Fintype.sum_unique, ← Finset.sum_add_distrib]; ac_rfl

/-- `P.toDecomposableProgram.toHierarchicalProgram` is `RecursiveFeasible` when `0 ≤ h rᵢ`. -/
theorem ProductionProblem.toDecomposableProgram_recursiveFeasible_of_nonneg
    {f q m s : Type*} {nᵢ : f → Type*} [Fintype f] [Fintype s] [∀ i, Fintype (nᵢ i)]
    (P : ProductionProblem f q m s nᵢ)
    (hcap : ∀ r : f × s → ℝ, r ∈ P.A.halfspacePolyhedron P.b ∩ intPoints (f × s) →
      ∀ i : f, 0 ≤ (P.factory i).h fun j ↦ r (i, j)) :
    P.toDecomposableProgram.toHierarchicalProgram.RecursiveFeasible := by
  rw [DecomposableProgram.toHierarchicalProgram_recursiveFeasible_iff]
  exact fun _ _ u hu i ↦ ⟨0, (P.factory i).zero_mem_feasibleSet (hcap _ hu.2 i)⟩

/-- Embed a `ProductionProblem` with demand `p` into `HierarchicalProgram` with upper variable
`u = (dBar, r) : f ⊕ (f × s) → ℝ` and lower variable `v = (η, d) : (Σ i, nᵢ i) ⊕ f → ℝ`. -/
def ProductionProblem.toHierarchicalProgram {f q m s : Type*} {nᵢ : f → Type*}
    [Fintype f] [Fintype s] [∀ i, Fintype (nᵢ i)] (P : ProductionProblem f q m s nᵢ) (p : ℝ) :
    HierarchicalProgram ℝ (f ⊕ (f × s)) ((Σ i, nᵢ i) ⊕ f) where
  paramSpace := {p}
  X _ := {u | ((fun i ↦ u (.inl i)), (fun r ↦ u (.inr r))) ∈ P.upperFeasibleSet}
  Y u _ := {v | ∀ i : f, ((fun j ↦ v (.inl ⟨i, j⟩)), v (.inr i)) ∈
    (P.factory i).feasibleSet (fun j ↦ u (.inr (i, j)))}
  c _ := Sum.elim (fun _ ↦ 0) (fun r ↦ P.hCost r.2)
  d _ := Sum.elim (fun idx ↦ (P.factory idx.1).c idx.2) P.e

/-- Master feasibility in `P.toHierarchicalProgram p` matches `P.feasibleSet` plus `dBar ∈ ℤ^f`. -/
theorem ProductionProblem.mem_toHierarchicalProgram_masterFeasible_iff
    {f q m s : Type*} {nᵢ : f → Type*} [Fintype f] [Fintype s] [∀ i, Fintype (nᵢ i)]
    (P : ProductionProblem f q m s nᵢ) (p : ℝ)
    {u : f ⊕ (f × s) → ℝ} {v : (Σ i, nᵢ i) ⊕ f → ℝ} :
    (u, v) ∈ (P.toHierarchicalProgram p).masterFeasible p ↔
      ((fun r ↦ u (.inr r)), (fun i j ↦ v (.inl ⟨i, j⟩)), (fun i ↦ v (.inr i))) ∈
          P.feasibleSet ∧ (fun i ↦ u (.inl i)) ∈ intPoints f := by
  simp only [HierarchicalProgram.mem_masterFeasible_iff, toHierarchicalProgram,
    mem_upperFeasibleSet_iff, feasibleSet_def, mem_ofPred_eq]; tauto

/-- Adding `P.g * max (p - ∑ i, dᵢ) 0` to `toHierarchicalProgram` cost gives `P.objective`. -/
theorem ProductionProblem.toHierarchicalProgram_masterCost_add_shortfall
    {f q m s : Type*} {nᵢ : f → Type*} [Fintype f] [Fintype s] [∀ i, Fintype (nᵢ i)]
    (P : ProductionProblem f q m s nᵢ) (p : ℝ)
    (u : f ⊕ (f × s) → ℝ) (v : (Σ i, nᵢ i) ⊕ f → ℝ) :
    (P.toHierarchicalProgram p).masterCost p u v +
        P.g * max (p - ∑ i : f, v (.inr i)) 0 =
      P.objective p (fun r ↦ u (.inr r)) (fun i j ↦ v (.inl ⟨i, j⟩)) (fun i ↦ v (.inr i)) := by
  rw [HierarchicalProgram.masterCost_def, objective_def]
  simp only [toHierarchicalProgram, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, zero_mul,
    Finset.sum_const_zero, Sum.elim_inr, zero_add, Fintype.sum_prod_type, Fintype.sum_sigma,
    ← Finset.sum_add_distrib]; ac_rfl

/-- True upper cost of `P.toHierarchicalProgram p` equals that of `P.toDecomposableProgram`. -/
theorem ProductionProblem.toHierarchicalProgram_trueCost_eq
    {f q m s : Type*} {nᵢ : f → Type*} [Fintype f] [Fintype s] [∀ i, Fintype (nᵢ i)]
    (P : ProductionProblem f q m s nᵢ) (p : ℝ) (u : f ⊕ (f × s) → ℝ) :
    (P.toHierarchicalProgram p).trueCost p u =
      P.toDecomposableProgram.toHierarchicalProgram.trueCost () u := by
  rw [HierarchicalProgram.trueCost_def, HierarchicalProgram.trueCost_def]
  congr 2; ext z
  refine ⟨fun ⟨v, hv, hz⟩ ↦ ⟨fun ⟨i, x⟩ ↦ Sum.elim (fun j ↦ v (.inl ⟨i, j⟩))
      (fun _ ↦ v (.inr i)) x, fun i ↦ hv i, ?_⟩,
    fun ⟨w, hw, hz⟩ ↦ ⟨Sum.elim (fun idx ↦ w ⟨idx.1, .inl idx.2⟩) (fun i ↦ w ⟨i, .inr ()⟩),
      fun i ↦ hw i, ?_⟩⟩ <;>
  · rw [← hz]
    simp [DecomposableProgram.toHierarchicalProgram, toHierarchicalProgram,
      toDecomposableProgram, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma,
      ← Finset.sum_add_distrib]

/-- `P.toHierarchicalProgram p` satisfies `RecursiveFeasible` when `0 ≤ (P.factory i).h rᵢ`. -/
theorem ProductionProblem.toHierarchicalProgram_recursiveFeasible_of_nonneg
    {f q m s : Type*} {nᵢ : f → Type*} [Fintype f] [Fintype s] [∀ i, Fintype (nᵢ i)]
    (P : ProductionProblem f q m s nᵢ) (p : ℝ)
    (hcap : ∀ r : f × s → ℝ, r ∈ P.A.halfspacePolyhedron P.b ∩ intPoints (f × s) →
      ∀ i : f, 0 ≤ (P.factory i).h fun j ↦ r (i, j)) :
    (P.toHierarchicalProgram p).RecursiveFeasible := by
  intro θ hθ u hu; change θ = p at hθ; subst hθ
  exact ⟨0, fun i ↦ (P.factory i).zero_mem_feasibleSet (hcap _ hu.2 i)⟩

end ProductionBridge

/-! ### Non-degenerate Example Inhabiting `HierarchicalProgram` and `RecursiveFeasible` -/

section ConcreteExample

/-- Concrete binary hierarchical MIP instance on `ℝ² × ℝ²` verifying joint satisfiability of
`RecursiveFeasible`, exact master optimality, and zero suboptimality loss for a separating cost. -/
def binaryTwoLevelExample : HierarchicalProgram Unit (Fin 2) (Fin 2) where
  paramSpace := {()}
  X _ := {x : Fin 2 → ℝ | (x 0 = 0 ∨ x 0 = 1) ∧ (x 1 = 0 ∨ x 1 = 1) ∧ x 0 + x 1 ≤ 1}
  Y x _ := {y : Fin 2 → ℝ | 0 ≤ y 0 ∧ y 0 ≤ x 0 ∧ 0 ≤ y 1 ∧ y 1 ≤ x 1}
  c _ := ![1, 2]
  d _ := ![-3, -1]

/-- `binaryTwoLevelExample` satisfies `RecursiveFeasible` (`Assumption 2.1`), attains its master
optimum at `(![1, 0], ![1, 0])` with value `-2`, and achieves zero suboptimality loss under the
learned vector `cHat = ![-1, 0]`. -/
theorem binaryTwoLevelExample_faithful :
    binaryTwoLevelExample.RecursiveFeasible ∧
      binaryTwoLevelExample.masterValue () = -2 ∧
      binaryTwoLevelExample.trueCost () ![1, 0] = -2 ∧
      suboptimalityLoss (binaryTwoLevelExample.X ()) (binaryTwoLevelExample.trueCost ())
        ![1, 0] ![-1, 0] = 0 := by
  have hrec : binaryTwoLevelExample.RecursiveFeasible := by
    intro _ _ x hx; refine ⟨0, ?_⟩
    simp only [binaryTwoLevelExample, Set.mem_ofPred_eq, Pi.zero_apply, le_refl, true_and] at hx ⊢
    rcases hx with ⟨h0 | h0, h1 | h1, _⟩ <;> refine ⟨?_, ?_⟩ <;> linarith
  have hx10 : ![1, 0] ∈ binaryTwoLevelExample.X () := by simp [binaryTwoLevelExample]
  have hy10 : ![1, 0] ∈ binaryTwoLevelExample.Y ![1, 0] () := by simp [binaryTwoLevelExample]
  have hopt : (![1, 0], ![1, 0]) ∈ binaryTwoLevelExample.masterFeasible () ∧
      IsMinOn (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        binaryTwoLevelExample.masterCost () p.1 p.2)
        (binaryTwoLevelExample.masterFeasible ()) (![1, 0], ![1, 0]) := by
    refine ⟨⟨hx10, hy10⟩, fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ?_⟩
    change binaryTwoLevelExample.masterCost () ![1, 0] ![1, 0] ≤
      binaryTwoLevelExample.masterCost () x y
    simp only [HierarchicalProgram.masterCost_def, binaryTwoLevelExample, dotProduct,
      Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Set.mem_ofPred_eq] at hx hy ⊢
    rcases hx with ⟨hx0 | hx0, hx1 | hx1, hsum⟩ <;> linarith
  have hres := binaryTwoLevelExample.isMinOn_trueCost_of_masterOptimal hopt
    (hrec () (mem_singleton ()))
  have hcostVal : binaryTwoLevelExample.masterCost () ![1, 0] ![1, 0] = -2 := by
    simp [HierarchicalProgram.masterCost_def, binaryTwoLevelExample, dotProduct, Fin.sum_univ_two]
    norm_num
  have hsub : suboptimalityLoss (binaryTwoLevelExample.X ()) (binaryTwoLevelExample.trueCost ())
      ![1, 0] ![-1, 0] = 0 := by
    refine suboptimalityLoss_eq_zero_of_isMinOn ⟨![1, 0], hx10, fun x hx ↦ ?_⟩ fun x ⟨hx, hmin⟩ ↦ ?_
    · change ![-1, 0] ⬝ᵥ ![1, 0] ≤ ![-1, 0] ⬝ᵥ x
      simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, binaryTwoLevelExample,
        Set.mem_ofPred_eq] at hx ⊢
      rcases hx.1 with h | h <;> linarith
    · have hx0 : ![-1, 0] ⬝ᵥ x ≤ ![-1, 0] ⬝ᵥ ![1, 0] := hmin hx10
      simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, binaryTwoLevelExample,
        Set.mem_ofPred_eq] at hx0 hx
      have hx_eq_0 : x 0 = 1 := by rcases hx.1 with h | h <;> linarith
      have hx_eq_1 : x 1 = 0 := by rcases hx.2.1 with h | h <;> linarith
      have hxeq : x = ![1, 0] := by ext i; fin_cases i <;> assumption
      rw [hxeq]
  exact ⟨hrec, by rw [← hres.2.2.2.2, hcostVal], by rw [hres.2.2.2.1, hcostVal], hsub⟩

/-- Concrete 2-factory production MIP instance `\eqref{eq: bigproduct}` with resource budget
`r₀ + r₁ ≤ 3` and nonnegativity `r₀ ≥ 0`, `r₁ ≥ 0`. -/
def productionExample : ProductionProblem (Fin 2) (Fin 3) (Fin 1) (Fin 1) (fun _ ↦ Fin 1) where
  factory _ :=
    { c := ![2], p := 5, A := Matrix.of ![![1]], a := ![1], h := fun rᵢ ↦ ![2 * rᵢ 0] }
  e := ![3, 4]
  g := 10
  hCost := ![1]
  A := Matrix.of fun row col ↦
    (![![1, 1], ![-1, 0], ![0, -1]] : Matrix (Fin 3) (Fin 2) ℝ) row col.1
  b := ![3, 0, 0]

/-- `productionExample` satisfies `RecursiveFeasible` for all demands `p : ℝ`, and at `p = 4`
admits a nontrivial integer master-feasible plan with master cost `15` and full objective `25`. -/
theorem productionExample_faithful :
    (∀ p : ℝ, (productionExample.toHierarchicalProgram p).RecursiveFeasible) ∧
      productionExample.toDecomposableProgram.toHierarchicalProgram.RecursiveFeasible ∧
      let u₀ : Fin 2 ⊕ (Fin 2 × Fin 1) → ℝ := Sum.elim ![2, 1] (fun q ↦ ![2, 1] q.1)
      let v₀ : (Σ _ : Fin 2, Fin 1) ⊕ Fin 2 → ℝ := Sum.elim (fun idx ↦ ![1, 0] idx.1) ![2, 1]
      (u₀, v₀) ∈ (productionExample.toHierarchicalProgram 4).masterFeasible 4 ∧
        ((fun r ↦ u₀ (.inr r)), (fun i j ↦ v₀ (.inl ⟨i, j⟩)), (fun i ↦ v₀ (.inr i))) ∈
          productionExample.feasibleSet ∧
        (productionExample.toHierarchicalProgram 4).masterCost 4 u₀ v₀ = 15 ∧
        productionExample.objective 4
          (fun r ↦ u₀ (.inr r)) (fun i j ↦ v₀ (.inl ⟨i, j⟩)) (fun i ↦ v₀ (.inr i)) = 25 := by
  have hcap : ∀ r : Fin 2 × Fin 1 → ℝ,
      r ∈ productionExample.A.halfspacePolyhedron productionExample.b ∩
        intPoints (Fin 2 × Fin 1) →
      ∀ i : Fin 2, 0 ≤ (productionExample.factory i).h fun j ↦ r (i, j) := by
    rintro r ⟨hr, _⟩ i k
    have h := hr i.succ
    fin_cases k; fin_cases i <;>
      · simp [productionExample, Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at h ⊢; linarith
  refine ⟨fun p ↦ productionExample.toHierarchicalProgram_recursiveFeasible_of_nonneg p hcap,
    productionExample.toDecomposableProgram_recursiveFeasible_of_nonneg hcap, ?_⟩
  dsimp only
  set u₀ : Fin 2 ⊕ (Fin 2 × Fin 1) → ℝ := Sum.elim ![2, 1] (fun q ↦ ![2, 1] q.1)
  set v₀ : (Σ _ : Fin 2, Fin 1) ⊕ Fin 2 → ℝ := Sum.elim (fun idx ↦ ![1, 0] idx.1) ![2, 1]
  have hfeas : (u₀, v₀) ∈ (productionExample.toHierarchicalProgram 4).masterFeasible 4 := by
    refine ⟨⟨⟨![2, 1], by ext i; fin_cases i <;> simp [u₀]⟩, fun row ↦ ?_,
        ⟨fun q ↦ ![2, 1] q.1, by ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [u₀]⟩⟩,
      fun i ↦ ?_⟩
    · fin_cases row <;>
        simp [productionExample, u₀, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]; norm_num
    · fin_cases i
      · refine ⟨fun k ↦ ?_, by simp [v₀], ⟨2, by simp [v₀]⟩,
          ⟨![1], by ext j; fin_cases j; simp [v₀]⟩⟩
        fin_cases k; simp [productionExample, u₀, v₀, dotProduct]; norm_num
      · refine ⟨fun k ↦ ?_, by simp [v₀], ⟨1, by simp [v₀]⟩,
          ⟨![0], by ext j; fin_cases j; simp [v₀]⟩⟩
        fin_cases k; simp [productionExample, u₀, v₀, dotProduct]
  have hmc : (productionExample.toHierarchicalProgram 4).masterCost 4 u₀ v₀ = 15 := by
    simp [HierarchicalProgram.masterCost_def, ProductionProblem.toHierarchicalProgram,
      productionExample, u₀, v₀, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_sigma]; norm_num
  refine ⟨hfeas, ((productionExample.mem_toHierarchicalProgram_masterFeasible_iff 4).mp hfeas).1,
    hmc, ?_⟩
  rw [← productionExample.toHierarchicalProgram_masterCost_add_shortfall 4 u₀ v₀, hmc]
  simp [productionExample, v₀]; norm_num

end ConcreteExample

end Papers.arxiv_2512_03547
