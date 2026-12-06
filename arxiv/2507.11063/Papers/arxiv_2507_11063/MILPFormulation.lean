module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gwen Maudet, Grégoire Danoy, "A Distance
   Metric for Mixed Integer Programming Instances", arXiv:2507.11063 (v1),
   https://arxiv.org/abs/2507.11063v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card

/-!
# MILP Formulation and Discrete Feature Classifications

This module formalizes the mixed-integer linear programming (MILP) instance representation and the
three-way feature classification scheme for decision variables, constraint weights, and right-hand
sides introduced in Section 3.1 and Section 3.2 of Gwen Maudet and Grégoire Danoy, *A Distance
Metric for Mixed Integer Programming Instances* (`arXiv:2507.11063v1`).

## Main declarations

- `Papers.arxiv_2507_11063.VarClass`, `Papers.arxiv_2507_11063.WeightClass`,
  `Papers.arxiv_2507_11063.RhsClass`, `Papers.arxiv_2507_11063.WeightVarPair`: discrete feature
  classes $\mathcal{C}(v) = \{B, I, C\}$,
  $\mathcal{C}(w) = \{-1, 1, \mathbb{R} \setminus \{-1, 1\}\}$,
  $\mathcal{C}(b) = \{0, 1, \mathbb{R} \setminus \{0, 1\}\}$, and their product
  $\mathcal{C}(w) \times \mathcal{C}(v)$.
- `Papers.arxiv_2507_11063.classifyWeight`, `Papers.arxiv_2507_11063.classifyRhs`: feature
  classification maps isolating the singleton values $\{-1, 1\}$ for weights and $\{0, 1\}$ for
  right-hand sides.
- `Papers.arxiv_2507_11063.classIndicator`: the discrete disagreement indicator
  $\mathbbm{1}(x_1 \neq x_2)$ and its metric properties.
- `Papers.arxiv_2507_11063.MILPConstraint`, `Papers.arxiv_2507_11063.MILPObjective`,
  `Papers.arxiv_2507_11063.MILPInstance`, `Papers.arxiv_2507_11063.MILPInstance.feasibleSet`:
  formal MILP formulation matching Eq. (1) and its feasible set in `Fin n → ℝ`.

## Source correspondence

- `main.tex` (`arXiv:2507.11063v1`):
  - Section 3.1 (Eq. (1), lines 194–212): `MILPConstraint`, `MILPObjective`,
    `MILPInstance`, `MILPInstance.feasibleSet`.
  - Section 3.2 (lines 215–238): `VarClass`, `WeightClass`, `RhsClass`, `WeightVarPair`,
    `classifyWeight`, `classifyRhs`, `classIndicator`.

## Formalization Notes

- **Explicit non-emptiness preconditions**: `MILPConstraint.support_nonempty`
  ($n_i = |\mathbb{N}_i| > 0$), `MILPObjective.support_nonempty` ($n_0 = |\mathbb{N}_0| > 0$), and
  `MILPInstance.numConstraints_pos` ($m > 0$) make explicit the positivity conditions left implicit
  in `main.tex` (Eq. (1) and Eq. (2)), which are mathematically required so the normalized empirical
  proportions $p_c(\hat{w}, \hat{v}, i) = n(\hat{w}, \hat{v}, i) / n_i$ and
  $p_{\mathbf{P}}(\mathbf{P}, c_i) = m_i / m$ have nonzero denominators and form probability
  distributions summing to $1$.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2507_11063

/-! ### 1. Discrete MILP Feature Classes -/

/-- Discrete classification $\mathcal{C}(v) = \{B, I, C\}$ of MILP decision variables into binary
(`v^j ∈ {0, 1}`), general integer (`v^j ∈ ℤ`), and continuous (`v^j ∈ ℝ`). -/
inductive VarClass : Type
  | binary
  | integer
  | continuous
  deriving DecidableEq, Repr

/-- `Fintype` instance for `VarClass` enumerating `{binary, integer, continuous}`. -/
instance VarClass.instFintype : Fintype VarClass where
  elems := {.binary, .integer, .continuous}
  complete x := by cases x <;> simp

/-- The variable class alphabet $\mathcal{C}(v)$ has cardinality `3`. -/
@[simp]
theorem card_varClass : Fintype.card VarClass = 3 := rfl

/-- Discrete classification $\mathcal{C}(w) = \{-1, 1, \mathbb{R} \setminus \{-1, 1\}\}$ of
non-zero MILP constraint and objective weights. -/
inductive WeightClass : Type
  | negOne
  | posOne
  | other
  deriving DecidableEq, Repr

/-- `Fintype` instance for `WeightClass` enumerating `{negOne, posOne, other}`. -/
instance WeightClass.instFintype : Fintype WeightClass where
  elems := {.negOne, .posOne, .other}
  complete x := by cases x <;> simp

/-- The weight class alphabet $\mathcal{C}(w)$ has cardinality `3`. -/
@[simp]
theorem card_weightClass : Fintype.card WeightClass = 3 := rfl

/-- Discrete classification $\mathcal{C}(b) = \{0, 1, \mathbb{R} \setminus \{0, 1\}\}$ of MILP
constraint right-hand sides. -/
inductive RhsClass : Type
  | zero
  | one
  | other
  deriving DecidableEq, Repr

/-- `Fintype` instance for `RhsClass` enumerating `{zero, one, other}`. -/
instance RhsClass.instFintype : Fintype RhsClass where
  elems := {.zero, .one, .other}
  complete x := by cases x <;> simp

/-- The right-hand side class alphabet $\mathcal{C}(b)$ has cardinality `3`. -/
@[simp]
theorem card_rhsClass : Fintype.card RhsClass = 3 := rfl

/-- Product alphabet $\mathcal{C}(w) \times \mathcal{C}(v)$ of classified weight-variable pairs. -/
abbrev WeightVarPair : Type := WeightClass × VarClass

/-- The weight-variable pair alphabet $\mathcal{C}(w) \times \mathcal{C}(v)$ has cardinality `9`. -/
@[simp]
theorem card_weightVarPair : Fintype.card WeightVarPair = 9 := rfl

/-! ### 2. Feature Classification Maps and Disagreement Indicator -/

/-- Classification map $t : \mathbb{R} \to \mathcal{C}(w)$ isolating `-1` and `1` as singleton
classes and grouping all remaining real weights into `WeightClass.other`. -/
noncomputable def classifyWeight (w : ℝ) : WeightClass := by
  classical
  exact if w = -1 then .negOne else if w = 1 then .posOne else .other

/-- `classifyWeight (-1) = WeightClass.negOne`. -/
@[simp]
theorem classifyWeight_neg_one : classifyWeight (-1) = .negOne := by
  classical simp [classifyWeight]

/-- `classifyWeight 1 = WeightClass.posOne`. -/
@[simp]
theorem classifyWeight_one : classifyWeight 1 = .posOne := by
  classical
  rw [classifyWeight]
  have h : (1 : ℝ) ≠ -1 := by norm_num
  simp [h]

/-- A weight is classified as `WeightClass.negOne` if and only if it equals `-1`. -/
@[simp, grind =]
theorem classifyWeight_eq_negOne_iff (w : ℝ) : classifyWeight w = .negOne ↔ w = -1 := by
  classical
  unfold classifyWeight
  split_ifs with h1 h2 <;> simp [h1]

/-- A weight is classified as `WeightClass.posOne` if and only if it equals `1`. -/
@[simp, grind =]
theorem classifyWeight_eq_posOne_iff (w : ℝ) : classifyWeight w = .posOne ↔ w = 1 := by
  classical
  unfold classifyWeight
  split_ifs with h1 h2
  · simp [h1]; norm_num
  · simp [h2]
  · simp [h2]

/-- A weight is classified as `WeightClass.other` if and only if it equals neither `-1` nor `1`. -/
@[grind =]
theorem classifyWeight_eq_other_iff (w : ℝ) :
    classifyWeight w = .other ↔ w ≠ -1 ∧ w ≠ 1 := by
  classical
  unfold classifyWeight
  split_ifs with h1 h2
  · simp [h1]
  · simp [h2]
  · simp [h1, h2]

/-- Classification map $t : \mathbb{R} \to \mathcal{C}(b)$ isolating `0` and `1` as singleton
classes and grouping all remaining real right-hand sides into `RhsClass.other`. -/
noncomputable def classifyRhs (b : ℝ) : RhsClass := by
  classical
  exact if b = 0 then .zero else if b = 1 then .one else .other

/-- `classifyRhs 0 = RhsClass.zero`. -/
@[simp]
theorem classifyRhs_zero : classifyRhs 0 = .zero := by
  classical simp [classifyRhs]

/-- `classifyRhs 1 = RhsClass.one`. -/
@[simp]
theorem classifyRhs_one : classifyRhs 1 = .one := by
  classical
  rw [classifyRhs]
  have h : (1 : ℝ) ≠ 0 := one_ne_zero
  simp [h]

/-- A right-hand side is classified as `RhsClass.zero` if and only if it equals `0`. -/
@[simp, grind =]
theorem classifyRhs_eq_zero_iff (b : ℝ) : classifyRhs b = .zero ↔ b = 0 := by
  classical
  unfold classifyRhs
  split_ifs with h1 h2 <;> simp [h1]

/-- A right-hand side is classified as `RhsClass.one` if and only if it equals `1`. -/
@[simp, grind =]
theorem classifyRhs_eq_one_iff (b : ℝ) : classifyRhs b = .one ↔ b = 1 := by
  classical
  unfold classifyRhs
  split_ifs with h1 h2
  · simp [h1]
  · simp [h2]
  · simp [h2]

/-- A right-hand side is classified as `RhsClass.other` if and only if it equals neither `0` nor
`1`. -/
@[grind =]
theorem classifyRhs_eq_other_iff (b : ℝ) : classifyRhs b = .other ↔ b ≠ 0 ∧ b ≠ 1 := by
  classical
  unfold classifyRhs
  split_ifs with h1 h2
  · simp [h1]
  · simp [h2]
  · simp [h1, h2]

/-- Real-valued disagreement indicator $\mathbbm{1}(x_1 \neq x_2) \in \{0, 1\}$. -/
def classIndicator {α : Type*} [DecidableEq α] (x₁ x₂ : α) : ℝ :=
  if x₁ ≠ x₂ then 1 else 0

/-- Definitional equation for `classIndicator`. -/
theorem classIndicator_def {α : Type*} [DecidableEq α] (x₁ x₂ : α) :
    classIndicator x₁ x₂ = if x₁ ≠ x₂ then 1 else 0 := by
  unfold classIndicator; rfl

/-- `classIndicator x x = 0`. -/
@[simp]
theorem classIndicator_self {α : Type*} [DecidableEq α] (x : α) :
    classIndicator x x = 0 := by
  simp [classIndicator]

/-- `classIndicator` is symmetric. -/
theorem classIndicator_comm {α : Type*} [DecidableEq α] (x₁ x₂ : α) :
    classIndicator x₁ x₂ = classIndicator x₂ x₁ := by
  simp only [classIndicator, ne_comm]

/-- `classIndicator` is nonnegative. -/
theorem classIndicator_nonneg {α : Type*} [DecidableEq α] (x₁ x₂ : α) :
    0 ≤ classIndicator x₁ x₂ := by
  unfold classIndicator
  split_ifs <;> norm_num

/-- `classIndicator` is at most `1`. -/
theorem classIndicator_le_one {α : Type*} [DecidableEq α] (x₁ x₂ : α) :
    classIndicator x₁ x₂ ≤ 1 := by
  unfold classIndicator
  split_ifs <;> norm_num

/-- `classIndicator x₁ x₂ = 0` if and only if `x₁ = x₂`. -/
@[simp, grind =]
theorem classIndicator_eq_zero_iff {α : Type*} [DecidableEq α] (x₁ x₂ : α) :
    classIndicator x₁ x₂ = 0 ↔ x₁ = x₂ := by
  unfold classIndicator
  split_ifs with h
  · simp [h]
  · exact ⟨fun _ ↦ not_not.mp h, fun _ ↦ rfl⟩

/-- `classIndicator` satisfies the triangle inequality. -/
theorem classIndicator_triangle {α : Type*} [DecidableEq α] (x₁ x₂ x₃ : α) :
    classIndicator x₁ x₃ ≤ classIndicator x₁ x₂ + classIndicator x₂ x₃ := by
  unfold classIndicator
  by_cases h12 : x₁ = x₂
  · subst h12; simp
  · by_cases h23 : x₂ = x₃
    · subst h23; simp [h12]
    · by_cases h13 : x₁ = x₃
      · subst h13; simp [h12, h23]
      · simp [h12, h23, h13]

/-! ### 3. MILP Formulation (Eq. (1)) -/

/-- A single linear inequality constraint $c_i : \sum_{j \in \mathbb{N}_i} w_i^j v^j \leq b_i$ of
a MILP instance over `n` decision variables, with nonempty support $\mathbb{N}_i$ of non-zero
weights. -/
@[ext]
structure MILPConstraint (n : ℕ) where
  /-- Indices $\mathbb{N}_i \subseteq \{0, \dots, n - 1\}$ of variables with non-zero weights. -/
  support : Finset (Fin n)
  /-- Every constraint involves at least one variable (`n_i = |ℕ_i| > 0`). -/
  support_nonempty : support.Nonempty
  /-- Coefficient vector $w_i^j$ for $j \in \{0, \dots, n - 1\}$. -/
  weight : Fin n → ℝ
  /-- All weights in the support $\mathbb{N}_i$ are non-zero ($w_i^j \in \mathbb{R}^*$). -/
  weight_ne_zero : ∀ j ∈ support, weight j ≠ 0
  /-- Right-hand side scalar $b_i \in \mathbb{R}$. -/
  rhs : ℝ

/-- A linear objective function $c_0 : \sum_{j \in \mathbb{N}_0} w_0^j v^j$ to minimize, with
nonempty support $\mathbb{N}_0$ of non-zero weights. -/
@[ext]
structure MILPObjective (n : ℕ) where
  /-- Indices $\mathbb{N}_0 \subseteq \{0, \dots, n - 1\}$ of variables with non-zero objective
  weights. -/
  support : Finset (Fin n)
  /-- The objective function involves at least one variable (`n_0 = |ℕ_0| > 0`). -/
  support_nonempty : support.Nonempty
  /-- Objective weight vector $w_0^j$. -/
  weight : Fin n → ℝ
  /-- All objective weights in $\mathbb{N}_0$ are non-zero. -/
  weight_ne_zero : ∀ j ∈ support, weight j ≠ 0

/-- A mixed-integer linear programming (MILP) instance $\mathbf{P}$ in the standard inequality
form Eq. (1) with `numVars` decision variables and `numConstraints` constraints. -/
@[ext]
structure MILPInstance where
  /-- Number $n$ of decision variables. -/
  numVars : ℕ
  /-- Variable domain class ($B$, $I$, or $C$) for each variable $v^j$. -/
  varClass : Fin numVars → VarClass
  /-- Linear objective function $c_0$ to minimize. -/
  objective : MILPObjective numVars
  /-- Number $m$ of constraints. -/
  numConstraints : ℕ
  /-- Every instance has at least one constraint ($m > 0$). -/
  numConstraints_pos : 0 < numConstraints
  /-- Indexed family $(c_i)_{1 \leq i \leq m}$ of linear inequality constraints. -/
  constraints : Fin numConstraints → MILPConstraint numVars

namespace MILPInstance

/-- Left-hand side evaluation $\sum_{j \in \mathbb{N}_i} w_i^j x_j$ of constraint `c_i` at
`x : Fin P.numVars → ℝ`. -/
def evalConstraint (P : MILPInstance) (i : Fin P.numConstraints) (x : Fin P.numVars → ℝ) : ℝ :=
  ∑ j ∈ (P.constraints i).support, (P.constraints i).weight j * x j

/-- Definitional equation for `MILPInstance.evalConstraint`. -/
theorem evalConstraint_def (P : MILPInstance) (i : Fin P.numConstraints) (x : Fin P.numVars → ℝ) :
    P.evalConstraint i x = ∑ j ∈ (P.constraints i).support, (P.constraints i).weight j * x j := by
  unfold evalConstraint
  exact (rfl : (∑ j ∈ (P.constraints i).support, (P.constraints i).weight j * x j) = _)

/-- Objective value $\sum_{j \in \mathbb{N}_0} w_0^j x_j$ at `x : Fin P.numVars → ℝ`. -/
def evalObjective (P : MILPInstance) (x : Fin P.numVars → ℝ) : ℝ :=
  ∑ j ∈ P.objective.support, P.objective.weight j * x j

/-- Definitional equation for `MILPInstance.evalObjective`. -/
theorem evalObjective_def (P : MILPInstance) (x : Fin P.numVars → ℝ) :
    P.evalObjective x = ∑ j ∈ P.objective.support, P.objective.weight j * x j := by
  unfold evalObjective
  exact (rfl : (∑ j ∈ P.objective.support, P.objective.weight j * x j) = _)

/-- Set of variable indices constrained to take integer values (both `binary` and `integer`). -/
def integerVarSet (P : MILPInstance) : Set (Fin P.numVars) :=
  {j | P.varClass j = .binary ∨ P.varClass j = .integer}

/-- Membership characterization for `MILPInstance.integerVarSet`. -/
@[simp]
theorem mem_integerVarSet_iff (P : MILPInstance) (j : Fin P.numVars) :
    j ∈ P.integerVarSet ↔ P.varClass j = .binary ∨ P.varClass j = .integer := by
  unfold integerVarSet
  exact (Iff.rfl : (j ∈ {k | P.varClass k = .binary ∨ P.varClass k = .integer}) ↔ _)

/-- Set of variable indices constrained to be binary (`x j ∈ {0, 1}`). -/
def binaryVarSet (P : MILPInstance) : Set (Fin P.numVars) :=
  {j | P.varClass j = .binary}

/-- Membership characterization for `MILPInstance.binaryVarSet`. -/
@[simp]
theorem mem_binaryVarSet_iff (P : MILPInstance) (j : Fin P.numVars) :
    j ∈ P.binaryVarSet ↔ P.varClass j = .binary := by
  unfold binaryVarSet
  exact (Iff.rfl : (j ∈ {k | P.varClass k = .binary}) ↔ _)

/-- The mixed-integer feasible set of `P` in `Fin P.numVars → ℝ`, combining integrality on
`P.integerVarSet` (via `mixedIntPoints`), `{0, 1}` bounds on `P.binaryVarSet`, and all linear
inequality constraints $\sum_{j \in \mathbb{N}_i} w_i^j x_j \leq b_i$. -/
def feasibleSet (P : MILPInstance) : Set (Fin P.numVars → ℝ) :=
  mixedIntPoints P.integerVarSet ∩
    {x | (∀ j ∈ P.binaryVarSet, x j = 0 ∨ x j = 1) ∧
      ∀ i : Fin P.numConstraints, P.evalConstraint i x ≤ (P.constraints i).rhs}

/-- Membership characterization for `MILPInstance.feasibleSet`. -/
theorem mem_feasibleSet_iff (P : MILPInstance) (x : Fin P.numVars → ℝ) :
    x ∈ P.feasibleSet ↔
      x ∈ mixedIntPoints P.integerVarSet ∧
      (∀ j ∈ P.binaryVarSet, x j = 0 ∨ x j = 1) ∧
      ∀ i : Fin P.numConstraints, P.evalConstraint i x ≤ (P.constraints i).rhs := by
  unfold feasibleSet
  exact (Iff.rfl : (x ∈ mixedIntPoints P.integerVarSet ∩
    {x | (∀ j ∈ P.binaryVarSet, x j = 0 ∨ x j = 1) ∧
      ∀ i : Fin P.numConstraints, P.evalConstraint i x ≤ (P.constraints i).rhs}) ↔ _)

end MILPInstance

end Papers.arxiv_2507_11063
