module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirco A. Mannucci, Corey Thuro,
   "Resource-Bounded Type Theory: Compositional Cost Analysis via Graded Modalities",
   arXiv:2512.06952 (v1), https://arxiv.org/abs/2512.06952. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Lattice
public import Mathlib.Order.Nat

/-!
# Abstract Resource Lattices and Cost Parameters

Formalization of abstract resource lattices, per-operation cost parameters, and their concrete
instantiations from Mannucci and Thuro, *Resource-Bounded Type Theory: Compositional Cost Analysis
via Graded Modalities* (`arXiv:2512.06952v1`).

## Main declarations

- `Papers.arxiv_2512_06952.ResourceLattice`: typeclass bundling a join-semilattice with bottom
  (`SemilatticeSup`, `OrderBot`) and a monotone commutative additive monoid (`AddCommMonoid`,
  `IsOrderedAddMonoid`) satisfying `⊥ = 0`.
- `Papers.arxiv_2512_06952.bot_eq_zero'`, `Papers.arxiv_2512_06952.add_bot`,
  `Papers.arxiv_2512_06952.bot_add'`, `Papers.arxiv_2512_06952.zero_le_of_resourceLattice`,
  `Papers.arxiv_2512_06952.le_add_right_of_resourceLattice`,
  `Papers.arxiv_2512_06952.le_add_left_of_resourceLattice`,
  `Papers.arxiv_2512_06952.add_le_add_of_resourceLattice`,
  `Papers.arxiv_2512_06952.sup_le_add_of_resourceLattice`,
  `Papers.arxiv_2512_06952.add_eq_bot_iff`: core algebraic and order lemmas for
  `ResourceLattice`.
- `Papers.arxiv_2512_06952.CostParams`: per-operation cost parameters
  `(δ_app, δ_if, δ_unbox, δ_π)`, together with `CostParams.zero` and `CostParams.unit`.
- `Papers.arxiv_2512_06952.instResourceLatticeNat`,
  `Papers.arxiv_2512_06952.instResourceLatticeProd`,
  `Papers.arxiv_2512_06952.MultiDimResource`: concrete resource lattice instances for `ℕ`
  (single-dimension time / blockchain gas), products `L₁ × L₂`, and `ℕ × ℕ × ℕ`
  (time, memory, depth), along with illustrative parameter sets `timeCostParams`,
  `gasCostParams`, and `multiDimCostParams`.

## Source correspondence

Formalizes `main.tex` (`arXiv:2512.06952v1`):
- Section 3.1 (`\label{def:resource-lattice}` and Examples 1–3): `ResourceLattice`,
  `instResourceLatticeNat`, `instResourceLatticeProd`, `MultiDimResource`, and the explicit
  componentwise formulas on `ℕ × ℕ × ℕ`.
- Section 4.8: `timeCostParams`, `gasCostParams`,
  `multiDimCostParams`, and concrete checks on `ℕ` and `ℕ × ℕ × ℕ`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_06952

universe u v

/-- An abstract resource lattice `(L, ≤, +, ⊔, ⊥)` for compositional cost analysis, where `+`
models sequential composition, `⊔` models worst-case branching (join), and `⊥ = 0` is both the
least element and the additive identity. -/
class ResourceLattice (L : Type u) extends
    SemilatticeSup L, OrderBot L, AddCommMonoid L, IsOrderedAddMonoid L where
  /-- The least resource `⊥` coincides with the additive identity `0`. -/
  bot_eq_zero : (⊥ : L) = 0

section ResourceLatticeAPI

/-- Explicit-type form of the identity `⊥ = 0` in a resource lattice `L`. -/
theorem bot_eq_zero' (L : Type u) [ResourceLattice L] : (⊥ : L) = 0 :=
  ResourceLattice.bot_eq_zero

variable {L : Type u} [ResourceLattice L]

/-- Sequential composition on the right with the bottom resource `⊥` leaves `a` unchanged. -/
@[simp]
theorem add_bot (a : L) : a + (⊥ : L) = a := by
  rw [ResourceLattice.bot_eq_zero, add_zero]

/-- Sequential composition on the left with the bottom resource `⊥` leaves `a` unchanged. -/
@[simp]
theorem bot_add' (a : L) : (⊥ : L) + a = a := by
  rw [ResourceLattice.bot_eq_zero, zero_add]

/-- Every resource element is bounded below by `0`. -/
theorem zero_le_of_resourceLattice (a : L) : (0 : L) ≤ a := by
  rw [← ResourceLattice.bot_eq_zero]
  exact bot_le

/-- Sequential composition is non-decreasing on the right: `a ≤ a + b`. -/
theorem le_add_right_of_resourceLattice (a b : L) : a ≤ a + b := by
  simpa using add_le_add_right (zero_le_of_resourceLattice b) a

/-- Sequential composition is non-decreasing on the left: `b ≤ a + b`. -/
theorem le_add_left_of_resourceLattice (a b : L) : b ≤ a + b := by
  simpa using add_le_add_left (zero_le_of_resourceLattice a) b

/-- Sequential composition is monotone in both arguments. -/
theorem add_le_add_of_resourceLattice {a₁ a₂ b₁ b₂ : L} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    a₁ + b₁ ≤ a₂ + b₂ :=
  add_le_add ha hb

/-- Worst-case branching (`⊔`) is bounded above by sequential composition (`+`). -/
theorem sup_le_add_of_resourceLattice (a b : L) : a ⊔ b ≤ a + b :=
  sup_le (le_add_right_of_resourceLattice a b) (le_add_left_of_resourceLattice a b)

/-- A sequential sum equals `⊥` if and only if both summands equal `⊥`. -/
@[simp]
theorem add_eq_bot_iff (a b : L) : a + b = (⊥ : L) ↔ a = ⊥ ∧ b = ⊥ := by
  constructor
  · intro h
    refine ⟨le_bot_iff.mp ?_, le_bot_iff.mp ?_⟩
    · exact (le_add_right_of_resourceLattice a b).trans_eq h
    · exact (le_add_left_of_resourceLattice a b).trans_eq h
  · rintro ⟨rfl, rfl⟩
    exact add_bot ⊥

end ResourceLatticeAPI

/-- Per-operation cost constants `(δ_{\mathrm{app}}, δ_{\mathrm{if}}, δ_{\mathrm{unbox}}, δ_\pi)`
drawn from a resource type `L` to parameterize typing and operational cost accounting. -/
@[ext]
structure CostParams (L : Type u) where
  /-- Cost `δ_{\mathrm{app}}` charged for function application. -/
  appCost : L
  /-- Cost `δ_{\mathrm{if}}` charged for conditional branching. -/
  ifCost : L
  /-- Cost `δ_{\mathrm{unbox}}` charged for unboxing a graded modality term. -/
  unboxCost : L
  /-- Cost `δ_\pi` charged for product projection. -/
  projCost : L

namespace CostParams

/-- Zero-cost parameters `(⊥, ⊥, ⊥, ⊥)` for an abstract resource lattice `L`. -/
def zero {L : Type u} [ResourceLattice L] : CostParams L :=
  ⟨⊥, ⊥, ⊥, ⊥⟩

/-- The application cost of `CostParams.zero` is `⊥`. -/
@[simp]
theorem zero_appCost {L : Type u} [ResourceLattice L] :
    (zero : CostParams L).appCost = ⊥ :=
  rfl

/-- The conditional cost of `CostParams.zero` is `⊥`. -/
@[simp]
theorem zero_ifCost {L : Type u} [ResourceLattice L] :
    (zero : CostParams L).ifCost = ⊥ :=
  rfl

/-- The unboxing cost of `CostParams.zero` is `⊥`. -/
@[simp]
theorem zero_unboxCost {L : Type u} [ResourceLattice L] :
    (zero : CostParams L).unboxCost = ⊥ :=
  rfl

/-- The projection cost of `CostParams.zero` is `⊥`. -/
@[simp]
theorem zero_projCost {L : Type u} [ResourceLattice L] :
    (zero : CostParams L).projCost = ⊥ :=
  rfl

/-- Unit-cost parameters `(1, 1, 1, 1)` over any type `L` equipped with `1`. -/
def unit {L : Type u} [One L] : CostParams L :=
  ⟨1, 1, 1, 1⟩

/-- The application cost of `CostParams.unit` is `1`. -/
@[simp]
theorem unit_appCost {L : Type u} [One L] : (unit : CostParams L).appCost = 1 :=
  rfl

/-- The conditional cost of `CostParams.unit` is `1`. -/
@[simp]
theorem unit_ifCost {L : Type u} [One L] : (unit : CostParams L).ifCost = 1 :=
  rfl

/-- The unboxing cost of `CostParams.unit` is `1`. -/
@[simp]
theorem unit_unboxCost {L : Type u} [One L] : (unit : CostParams L).unboxCost = 1 :=
  rfl

/-- The projection cost of `CostParams.unit` is `1`. -/
@[simp]
theorem unit_projCost {L : Type u} [One L] : (unit : CostParams L).projCost = 1 :=
  rfl

end CostParams

section ConcreteInstances

/-- The natural numbers `ℕ` form a resource lattice under `≤`, `+`, `max`, and `0`, modeling
single-dimension time or blockchain gas budgets. -/
instance instResourceLatticeNat : ResourceLattice ℕ where
  bot_eq_zero := by rfl

/-- Product of two resource lattices `(L₁ × L₂)` with componentwise order, addition, join,
and bottom element. -/
instance instResourceLatticeProd {L₁ : Type u} {L₂ : Type v}
    [ResourceLattice L₁] [ResourceLattice L₂] : ResourceLattice (L₁ × L₂) where
  bot_eq_zero := by
    ext <;> exact ResourceLattice.bot_eq_zero

/-- Three-dimensional resource lattice `ℕ × ℕ × ℕ` tracking `(time, memory, depth)`. -/
abbrev MultiDimResource : Type := ℕ × ℕ × ℕ

/-- The synthesized `ResourceLattice MultiDimResource` instance satisfies `⊥ = 0`. -/
theorem multiDimResource_bot_eq_zero : (⊥ : MultiDimResource) = 0 :=
  ResourceLattice.bot_eq_zero

/-- The bottom element of `MultiDimResource` is `(0, 0, 0)`. -/
theorem multiDimResource_bot : (⊥ : MultiDimResource) = (0, 0, 0) :=
  rfl

/-- Sequential composition on `MultiDimResource` adds `(time, memory, depth)` componentwise. -/
theorem multiDimResource_add (a b : MultiDimResource) :
    a + b = (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2) :=
  rfl

/-- Worst-case branching on `MultiDimResource` takes the componentwise maximum. -/
theorem multiDimResource_sup (a b : MultiDimResource) :
    a ⊔ b = (max a.1 b.1, max a.2.1 b.2.1, max a.2.2 b.2.2) :=
  rfl

/-- Order on `MultiDimResource` holds if and only if it holds in all three coordinates. -/
theorem multiDimResource_le_iff (a b : MultiDimResource) :
    a ≤ b ↔ a.1 ≤ b.1 ∧ a.2.1 ≤ b.2.1 ∧ a.2.2 ≤ b.2.2 := by
  simp [Prod.le_def]

/-- Unit-step cost parameters `(1, 1, 1, 1)` for time-only resource analysis on `ℕ`. -/
def timeCostParams : CostParams ℕ :=
  CostParams.unit

/-- Illustrative gas-budget cost parameters on `ℕ` (per-operation gas charges can vary across
execution environments). -/
def gasCostParams : CostParams ℕ :=
  ⟨3, 10, 3, 2⟩

/-- Illustrative three-dimensional `(time, memory, depth)` cost parameters on `MultiDimResource`. -/
def multiDimCostParams : CostParams MultiDimResource :=
  ⟨(1, 1, 1), (1, 0, 1), (1, 0, 0), (1, 0, 0)⟩

/-- Verification that `timeCostParams` and `gasCostParams` are distinct parameterizations on `ℕ`. -/
theorem gasCostParams_ne_timeCostParams : gasCostParams ≠ timeCostParams := by
  intro h
  have happ : gasCostParams.appCost = timeCostParams.appCost := congrArg CostParams.appCost h
  simp [gasCostParams, timeCostParams] at happ

/-- The synthesized `ResourceLattice ℕ` instance satisfies `⊥ = 0`. -/
theorem nat_bot_eq_zero : (⊥ : ℕ) = 0 :=
  ResourceLattice.bot_eq_zero

/-- Concrete arithmetic check combining `timeCostParams` with sequential composition in `ℕ`. -/
theorem timeCostParams_sample_add : timeCostParams.appCost + 2 = 3 :=
  rfl

/-- Concrete componentwise order check in `MultiDimResource`. -/
theorem multiDimResource_sample_le : ((1, 2, 0) : MultiDimResource) ≤ (1, 3, 1) := by
  rw [multiDimResource_le_iff]
  decide

/-- Witness that `MultiDimResource` is not linearly ordered: `(1, 2, 0)` and `(2, 1, 1)` are
incomparable. -/
theorem multiDimResource_incomparable_witness :
    ¬ ((1, 2, 0) : MultiDimResource) ≤ (2, 1, 1) ∧
      ¬ ((2, 1, 1) : MultiDimResource) ≤ (1, 2, 0) := by
  simp only [multiDimResource_le_iff]
  decide

/-- Witness that worst-case branching (`⊔`) is strictly smaller than sequential composition (`+`)
on incomparable resources in `MultiDimResource`. -/
theorem multiDimResource_sup_lt_add_witness :
    ((1, 2, 0) : MultiDimResource) ⊔ (2, 1, 1) < (1, 2, 0) + (2, 1, 1) := by
  rw [multiDimResource_sup, multiDimResource_add]
  refine lt_of_le_of_ne ?_ ?_
  · rw [multiDimResource_le_iff]
    decide
  · decide

end ConcreteInstances

end Papers.arxiv_2512_06952
