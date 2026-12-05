module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ni Wang, Germán Morales-España,
   "Vintage-Based Formulations in Multi-Year Investment Modelling for Energy Systems",
   arXiv:2505.00379 (v1), https://arxiv.org/abs/2505.00379v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Ring

/-!
# Core Formulations for Multi-Year Energy Investment Modelling

This module defines the linear programming structures, real vector spaces of decision plans,
linear objective functionals, rolling-window and vintage-domain unit-balance constraints,
producer capacity constraints, feasibility predicates, optimality predicates, and conversion
dispatch specifications formalized under standard Lean axioms for multi-year energy system
investment planning (`arXiv:2505.00379v1`).

All planning years and investment vintages are indexed over `ℤ` so that lifetime window bounds
such as `y - L + 1 ≤ i ∧ i ≤ y` use exact integer arithmetic without natural-number truncation.
Decision plans for each formulation carry `AddCommGroup` and `Module ℝ` instances together with
componentwise non-negativity cones and bundled `ℝ`-linear objective maps.

## Main declarations

* `Papers.arxiv_2505_00379.SimpleProgram` and `Papers.arxiv_2505_00379.SimplePlan`:
  parameters, index sets, decision variables, linear objective (`SimpleProgram.objective`,
  `SimpleProgram.objectiveLinearMap`), rolling-lifetime unit balance
  (`SimpleProgram.IsAvailUnitsBalanced`), producer capacity constraints
  (`SimpleProgram.IsCapacityFeasible`), non-negativity, LP feasibility, and optimality for the
  simple investment formulation.
* `Papers.arxiv_2505_00379.VintageProgram` and `Papers.arxiv_2505_00379.VintagePlan`:
  vintage-indexed parameters, decision variables (`inv`, `decomVintage`, `availVintage`,
  `flowVintage`), linear objective, general (`v ≤ i ≤ y`) and post-commissioning (`v < i ≤ y`)
  decommissioning windows and unit balances, vintage-level capacity constraints, inactive-vintage
  zero-flow constraints, LP feasibility, and optimality for the vintage investment formulation.
* `Papers.arxiv_2505_00379.CompactProgram` and `Papers.arxiv_2505_00379.CompactPlan`:
  parameters, vintage-free flow variables combined with vintage-tracked unit balances, linear
  objective, aggregated capacity right-hand side (`CompactProgram.compactCapRHS` and its factored
  form `CompactProgram.compactCapRHS_eq_mul_sum`), LP feasibility, and optimality for the compact
  investment formulation.
* `Papers.arxiv_2505_00379.VintageConversionSpec`:
  single-period conversion asset dispatch specification comparing vintage-differentiated conversion
  efficiencies against uniform compact efficiency approximations.

## Source correspondence

* Section 2.1, Equation (1) (lines 65–69): `SimpleProgram.invObjective`,
  `SimpleProgram.fixedObjective`, `SimpleProgram.varObjective`, `SimpleProgram.objective`.
* Section 2.1, Equations (2)–(3) (lines 71–78): `SimpleProgram.invLifetimeWindow`,
  `SimpleProgram.decomLifetimeWindow`, `SimpleProgram.availSimpleRHS`,
  `SimpleProgram.IsAvailUnitsBalanced`, `SimpleProgram.IsCapacityFeasible`.
* Section 2.2 (lines 95–125): `VintageProgram`, `VintagePlan`, `VintageProgram.decomWindow`,
  `VintageProgram.strictDecomWindow`, `VintageProgram.IsAvailUnitsBalanced`,
  `VintageProgram.IsCapacityFeasible`, `VintageProgram.IsInactiveFlowZero`.
* Section 2.3, Equation (4) (lines 132–136): `CompactProgram.invObjective`,
  `CompactProgram.fixedObjective`, `CompactProgram.varObjective`, `CompactProgram.objective`.
* Section 2.3, Equations (5)–(6) (lines 140–148): `CompactProgram.decomCompactWindow`,
  `CompactProgram.availCompactRHS`, `CompactProgram.IsAvailUnitsBalanced`,
  `CompactProgram.activeVintages`, `CompactProgram.compactCapRHS`,
  `CompactProgram.IsCapacityFeasible`.
* Section 2.3.1 (lines 152–160): `VintageConversionSpec` and its vintage and compact dispatch
  output, input, cost, feasibility, and optimality predicates.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_00379

/-! ### Simple investment formulation -/

/-- Index sets and techno-economic parameters for the simple multi-year investment linear program,
aggregating available asset units across commissioning years without a vintage index. -/
structure SimpleProgram (A F K B : Type*) where
  /-- Assets contributing to investment and fixed-cost terms in the objective. -/
  assets : Finset A
  /-- Assets managed under the simple investment method. -/
  simpleInvAssets : Finset A
  /-- Existing operational assets tracked alongside simple-investment assets. -/
  operationAssets : Finset A
  /-- Producer assets active in operational year `y`. -/
  producerAssets : ℤ → Finset A
  /-- Planning horizon years. -/
  years : Finset ℤ
  /-- Candidate years in which investments in asset `a` are permitted. -/
  invYears : A → Finset ℤ
  /-- Energy or commodity flows in the network. -/
  flows : Finset F
  /-- Outgoing flows from producer asset `a` in operational year `y`. -/
  outFlows : A → ℤ → Finset F
  /-- Representative operational periods within year `y`. -/
  repPeriods : ℤ → Finset K
  /-- Time blocks within representative period `k`. -/
  blocks : K → Finset B
  /-- Unit investment cost per unit of capacity for asset `a` in year `y`. -/
  investmentCost : A → ℤ → ℝ
  /-- Nominal capacity per unit of asset `a`. -/
  unitCapacity : A → ℝ
  /-- Annual fixed operation and maintenance cost per unit of capacity for asset `a` in year `y`. -/
  fixedCost : A → ℤ → ℝ
  /-- Weight of representative period `k` within its operational year. -/
  rpWeight : K → ℝ
  /-- Variable operational cost per unit of flow `f` in year `y`. -/
  variableCost : F → ℤ → ℝ
  /-- Duration of time block `b`. -/
  duration : B → ℝ
  /-- Pre-existing initial units of asset `a` remaining available in year `y`. -/
  initialUnits : A → ℤ → ℝ
  /-- Technical lifetime of asset `a` in integer years. -/
  technicalLifetime : A → ℤ
  /-- Availability factor of asset `a` in representative period `k` and block `b`. -/
  availability : A → K → B → ℝ
  /-- Operational capacity per available unit of asset `a` in year `y`. -/
  capacity : A → ℤ → ℝ

/-- Decision variables for the simple investment formulation. -/
@[ext]
structure SimplePlan (A F K B : Type*) where
  /-- Newly invested units of asset `a` in year `y`. -/
  inv : A → ℤ → ℝ
  /-- Decommissioned units of asset `a` in year `i`. -/
  decomSimple : A → ℤ → ℝ
  /-- Accumulated available units of asset `a` in operational year `y`. -/
  availSimple : A → ℤ → ℝ
  /-- Operational flow on `f` in representative period `k` and time block `b`. -/
  flow : F → K → B → ℝ

namespace SimplePlan
section Algebra
variable {A F K B : Type*}

/-- Zero simple investment plan with all decision variables identically zero. -/
instance instZero : Zero (SimplePlan A F K B) where zero := ⟨0, 0, 0, 0⟩
/-- Componentwise additive negation on simple investment plans. -/
instance instNeg : Neg (SimplePlan A F K B) where
  neg x := ⟨-x.inv, -x.decomSimple, -x.availSimple, -x.flow⟩
/-- Componentwise addition of simple investment plans. -/
instance instAdd : Add (SimplePlan A F K B) where
  add x y := ⟨x.inv + y.inv, x.decomSimple + y.decomSimple,
    x.availSimple + y.availSimple, x.flow + y.flow⟩
/-- Componentwise subtraction of simple investment plans. -/
instance instSub : Sub (SimplePlan A F K B) where
  sub x y := ⟨x.inv - y.inv, x.decomSimple - y.decomSimple,
    x.availSimple - y.availSimple, x.flow - y.flow⟩
/-- Componentwise real scalar multiplication on simple investment plans. -/
instance instSMulReal : SMul ℝ (SimplePlan A F K B) where
  smul c x := ⟨c • x.inv, c • x.decomSimple, c • x.availSimple, c • x.flow⟩

/-- Additive commutative group structure on simple investment plans. -/
instance instAddCommGroup : AddCommGroup (SimplePlan A F K B) where
  nsmul n x := ⟨n • x.inv, n • x.decomSimple, n • x.availSimple, n • x.flow⟩
  zsmul z x := ⟨z • x.inv, z • x.decomSimple, z • x.availSimple, z • x.flow⟩
  add_assoc _ _ _ := by apply SimplePlan.ext <;> exact add_assoc _ _ _
  zero_add _ := by apply SimplePlan.ext <;> exact zero_add _
  add_zero _ := by apply SimplePlan.ext <;> exact add_zero _
  nsmul_zero _ := by apply SimplePlan.ext <;> exact zero_nsmul _
  nsmul_succ _ _ := by apply SimplePlan.ext <;> exact succ_nsmul _ _
  zsmul_zero' _ := by apply SimplePlan.ext <;> exact SubNegMonoid.zsmul_zero' _
  zsmul_succ' _ _ := by apply SimplePlan.ext <;> exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by apply SimplePlan.ext <;> exact SubNegMonoid.zsmul_neg' _ _
  sub_eq_add_neg _ _ := by apply SimplePlan.ext <;> exact sub_eq_add_neg _ _
  neg_add_cancel _ := by apply SimplePlan.ext <;> exact neg_add_cancel _
  add_comm _ _ := by apply SimplePlan.ext <;> exact add_comm _ _

/-- Real vector space structure on simple investment plans. -/
instance instModuleReal : Module ℝ (SimplePlan A F K B) where
  one_smul _ := by apply SimplePlan.ext <;> exact one_smul ℝ _
  mul_smul c d _ := by apply SimplePlan.ext <;> exact mul_smul c d _
  smul_zero c := by apply SimplePlan.ext <;> exact smul_zero c
  smul_add c _ _ := by apply SimplePlan.ext <;> exact smul_add c _ _
  add_smul c d _ := by apply SimplePlan.ext <;> exact add_smul c d _
  zero_smul _ := by apply SimplePlan.ext <;> exact zero_smul ℝ _

@[simp, grind =] theorem zero_inv : (0 : SimplePlan A F K B).inv = 0 := by rfl
@[simp, grind =] theorem zero_decomSimple : (0 : SimplePlan A F K B).decomSimple = 0 := by rfl
@[simp, grind =] theorem zero_availSimple : (0 : SimplePlan A F K B).availSimple = 0 := by rfl
@[simp, grind =] theorem zero_flow : (0 : SimplePlan A F K B).flow = 0 := by rfl
@[simp, grind =] theorem add_inv (x y : SimplePlan A F K B) : (x + y).inv = x.inv + y.inv := by rfl
@[simp, grind =] theorem add_decomSimple (x y : SimplePlan A F K B) :
    (x + y).decomSimple = x.decomSimple + y.decomSimple := by rfl
@[simp, grind =] theorem add_availSimple (x y : SimplePlan A F K B) :
    (x + y).availSimple = x.availSimple + y.availSimple := by rfl
@[simp, grind =] theorem add_flow (x y : SimplePlan A F K B) :
    (x + y).flow = x.flow + y.flow := by rfl
@[simp, grind =] theorem sub_inv (x y : SimplePlan A F K B) : (x - y).inv = x.inv - y.inv := by rfl
@[simp, grind =] theorem sub_decomSimple (x y : SimplePlan A F K B) :
    (x - y).decomSimple = x.decomSimple - y.decomSimple := by rfl
@[simp, grind =] theorem sub_availSimple (x y : SimplePlan A F K B) :
    (x - y).availSimple = x.availSimple - y.availSimple := by rfl
@[simp, grind =] theorem sub_flow (x y : SimplePlan A F K B) :
    (x - y).flow = x.flow - y.flow := by rfl
@[simp, grind =] theorem neg_inv (x : SimplePlan A F K B) : (-x).inv = -x.inv := by rfl
@[simp, grind =] theorem neg_decomSimple (x : SimplePlan A F K B) :
    (-x).decomSimple = -x.decomSimple := by rfl
@[simp, grind =] theorem neg_availSimple (x : SimplePlan A F K B) :
    (-x).availSimple = -x.availSimple := by rfl
@[simp, grind =] theorem neg_flow (x : SimplePlan A F K B) : (-x).flow = -x.flow := by rfl
@[simp, grind =] theorem smul_inv (c : ℝ) (x : SimplePlan A F K B) :
    (c • x).inv = c • x.inv := by rfl
@[simp, grind =] theorem smul_decomSimple (c : ℝ) (x : SimplePlan A F K B) :
    (c • x).decomSimple = c • x.decomSimple := by rfl
@[simp, grind =] theorem smul_availSimple (c : ℝ) (x : SimplePlan A F K B) :
    (c • x).availSimple = c • x.availSimple := by rfl
@[simp, grind =] theorem smul_flow (c : ℝ) (x : SimplePlan A F K B) :
    (c • x).flow = c • x.flow := by rfl

/-- Componentwise non-negativity of all decision variables in a simple investment plan. -/
def IsNonneg (x : SimplePlan A F K B) : Prop :=
  (∀ a y, 0 ≤ x.inv a y) ∧ (∀ a y, 0 ≤ x.decomSimple a y) ∧
    (∀ a y, 0 ≤ x.availSimple a y) ∧ (∀ f k b, 0 ≤ x.flow f k b)
@[simp, grind =] theorem isNonneg_iff (x : SimplePlan A F K B) :
    x.IsNonneg ↔ (∀ a y, 0 ≤ x.inv a y) ∧ (∀ a y, 0 ≤ x.decomSimple a y) ∧
      (∀ a y, 0 ≤ x.availSimple a y) ∧ (∀ f k b, 0 ≤ x.flow f k b) := by rfl
/-- The zero simple investment plan is componentwise non-negative. -/
theorem IsNonneg.zero : (0 : SimplePlan A F K B).IsNonneg := by
  exact ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl⟩
/-- Componentwise non-negativity of simple plans is closed under addition. -/
theorem IsNonneg.add {x y : SimplePlan A F K B} (hx : x.IsNonneg) (hy : y.IsNonneg) :
    (x + y).IsNonneg := by
  exact ⟨fun a yr ↦ add_nonneg (hx.1 a yr) (hy.1 a yr),
    fun a yr ↦ add_nonneg (hx.2.1 a yr) (hy.2.1 a yr),
    fun a yr ↦ add_nonneg (hx.2.2.1 a yr) (hy.2.2.1 a yr),
    fun f k b ↦ add_nonneg (hx.2.2.2 f k b) (hy.2.2.2 f k b)⟩
/-- Componentwise non-negativity of simple plans is preserved by non-negative scaling. -/
theorem IsNonneg.smul {x : SimplePlan A F K B} (hx : x.IsNonneg) {c : ℝ} (hc : 0 ≤ c) :
    (c • x).IsNonneg := by
  exact ⟨fun a yr ↦ mul_nonneg hc (hx.1 a yr), fun a yr ↦ mul_nonneg hc (hx.2.1 a yr),
    fun a yr ↦ mul_nonneg hc (hx.2.2.1 a yr), fun f k b ↦ mul_nonneg hc (hx.2.2.2 f k b)⟩

end Algebra
end SimplePlan

namespace SimpleProgram
section Core
variable {A F K B : Type*}

/-- Total investment cost component of the simple investment objective. -/
def invObjective (P : SimpleProgram A F K B) (x : SimplePlan A F K B) : ℝ :=
  ∑ a ∈ P.assets, ∑ y ∈ P.years, P.investmentCost a y * P.unitCapacity a * x.inv a y
theorem invObjective_def (P : SimpleProgram A F K B) (x : SimplePlan A F K B) :
    P.invObjective x =
      ∑ a ∈ P.assets, ∑ y ∈ P.years, P.investmentCost a y * P.unitCapacity a * x.inv a y := by rfl

/-- Total fixed operation and maintenance cost component of the simple investment objective. -/
def fixedObjective (P : SimpleProgram A F K B) (x : SimplePlan A F K B) : ℝ :=
  ∑ a ∈ P.assets, ∑ y ∈ P.years, P.fixedCost a y * P.unitCapacity a * x.availSimple a y
theorem fixedObjective_def (P : SimpleProgram A F K B) (x : SimplePlan A F K B) :
    P.fixedObjective x =
      ∑ a ∈ P.assets, ∑ y ∈ P.years, P.fixedCost a y * P.unitCapacity a * x.availSimple a y := by
  rfl

/-- Total variable operational cost component of the simple investment objective. -/
def varObjective (P : SimpleProgram A F K B) (x : SimplePlan A F K B) : ℝ :=
  ∑ f ∈ P.flows, ∑ y ∈ P.years, ∑ k ∈ P.repPeriods y, ∑ b ∈ P.blocks k,
    P.rpWeight k * P.variableCost f y * P.duration b * x.flow f k b
theorem varObjective_def (P : SimpleProgram A F K B) (x : SimplePlan A F K B) :
    P.varObjective x =
      ∑ f ∈ P.flows, ∑ y ∈ P.years, ∑ k ∈ P.repPeriods y, ∑ b ∈ P.blocks k,
        P.rpWeight k * P.variableCost f y * P.duration b * x.flow f k b := by rfl

/-- Total system cost objective for the simple investment formulation. -/
def objective (P : SimpleProgram A F K B) (x : SimplePlan A F K B) : ℝ :=
  P.invObjective x + P.fixedObjective x + P.varObjective x
theorem objective_def (P : SimpleProgram A F K B) (x : SimplePlan A F K B) :
    P.objective x = P.invObjective x + P.fixedObjective x + P.varObjective x := by rfl

@[simp, grind =] theorem invObjective_zero (P : SimpleProgram A F K B) :
    P.invObjective 0 = 0 := by simp [invObjective]
@[simp, grind =] theorem invObjective_add (P : SimpleProgram A F K B) (x y : SimplePlan A F K B) :
    P.invObjective (x + y) = P.invObjective x + P.invObjective y := by
  simp only [invObjective, SimplePlan.add_inv, Pi.add_apply, mul_add, Finset.sum_add_distrib]
@[simp, grind =] theorem invObjective_smul (P : SimpleProgram A F K B) (c : ℝ)
    (x : SimplePlan A F K B) : P.invObjective (c • x) = c * P.invObjective x := by
  simp only [invObjective, SimplePlan.smul_inv, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp, grind =] theorem fixedObjective_zero (P : SimpleProgram A F K B) :
    P.fixedObjective 0 = 0 := by simp [fixedObjective]
@[simp, grind =] theorem fixedObjective_add (P : SimpleProgram A F K B) (x y : SimplePlan A F K B) :
    P.fixedObjective (x + y) = P.fixedObjective x + P.fixedObjective y := by
  simp only [fixedObjective, SimplePlan.add_availSimple, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]
@[simp, grind =] theorem fixedObjective_smul (P : SimpleProgram A F K B) (c : ℝ)
    (x : SimplePlan A F K B) : P.fixedObjective (c • x) = c * P.fixedObjective x := by
  simp only [fixedObjective, SimplePlan.smul_availSimple, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp, grind =] theorem varObjective_zero (P : SimpleProgram A F K B) :
    P.varObjective 0 = 0 := by simp [varObjective]
@[simp, grind =] theorem varObjective_add (P : SimpleProgram A F K B) (x y : SimplePlan A F K B) :
    P.varObjective (x + y) = P.varObjective x + P.varObjective y := by
  simp only [varObjective, SimplePlan.add_flow, Pi.add_apply, mul_add, Finset.sum_add_distrib]
@[simp, grind =] theorem varObjective_smul (P : SimpleProgram A F K B) (c : ℝ)
    (x : SimplePlan A F K B) : P.varObjective (c • x) = c * P.varObjective x := by
  simp only [varObjective, SimplePlan.smul_flow, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp, grind =] theorem objective_zero (P : SimpleProgram A F K B) :
    P.objective 0 = 0 := by simp [objective]
@[simp, grind =] theorem objective_add (P : SimpleProgram A F K B) (x y : SimplePlan A F K B) :
    P.objective (x + y) = P.objective x + P.objective y := by
  simp only [objective, invObjective_add, fixedObjective_add, varObjective_add]; ring
@[simp, grind =] theorem objective_smul (P : SimpleProgram A F K B) (c : ℝ)
    (x : SimplePlan A F K B) : P.objective (c • x) = c * P.objective x := by
  simp only [objective, invObjective_smul, fixedObjective_smul, varObjective_smul]; ring
@[simp, grind =] theorem objective_neg (P : SimpleProgram A F K B) (x : SimplePlan A F K B) :
    P.objective (-x) = -P.objective x := by
  rw [← neg_one_smul ℝ x, objective_smul, neg_one_mul]
@[simp, grind =] theorem objective_sub (P : SimpleProgram A F K B) (x y : SimplePlan A F K B) :
    P.objective (x - y) = P.objective x - P.objective y := by
  rw [sub_eq_add_neg, objective_add, objective_neg, sub_eq_add_neg]

/-- Bundled `ℝ`-linear objective functional for the simple investment formulation. -/
noncomputable def objectiveLinearMap (P : SimpleProgram A F K B) : SimplePlan A F K B →ₗ[ℝ] ℝ where
  toFun := P.objective
  map_add' := P.objective_add
  map_smul' c x := by simp [objective_smul]
@[simp, grind =] theorem objectiveLinearMap_apply (P : SimpleProgram A F K B)
    (x : SimplePlan A F K B) : P.objectiveLinearMap x = P.objective x := by rfl

/-- Investment years `i ∈ P.invYears a` within the technical lifetime window of `(a, y)`. -/
def invLifetimeWindow (P : SimpleProgram A F K B) (a : A) (y : ℤ) : Finset ℤ :=
  {i ∈ P.invYears a | y - P.technicalLifetime a + 1 ≤ i ∧ i ≤ y}
theorem invLifetimeWindow_def (P : SimpleProgram A F K B) (a : A) (y : ℤ) :
    P.invLifetimeWindow a y =
      {i ∈ P.invYears a | y - P.technicalLifetime a + 1 ≤ i ∧ i ≤ y} := by rfl
@[simp, grind =] theorem mem_invLifetimeWindow {P : SimpleProgram A F K B} {a : A} {y i : ℤ} :
    i ∈ P.invLifetimeWindow a y ↔
      i ∈ P.invYears a ∧ y - P.technicalLifetime a + 1 ≤ i ∧ i ≤ y := by
  exact Finset.mem_filter

/-- Planning years `i ∈ P.years` within the technical lifetime window of asset `a` in year `y`. -/
def decomLifetimeWindow (P : SimpleProgram A F K B) (a : A) (y : ℤ) : Finset ℤ :=
  {i ∈ P.years | y - P.technicalLifetime a + 1 ≤ i ∧ i ≤ y}
theorem decomLifetimeWindow_def (P : SimpleProgram A F K B) (a : A) (y : ℤ) :
    P.decomLifetimeWindow a y =
      {i ∈ P.years | y - P.technicalLifetime a + 1 ≤ i ∧ i ≤ y} := by rfl
@[simp, grind =] theorem mem_decomLifetimeWindow {P : SimpleProgram A F K B} {a : A} {y i : ℤ} :
    i ∈ P.decomLifetimeWindow a y ↔
      i ∈ P.years ∧ y - P.technicalLifetime a + 1 ≤ i ∧ i ≤ y := by
  exact Finset.mem_filter

/-- Right-hand side of the simple available-units accumulation identity for `(a, y)`. -/
def availSimpleRHS (P : SimpleProgram A F K B) (x : SimplePlan A F K B) (a : A) (y : ℤ) : ℝ :=
  P.initialUnits a y + (∑ i ∈ P.invLifetimeWindow a y, x.inv a i) -
    (∑ i ∈ P.decomLifetimeWindow a y, x.decomSimple a i)
theorem availSimpleRHS_def (P : SimpleProgram A F K B) (x : SimplePlan A F K B) (a : A) (y : ℤ) :
    P.availSimpleRHS x a y =
      P.initialUnits a y + (∑ i ∈ P.invLifetimeWindow a y, x.inv a i) -
        (∑ i ∈ P.decomLifetimeWindow a y, x.decomSimple a i) := by rfl
/-- Affine-combination preservation for the simple available-units right-hand side. -/
theorem availSimpleRHS_combo (P : SimpleProgram A F K B) (x z : SimplePlan A F K B) {c₁ c₂ : ℝ}
    (hc : c₁ + c₂ = 1) (a : A) (y : ℤ) :
    P.availSimpleRHS (c₁ • x + c₂ • z) a y =
      c₁ * P.availSimpleRHS x a y + c₂ * P.availSimpleRHS z a y := by
  simp only [availSimpleRHS, SimplePlan.add_inv, SimplePlan.smul_inv, SimplePlan.add_decomSimple,
    SimplePlan.smul_decomSimple, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  conv_lhs => rw [← one_mul (P.initialUnits a y), ← hc]
  ring

/-- Rolling-window available-units balance for simple-investment and operational assets. -/
def IsAvailUnitsBalanced (P : SimpleProgram A F K B) (x : SimplePlan A F K B) : Prop :=
  ∀ a, (a ∈ P.simpleInvAssets ∨ a ∈ P.operationAssets) →
    ∀ y ∈ P.years, x.availSimple a y = P.availSimpleRHS x a y
@[simp, grind =] theorem isAvailUnitsBalanced_iff (P : SimpleProgram A F K B)
    (x : SimplePlan A F K B) :
    P.IsAvailUnitsBalanced x ↔ ∀ a, (a ∈ P.simpleInvAssets ∨ a ∈ P.operationAssets) →
      ∀ y ∈ P.years, x.availSimple a y = P.availSimpleRHS x a y := by rfl
/-- Rewrites `IsAvailUnitsBalanced` as quantification over `simpleInvAssets ∪ operationAssets`. -/
theorem isAvailUnitsBalanced_iff_union [DecidableEq A] (P : SimpleProgram A F K B)
    (x : SimplePlan A F K B) :
    P.IsAvailUnitsBalanced x ↔ ∀ a ∈ P.simpleInvAssets ∪ P.operationAssets,
      ∀ y ∈ P.years, x.availSimple a y = P.availSimpleRHS x a y := by
  simp only [isAvailUnitsBalanced_iff, Finset.mem_union]

/-- Producer capacity constraint bounding outgoing flows by availability-weighted unit capacity. -/
def IsCapacityFeasible (P : SimpleProgram A F K B) (x : SimplePlan A F K B) : Prop :=
  ∀ y ∈ P.years, ∀ a, (a ∈ P.simpleInvAssets ∨ a ∈ P.operationAssets) →
    a ∈ P.producerAssets y → ∀ k ∈ P.repPeriods y, ∀ b ∈ P.blocks k,
      (∑ f ∈ P.outFlows a y, x.flow f k b) ≤
        P.availability a k b * P.capacity a y * x.availSimple a y
@[simp, grind =] theorem isCapacityFeasible_iff (P : SimpleProgram A F K B)
    (x : SimplePlan A F K B) :
    P.IsCapacityFeasible x ↔
      ∀ y ∈ P.years, ∀ a, (a ∈ P.simpleInvAssets ∨ a ∈ P.operationAssets) →
        a ∈ P.producerAssets y → ∀ k ∈ P.repPeriods y, ∀ b ∈ P.blocks k,
          (∑ f ∈ P.outFlows a y, x.flow f k b) ≤
            P.availability a k b * P.capacity a y * x.availSimple a y := by rfl
/-- Rewrites `IsCapacityFeasible` using the intersected active producer asset set. -/
theorem isCapacityFeasible_iff_inter [DecidableEq A] (P : SimpleProgram A F K B)
    (x : SimplePlan A F K B) :
    P.IsCapacityFeasible x ↔
      ∀ y ∈ P.years, ∀ a ∈ (P.simpleInvAssets ∪ P.operationAssets) ∩ P.producerAssets y,
        ∀ k ∈ P.repPeriods y, ∀ b ∈ P.blocks k,
          (∑ f ∈ P.outFlows a y, x.flow f k b) ≤
            P.availability a k b * P.capacity a y * x.availSimple a y := by
  simp only [isCapacityFeasible_iff, Finset.mem_inter, Finset.mem_union, and_imp]

/-- Structural constraint feasibility for the simple investment formulation. -/
def IsConstraintFeasible (P : SimpleProgram A F K B) (x : SimplePlan A F K B) : Prop :=
  P.IsAvailUnitsBalanced x ∧ P.IsCapacityFeasible x
@[simp, grind =] theorem isConstraintFeasible_iff (P : SimpleProgram A F K B)
    (x : SimplePlan A F K B) :
    P.IsConstraintFeasible x ↔ P.IsAvailUnitsBalanced x ∧ P.IsCapacityFeasible x := by rfl

/-- Full LP feasibility (structural constraints and non-negativity) for the simple formulation. -/
def IsLPFeasible (P : SimpleProgram A F K B) (x : SimplePlan A F K B) : Prop :=
  P.IsConstraintFeasible x ∧ x.IsNonneg
@[simp, grind =] theorem isLPFeasible_iff (P : SimpleProgram A F K B) (x : SimplePlan A F K B) :
    P.IsLPFeasible x ↔ P.IsConstraintFeasible x ∧ x.IsNonneg := by rfl

/-- Optimality of a simple investment plan among all LP-feasible plans. -/
def IsOptimal (P : SimpleProgram A F K B) (x : SimplePlan A F K B) : Prop :=
  P.IsLPFeasible x ∧ ∀ z, P.IsLPFeasible z → P.objective x ≤ P.objective z
@[simp, grind =] theorem isOptimal_iff (P : SimpleProgram A F K B) (x : SimplePlan A F K B) :
    P.IsOptimal x ↔
      P.IsLPFeasible x ∧ ∀ z, P.IsLPFeasible z → P.objective x ≤ P.objective z := by rfl
/-- Equivalence between simple LP optimality and `IsLeast` on the feasible objective image. -/
theorem isOptimal_iff_isLeast (P : SimpleProgram A F K B) (x : SimplePlan A F K B) :
    P.IsOptimal x ↔
      P.IsLPFeasible x ∧ IsLeast (P.objective '' {z | P.IsLPFeasible z}) (P.objective x) := by
  exact ⟨fun ⟨hx, hmin⟩ ↦ ⟨hx, ⟨x, hx, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; exact hmin z hz⟩,
    fun ⟨hx, _, hlb⟩ ↦ ⟨hx, fun z hz ↦ hlb ⟨z, hz, rfl⟩⟩⟩

end Core
end SimpleProgram

/-! ### Vintage investment formulation -/

/-- Index sets and vintage-differentiated techno-economic parameters for the vintage investment
linear program, tracking both commissioning vintage `v` and operational year `y`. -/
structure VintageProgram (A F K B : Type*) where
  /-- Assets contributing to investment cost terms in the objective. -/
  assets : Finset A
  /-- Assets managed under the vintage investment method. -/
  vintageInvAssets : Finset A
  /-- Producer assets active in operational year `y`. -/
  producerAssets : ℤ → Finset A
  /-- Operational planning horizon years. -/
  years : Finset ℤ
  /-- Candidate investment vintage years. -/
  vintages : Finset ℤ
  /-- Active triples `(a, y, v)` of asset, operational year `y`, and commissioning vintage `v`. -/
  vintageDomain : Finset (A × ℤ × ℤ)
  /-- Energy or commodity flows in the network. -/
  flows : Finset F
  /-- Outgoing flows from producer asset `a` in operational year `y`. -/
  outFlows : A → ℤ → Finset F
  /-- Representative operational periods within year `y`. -/
  repPeriods : ℤ → Finset K
  /-- Time blocks within representative period `k`. -/
  blocks : K → Finset B
  /-- Unit investment cost per unit of capacity for asset `a` commissioned in year `y`. -/
  investmentCost : A → ℤ → ℝ
  /-- Nominal capacity per unit of asset `a`. -/
  unitCapacity : A → ℝ
  /-- Annual fixed cost per unit of capacity for asset `a` in year `y` of vintage `v`. -/
  fixedCost : A → ℤ → ℤ → ℝ
  /-- Weight of representative period `k` within its operational year. -/
  rpWeight : K → ℝ
  /-- Variable operational cost per unit of flow `f` in year `y` supplied by vintage `v`. -/
  variableCost : F → ℤ → ℤ → ℝ
  /-- Duration of time block `b`. -/
  duration : B → ℝ
  /-- Pre-existing initial units of asset `a` in operational year `y` of vintage `v`. -/
  initialUnits : A → ℤ → ℤ → ℝ
  /-- Vintage-specific availability factor of asset `a` of vintage `v` in `(k, b)`. -/
  availability : A → ℤ → K → B → ℝ
  /-- Vintage-specific operational capacity per available unit of asset `a` in `(y, v)`. -/
  capacity : A → ℤ → ℤ → ℝ

/-- Decision variables for the vintage investment formulation. -/
@[ext]
structure VintagePlan (A F K B : Type*) where
  /-- Newly invested units of asset `a` commissioned in year `v`. -/
  inv : A → ℤ → ℝ
  /-- Decommissioned units of asset `a` in operational year `i` from vintage `v`. -/
  decomVintage : A → ℤ → ℤ → ℝ
  /-- Available active units of asset `a` in operational year `y` from vintage `v`. -/
  availVintage : A → ℤ → ℤ → ℝ
  /-- Operational flow on `f` in representative period `k` and block `b` supplied by vintage `v`. -/
  flowVintage : F → K → B → ℤ → ℝ

namespace VintagePlan
section Algebra
variable {A F K B : Type*}

/-- Zero vintage investment plan with all decision variables identically zero. -/
instance instZero : Zero (VintagePlan A F K B) where zero := ⟨0, 0, 0, 0⟩
/-- Componentwise additive negation on vintage investment plans. -/
instance instNeg : Neg (VintagePlan A F K B) where
  neg x := ⟨-x.inv, -x.decomVintage, -x.availVintage, -x.flowVintage⟩
/-- Componentwise addition of vintage investment plans. -/
instance instAdd : Add (VintagePlan A F K B) where
  add x y := ⟨x.inv + y.inv, x.decomVintage + y.decomVintage,
    x.availVintage + y.availVintage, x.flowVintage + y.flowVintage⟩
/-- Componentwise subtraction of vintage investment plans. -/
instance instSub : Sub (VintagePlan A F K B) where
  sub x y := ⟨x.inv - y.inv, x.decomVintage - y.decomVintage,
    x.availVintage - y.availVintage, x.flowVintage - y.flowVintage⟩
/-- Componentwise real scalar multiplication on vintage investment plans. -/
instance instSMulReal : SMul ℝ (VintagePlan A F K B) where
  smul c x := ⟨c • x.inv, c • x.decomVintage, c • x.availVintage, c • x.flowVintage⟩

/-- Additive commutative group structure on vintage investment plans. -/
instance instAddCommGroup : AddCommGroup (VintagePlan A F K B) where
  nsmul n x := ⟨n • x.inv, n • x.decomVintage, n • x.availVintage, n • x.flowVintage⟩
  zsmul z x := ⟨z • x.inv, z • x.decomVintage, z • x.availVintage, z • x.flowVintage⟩
  add_assoc _ _ _ := by apply VintagePlan.ext <;> exact add_assoc _ _ _
  zero_add _ := by apply VintagePlan.ext <;> exact zero_add _
  add_zero _ := by apply VintagePlan.ext <;> exact add_zero _
  nsmul_zero _ := by apply VintagePlan.ext <;> exact zero_nsmul _
  nsmul_succ _ _ := by apply VintagePlan.ext <;> exact succ_nsmul _ _
  zsmul_zero' _ := by apply VintagePlan.ext <;> exact SubNegMonoid.zsmul_zero' _
  zsmul_succ' _ _ := by apply VintagePlan.ext <;> exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by apply VintagePlan.ext <;> exact SubNegMonoid.zsmul_neg' _ _
  sub_eq_add_neg _ _ := by apply VintagePlan.ext <;> exact sub_eq_add_neg _ _
  neg_add_cancel _ := by apply VintagePlan.ext <;> exact neg_add_cancel _
  add_comm _ _ := by apply VintagePlan.ext <;> exact add_comm _ _

/-- Real vector space structure on vintage investment plans. -/
instance instModuleReal : Module ℝ (VintagePlan A F K B) where
  one_smul _ := by apply VintagePlan.ext <;> exact one_smul ℝ _
  mul_smul c d _ := by apply VintagePlan.ext <;> exact mul_smul c d _
  smul_zero c := by apply VintagePlan.ext <;> exact smul_zero c
  smul_add c _ _ := by apply VintagePlan.ext <;> exact smul_add c _ _
  add_smul c d _ := by apply VintagePlan.ext <;> exact add_smul c d _
  zero_smul _ := by apply VintagePlan.ext <;> exact zero_smul ℝ _

@[simp, grind =] theorem zero_inv : (0 : VintagePlan A F K B).inv = 0 := by rfl
@[simp, grind =] theorem zero_decomVintage : (0 : VintagePlan A F K B).decomVintage = 0 := by rfl
@[simp, grind =] theorem zero_availVintage : (0 : VintagePlan A F K B).availVintage = 0 := by rfl
@[simp, grind =] theorem zero_flowVintage : (0 : VintagePlan A F K B).flowVintage = 0 := by rfl
@[simp, grind =] theorem add_inv (x y : VintagePlan A F K B) : (x + y).inv = x.inv + y.inv := by rfl
@[simp, grind =] theorem add_decomVintage (x y : VintagePlan A F K B) :
    (x + y).decomVintage = x.decomVintage + y.decomVintage := by rfl
@[simp, grind =] theorem add_availVintage (x y : VintagePlan A F K B) :
    (x + y).availVintage = x.availVintage + y.availVintage := by rfl
@[simp, grind =] theorem add_flowVintage (x y : VintagePlan A F K B) :
    (x + y).flowVintage = x.flowVintage + y.flowVintage := by rfl
@[simp, grind =] theorem sub_inv (x y : VintagePlan A F K B) : (x - y).inv = x.inv - y.inv := by rfl
@[simp, grind =] theorem sub_decomVintage (x y : VintagePlan A F K B) :
    (x - y).decomVintage = x.decomVintage - y.decomVintage := by rfl
@[simp, grind =] theorem sub_availVintage (x y : VintagePlan A F K B) :
    (x - y).availVintage = x.availVintage - y.availVintage := by rfl
@[simp, grind =] theorem sub_flowVintage (x y : VintagePlan A F K B) :
    (x - y).flowVintage = x.flowVintage - y.flowVintage := by rfl
@[simp, grind =] theorem neg_inv (x : VintagePlan A F K B) : (-x).inv = -x.inv := by rfl
@[simp, grind =] theorem neg_decomVintage (x : VintagePlan A F K B) :
    (-x).decomVintage = -x.decomVintage := by rfl
@[simp, grind =] theorem neg_availVintage (x : VintagePlan A F K B) :
    (-x).availVintage = -x.availVintage := by rfl
@[simp, grind =] theorem neg_flowVintage (x : VintagePlan A F K B) :
    (-x).flowVintage = -x.flowVintage := by rfl
@[simp, grind =] theorem smul_inv (c : ℝ) (x : VintagePlan A F K B) :
    (c • x).inv = c • x.inv := by rfl
@[simp, grind =] theorem smul_decomVintage (c : ℝ) (x : VintagePlan A F K B) :
    (c • x).decomVintage = c • x.decomVintage := by rfl
@[simp, grind =] theorem smul_availVintage (c : ℝ) (x : VintagePlan A F K B) :
    (c • x).availVintage = c • x.availVintage := by rfl
@[simp, grind =] theorem smul_flowVintage (c : ℝ) (x : VintagePlan A F K B) :
    (c • x).flowVintage = c • x.flowVintage := by rfl

/-- Componentwise non-negativity of all decision variables in a vintage investment plan. -/
def IsNonneg (x : VintagePlan A F K B) : Prop :=
  (∀ a y, 0 ≤ x.inv a y) ∧ (∀ a i v, 0 ≤ x.decomVintage a i v) ∧
    (∀ a y v, 0 ≤ x.availVintage a y v) ∧ (∀ f k b v, 0 ≤ x.flowVintage f k b v)
@[simp, grind =] theorem isNonneg_iff (x : VintagePlan A F K B) :
    x.IsNonneg ↔ (∀ a y, 0 ≤ x.inv a y) ∧ (∀ a i v, 0 ≤ x.decomVintage a i v) ∧
      (∀ a y v, 0 ≤ x.availVintage a y v) ∧ (∀ f k b v, 0 ≤ x.flowVintage f k b v) := by rfl
/-- The zero vintage investment plan is componentwise non-negative. -/
theorem IsNonneg.zero : (0 : VintagePlan A F K B).IsNonneg := by
  exact ⟨fun _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ le_rfl⟩
/-- Componentwise non-negativity of vintage plans is closed under addition. -/
theorem IsNonneg.add {x y : VintagePlan A F K B} (hx : x.IsNonneg) (hy : y.IsNonneg) :
    (x + y).IsNonneg := by
  exact ⟨fun a yr ↦ add_nonneg (hx.1 a yr) (hy.1 a yr),
    fun a i v ↦ add_nonneg (hx.2.1 a i v) (hy.2.1 a i v),
    fun a yr v ↦ add_nonneg (hx.2.2.1 a yr v) (hy.2.2.1 a yr v),
    fun f k b v ↦ add_nonneg (hx.2.2.2 f k b v) (hy.2.2.2 f k b v)⟩
/-- Componentwise non-negativity of vintage plans is preserved by non-negative scaling. -/
theorem IsNonneg.smul {x : VintagePlan A F K B} (hx : x.IsNonneg) {c : ℝ} (hc : 0 ≤ c) :
    (c • x).IsNonneg := by
  exact ⟨fun a yr ↦ mul_nonneg hc (hx.1 a yr), fun a i v ↦ mul_nonneg hc (hx.2.1 a i v),
    fun a yr v ↦ mul_nonneg hc (hx.2.2.1 a yr v),
    fun f k b v ↦ mul_nonneg hc (hx.2.2.2 f k b v)⟩

end Algebra
end VintagePlan

namespace VintageProgram
section ObjectiveAndFlowConstraints
variable {A F K B : Type*}

/-- Total investment cost component of the vintage investment objective. -/
def invObjective (P : VintageProgram A F K B) (x : VintagePlan A F K B) : ℝ :=
  ∑ a ∈ P.assets, ∑ y ∈ P.years, P.investmentCost a y * P.unitCapacity a * x.inv a y
theorem invObjective_def (P : VintageProgram A F K B) (x : VintagePlan A F K B) :
    P.invObjective x =
      ∑ a ∈ P.assets, ∑ y ∈ P.years, P.investmentCost a y * P.unitCapacity a * x.inv a y := by rfl

/-- Total fixed operation and maintenance cost summed over active triples in `vintageDomain`. -/
def fixedObjective (P : VintageProgram A F K B) (x : VintagePlan A F K B) : ℝ :=
  ∑ t ∈ P.vintageDomain,
    P.fixedCost t.1 t.2.1 t.2.2 * P.unitCapacity t.1 * x.availVintage t.1 t.2.1 t.2.2
theorem fixedObjective_def (P : VintageProgram A F K B) (x : VintagePlan A F K B) :
    P.fixedObjective x = ∑ t ∈ P.vintageDomain,
      P.fixedCost t.1 t.2.1 t.2.2 * P.unitCapacity t.1 * x.availVintage t.1 t.2.1 t.2.2 := by rfl

/-- Total variable operational cost summed across flows, years, periods, blocks, and vintages. -/
def varObjective (P : VintageProgram A F K B) (x : VintagePlan A F K B) : ℝ :=
  ∑ f ∈ P.flows, ∑ y ∈ P.years, ∑ k ∈ P.repPeriods y, ∑ b ∈ P.blocks k, ∑ v ∈ P.vintages,
    P.rpWeight k * P.variableCost f y v * P.duration b * x.flowVintage f k b v
theorem varObjective_def (P : VintageProgram A F K B) (x : VintagePlan A F K B) :
    P.varObjective x =
      ∑ f ∈ P.flows, ∑ y ∈ P.years, ∑ k ∈ P.repPeriods y, ∑ b ∈ P.blocks k, ∑ v ∈ P.vintages,
        P.rpWeight k * P.variableCost f y v * P.duration b * x.flowVintage f k b v := by rfl

/-- Total system cost objective for the vintage investment formulation. -/
def objective (P : VintageProgram A F K B) (x : VintagePlan A F K B) : ℝ :=
  P.invObjective x + P.fixedObjective x + P.varObjective x
theorem objective_def (P : VintageProgram A F K B) (x : VintagePlan A F K B) :
    P.objective x = P.invObjective x + P.fixedObjective x + P.varObjective x := by rfl

@[simp, grind =] theorem invObjective_zero (P : VintageProgram A F K B) :
    P.invObjective 0 = 0 := by simp [invObjective]
@[simp, grind =] theorem invObjective_add (P : VintageProgram A F K B) (x y : VintagePlan A F K B) :
    P.invObjective (x + y) = P.invObjective x + P.invObjective y := by
  simp only [invObjective, VintagePlan.add_inv, Pi.add_apply, mul_add, Finset.sum_add_distrib]
@[simp, grind =] theorem invObjective_smul (P : VintageProgram A F K B) (c : ℝ)
    (x : VintagePlan A F K B) : P.invObjective (c • x) = c * P.invObjective x := by
  simp only [invObjective, VintagePlan.smul_inv, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp, grind =] theorem fixedObjective_zero (P : VintageProgram A F K B) :
    P.fixedObjective 0 = 0 := by simp [fixedObjective]
@[simp, grind =] theorem fixedObjective_add (P : VintageProgram A F K B)
    (x y : VintagePlan A F K B) :
    P.fixedObjective (x + y) = P.fixedObjective x + P.fixedObjective y := by
  simp only [fixedObjective, VintagePlan.add_availVintage, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]
@[simp, grind =] theorem fixedObjective_smul (P : VintageProgram A F K B) (c : ℝ)
    (x : VintagePlan A F K B) : P.fixedObjective (c • x) = c * P.fixedObjective x := by
  simp only [fixedObjective, VintagePlan.smul_availVintage, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp, grind =] theorem varObjective_zero (P : VintageProgram A F K B) :
    P.varObjective 0 = 0 := by simp [varObjective]
@[simp, grind =] theorem varObjective_add (P : VintageProgram A F K B) (x y : VintagePlan A F K B) :
    P.varObjective (x + y) = P.varObjective x + P.varObjective y := by
  simp only [varObjective, VintagePlan.add_flowVintage, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]
@[simp, grind =] theorem varObjective_smul (P : VintageProgram A F K B) (c : ℝ)
    (x : VintagePlan A F K B) : P.varObjective (c • x) = c * P.varObjective x := by
  simp only [varObjective, VintagePlan.smul_flowVintage, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp, grind =] theorem objective_zero (P : VintageProgram A F K B) :
    P.objective 0 = 0 := by simp [objective]
@[simp, grind =] theorem objective_add (P : VintageProgram A F K B) (x y : VintagePlan A F K B) :
    P.objective (x + y) = P.objective x + P.objective y := by
  simp only [objective, invObjective_add, fixedObjective_add, varObjective_add]; ring
@[simp, grind =] theorem objective_smul (P : VintageProgram A F K B) (c : ℝ)
    (x : VintagePlan A F K B) : P.objective (c • x) = c * P.objective x := by
  simp only [objective, invObjective_smul, fixedObjective_smul, varObjective_smul]; ring
@[simp, grind =] theorem objective_neg (P : VintageProgram A F K B) (x : VintagePlan A F K B) :
    P.objective (-x) = -P.objective x := by
  rw [← neg_one_smul ℝ x, objective_smul, neg_one_mul]
@[simp, grind =] theorem objective_sub (P : VintageProgram A F K B) (x y : VintagePlan A F K B) :
    P.objective (x - y) = P.objective x - P.objective y := by
  rw [sub_eq_add_neg, objective_add, objective_neg, sub_eq_add_neg]

/-- Bundled `ℝ`-linear objective functional for the vintage investment formulation. -/
noncomputable def objectiveLinearMap (P : VintageProgram A F K B) :
    VintagePlan A F K B →ₗ[ℝ] ℝ where
  toFun := P.objective
  map_add' := P.objective_add
  map_smul' c x := by simp [objective_smul]
@[simp, grind =] theorem objectiveLinearMap_apply (P : VintageProgram A F K B)
    (x : VintagePlan A F K B) : P.objectiveLinearMap x = P.objective x := by rfl

/-- Vintage-level producer capacity constraint on active `(a, y, v)` triples. -/
def IsCapacityFeasible (P : VintageProgram A F K B) (x : VintagePlan A F K B) : Prop :=
  ∀ y ∈ P.years, ∀ a ∈ P.vintageInvAssets, a ∈ P.producerAssets y →
    ∀ v ∈ P.vintages, (a, y, v) ∈ P.vintageDomain →
      ∀ k ∈ P.repPeriods y, ∀ b ∈ P.blocks k,
        (∑ f ∈ P.outFlows a y, x.flowVintage f k b v) ≤
          P.availability a v k b * P.capacity a y v * x.availVintage a y v
@[simp, grind =] theorem isCapacityFeasible_iff (P : VintageProgram A F K B)
    (x : VintagePlan A F K B) :
    P.IsCapacityFeasible x ↔
      ∀ y ∈ P.years, ∀ a ∈ P.vintageInvAssets, a ∈ P.producerAssets y →
        ∀ v ∈ P.vintages, (a, y, v) ∈ P.vintageDomain →
          ∀ k ∈ P.repPeriods y, ∀ b ∈ P.blocks k,
            (∑ f ∈ P.outFlows a y, x.flowVintage f k b v) ≤
              P.availability a v k b * P.capacity a y v * x.availVintage a y v := by rfl

/-- Zero-production requirement on inactive triples `(a, y, v) ∉ P.vintageDomain`. -/
def IsInactiveFlowZero (P : VintageProgram A F K B) (x : VintagePlan A F K B) : Prop :=
  ∀ y ∈ P.years, ∀ a ∈ P.vintageInvAssets, a ∈ P.producerAssets y →
    ∀ v ∈ P.vintages, (a, y, v) ∉ P.vintageDomain →
      ∀ k ∈ P.repPeriods y, ∀ b ∈ P.blocks k, ∀ f ∈ P.outFlows a y,
        x.flowVintage f k b v = 0
@[simp, grind =] theorem isInactiveFlowZero_iff (P : VintageProgram A F K B)
    (x : VintagePlan A F K B) :
    P.IsInactiveFlowZero x ↔
      ∀ y ∈ P.years, ∀ a ∈ P.vintageInvAssets, a ∈ P.producerAssets y →
        ∀ v ∈ P.vintages, (a, y, v) ∉ P.vintageDomain →
          ∀ k ∈ P.repPeriods y, ∀ b ∈ P.blocks k, ∀ f ∈ P.outFlows a y,
            x.flowVintage f k b v = 0 := by rfl

end ObjectiveAndFlowConstraints

section DomainWindows
variable {A F K B : Type*} [DecidableEq A]

/-- Active vintages `v ∈ P.vintages` for asset `a` in operational year `y` under `vintageDomain`. -/
def activeVintages (P : VintageProgram A F K B) (a : A) (y : ℤ) : Finset ℤ :=
  {v ∈ P.vintages | (a, y, v) ∈ P.vintageDomain}
theorem activeVintages_def (P : VintageProgram A F K B) (a : A) (y : ℤ) :
    P.activeVintages a y = {v ∈ P.vintages | (a, y, v) ∈ P.vintageDomain} := by rfl
@[simp, grind =] theorem mem_activeVintages {P : VintageProgram A F K B} {a : A} {y v : ℤ} :
    v ∈ P.activeVintages a y ↔ v ∈ P.vintages ∧ (a, y, v) ∈ P.vintageDomain := by
  exact Finset.mem_filter

/-- General active-pair decommissioning window `{i ∈ P.years | (v ≤ i ∧ i ≤ y) ∧ (a, i, v) ∈ D}`. -/
def decomWindow (P : VintageProgram A F K B) (a : A) (y v : ℤ) : Finset ℤ :=
  {i ∈ P.years | (v ≤ i ∧ i ≤ y) ∧ (a, i, v) ∈ P.vintageDomain}
theorem decomWindow_def (P : VintageProgram A F K B) (a : A) (y v : ℤ) :
    P.decomWindow a y v = {i ∈ P.years | (v ≤ i ∧ i ≤ y) ∧ (a, i, v) ∈ P.vintageDomain} := by rfl
@[simp, grind =] theorem mem_decomWindow {P : VintageProgram A F K B} {a : A} {y v i : ℤ} :
    i ∈ P.decomWindow a y v ↔
      i ∈ P.years ∧ (v ≤ i ∧ i ≤ y) ∧ (a, i, v) ∈ P.vintageDomain := by
  exact Finset.mem_filter

/-- Post-commissioning decommissioning window `{i ∈ P.years | (v < i ∧ i ≤ y) ∧ (a, i, v) ∈ D}`. -/
def strictDecomWindow (P : VintageProgram A F K B) (a : A) (y v : ℤ) : Finset ℤ :=
  {i ∈ P.years | (v < i ∧ i ≤ y) ∧ (a, i, v) ∈ P.vintageDomain}
theorem strictDecomWindow_def (P : VintageProgram A F K B) (a : A) (y v : ℤ) :
    P.strictDecomWindow a y v =
      {i ∈ P.years | (v < i ∧ i ≤ y) ∧ (a, i, v) ∈ P.vintageDomain} := by rfl
@[simp, grind =] theorem mem_strictDecomWindow {P : VintageProgram A F K B} {a : A} {y v i : ℤ} :
    i ∈ P.strictDecomWindow a y v ↔
      i ∈ P.years ∧ (v < i ∧ i ≤ y) ∧ (a, i, v) ∈ P.vintageDomain := by
  exact Finset.mem_filter
/-- Post-commissioning decommissioning windows are subsets of general decommissioning windows. -/
theorem strictDecomWindow_subset_decomWindow (P : VintageProgram A F K B) (a : A) (y v : ℤ) :
    P.strictDecomWindow a y v ⊆ P.decomWindow a y v := by
  intro i hi; rw [mem_strictDecomWindow] at hi
  exact mem_decomWindow.mpr ⟨hi.1, ⟨le_of_lt hi.2.1.1, hi.2.1.2⟩, hi.2.2⟩

/-- Right-hand side of the vintage available-units identity using `decomWindow` (`v ≤ i ≤ y`). -/
def availVintageRHS (P : VintageProgram A F K B) (x : VintagePlan A F K B)
    (a : A) (y v : ℤ) : ℝ :=
  P.initialUnits a y v + x.inv a v - ∑ i ∈ P.decomWindow a y v, x.decomVintage a i v
theorem availVintageRHS_def (P : VintageProgram A F K B) (x : VintagePlan A F K B)
    (a : A) (y v : ℤ) :
    P.availVintageRHS x a y v =
      P.initialUnits a y v + x.inv a v - ∑ i ∈ P.decomWindow a y v, x.decomVintage a i v := by rfl
/-- Affine-combination preservation for the general vintage available-units right-hand side. -/
theorem availVintageRHS_combo (P : VintageProgram A F K B) (x z : VintagePlan A F K B)
    {c₁ c₂ : ℝ} (hc : c₁ + c₂ = 1) (a : A) (y v : ℤ) :
    P.availVintageRHS (c₁ • x + c₂ • z) a y v =
      c₁ * P.availVintageRHS x a y v + c₂ * P.availVintageRHS z a y v := by
  simp only [availVintageRHS, VintagePlan.add_inv, VintagePlan.smul_inv,
    VintagePlan.add_decomVintage, VintagePlan.smul_decomVintage, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  conv_lhs => rw [← one_mul (P.initialUnits a y v), ← hc]
  ring

/-- Right-hand side of the post-commissioning vintage available-units identity (`v < i ≤ y`). -/
def strictAvailVintageRHS (P : VintageProgram A F K B) (x : VintagePlan A F K B)
    (a : A) (y v : ℤ) : ℝ :=
  P.initialUnits a y v + x.inv a v - ∑ i ∈ P.strictDecomWindow a y v, x.decomVintage a i v
theorem strictAvailVintageRHS_def (P : VintageProgram A F K B) (x : VintagePlan A F K B)
    (a : A) (y v : ℤ) :
    P.strictAvailVintageRHS x a y v = P.initialUnits a y v + x.inv a v -
      ∑ i ∈ P.strictDecomWindow a y v, x.decomVintage a i v := by rfl
/-- Affine-combination preservation for the post-commissioning available-units right-hand side. -/
theorem strictAvailVintageRHS_combo (P : VintageProgram A F K B) (x z : VintagePlan A F K B)
    {c₁ c₂ : ℝ} (hc : c₁ + c₂ = 1) (a : A) (y v : ℤ) :
    P.strictAvailVintageRHS (c₁ • x + c₂ • z) a y v =
      c₁ * P.strictAvailVintageRHS x a y v + c₂ * P.strictAvailVintageRHS z a y v := by
  simp only [strictAvailVintageRHS, VintagePlan.add_inv, VintagePlan.smul_inv,
    VintagePlan.add_decomVintage, VintagePlan.smul_decomVintage, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  conv_lhs => rw [← one_mul (P.initialUnits a y v), ← hc]
  ring

/-- Vintage available-units balance constraint over active triples (`v ≤ i ≤ y` window). -/
def IsAvailUnitsBalanced (P : VintageProgram A F K B) (x : VintagePlan A F K B) : Prop :=
  ∀ a ∈ P.vintageInvAssets, ∀ y ∈ P.years, ∀ v ∈ P.vintages, (a, y, v) ∈ P.vintageDomain →
    x.availVintage a y v = P.availVintageRHS x a y v
@[simp, grind =] theorem isAvailUnitsBalanced_iff (P : VintageProgram A F K B)
    (x : VintagePlan A F K B) :
    P.IsAvailUnitsBalanced x ↔
      ∀ a ∈ P.vintageInvAssets, ∀ y ∈ P.years, ∀ v ∈ P.vintages,
        (a, y, v) ∈ P.vintageDomain → x.availVintage a y v = P.availVintageRHS x a y v := by rfl

/-- Vintage available-units balance constraint over active triples (`v < i ≤ y` window). -/
def IsStrictAvailUnitsBalanced (P : VintageProgram A F K B) (x : VintagePlan A F K B) : Prop :=
  ∀ a ∈ P.vintageInvAssets, ∀ y ∈ P.years, ∀ v ∈ P.vintages, (a, y, v) ∈ P.vintageDomain →
    x.availVintage a y v = P.strictAvailVintageRHS x a y v
@[simp, grind =] theorem isStrictAvailUnitsBalanced_iff (P : VintageProgram A F K B)
    (x : VintagePlan A F K B) :
    P.IsStrictAvailUnitsBalanced x ↔
      ∀ a ∈ P.vintageInvAssets, ∀ y ∈ P.years, ∀ v ∈ P.vintages,
        (a, y, v) ∈ P.vintageDomain →
          x.availVintage a y v = P.strictAvailVintageRHS x a y v := by rfl

/-- Structural constraint feasibility for the vintage formulation with general decommissioning. -/
def IsConstraintFeasible (P : VintageProgram A F K B) (x : VintagePlan A F K B) : Prop :=
  P.IsAvailUnitsBalanced x ∧ P.IsCapacityFeasible x ∧ P.IsInactiveFlowZero x
@[simp, grind =] theorem isConstraintFeasible_iff (P : VintageProgram A F K B)
    (x : VintagePlan A F K B) :
    P.IsConstraintFeasible x ↔
      P.IsAvailUnitsBalanced x ∧ P.IsCapacityFeasible x ∧ P.IsInactiveFlowZero x := by rfl

/-- Structural constraint feasibility for the vintage formulation (`v < i ≤ y` decommissioning). -/
def IsStrictConstraintFeasible (P : VintageProgram A F K B) (x : VintagePlan A F K B) : Prop :=
  P.IsStrictAvailUnitsBalanced x ∧ P.IsCapacityFeasible x ∧ P.IsInactiveFlowZero x
@[simp, grind =] theorem isStrictConstraintFeasible_iff (P : VintageProgram A F K B)
    (x : VintagePlan A F K B) :
    P.IsStrictConstraintFeasible x ↔
      P.IsStrictAvailUnitsBalanced x ∧ P.IsCapacityFeasible x ∧ P.IsInactiveFlowZero x := by rfl

/-- Full LP feasibility for the vintage investment formulation with general decommissioning. -/
def IsLPFeasible (P : VintageProgram A F K B) (x : VintagePlan A F K B) : Prop :=
  P.IsConstraintFeasible x ∧ x.IsNonneg
@[simp, grind =] theorem isLPFeasible_iff (P : VintageProgram A F K B) (x : VintagePlan A F K B) :
    P.IsLPFeasible x ↔ P.IsConstraintFeasible x ∧ x.IsNonneg := by rfl

/-- Full LP feasibility for the vintage formulation with post-commissioning decommissioning. -/
def IsStrictLPFeasible (P : VintageProgram A F K B) (x : VintagePlan A F K B) : Prop :=
  P.IsStrictConstraintFeasible x ∧ x.IsNonneg
@[simp, grind =] theorem isStrictLPFeasible_iff (P : VintageProgram A F K B)
    (x : VintagePlan A F K B) :
    P.IsStrictLPFeasible x ↔ P.IsStrictConstraintFeasible x ∧ x.IsNonneg := by rfl

/-- Optimality of a vintage investment plan under general decommissioning (`v ≤ i ≤ y`). -/
def IsOptimal (P : VintageProgram A F K B) (x : VintagePlan A F K B) : Prop :=
  P.IsLPFeasible x ∧ ∀ z, P.IsLPFeasible z → P.objective x ≤ P.objective z
@[simp, grind =] theorem isOptimal_iff (P : VintageProgram A F K B) (x : VintagePlan A F K B) :
    P.IsOptimal x ↔
      P.IsLPFeasible x ∧ ∀ z, P.IsLPFeasible z → P.objective x ≤ P.objective z := by rfl
/-- Equivalence between general vintage LP optimality and `IsLeast` on feasible objectives. -/
theorem isOptimal_iff_isLeast (P : VintageProgram A F K B) (x : VintagePlan A F K B) :
    P.IsOptimal x ↔
      P.IsLPFeasible x ∧ IsLeast (P.objective '' {z | P.IsLPFeasible z}) (P.objective x) := by
  exact ⟨fun ⟨hx, hmin⟩ ↦ ⟨hx, ⟨x, hx, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; exact hmin z hz⟩,
    fun ⟨hx, _, hlb⟩ ↦ ⟨hx, fun z hz ↦ hlb ⟨z, hz, rfl⟩⟩⟩

/-- Optimality of a vintage investment plan under post-commissioning decommissioning. -/
def IsStrictOptimal (P : VintageProgram A F K B) (x : VintagePlan A F K B) : Prop :=
  P.IsStrictLPFeasible x ∧ ∀ z, P.IsStrictLPFeasible z → P.objective x ≤ P.objective z
@[simp, grind =] theorem isStrictOptimal_iff (P : VintageProgram A F K B)
    (x : VintagePlan A F K B) :
    P.IsStrictOptimal x ↔
      P.IsStrictLPFeasible x ∧ ∀ z, P.IsStrictLPFeasible z → P.objective x ≤ P.objective z := by rfl
/-- Equivalence between strict vintage LP optimality and `IsLeast` on feasible objectives. -/
theorem isStrictOptimal_iff_isLeast (P : VintageProgram A F K B) (x : VintagePlan A F K B) :
    P.IsStrictOptimal x ↔ P.IsStrictLPFeasible x ∧
      IsLeast (P.objective '' {z | P.IsStrictLPFeasible z}) (P.objective x) := by
  exact ⟨fun ⟨hx, hmin⟩ ↦ ⟨hx, ⟨x, hx, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; exact hmin z hz⟩,
    fun ⟨hx, _, hlb⟩ ↦ ⟨hx, fun z hz ↦ hlb ⟨z, hz, rfl⟩⟩⟩

end DomainWindows
end VintageProgram

/-! ### Compact investment formulation -/

/-- Index sets and techno-economic parameters for the compact multi-year investment linear program,
retaining vintage-tracked available units and fixed costs while using operational-year capacity
and availability profiles without vintage-indexed production flows. -/
structure CompactProgram (A F K B : Type*) where
  /-- Assets contributing to investment cost terms in the objective. -/
  assets : Finset A
  /-- Assets managed under the compact investment method. -/
  compactInvAssets : Finset A
  /-- Producer assets active in operational year `y`. -/
  producerAssets : ℤ → Finset A
  /-- Operational planning horizon years. -/
  years : Finset ℤ
  /-- Candidate investment vintage years. -/
  vintages : Finset ℤ
  /-- Active triples `(a, y, v)` in the compact investment domain. -/
  compactDomain : Finset (A × ℤ × ℤ)
  /-- Energy or commodity flows in the network. -/
  flows : Finset F
  /-- Outgoing flows from producer asset `a` in operational year `y`. -/
  outFlows : A → ℤ → Finset F
  /-- Representative operational periods within year `y`. -/
  repPeriods : ℤ → Finset K
  /-- Time blocks within representative period `k`. -/
  blocks : K → Finset B
  /-- Unit investment cost per unit of capacity for asset `a` in year `y`. -/
  investmentCost : A → ℤ → ℝ
  /-- Nominal capacity per unit of asset `a`. -/
  unitCapacity : A → ℝ
  /-- Annual fixed cost per unit of capacity for asset `a` in year `y` of vintage `v`. -/
  fixedCost : A → ℤ → ℤ → ℝ
  /-- Weight of representative period `k` within its operational year. -/
  rpWeight : K → ℝ
  /-- Variable operational cost per unit of flow `f` in year `y`. -/
  variableCost : F → ℤ → ℝ
  /-- Duration of time block `b`. -/
  duration : B → ℝ
  /-- Pre-existing initial units of asset `a` in operational year `y` of vintage `v`. -/
  initialUnits : A → ℤ → ℤ → ℝ
  /-- Availability factor of asset `a` in representative period `k` and block `b`. -/
  availability : A → K → B → ℝ
  /-- Operational capacity per available unit of asset `a` in year `y`. -/
  capacity : A → ℤ → ℝ

/-- Decision variables for the compact investment formulation. -/
@[ext]
structure CompactPlan (A F K B : Type*) where
  /-- Newly invested units of asset `a` in year `v`. -/
  inv : A → ℤ → ℝ
  /-- Decommissioned units of asset `a` in operational year `i` from vintage `v`. -/
  decomCompact : A → ℤ → ℤ → ℝ
  /-- Available active units of asset `a` in operational year `y` from vintage `v`. -/
  availCompact : A → ℤ → ℤ → ℝ
  /-- Operational flow on `f` in representative period `k` and block `b` without a vintage index. -/
  flow : F → K → B → ℝ

namespace CompactPlan
section Algebra
variable {A F K B : Type*}

/-- Zero compact investment plan with all decision variables identically zero. -/
instance instZero : Zero (CompactPlan A F K B) where zero := ⟨0, 0, 0, 0⟩
/-- Componentwise additive negation on compact investment plans. -/
instance instNeg : Neg (CompactPlan A F K B) where
  neg x := ⟨-x.inv, -x.decomCompact, -x.availCompact, -x.flow⟩
/-- Componentwise addition of compact investment plans. -/
instance instAdd : Add (CompactPlan A F K B) where
  add x y := ⟨x.inv + y.inv, x.decomCompact + y.decomCompact,
    x.availCompact + y.availCompact, x.flow + y.flow⟩
/-- Componentwise subtraction of compact investment plans. -/
instance instSub : Sub (CompactPlan A F K B) where
  sub x y := ⟨x.inv - y.inv, x.decomCompact - y.decomCompact,
    x.availCompact - y.availCompact, x.flow - y.flow⟩
/-- Componentwise real scalar multiplication on compact investment plans. -/
instance instSMulReal : SMul ℝ (CompactPlan A F K B) where
  smul c x := ⟨c • x.inv, c • x.decomCompact, c • x.availCompact, c • x.flow⟩

/-- Additive commutative group structure on compact investment plans. -/
instance instAddCommGroup : AddCommGroup (CompactPlan A F K B) where
  nsmul n x := ⟨n • x.inv, n • x.decomCompact, n • x.availCompact, n • x.flow⟩
  zsmul z x := ⟨z • x.inv, z • x.decomCompact, z • x.availCompact, z • x.flow⟩
  add_assoc _ _ _ := by apply CompactPlan.ext <;> exact add_assoc _ _ _
  zero_add _ := by apply CompactPlan.ext <;> exact zero_add _
  add_zero _ := by apply CompactPlan.ext <;> exact add_zero _
  nsmul_zero _ := by apply CompactPlan.ext <;> exact zero_nsmul _
  nsmul_succ _ _ := by apply CompactPlan.ext <;> exact succ_nsmul _ _
  zsmul_zero' _ := by apply CompactPlan.ext <;> exact SubNegMonoid.zsmul_zero' _
  zsmul_succ' _ _ := by apply CompactPlan.ext <;> exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by apply CompactPlan.ext <;> exact SubNegMonoid.zsmul_neg' _ _
  sub_eq_add_neg _ _ := by apply CompactPlan.ext <;> exact sub_eq_add_neg _ _
  neg_add_cancel _ := by apply CompactPlan.ext <;> exact neg_add_cancel _
  add_comm _ _ := by apply CompactPlan.ext <;> exact add_comm _ _

/-- Real vector space structure on compact investment plans. -/
instance instModuleReal : Module ℝ (CompactPlan A F K B) where
  one_smul _ := by apply CompactPlan.ext <;> exact one_smul ℝ _
  mul_smul c d _ := by apply CompactPlan.ext <;> exact mul_smul c d _
  smul_zero c := by apply CompactPlan.ext <;> exact smul_zero c
  smul_add c _ _ := by apply CompactPlan.ext <;> exact smul_add c _ _
  add_smul c d _ := by apply CompactPlan.ext <;> exact add_smul c d _
  zero_smul _ := by apply CompactPlan.ext <;> exact zero_smul ℝ _

@[simp, grind =] theorem zero_inv : (0 : CompactPlan A F K B).inv = 0 := by rfl
@[simp, grind =] theorem zero_decomCompact : (0 : CompactPlan A F K B).decomCompact = 0 := by rfl
@[simp, grind =] theorem zero_availCompact : (0 : CompactPlan A F K B).availCompact = 0 := by rfl
@[simp, grind =] theorem zero_flow : (0 : CompactPlan A F K B).flow = 0 := by rfl
@[simp, grind =] theorem add_inv (x y : CompactPlan A F K B) : (x + y).inv = x.inv + y.inv := by rfl
@[simp, grind =] theorem add_decomCompact (x y : CompactPlan A F K B) :
    (x + y).decomCompact = x.decomCompact + y.decomCompact := by rfl
@[simp, grind =] theorem add_availCompact (x y : CompactPlan A F K B) :
    (x + y).availCompact = x.availCompact + y.availCompact := by rfl
@[simp, grind =] theorem add_flow (x y : CompactPlan A F K B) :
    (x + y).flow = x.flow + y.flow := by rfl
@[simp, grind =] theorem sub_inv (x y : CompactPlan A F K B) : (x - y).inv = x.inv - y.inv := by rfl
@[simp, grind =] theorem sub_decomCompact (x y : CompactPlan A F K B) :
    (x - y).decomCompact = x.decomCompact - y.decomCompact := by rfl
@[simp, grind =] theorem sub_availCompact (x y : CompactPlan A F K B) :
    (x - y).availCompact = x.availCompact - y.availCompact := by rfl
@[simp, grind =] theorem sub_flow (x y : CompactPlan A F K B) :
    (x - y).flow = x.flow - y.flow := by rfl
@[simp, grind =] theorem neg_inv (x : CompactPlan A F K B) : (-x).inv = -x.inv := by rfl
@[simp, grind =] theorem neg_decomCompact (x : CompactPlan A F K B) :
    (-x).decomCompact = -x.decomCompact := by rfl
@[simp, grind =] theorem neg_availCompact (x : CompactPlan A F K B) :
    (-x).availCompact = -x.availCompact := by rfl
@[simp, grind =] theorem neg_flow (x : CompactPlan A F K B) : (-x).flow = -x.flow := by rfl
@[simp, grind =] theorem smul_inv (c : ℝ) (x : CompactPlan A F K B) :
    (c • x).inv = c • x.inv := by rfl
@[simp, grind =] theorem smul_decomCompact (c : ℝ) (x : CompactPlan A F K B) :
    (c • x).decomCompact = c • x.decomCompact := by rfl
@[simp, grind =] theorem smul_availCompact (c : ℝ) (x : CompactPlan A F K B) :
    (c • x).availCompact = c • x.availCompact := by rfl
@[simp, grind =] theorem smul_flow (c : ℝ) (x : CompactPlan A F K B) :
    (c • x).flow = c • x.flow := by rfl

/-- Componentwise non-negativity of all decision variables in a compact investment plan. -/
def IsNonneg (x : CompactPlan A F K B) : Prop :=
  (∀ a y, 0 ≤ x.inv a y) ∧ (∀ a i v, 0 ≤ x.decomCompact a i v) ∧
    (∀ a y v, 0 ≤ x.availCompact a y v) ∧ (∀ f k b, 0 ≤ x.flow f k b)
@[simp, grind =] theorem isNonneg_iff (x : CompactPlan A F K B) :
    x.IsNonneg ↔ (∀ a y, 0 ≤ x.inv a y) ∧ (∀ a i v, 0 ≤ x.decomCompact a i v) ∧
      (∀ a y v, 0 ≤ x.availCompact a y v) ∧ (∀ f k b, 0 ≤ x.flow f k b) := by rfl
/-- The zero compact investment plan is componentwise non-negative. -/
theorem IsNonneg.zero : (0 : CompactPlan A F K B).IsNonneg := by
  exact ⟨fun _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl⟩
/-- Componentwise non-negativity of compact plans is closed under addition. -/
theorem IsNonneg.add {x y : CompactPlan A F K B} (hx : x.IsNonneg) (hy : y.IsNonneg) :
    (x + y).IsNonneg := by
  exact ⟨fun a yr ↦ add_nonneg (hx.1 a yr) (hy.1 a yr),
    fun a i v ↦ add_nonneg (hx.2.1 a i v) (hy.2.1 a i v),
    fun a yr v ↦ add_nonneg (hx.2.2.1 a yr v) (hy.2.2.1 a yr v),
    fun f k b ↦ add_nonneg (hx.2.2.2 f k b) (hy.2.2.2 f k b)⟩
/-- Componentwise non-negativity of compact plans is preserved by non-negative scaling. -/
theorem IsNonneg.smul {x : CompactPlan A F K B} (hx : x.IsNonneg) {c : ℝ} (hc : 0 ≤ c) :
    (c • x).IsNonneg := by
  exact ⟨fun a yr ↦ mul_nonneg hc (hx.1 a yr), fun a i v ↦ mul_nonneg hc (hx.2.1 a i v),
    fun a yr v ↦ mul_nonneg hc (hx.2.2.1 a yr v), fun f k b ↦ mul_nonneg hc (hx.2.2.2 f k b)⟩

end Algebra
end CompactPlan

namespace CompactProgram
section Objective
variable {A F K B : Type*}

/-- Total investment cost component of the compact investment objective. -/
def invObjective (P : CompactProgram A F K B) (x : CompactPlan A F K B) : ℝ :=
  ∑ a ∈ P.assets, ∑ y ∈ P.years, P.investmentCost a y * P.unitCapacity a * x.inv a y
theorem invObjective_def (P : CompactProgram A F K B) (x : CompactPlan A F K B) :
    P.invObjective x =
      ∑ a ∈ P.assets, ∑ y ∈ P.years, P.investmentCost a y * P.unitCapacity a * x.inv a y := by rfl

/-- Total fixed operation and maintenance cost summed over `(a, y, v) ∈ P.compactDomain`. -/
def fixedObjective (P : CompactProgram A F K B) (x : CompactPlan A F K B) : ℝ :=
  ∑ t ∈ P.compactDomain,
    P.fixedCost t.1 t.2.1 t.2.2 * P.unitCapacity t.1 * x.availCompact t.1 t.2.1 t.2.2
theorem fixedObjective_def (P : CompactProgram A F K B) (x : CompactPlan A F K B) :
    P.fixedObjective x = ∑ t ∈ P.compactDomain,
      P.fixedCost t.1 t.2.1 t.2.2 * P.unitCapacity t.1 * x.availCompact t.1 t.2.1 t.2.2 := by rfl

/-- Total variable operational cost component of the compact investment objective. -/
def varObjective (P : CompactProgram A F K B) (x : CompactPlan A F K B) : ℝ :=
  ∑ f ∈ P.flows, ∑ y ∈ P.years, ∑ k ∈ P.repPeriods y, ∑ b ∈ P.blocks k,
    P.rpWeight k * P.variableCost f y * P.duration b * x.flow f k b
theorem varObjective_def (P : CompactProgram A F K B) (x : CompactPlan A F K B) :
    P.varObjective x =
      ∑ f ∈ P.flows, ∑ y ∈ P.years, ∑ k ∈ P.repPeriods y, ∑ b ∈ P.blocks k,
        P.rpWeight k * P.variableCost f y * P.duration b * x.flow f k b := by rfl

/-- Total system cost objective for the compact investment formulation. -/
def objective (P : CompactProgram A F K B) (x : CompactPlan A F K B) : ℝ :=
  P.invObjective x + P.fixedObjective x + P.varObjective x
theorem objective_def (P : CompactProgram A F K B) (x : CompactPlan A F K B) :
    P.objective x = P.invObjective x + P.fixedObjective x + P.varObjective x := by rfl

@[simp, grind =] theorem invObjective_zero (P : CompactProgram A F K B) :
    P.invObjective 0 = 0 := by simp [invObjective]
@[simp, grind =] theorem invObjective_add (P : CompactProgram A F K B) (x y : CompactPlan A F K B) :
    P.invObjective (x + y) = P.invObjective x + P.invObjective y := by
  simp only [invObjective, CompactPlan.add_inv, Pi.add_apply, mul_add, Finset.sum_add_distrib]
@[simp, grind =] theorem invObjective_smul (P : CompactProgram A F K B) (c : ℝ)
    (x : CompactPlan A F K B) : P.invObjective (c • x) = c * P.invObjective x := by
  simp only [invObjective, CompactPlan.smul_inv, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp, grind =] theorem fixedObjective_zero (P : CompactProgram A F K B) :
    P.fixedObjective 0 = 0 := by simp [fixedObjective]
@[simp, grind =] theorem fixedObjective_add (P : CompactProgram A F K B)
    (x y : CompactPlan A F K B) :
    P.fixedObjective (x + y) = P.fixedObjective x + P.fixedObjective y := by
  simp only [fixedObjective, CompactPlan.add_availCompact, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]
@[simp, grind =] theorem fixedObjective_smul (P : CompactProgram A F K B) (c : ℝ)
    (x : CompactPlan A F K B) : P.fixedObjective (c • x) = c * P.fixedObjective x := by
  simp only [fixedObjective, CompactPlan.smul_availCompact, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp, grind =] theorem varObjective_zero (P : CompactProgram A F K B) :
    P.varObjective 0 = 0 := by simp [varObjective]
@[simp, grind =] theorem varObjective_add (P : CompactProgram A F K B) (x y : CompactPlan A F K B) :
    P.varObjective (x + y) = P.varObjective x + P.varObjective y := by
  simp only [varObjective, CompactPlan.add_flow, Pi.add_apply, mul_add, Finset.sum_add_distrib]
@[simp, grind =] theorem varObjective_smul (P : CompactProgram A F K B) (c : ℝ)
    (x : CompactPlan A F K B) : P.varObjective (c • x) = c * P.varObjective x := by
  simp only [varObjective, CompactPlan.smul_flow, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp, grind =] theorem objective_zero (P : CompactProgram A F K B) :
    P.objective 0 = 0 := by simp [objective]
@[simp, grind =] theorem objective_add (P : CompactProgram A F K B) (x y : CompactPlan A F K B) :
    P.objective (x + y) = P.objective x + P.objective y := by
  simp only [objective, invObjective_add, fixedObjective_add, varObjective_add]; ring
@[simp, grind =] theorem objective_smul (P : CompactProgram A F K B) (c : ℝ)
    (x : CompactPlan A F K B) : P.objective (c • x) = c * P.objective x := by
  simp only [objective, invObjective_smul, fixedObjective_smul, varObjective_smul]; ring
@[simp, grind =] theorem objective_neg (P : CompactProgram A F K B) (x : CompactPlan A F K B) :
    P.objective (-x) = -P.objective x := by
  rw [← neg_one_smul ℝ x, objective_smul, neg_one_mul]
@[simp, grind =] theorem objective_sub (P : CompactProgram A F K B) (x y : CompactPlan A F K B) :
    P.objective (x - y) = P.objective x - P.objective y := by
  rw [sub_eq_add_neg, objective_add, objective_neg, sub_eq_add_neg]

/-- Bundled `ℝ`-linear objective functional for the compact investment formulation. -/
noncomputable def objectiveLinearMap (P : CompactProgram A F K B) :
    CompactPlan A F K B →ₗ[ℝ] ℝ where
  toFun := P.objective
  map_add' := P.objective_add
  map_smul' c x := by simp [objective_smul]
@[simp, grind =] theorem objectiveLinearMap_apply (P : CompactProgram A F K B)
    (x : CompactPlan A F K B) : P.objectiveLinearMap x = P.objective x := by rfl

end Objective

section Constraints
variable {A F K B : Type*} [DecidableEq A]

/-- Post-commissioning decommissioning window `{i ∈ P.years | (v < i ∧ i ≤ y) ∧ (a, i, v) ∈ D}`. -/
def decomCompactWindow (P : CompactProgram A F K B) (a : A) (y v : ℤ) : Finset ℤ :=
  {i ∈ P.years | (v < i ∧ i ≤ y) ∧ (a, i, v) ∈ P.compactDomain}
theorem decomCompactWindow_def (P : CompactProgram A F K B) (a : A) (y v : ℤ) :
    P.decomCompactWindow a y v =
      {i ∈ P.years | (v < i ∧ i ≤ y) ∧ (a, i, v) ∈ P.compactDomain} := by rfl
@[simp, grind =] theorem mem_decomCompactWindow {P : CompactProgram A F K B} {a : A} {y v i : ℤ} :
    i ∈ P.decomCompactWindow a y v ↔
      i ∈ P.years ∧ (v < i ∧ i ≤ y) ∧ (a, i, v) ∈ P.compactDomain := by
  exact Finset.mem_filter

/-- Right-hand side of the compact available-units balance identity for `(a, y, v)`. -/
def availCompactRHS (P : CompactProgram A F K B) (x : CompactPlan A F K B)
    (a : A) (y v : ℤ) : ℝ :=
  P.initialUnits a y v + x.inv a v - ∑ i ∈ P.decomCompactWindow a y v, x.decomCompact a i v
theorem availCompactRHS_def (P : CompactProgram A F K B) (x : CompactPlan A F K B)
    (a : A) (y v : ℤ) :
    P.availCompactRHS x a y v = P.initialUnits a y v + x.inv a v -
      ∑ i ∈ P.decomCompactWindow a y v, x.decomCompact a i v := by rfl
/-- Affine-combination preservation for the compact available-units right-hand side. -/
theorem availCompactRHS_combo (P : CompactProgram A F K B) (x z : CompactPlan A F K B)
    {c₁ c₂ : ℝ} (hc : c₁ + c₂ = 1) (a : A) (y v : ℤ) :
    P.availCompactRHS (c₁ • x + c₂ • z) a y v =
      c₁ * P.availCompactRHS x a y v + c₂ * P.availCompactRHS z a y v := by
  simp only [availCompactRHS, CompactPlan.add_inv, CompactPlan.smul_inv,
    CompactPlan.add_decomCompact, CompactPlan.smul_decomCompact, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  conv_lhs => rw [← one_mul (P.initialUnits a y v), ← hc]
  ring

/-- Available-units balance constraint for compact-investment assets across active triples. -/
def IsAvailUnitsBalanced (P : CompactProgram A F K B) (x : CompactPlan A F K B) : Prop :=
  ∀ a ∈ P.compactInvAssets, ∀ y ∈ P.years, ∀ v ∈ P.vintages, (a, y, v) ∈ P.compactDomain →
    x.availCompact a y v = P.availCompactRHS x a y v
@[simp, grind =] theorem isAvailUnitsBalanced_iff (P : CompactProgram A F K B)
    (x : CompactPlan A F K B) :
    P.IsAvailUnitsBalanced x ↔
      ∀ a ∈ P.compactInvAssets, ∀ y ∈ P.years, ∀ v ∈ P.vintages,
        (a, y, v) ∈ P.compactDomain → x.availCompact a y v = P.availCompactRHS x a y v := by rfl

/-- Active vintages `v ∈ P.vintages` for asset `a` in operational year `y` under `compactDomain`. -/
def activeVintages (P : CompactProgram A F K B) (a : A) (y : ℤ) : Finset ℤ :=
  {v ∈ P.vintages | (a, y, v) ∈ P.compactDomain}
theorem activeVintages_def (P : CompactProgram A F K B) (a : A) (y : ℤ) :
    P.activeVintages a y = {v ∈ P.vintages | (a, y, v) ∈ P.compactDomain} := by rfl
@[simp, grind =] theorem mem_activeVintages {P : CompactProgram A F K B} {a : A} {y v : ℤ} :
    v ∈ P.activeVintages a y ↔ v ∈ P.vintages ∧ (a, y, v) ∈ P.compactDomain := by
  exact Finset.mem_filter

/-- Aggregated capacity right-hand side summing capacity contributions over `activeVintages`. -/
def compactCapRHS (P : CompactProgram A F K B) (x : CompactPlan A F K B)
    (a : A) (y : ℤ) (k : K) (b : B) : ℝ :=
  ∑ v ∈ P.activeVintages a y, P.availability a k b * P.capacity a y * x.availCompact a y v
theorem compactCapRHS_def (P : CompactProgram A F K B) (x : CompactPlan A F K B)
    (a : A) (y : ℤ) (k : K) (b : B) :
    P.compactCapRHS x a y k b = ∑ v ∈ P.activeVintages a y,
      P.availability a k b * P.capacity a y * x.availCompact a y v := by rfl
/-- Factors operational availability and capacity out of the compact capacity right-hand side. -/
theorem compactCapRHS_eq_mul_sum (P : CompactProgram A F K B) (x : CompactPlan A F K B)
    (a : A) (y : ℤ) (k : K) (b : B) :
    P.compactCapRHS x a y k b = P.availability a k b * P.capacity a y *
      ∑ v ∈ P.activeVintages a y, x.availCompact a y v := by
  rw [compactCapRHS_def, Finset.mul_sum]
@[simp, grind =] theorem compactCapRHS_zero (P : CompactProgram A F K B)
    (a : A) (y : ℤ) (k : K) (b : B) : P.compactCapRHS 0 a y k b = 0 := by simp [compactCapRHS]
@[simp, grind =] theorem compactCapRHS_add (P : CompactProgram A F K B)
    (x z : CompactPlan A F K B) (a : A) (y : ℤ) (k : K) (b : B) :
    P.compactCapRHS (x + z) a y k b =
      P.compactCapRHS x a y k b + P.compactCapRHS z a y k b := by
  simp only [compactCapRHS, CompactPlan.add_availCompact, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]
@[simp, grind =] theorem compactCapRHS_smul (P : CompactProgram A F K B) (c : ℝ)
    (x : CompactPlan A F K B) (a : A) (y : ℤ) (k : K) (b : B) :
    P.compactCapRHS (c • x) a y k b = c * P.compactCapRHS x a y k b := by
  simp only [compactCapRHS, CompactPlan.smul_availCompact, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Producer capacity constraint bounding vintage-free outgoing flows by `compactCapRHS`. -/
def IsCapacityFeasible (P : CompactProgram A F K B) (x : CompactPlan A F K B) : Prop :=
  ∀ y ∈ P.years, ∀ a ∈ P.compactInvAssets, a ∈ P.producerAssets y →
    ∀ k ∈ P.repPeriods y, ∀ b ∈ P.blocks k,
      (∑ f ∈ P.outFlows a y, x.flow f k b) ≤ P.compactCapRHS x a y k b
@[simp, grind =] theorem isCapacityFeasible_iff (P : CompactProgram A F K B)
    (x : CompactPlan A F K B) :
    P.IsCapacityFeasible x ↔
      ∀ y ∈ P.years, ∀ a ∈ P.compactInvAssets, a ∈ P.producerAssets y →
        ∀ k ∈ P.repPeriods y, ∀ b ∈ P.blocks k,
          (∑ f ∈ P.outFlows a y, x.flow f k b) ≤ P.compactCapRHS x a y k b := by rfl
/-- Rewrites `IsCapacityFeasible` using the intersected compact producer asset set. -/
theorem isCapacityFeasible_iff_inter (P : CompactProgram A F K B) (x : CompactPlan A F K B) :
    P.IsCapacityFeasible x ↔
      ∀ y ∈ P.years, ∀ a ∈ P.compactInvAssets ∩ P.producerAssets y,
        ∀ k ∈ P.repPeriods y, ∀ b ∈ P.blocks k,
          (∑ f ∈ P.outFlows a y, x.flow f k b) ≤ P.compactCapRHS x a y k b := by
  simp only [isCapacityFeasible_iff, Finset.mem_inter, and_imp]

/-- Structural constraint feasibility for the compact investment formulation. -/
def IsConstraintFeasible (P : CompactProgram A F K B) (x : CompactPlan A F K B) : Prop :=
  P.IsAvailUnitsBalanced x ∧ P.IsCapacityFeasible x
@[simp, grind =] theorem isConstraintFeasible_iff (P : CompactProgram A F K B)
    (x : CompactPlan A F K B) :
    P.IsConstraintFeasible x ↔ P.IsAvailUnitsBalanced x ∧ P.IsCapacityFeasible x := by rfl

/-- Full LP feasibility for the compact investment formulation. -/
def IsLPFeasible (P : CompactProgram A F K B) (x : CompactPlan A F K B) : Prop :=
  P.IsConstraintFeasible x ∧ x.IsNonneg
@[simp, grind =] theorem isLPFeasible_iff (P : CompactProgram A F K B) (x : CompactPlan A F K B) :
    P.IsLPFeasible x ↔ P.IsConstraintFeasible x ∧ x.IsNonneg := by rfl

/-- Optimality of a compact investment plan among all LP-feasible compact plans. -/
def IsOptimal (P : CompactProgram A F K B) (x : CompactPlan A F K B) : Prop :=
  P.IsLPFeasible x ∧ ∀ z, P.IsLPFeasible z → P.objective x ≤ P.objective z
@[simp, grind =] theorem isOptimal_iff (P : CompactProgram A F K B) (x : CompactPlan A F K B) :
    P.IsOptimal x ↔
      P.IsLPFeasible x ∧ ∀ z, P.IsLPFeasible z → P.objective x ≤ P.objective z := by rfl
/-- Equivalence between compact LP optimality and `IsLeast` on the feasible objective image. -/
theorem isOptimal_iff_isLeast (P : CompactProgram A F K B) (x : CompactPlan A F K B) :
    P.IsOptimal x ↔
      P.IsLPFeasible x ∧ IsLeast (P.objective '' {z | P.IsLPFeasible z}) (P.objective x) := by
  exact ⟨fun ⟨hx, hmin⟩ ↦ ⟨hx, ⟨x, hx, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; exact hmin z hz⟩,
    fun ⟨hx, _, hlb⟩ ↦ ⟨hx, fun z hz ↦ hlb ⟨z, hz, rfl⟩⟩⟩

end Constraints
end CompactProgram

/-! ### Conversion efficiency dispatch specification -/

/-- Single-period conversion asset dispatch specification across active vintages, comparing exact
vintage-specific conversion efficiencies against uniform compact efficiency approximations. -/
structure VintageConversionSpec where
  /-- Active commissioning vintages available for conversion dispatch. -/
  activeVintages : Finset ℤ
  /-- Maximum input capacity of active vintage `v`. -/
  vintageCap : ℤ → ℝ
  /-- Conversion efficiency (output per unit of input) of vintage `v`. -/
  vintageEff : ℤ → ℝ
  /-- Cost per unit of input energy consumed. -/
  inputUnitCost : ℝ
  /-- Required conversion output demand. -/
  outputDemand : ℝ

namespace VintageConversionSpec

/-- Total conversion output generated by vintage-indexed input dispatch `u`. -/
def vintageOutput (S : VintageConversionSpec) (u : ℤ → ℝ) : ℝ :=
  ∑ v ∈ S.activeVintages, S.vintageEff v * u v
theorem vintageOutput_def (S : VintageConversionSpec) (u : ℤ → ℝ) :
    S.vintageOutput u = ∑ v ∈ S.activeVintages, S.vintageEff v * u v := by rfl

/-- Total input energy consumed across all active vintages under dispatch `u`. -/
def vintageInputTotal (S : VintageConversionSpec) (u : ℤ → ℝ) : ℝ :=
  ∑ v ∈ S.activeVintages, u v
theorem vintageInputTotal_def (S : VintageConversionSpec) (u : ℤ → ℝ) :
    S.vintageInputTotal u = ∑ v ∈ S.activeVintages, u v := by rfl

/-- Total input cost incurred by vintage-indexed dispatch `u`. -/
def vintageCost (S : VintageConversionSpec) (u : ℤ → ℝ) : ℝ :=
  S.inputUnitCost * S.vintageInputTotal u
theorem vintageCost_def (S : VintageConversionSpec) (u : ℤ → ℝ) :
    S.vintageCost u = S.inputUnitCost * S.vintageInputTotal u := by rfl

/-- Feasibility of a vintage-indexed conversion dispatch `u`. -/
def IsVintageDispatchFeasible (S : VintageConversionSpec) (u : ℤ → ℝ) : Prop :=
  (∀ v ∈ S.activeVintages, 0 ≤ u v ∧ u v ≤ S.vintageCap v) ∧
    S.outputDemand ≤ S.vintageOutput u
@[simp, grind =] theorem isVintageDispatchFeasible_iff (S : VintageConversionSpec) (u : ℤ → ℝ) :
    S.IsVintageDispatchFeasible u ↔
      (∀ v ∈ S.activeVintages, 0 ≤ u v ∧ u v ≤ S.vintageCap v) ∧
        S.outputDemand ≤ S.vintageOutput u := by rfl

/-- Optimality of a vintage-indexed conversion dispatch `u` among feasible vintage dispatches. -/
def IsVintageDispatchOptimal (S : VintageConversionSpec) (u : ℤ → ℝ) : Prop :=
  S.IsVintageDispatchFeasible u ∧
    ∀ w, S.IsVintageDispatchFeasible w → S.vintageCost u ≤ S.vintageCost w
@[simp, grind =] theorem isVintageDispatchOptimal_iff (S : VintageConversionSpec) (u : ℤ → ℝ) :
    S.IsVintageDispatchOptimal u ↔ S.IsVintageDispatchFeasible u ∧
      ∀ w, S.IsVintageDispatchFeasible w → S.vintageCost u ≤ S.vintageCost w := by rfl
/-- Equivalence between vintage dispatch optimality and `IsLeast` on feasible vintage costs. -/
theorem isVintageDispatchOptimal_iff_isLeast (S : VintageConversionSpec) (u : ℤ → ℝ) :
    S.IsVintageDispatchOptimal u ↔ S.IsVintageDispatchFeasible u ∧
      IsLeast (S.vintageCost '' {w | S.IsVintageDispatchFeasible w}) (S.vintageCost u) := by
  exact ⟨fun ⟨hu, hmin⟩ ↦ ⟨hu, ⟨u, hu, rfl⟩, by rintro _ ⟨w, hw, rfl⟩; exact hmin w hw⟩,
    fun ⟨hu, _, hlb⟩ ↦ ⟨hu, fun w hw ↦ hlb ⟨w, hw, rfl⟩⟩⟩

/-- Aggregate input capacity summed across all active vintages for compact dispatch. -/
def compactCapTotal (S : VintageConversionSpec) : ℝ :=
  ∑ v ∈ S.activeVintages, S.vintageCap v
theorem compactCapTotal_def (S : VintageConversionSpec) :
    S.compactCapTotal = ∑ v ∈ S.activeVintages, S.vintageCap v := by rfl

/-- Conversion output under a single uniform compact efficiency `eff` on aggregate input. -/
def compactOutput (eff : ℝ) (totalIn : ℝ) : ℝ := eff * totalIn
theorem compactOutput_def (eff : ℝ) (totalIn : ℝ) : compactOutput eff totalIn = eff * totalIn := by
  rfl
@[simp, grind =] theorem compactOutput_apply (eff : ℝ) (totalIn : ℝ) :
    compactOutput eff totalIn = eff * totalIn := by rfl

/-- Total input cost under aggregate compact input `totalIn`. -/
def compactCost (S : VintageConversionSpec) (totalIn : ℝ) : ℝ := S.inputUnitCost * totalIn
theorem compactCost_def (S : VintageConversionSpec) (totalIn : ℝ) :
    S.compactCost totalIn = S.inputUnitCost * totalIn := by rfl

/-- Feasibility of aggregate input `totalIn` under a single compact conversion efficiency `eff`. -/
def IsCompactDispatchFeasible (S : VintageConversionSpec) (eff : ℝ) (totalIn : ℝ) : Prop :=
  0 ≤ totalIn ∧ totalIn ≤ S.compactCapTotal ∧ S.outputDemand ≤ eff * totalIn
@[simp, grind =] theorem isCompactDispatchFeasible_iff (S : VintageConversionSpec) (eff : ℝ)
    (totalIn : ℝ) :
    S.IsCompactDispatchFeasible eff totalIn ↔
      0 ≤ totalIn ∧ totalIn ≤ S.compactCapTotal ∧ S.outputDemand ≤ eff * totalIn := by rfl

/-- Optimality of aggregate input `totalIn` among feasible compact dispatches. -/
def IsCompactDispatchOptimal (S : VintageConversionSpec) (eff : ℝ) (totalIn : ℝ) : Prop :=
  S.IsCompactDispatchFeasible eff totalIn ∧
    ∀ z, S.IsCompactDispatchFeasible eff z → S.compactCost totalIn ≤ S.compactCost z
@[simp, grind =] theorem isCompactDispatchOptimal_iff (S : VintageConversionSpec) (eff : ℝ)
    (totalIn : ℝ) :
    S.IsCompactDispatchOptimal eff totalIn ↔ S.IsCompactDispatchFeasible eff totalIn ∧
      ∀ z, S.IsCompactDispatchFeasible eff z → S.compactCost totalIn ≤ S.compactCost z := by rfl
/-- Equivalence between compact dispatch optimality and `IsLeast` on feasible compact costs. -/
theorem isCompactDispatchOptimal_iff_isLeast (S : VintageConversionSpec) (eff : ℝ)
    (totalIn : ℝ) :
    S.IsCompactDispatchOptimal eff totalIn ↔
      S.IsCompactDispatchFeasible eff totalIn ∧
        IsLeast (S.compactCost '' {z | S.IsCompactDispatchFeasible eff z})
          (S.compactCost totalIn) := by
  exact ⟨fun ⟨ht, hmin⟩ ↦ ⟨ht, ⟨totalIn, ht, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; exact hmin z hz⟩,
    fun ⟨ht, _, hlb⟩ ↦ ⟨ht, fun z hz ↦ hlb ⟨z, hz, rfl⟩⟩⟩

end VintageConversionSpec

end Papers.arxiv_2505_00379
