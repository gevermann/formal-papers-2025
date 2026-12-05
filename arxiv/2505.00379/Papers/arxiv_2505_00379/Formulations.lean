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
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Papers.arxiv_2505_00379.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polyhedral Convexity, Aggregation Equivalence, and Lifetime Reductions

This module establishes the structural relationships among the simple, vintage, and compact
multi-year energy investment linear programs under standard Lean axioms (`arXiv:2505.00379v1`):

1. **Polyhedral convexity**: Feasible and optimal solution sets of `SimpleProgram`,
   `VintageProgram` (general and post-commissioning windows), and `CompactProgram` are convex.
2. **Vintage-compact aggregation and disaggregation**: `CompactProgram.toVintageProgram`,
   `aggregateVintagePlan`, and `disaggregateCompactPlan` preserve LP feasibility and objective
   value, equating feasible objective images, optimal `sInf` values, and optimal solution sets.
3. **Same-year decommissioning absorption**: `VintageProgram.absorbSameYearDecom` absorbs
   commissioning-year decommissioning into reduced net investment without increasing system cost.
4. **Rolling-window reductions and separation**: `SimpleProgram.toLifetimeCompactProgram` and
   `projectCompactPlan` give exact reductions under zero decommissioning or horizon-spanning
   lifetimes, paired with multi-asset non-vacuity and early-decommissioning separation witnesses.

## Main declarations

* `Papers.arxiv_2505_00379.SimpleProgram.convex_isConstraintFeasible`, `convex_isLPFeasible`,
  `convex_isOptimal`; `VintageProgram.convex_isConstraintFeasible`, `convex_isLPFeasible`,
  `convex_isOptimal`, `convex_isStrictConstraintFeasible`, `convex_isStrictLPFeasible`,
  `convex_isStrictOptimal`; `CompactProgram.convex_isConstraintFeasible`, `convex_isLPFeasible`,
  `convex_isOptimal`.
* `Papers.arxiv_2505_00379.CompactProgram.toVintageProgram`, `aggregateVintagePlan`,
  `disaggregateCompactPlan`, `image_objective_toVintageProgram_eq`,
  `sInf_objective_toVintageProgram_eq`, `isOptimal_iff_exists_isStrictOptimal`.
* `Papers.arxiv_2505_00379.VintageProgram.absorbSameYearDecom`,
  `isStrictLPFeasible_absorbSameYearDecom`, `objective_absorbSameYearDecom_le`.
* `Papers.arxiv_2505_00379.SimpleProgram.toLifetimeCompactProgram`, `projectCompactPlan`,
  `isConstraintFeasible_projectCompactPlan_zero`,
  `isConstraintFeasible_projectCompactPlan_horizon`.
* `Papers.arxiv_2505_00379.twoAssetBenchmarkProgram`, `earlyDecomSimpleProgram`.

## Source correspondence

* Section 2.1, Equations (1)–(3) (lines 59–93): `SimpleProgram` convexity, rolling-window
  reductions, and early-decommissioning separation `earlyDecomSimple_availRHS_year3_eq_neg_one`.
* Section 2.2 (lines 95–125): `VintageProgram` convexity and `VintageProgram.absorbSameYearDecom`.
* Section 2.3, Equations (4)–(6) (lines 126–151): `CompactProgram` convexity, `toVintageProgram`,
  `aggregateVintagePlan`, `disaggregateCompactPlan`, and optimality equivalence theorems.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_00379

/-! ### Polyhedral convexity of feasible and optimal sets -/

private theorem convex_minimizers_of_linearMap {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (L : E →ₗ[ℝ] ℝ) {S : Set E} (hS : Convex ℝ S) :
    Convex ℝ {x | x ∈ S ∧ ∀ z, z ∈ S → L x ≤ L z} := by
  rw [convex_iff_add_mem]
  rintro x ⟨hxS, hxMin⟩ y ⟨hyS, hyMin⟩ c₁ c₂ hc₁ hc₂ hc
  refine ⟨convex_iff_add_mem.mp hS hxS hyS hc₁ hc₂ hc, fun z hzS ↦ ?_⟩
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  calc c₁ * L x + c₂ * L y
      ≤ c₁ * L z + c₂ * L z := add_le_add
        (mul_le_mul_of_nonneg_left (hxMin z hzS) hc₁)
        (mul_le_mul_of_nonneg_left (hyMin z hzS) hc₂)
    _ = (c₁ + c₂) * L z := by ring
    _ = L z := by rw [hc, one_mul]

namespace SimplePlan
variable {A F K B : Type*}

/-- The componentwise non-negativity cone of simple investment plans is convex over `ℝ`. -/
theorem convex_isNonneg : Convex ℝ {x : SimplePlan A F K B | x.IsNonneg} := by
  rw [convex_iff_add_mem]; intro _ hx _ hy _ _ hc₁ hc₂ _; exact (hx.smul hc₁).add (hy.smul hc₂)

end SimplePlan

namespace SimpleProgram
variable {A F K B : Type*} (P : SimpleProgram A F K B)

/-- The affine subspace of available-unit-balanced simple plans is convex over `ℝ`. -/
theorem convex_isAvailUnitsBalanced :
    Convex ℝ {x : SimplePlan A F K B | P.IsAvailUnitsBalanced x} := by
  rw [convex_iff_add_mem]; intro x hx y hy _ _ _ _ hc
  rw [Set.mem_ofPred_eq, isAvailUnitsBalanced_iff] at hx hy ⊢; intro a ha yr hyr
  simp only [SimplePlan.add_availSimple, SimplePlan.smul_availSimple, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, hx a ha yr hyr, hy a ha yr hyr, P.availSimpleRHS_combo x y hc a yr]

/-- The halfspace intersection of capacity-feasible simple plans is convex over `ℝ`. -/
theorem convex_isCapacityFeasible : Convex ℝ {x : SimplePlan A F K B | P.IsCapacityFeasible x} := by
  rw [convex_iff_add_mem]; intro x hx y hy c₁ c₂ hc₁ hc₂ _
  rw [Set.mem_ofPred_eq, isCapacityFeasible_iff] at hx hy ⊢; intro yr hyr a ha hp k hk b hb
  simp only [SimplePlan.add_flow, SimplePlan.smul_flow, SimplePlan.add_availSimple,
    SimplePlan.smul_availSimple, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left (hx yr hyr a ha hp k hk b hb) hc₁)
    (mul_le_mul_of_nonneg_left (hy yr hyr a ha hp k hk b hb) hc₂)) (by linarith)

/-- The set of structurally constraint-feasible simple plans is convex over `ℝ`. -/
theorem convex_isConstraintFeasible :
    Convex ℝ {x : SimplePlan A F K B | P.IsConstraintFeasible x} := by
  convert P.convex_isAvailUnitsBalanced.inter P.convex_isCapacityFeasible using 1
  ext x; exact P.isConstraintFeasible_iff x

/-- The polyhedron of LP-feasible simple plans is convex over `ℝ`. -/
theorem convex_isLPFeasible : Convex ℝ {x : SimplePlan A F K B | P.IsLPFeasible x} := by
  convert P.convex_isConstraintFeasible.inter SimplePlan.convex_isNonneg using 1
  ext x; exact P.isLPFeasible_iff x

/-- The set of optimal simple investment plans is convex over `ℝ`. -/
theorem convex_isOptimal : Convex ℝ {x : SimplePlan A F K B | P.IsOptimal x} := by
  convert convex_minimizers_of_linearMap P.objectiveLinearMap P.convex_isLPFeasible using 1
  ext x; simp only [Set.mem_ofPred_eq, isOptimal_iff, objectiveLinearMap_apply]

end SimpleProgram

namespace VintagePlan
variable {A F K B : Type*}

/-- The componentwise non-negativity cone of vintage investment plans is convex over `ℝ`. -/
theorem convex_isNonneg : Convex ℝ {x : VintagePlan A F K B | x.IsNonneg} := by
  rw [convex_iff_add_mem]; intro _ hx _ hy _ _ hc₁ hc₂ _; exact (hx.smul hc₁).add (hy.smul hc₂)

end VintagePlan

namespace VintageProgram
section ConvexFlow
variable {A F K B : Type*} (P : VintageProgram A F K B)

/-- The halfspace intersection of capacity-feasible vintage plans is convex over `ℝ`. -/
theorem convex_isCapacityFeasible :
    Convex ℝ {x : VintagePlan A F K B | P.IsCapacityFeasible x} := by
  rw [convex_iff_add_mem]; intro x hx y hy c₁ c₂ hc₁ hc₂ _
  rw [Set.mem_ofPred_eq, isCapacityFeasible_iff] at hx hy ⊢
  intro yr hyr a ha hp v hv hdom k hk b hb
  simp only [VintagePlan.add_flowVintage, VintagePlan.smul_flowVintage,
    VintagePlan.add_availVintage, VintagePlan.smul_availVintage, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left (hx yr hyr a ha hp v hv hdom k hk b hb) hc₁)
    (mul_le_mul_of_nonneg_left (hy yr hyr a ha hp v hv hdom k hk b hb) hc₂)) (by linarith)

/-- The subspace of vintage plans vanishing on inactive `(a, y, v)` triples is convex over `ℝ`. -/
theorem convex_isInactiveFlowZero :
    Convex ℝ {x : VintagePlan A F K B | P.IsInactiveFlowZero x} := by
  rw [convex_iff_add_mem]; intro x hx y hy _ _ _ _ _
  rw [Set.mem_ofPred_eq, isInactiveFlowZero_iff] at hx hy ⊢
  intro yr hyr a ha hp v hv hndom k hk b hb f hf
  simp only [VintagePlan.add_flowVintage, VintagePlan.smul_flowVintage, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, hx yr hyr a ha hp v hv hndom k hk b hb f hf,
    hy yr hyr a ha hp v hv hndom k hk b hb f hf, mul_zero, add_zero]

end ConvexFlow

section ConvexFull
variable {A F K B : Type*} [DecidableEq A] (P : VintageProgram A F K B)

/-- The affine subspace of available-unit-balanced vintage plans (`v ≤ i ≤ y`) is convex. -/
theorem convex_isAvailUnitsBalanced :
    Convex ℝ {x : VintagePlan A F K B | P.IsAvailUnitsBalanced x} := by
  rw [convex_iff_add_mem]; intro x hx y hy _ _ _ _ hc
  rw [Set.mem_ofPred_eq, isAvailUnitsBalanced_iff] at hx hy ⊢; intro a ha yr hyr v hv hdom
  simp only [VintagePlan.add_availVintage, VintagePlan.smul_availVintage, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, hx a ha yr hyr v hv hdom, hy a ha yr hyr v hv hdom,
    P.availVintageRHS_combo x y hc a yr v]

/-- The affine subspace of post-commissioning balanced vintage plans (`v < i ≤ y`) is convex. -/
theorem convex_isStrictAvailUnitsBalanced :
    Convex ℝ {x : VintagePlan A F K B | P.IsStrictAvailUnitsBalanced x} := by
  rw [convex_iff_add_mem]; intro x hx y hy _ _ _ _ hc
  rw [Set.mem_ofPred_eq, isStrictAvailUnitsBalanced_iff] at hx hy ⊢; intro a ha yr hyr v hv hdom
  simp only [VintagePlan.add_availVintage, VintagePlan.smul_availVintage, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, hx a ha yr hyr v hv hdom, hy a ha yr hyr v hv hdom,
    P.strictAvailVintageRHS_combo x y hc a yr v]

/-- The set of constraint-feasible vintage plans (`v ≤ i ≤ y`) is convex over `ℝ`. -/
theorem convex_isConstraintFeasible :
    Convex ℝ {x : VintagePlan A F K B | P.IsConstraintFeasible x} := by
  convert P.convex_isAvailUnitsBalanced.inter
    (P.convex_isCapacityFeasible.inter P.convex_isInactiveFlowZero) using 1
  ext x; exact P.isConstraintFeasible_iff x

/-- The set of post-commissioning constraint-feasible vintage plans (`v < i ≤ y`) is convex. -/
theorem convex_isStrictConstraintFeasible :
    Convex ℝ {x : VintagePlan A F K B | P.IsStrictConstraintFeasible x} := by
  convert P.convex_isStrictAvailUnitsBalanced.inter
    (P.convex_isCapacityFeasible.inter P.convex_isInactiveFlowZero) using 1
  ext x; exact P.isStrictConstraintFeasible_iff x

/-- The polyhedron of LP-feasible vintage plans (`v ≤ i ≤ y`) is convex over `ℝ`. -/
theorem convex_isLPFeasible : Convex ℝ {x : VintagePlan A F K B | P.IsLPFeasible x} := by
  convert P.convex_isConstraintFeasible.inter VintagePlan.convex_isNonneg using 1
  ext x; exact P.isLPFeasible_iff x

/-- The polyhedron of post-commissioning LP-feasible vintage plans (`v < i ≤ y`) is convex. -/
theorem convex_isStrictLPFeasible :
    Convex ℝ {x : VintagePlan A F K B | P.IsStrictLPFeasible x} := by
  convert P.convex_isStrictConstraintFeasible.inter VintagePlan.convex_isNonneg using 1
  ext x; exact P.isStrictLPFeasible_iff x

/-- The set of optimal vintage plans (`v ≤ i ≤ y`) is convex over `ℝ`. -/
theorem convex_isOptimal : Convex ℝ {x : VintagePlan A F K B | P.IsOptimal x} := by
  convert convex_minimizers_of_linearMap P.objectiveLinearMap P.convex_isLPFeasible using 1
  ext x; simp only [Set.mem_ofPred_eq, isOptimal_iff, objectiveLinearMap_apply]

/-- The set of post-commissioning optimal vintage plans (`v < i ≤ y`) is convex over `ℝ`. -/
theorem convex_isStrictOptimal : Convex ℝ {x : VintagePlan A F K B | P.IsStrictOptimal x} := by
  convert convex_minimizers_of_linearMap P.objectiveLinearMap P.convex_isStrictLPFeasible using 1
  ext x; simp only [Set.mem_ofPred_eq, isStrictOptimal_iff, objectiveLinearMap_apply]

end ConvexFull
end VintageProgram

namespace CompactPlan
variable {A F K B : Type*}

/-- The componentwise non-negativity cone of compact investment plans is convex over `ℝ`. -/
theorem convex_isNonneg : Convex ℝ {x : CompactPlan A F K B | x.IsNonneg} := by
  rw [convex_iff_add_mem]; intro _ hx _ hy _ _ hc₁ hc₂ _; exact (hx.smul hc₁).add (hy.smul hc₂)

end CompactPlan

namespace CompactProgram
section Convexity
variable {A F K B : Type*} [DecidableEq A] (P : CompactProgram A F K B)

/-- The affine subspace of available-unit-balanced compact plans is convex over `ℝ`. -/
theorem convex_isAvailUnitsBalanced :
    Convex ℝ {x : CompactPlan A F K B | P.IsAvailUnitsBalanced x} := by
  rw [convex_iff_add_mem]; intro x hx y hy _ _ _ _ hc
  rw [Set.mem_ofPred_eq, isAvailUnitsBalanced_iff] at hx hy ⊢; intro a ha yr hyr v hv hdom
  simp only [CompactPlan.add_availCompact, CompactPlan.smul_availCompact, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, hx a ha yr hyr v hv hdom, hy a ha yr hyr v hv hdom,
    P.availCompactRHS_combo x y hc a yr v]

/-- The halfspace intersection of capacity-feasible compact plans is convex over `ℝ`. -/
theorem convex_isCapacityFeasible :
    Convex ℝ {x : CompactPlan A F K B | P.IsCapacityFeasible x} := by
  rw [convex_iff_add_mem]; intro x hx y hy c₁ c₂ hc₁ hc₂ _
  rw [Set.mem_ofPred_eq, isCapacityFeasible_iff] at hx hy ⊢; intro yr hyr a ha hp k hk b hb
  simp only [CompactPlan.add_flow, CompactPlan.smul_flow, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    P.compactCapRHS_add, P.compactCapRHS_smul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hx yr hyr a ha hp k hk b hb) hc₁)
    (mul_le_mul_of_nonneg_left (hy yr hyr a ha hp k hk b hb) hc₂)

/-- The set of constraint-feasible compact investment plans is convex over `ℝ`. -/
theorem convex_isConstraintFeasible :
    Convex ℝ {x : CompactPlan A F K B | P.IsConstraintFeasible x} := by
  convert P.convex_isAvailUnitsBalanced.inter P.convex_isCapacityFeasible using 1
  ext x; exact P.isConstraintFeasible_iff x

/-- The polyhedron of LP-feasible compact investment plans is convex over `ℝ`. -/
theorem convex_isLPFeasible : Convex ℝ {x : CompactPlan A F K B | P.IsLPFeasible x} := by
  convert P.convex_isConstraintFeasible.inter CompactPlan.convex_isNonneg using 1
  ext x; exact P.isLPFeasible_iff x

/-- The set of optimal compact investment plans is convex over `ℝ`. -/
theorem convex_isOptimal : Convex ℝ {x : CompactPlan A F K B | P.IsOptimal x} := by
  convert convex_minimizers_of_linearMap P.objectiveLinearMap P.convex_isLPFeasible using 1
  ext x; simp only [Set.mem_ofPred_eq, isOptimal_iff, objectiveLinearMap_apply]

end Convexity

/-! ### Year-homogeneous vintage-compact aggregation and disaggregation -/

section EmbeddingAndAggregation
variable {A F K B : Type*} (P : CompactProgram A F K B)

/-- Canonical embedding of a compact investment program as a vintage investment program whose
operational availability, unit capacity, and variable flow cost are independent of vintage. -/
def toVintageProgram : VintageProgram A F K B :=
  { assets := P.assets, vintageInvAssets := P.compactInvAssets,
    producerAssets := P.producerAssets, years := P.years, vintages := P.vintages,
    vintageDomain := P.compactDomain, flows := P.flows, outFlows := P.outFlows,
    repPeriods := P.repPeriods, blocks := P.blocks, investmentCost := P.investmentCost,
    unitCapacity := P.unitCapacity, fixedCost := P.fixedCost, rpWeight := P.rpWeight,
    variableCost := fun f y _ ↦ P.variableCost f y, duration := P.duration,
    initialUnits := P.initialUnits, availability := fun a _ k b ↦ P.availability a k b,
    capacity := fun a y _ ↦ P.capacity a y }

/-- Definitional unfolding identity for `CompactProgram.toVintageProgram`. -/
theorem toVintageProgram_def :
    P.toVintageProgram =
      { assets := P.assets, vintageInvAssets := P.compactInvAssets,
        producerAssets := P.producerAssets, years := P.years, vintages := P.vintages,
        vintageDomain := P.compactDomain, flows := P.flows, outFlows := P.outFlows,
        repPeriods := P.repPeriods, blocks := P.blocks, investmentCost := P.investmentCost,
        unitCapacity := P.unitCapacity, fixedCost := P.fixedCost, rpWeight := P.rpWeight,
        variableCost := fun f y _ ↦ P.variableCost f y, duration := P.duration,
        initialUnits := P.initialUnits, availability := fun a _ k b ↦ P.availability a k b,
        capacity := fun a y _ ↦ P.capacity a y } := by rfl

@[simp, grind =] theorem toVintageProgram_assets : P.toVintageProgram.assets = P.assets := by rfl
@[simp, grind =] theorem toVintageProgram_vintageInvAssets :
    P.toVintageProgram.vintageInvAssets = P.compactInvAssets := by rfl
@[simp, grind =] theorem toVintageProgram_producerAssets :
    P.toVintageProgram.producerAssets = P.producerAssets := by rfl
@[simp, grind =] theorem toVintageProgram_years : P.toVintageProgram.years = P.years := by rfl
@[simp, grind =] theorem toVintageProgram_vintages :
    P.toVintageProgram.vintages = P.vintages := by rfl
@[simp, grind =] theorem toVintageProgram_vintageDomain :
    P.toVintageProgram.vintageDomain = P.compactDomain := by rfl
@[simp, grind =] theorem toVintageProgram_flows : P.toVintageProgram.flows = P.flows := by rfl
@[simp, grind =] theorem toVintageProgram_outFlows :
    P.toVintageProgram.outFlows = P.outFlows := by rfl
@[simp, grind =] theorem toVintageProgram_repPeriods :
    P.toVintageProgram.repPeriods = P.repPeriods := by rfl
@[simp, grind =] theorem toVintageProgram_blocks : P.toVintageProgram.blocks = P.blocks := by rfl
@[simp, grind =] theorem toVintageProgram_investmentCost :
    P.toVintageProgram.investmentCost = P.investmentCost := by rfl
@[simp, grind =] theorem toVintageProgram_unitCapacity :
    P.toVintageProgram.unitCapacity = P.unitCapacity := by rfl
@[simp, grind =] theorem toVintageProgram_fixedCost :
    P.toVintageProgram.fixedCost = P.fixedCost := by rfl
@[simp, grind =] theorem toVintageProgram_rpWeight :
    P.toVintageProgram.rpWeight = P.rpWeight := by rfl
@[simp, grind =] theorem toVintageProgram_variableCost (f : F) (y v : ℤ) :
    P.toVintageProgram.variableCost f y v = P.variableCost f y := by rfl
@[simp, grind =] theorem toVintageProgram_duration :
    P.toVintageProgram.duration = P.duration := by rfl
@[simp, grind =] theorem toVintageProgram_initialUnits :
    P.toVintageProgram.initialUnits = P.initialUnits := by rfl
@[simp, grind =] theorem toVintageProgram_availability (a : A) (v : ℤ) (k : K) (b : B) :
    P.toVintageProgram.availability a v k b = P.availability a k b := by rfl
@[simp, grind =] theorem toVintageProgram_capacity (a : A) (y v : ℤ) :
    P.toVintageProgram.capacity a y v = P.capacity a y := by rfl

/-- Forward aggregation summing vintage-indexed operational flows across `P.vintages` while
preserving investment, decommissioning, and available-unit trajectories. -/
def aggregateVintagePlan (z : VintagePlan A F K B) : CompactPlan A F K B :=
  { inv := z.inv, decomCompact := z.decomVintage, availCompact := z.availVintage,
    flow := fun f k b ↦ ∑ v ∈ P.vintages, z.flowVintage f k b v }

/-- Definitional unfolding identity for `CompactProgram.aggregateVintagePlan`. -/
theorem aggregateVintagePlan_def (z : VintagePlan A F K B) :
    P.aggregateVintagePlan z =
      { inv := z.inv, decomCompact := z.decomVintage, availCompact := z.availVintage,
        flow := fun f k b ↦ ∑ v ∈ P.vintages, z.flowVintage f k b v } := by rfl

@[simp, grind =] theorem aggregateVintagePlan_inv (z : VintagePlan A F K B) :
    (P.aggregateVintagePlan z).inv = z.inv := by rfl
@[simp, grind =] theorem aggregateVintagePlan_decomCompact (z : VintagePlan A F K B) :
    (P.aggregateVintagePlan z).decomCompact = z.decomVintage := by rfl
@[simp, grind =] theorem aggregateVintagePlan_availCompact (z : VintagePlan A F K B) :
    (P.aggregateVintagePlan z).availCompact = z.availVintage := by rfl
@[simp, grind =] theorem aggregateVintagePlan_flow (z : VintagePlan A F K B) (f : F) (k : K)
    (b : B) :
    (P.aggregateVintagePlan z).flow f k b = ∑ v ∈ P.vintages, z.flowVintage f k b v := by rfl

/-- Forward flow aggregation preserves componentwise non-negativity of decision variables. -/
theorem isNonneg_aggregateVintagePlan {z : VintagePlan A F K B} (hz : z.IsNonneg) :
    (P.aggregateVintagePlan z).IsNonneg := by
  rw [VintagePlan.isNonneg_iff] at hz; rw [CompactPlan.isNonneg_iff]
  exact ⟨hz.1, hz.2.1, hz.2.2.1, fun f k b ↦ Finset.sum_nonneg fun v _ ↦ hz.2.2.2 f k b v⟩

/-- Investment cost is preserved identically under `CompactProgram.aggregateVintagePlan`. -/
theorem invObjective_aggregateVintagePlan (z : VintagePlan A F K B) :
    P.invObjective (P.aggregateVintagePlan z) = P.toVintageProgram.invObjective z := by
  rw [invObjective_def, VintageProgram.invObjective_def, toVintageProgram_assets,
    toVintageProgram_years, toVintageProgram_investmentCost, toVintageProgram_unitCapacity,
    aggregateVintagePlan_inv]

/-- Fixed maintenance cost is preserved under `CompactProgram.aggregateVintagePlan`. -/
theorem fixedObjective_aggregateVintagePlan (z : VintagePlan A F K B) :
    P.fixedObjective (P.aggregateVintagePlan z) = P.toVintageProgram.fixedObjective z := by
  rw [fixedObjective_def, VintageProgram.fixedObjective_def, toVintageProgram_vintageDomain,
    toVintageProgram_fixedCost, toVintageProgram_unitCapacity, aggregateVintagePlan_availCompact]

/-- Variable operational cost of an aggregated plan equals that of the embedded vintage program. -/
theorem varObjective_aggregateVintagePlan (z : VintagePlan A F K B) :
    P.varObjective (P.aggregateVintagePlan z) = P.toVintageProgram.varObjective z := by
  rw [varObjective_def, VintageProgram.varObjective_def, toVintageProgram_flows,
    toVintageProgram_years, toVintageProgram_repPeriods, toVintageProgram_blocks,
    toVintageProgram_vintages, toVintageProgram_rpWeight, toVintageProgram_duration]
  refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun y _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [aggregateVintagePlan_flow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [toVintageProgram_variableCost]

/-- Total system cost objective is preserved identically by forward vintage-plan aggregation. -/
theorem objective_aggregateVintagePlan (z : VintagePlan A F K B) :
    P.objective (P.aggregateVintagePlan z) = P.toVintageProgram.objective z := by
  rw [objective_def, VintageProgram.objective_def, invObjective_aggregateVintagePlan,
    fixedObjective_aggregateVintagePlan, varObjective_aggregateVintagePlan]

end EmbeddingAndAggregation

section DisaggregationAndEquivalence
variable {A F K B : Type*} [DecidableEq A]

@[simp, grind =] theorem activeVintages_toVintageProgram (P : CompactProgram A F K B)
    (a : A) (y : ℤ) : P.toVintageProgram.activeVintages a y = P.activeVintages a y := by
  rw [VintageProgram.activeVintages_def, activeVintages_def, toVintageProgram_vintages,
    toVintageProgram_vintageDomain]

@[simp, grind =] theorem strictDecomWindow_toVintageProgram (P : CompactProgram A F K B)
    (a : A) (y v : ℤ) :
    P.toVintageProgram.strictDecomWindow a y v = P.decomCompactWindow a y v := by
  rw [VintageProgram.strictDecomWindow_def, decomCompactWindow_def, toVintageProgram_years,
    toVintageProgram_vintageDomain]

/-- Available-unit balance right-hand sides agree under `aggregateVintagePlan`. -/
theorem availCompactRHS_aggregateVintagePlan (P : CompactProgram A F K B)
    (z : VintagePlan A F K B) (a : A) (y v : ℤ) :
    P.availCompactRHS (P.aggregateVintagePlan z) a y v =
      P.toVintageProgram.strictAvailVintageRHS z a y v := by
  rw [availCompactRHS_def, VintageProgram.strictAvailVintageRHS_def,
    strictDecomWindow_toVintageProgram, toVintageProgram_initialUnits,
    aggregateVintagePlan_inv, aggregateVintagePlan_decomCompact]

/-- Forward aggregation maps any post-commissioning constraint-feasible vintage plan of
`P.toVintageProgram` to a constraint-feasible compact plan of `P`. -/
theorem isConstraintFeasible_aggregateVintagePlan (P : CompactProgram A F K B)
    {z : VintagePlan A F K B} (hz : P.toVintageProgram.IsStrictConstraintFeasible z) :
    P.IsConstraintFeasible (P.aggregateVintagePlan z) := by
  rw [VintageProgram.isStrictConstraintFeasible_iff] at hz; rcases hz with ⟨hBal, hCap, hInact⟩
  rw [isConstraintFeasible_iff]; refine ⟨?_, ?_⟩
  · rw [isAvailUnitsBalanced_iff]; rw [VintageProgram.isStrictAvailUnitsBalanced_iff] at hBal
    intro a ha y hy v hv hdom
    rw [aggregateVintagePlan_availCompact, availCompactRHS_aggregateVintagePlan]
    exact hBal a ha y hy v hv hdom
  · rw [isCapacityFeasible_iff]; rw [VintageProgram.isCapacityFeasible_iff] at hCap
    rw [VintageProgram.isInactiveFlowZero_iff] at hInact
    intro y hy a ha hp k hk b hb
    have hSwap : (∑ f ∈ P.outFlows a y, (P.aggregateVintagePlan z).flow f k b) =
        ∑ v ∈ P.vintages, ∑ f ∈ P.outFlows a y, z.flowVintage f k b v := by
      simp only [aggregateVintagePlan_flow]; exact Finset.sum_comm
    have hSplit : (∑ v ∈ P.vintages, ∑ f ∈ P.outFlows a y, z.flowVintage f k b v) =
        ∑ v ∈ P.activeVintages a y, ∑ f ∈ P.outFlows a y, z.flowVintage f k b v := by
      rw [activeVintages_def,
        ← Finset.sum_filter_add_sum_filter_not P.vintages (fun v ↦ (a, y, v) ∈ P.compactDomain)]
      suffices hZero : (∑ v ∈ {v ∈ P.vintages | ¬(a, y, v) ∈ P.compactDomain},
          ∑ f ∈ P.outFlows a y, z.flowVintage f k b v) = 0 by rw [hZero, add_zero]
      refine Finset.sum_eq_zero fun v hv ↦ Finset.sum_eq_zero fun f hf ↦ ?_
      rw [Finset.mem_filter] at hv; exact hInact y hy a ha hp v hv.1 hv.2 k hk b hb f hf
    rw [hSwap, hSplit, compactCapRHS_def]
    exact Finset.sum_le_sum fun v hv ↦
      hCap y hy a ha hp v (mem_activeVintages.mp hv).1 (mem_activeVintages.mp hv).2 k hk b hb

/-- Forward aggregation maps any post-commissioning LP-feasible vintage plan of
`P.toVintageProgram` to an LP-feasible compact plan of `P`. -/
theorem isLPFeasible_aggregateVintagePlan (P : CompactProgram A F K B)
    {z : VintagePlan A F K B} (hz : P.toVintageProgram.IsStrictLPFeasible z) :
    P.IsLPFeasible (P.aggregateVintagePlan z) := by
  rw [VintageProgram.isStrictLPFeasible_iff] at hz; rw [isLPFeasible_iff]
  exact ⟨P.isConstraintFeasible_aggregateVintagePlan hz.1, P.isNonneg_aggregateVintagePlan hz.2⟩

private def IsProducerFlowBlock (P : CompactProgram A F K B)
    (f : F) (k : K) (b : B) (y : ℤ) (a : A) : Prop :=
  y ∈ P.years ∧ k ∈ P.repPeriods y ∧ b ∈ P.blocks k ∧
    a ∈ P.compactInvAssets ∩ P.producerAssets y ∧ f ∈ P.outFlows a y

private theorem isProducerFlowBlock_unique {P : CompactProgram A F K B}
    (hRepDisj : ∀ y₁ ∈ P.years, ∀ y₂ ∈ P.years, y₁ ≠ y₂ →
      Disjoint (P.repPeriods y₁) (P.repPeriods y₂))
    (hFlowDisj : ∀ y ∈ P.years, ∀ a₁ ∈ P.compactInvAssets ∩ P.producerAssets y,
      ∀ a₂ ∈ P.compactInvAssets ∩ P.producerAssets y, a₁ ≠ a₂ →
        Disjoint (P.outFlows a₁ y) (P.outFlows a₂ y))
    {f : F} {k : K} {b : B} {y₁ y₂ : ℤ} {a₁ a₂ : A}
    (hp₁ : IsProducerFlowBlock P f k b y₁ a₁) (hp₂ : IsProducerFlowBlock P f k b y₂ a₂) :
    (y₁, a₁) = (y₂, a₂) := by
  have hyEq : y₁ = y₂ := by
    by_contra hne; exact Finset.disjoint_left.mp (hRepDisj y₁ hp₁.1 y₂ hp₂.1 hne) hp₁.2.1 hp₂.2.1
  subst hyEq
  have haEq : a₁ = a₂ := by
    by_contra hne; exact Finset.disjoint_left.mp
      (hFlowDisj y₁ hp₁.1 a₁ hp₁.2.2.2.1 a₂ hp₂.2.2.2.1 hne) hp₁.2.2.2.2 hp₂.2.2.2.2
  subst haEq; rfl

private noncomputable def lookupProducer (P : CompactProgram A F K B)
    (f : F) (k : K) (b : B) : Option (ℤ × A) := by
  classical
  exact if h : ∃ p : ℤ × A, IsProducerFlowBlock P f k b p.1 p.2 then
    some (Classical.choose h) else none

private theorem lookupProducer_eq_some {P : CompactProgram A F K B}
    (hRepDisj : ∀ y₁ ∈ P.years, ∀ y₂ ∈ P.years, y₁ ≠ y₂ →
      Disjoint (P.repPeriods y₁) (P.repPeriods y₂))
    (hFlowDisj : ∀ y ∈ P.years, ∀ a₁ ∈ P.compactInvAssets ∩ P.producerAssets y,
      ∀ a₂ ∈ P.compactInvAssets ∩ P.producerAssets y, a₁ ≠ a₂ →
        Disjoint (P.outFlows a₁ y) (P.outFlows a₂ y))
    {f : F} {k : K} {b : B} {y : ℤ} {a : A} (hp : IsProducerFlowBlock P f k b y a) :
    lookupProducer P f k b = some (y, a) := by
  unfold lookupProducer; split_ifs
  · rename_i hex; congr 1
    have hEq := isProducerFlowBlock_unique hRepDisj hFlowDisj (Classical.choose_spec hex) hp
    exact Prod.ext (congrArg Prod.fst hEq) (congrArg Prod.snd hEq)
  · rename_i hnot; exact absurd ⟨(y, a), hp⟩ hnot

private theorem lookupProducer_eq_none {P : CompactProgram A F K B} {f : F} {k : K} {b : B}
    (hnot : ¬∃ p : ℤ × A, IsProducerFlowBlock P f k b p.1 p.2) :
    lookupProducer P f k b = none := by
  unfold lookupProducer; split_ifs; rfl

private theorem lookupProducer_mem {P : CompactProgram A F K B} {f : F} {k : K} {b : B}
    {y : ℤ} {a : A} (h : lookupProducer P f k b = some (y, a)) :
    IsProducerFlowBlock P f k b y a := by
  unfold lookupProducer at h; split_ifs at h; rename_i hex
  injection h with hEq; have hp := Classical.choose_spec hex; rwa [hEq] at hp

private noncomputable def disaggFlow (P : CompactProgram A F K B) (v₀ : ℤ)
    (x : CompactPlan A F K B) (f : F) (k : K) (b : B) (v : ℤ) : ℝ := by
  classical
  exact match lookupProducer P f k b with
  | some (y, a) =>
    let S := ∑ v' ∈ P.activeVintages a y, x.availCompact a y v'
    if v ∈ P.activeVintages a y ∧ 0 < S then x.flow f k b * (x.availCompact a y v / S) else 0
  | none => if v = v₀ then x.flow f k b else 0

/-- Proportional vintage disaggregation lifting a compact investment plan `x` to a vintage plan by
allocating each producer flow across active vintages in proportion to available units and assigning
non-producer flows to a reference vintage `v₀`. -/
noncomputable def disaggregateCompactPlan (P : CompactProgram A F K B) (v₀ : ℤ)
    (x : CompactPlan A F K B) : VintagePlan A F K B :=
  { inv := x.inv, decomVintage := x.decomCompact, availVintage := x.availCompact,
    flowVintage := disaggFlow P v₀ x }

@[simp, grind =] theorem disaggregateCompactPlan_inv (P : CompactProgram A F K B) (v₀ : ℤ)
    (x : CompactPlan A F K B) : (P.disaggregateCompactPlan v₀ x).inv = x.inv := by rfl
@[simp, grind =] theorem disaggregateCompactPlan_decomVintage (P : CompactProgram A F K B)
    (v₀ : ℤ) (x : CompactPlan A F K B) :
    (P.disaggregateCompactPlan v₀ x).decomVintage = x.decomCompact := by rfl
@[simp, grind =] theorem disaggregateCompactPlan_availVintage (P : CompactProgram A F K B)
    (v₀ : ℤ) (x : CompactPlan A F K B) :
    (P.disaggregateCompactPlan v₀ x).availVintage = x.availCompact := by rfl

/-- On an active vintage with strictly positive total available units, `disaggregateCompactPlan`
allocates outgoing producer flows in proportion to `x.availCompact a y v`. -/
theorem disaggregateCompactPlan_flowVintage_of_producer_pos (P : CompactProgram A F K B)
    (hRepDisj : ∀ y₁ ∈ P.years, ∀ y₂ ∈ P.years, y₁ ≠ y₂ →
      Disjoint (P.repPeriods y₁) (P.repPeriods y₂))
    (hFlowDisj : ∀ y ∈ P.years, ∀ a₁ ∈ P.compactInvAssets ∩ P.producerAssets y,
      ∀ a₂ ∈ P.compactInvAssets ∩ P.producerAssets y, a₁ ≠ a₂ →
        Disjoint (P.outFlows a₁ y) (P.outFlows a₂ y))
    (v₀ : ℤ) (x : CompactPlan A F K B) {y : ℤ} (hy : y ∈ P.years) {a : A}
    (ha : a ∈ P.compactInvAssets ∩ P.producerAssets y) {k : K} (hk : k ∈ P.repPeriods y)
    {b : B} (hb : b ∈ P.blocks k) {f : F} (hf : f ∈ P.outFlows a y) {v : ℤ}
    (hv : v ∈ P.activeVintages a y)
    (hPos : 0 < ∑ v' ∈ P.activeVintages a y, x.availCompact a y v') :
    (P.disaggregateCompactPlan v₀ x).flowVintage f k b v = x.flow f k b *
      (x.availCompact a y v / ∑ v' ∈ P.activeVintages a y, x.availCompact a y v') := by
  change disaggFlow P v₀ x f k b v = _; unfold disaggFlow
  rw [lookupProducer_eq_some hRepDisj hFlowDisj ⟨hy, hk, hb, ha, hf⟩]; dsimp only
  split_ifs with hcond
  · rfl
  · exact absurd ⟨hv, hPos⟩ hcond

/-- On an inactive vintage or when total active available units vanish, `disaggregateCompactPlan`
assigns zero flow to outgoing producer flows. -/
theorem disaggregateCompactPlan_flowVintage_of_producer_eq_zero (P : CompactProgram A F K B)
    (hRepDisj : ∀ y₁ ∈ P.years, ∀ y₂ ∈ P.years, y₁ ≠ y₂ →
      Disjoint (P.repPeriods y₁) (P.repPeriods y₂))
    (hFlowDisj : ∀ y ∈ P.years, ∀ a₁ ∈ P.compactInvAssets ∩ P.producerAssets y,
      ∀ a₂ ∈ P.compactInvAssets ∩ P.producerAssets y, a₁ ≠ a₂ →
        Disjoint (P.outFlows a₁ y) (P.outFlows a₂ y))
    (v₀ : ℤ) (x : CompactPlan A F K B) {y : ℤ} (hy : y ∈ P.years) {a : A}
    (ha : a ∈ P.compactInvAssets ∩ P.producerAssets y) {k : K} (hk : k ∈ P.repPeriods y)
    {b : B} (hb : b ∈ P.blocks k) {f : F} (hf : f ∈ P.outFlows a y) {v : ℤ}
    (hZero : v ∉ P.activeVintages a y ∨
      ¬0 < ∑ v' ∈ P.activeVintages a y, x.availCompact a y v') :
    (P.disaggregateCompactPlan v₀ x).flowVintage f k b v = 0 := by
  change disaggFlow P v₀ x f k b v = 0; unfold disaggFlow
  rw [lookupProducer_eq_some hRepDisj hFlowDisj ⟨hy, hk, hb, ha, hf⟩]; dsimp only
  split_ifs with hcond
  · exact hZero.elim (fun hnv ↦ absurd hcond.1 hnv) (fun hnp ↦ absurd hcond.2 hnp)
  · rfl

/-- On flow-period-block triples not governed by any producer capacity constraint,
`disaggregateCompactPlan` concentrates the flow at the reference vintage `v₀`. -/
theorem disaggregateCompactPlan_flowVintage_of_not_producer (P : CompactProgram A F K B)
    (v₀ : ℤ) (x : CompactPlan A F K B) {f : F} {k : K} {b : B}
    (hnot : ¬∃ y ∈ P.years, k ∈ P.repPeriods y ∧ b ∈ P.blocks k ∧
      ∃ a ∈ P.compactInvAssets ∩ P.producerAssets y, f ∈ P.outFlows a y) (v : ℤ) :
    (P.disaggregateCompactPlan v₀ x).flowVintage f k b v =
      if v = v₀ then x.flow f k b else 0 := by
  have hnotPair : ¬∃ p : ℤ × A, IsProducerFlowBlock P f k b p.1 p.2 := fun ⟨⟨y, a⟩, hy, hk, hb,
    ha, hf⟩ ↦ hnot ⟨y, hy, hk, hb, a, ha, hf⟩
  change disaggFlow P v₀ x f k b v = _; unfold disaggFlow; rw [lookupProducer_eq_none hnotPair]

/-- Proportional disaggregation preserves componentwise non-negativity of decision variables. -/
theorem isNonneg_disaggregateCompactPlan (P : CompactProgram A F K B) (v₀ : ℤ)
    {x : CompactPlan A F K B} (hx : x.IsNonneg) :
    (P.disaggregateCompactPlan v₀ x).IsNonneg := by
  rw [CompactPlan.isNonneg_iff] at hx; rw [VintagePlan.isNonneg_iff]
  refine ⟨hx.1, hx.2.1, hx.2.2.1, fun f k b v ↦ ?_⟩
  change 0 ≤ disaggFlow P v₀ x f k b v; unfold disaggFlow
  rcases lookupProducer P f k b with _ | ⟨y, a⟩ <;> dsimp only
  · split_ifs
    · exact hx.2.2.2 f k b
    · exact le_rfl
  · split_ifs with hpos
    · exact mul_nonneg (hx.2.2.2 f k b) (div_nonneg (hx.2.2.1 a y v) (le_of_lt hpos.2))
    · exact le_rfl

/-- Aggregating the proportional disaggregation of any LP-feasible compact plan `x` recovers `x`. -/
theorem aggregateVintagePlan_disaggregateCompactPlan (P : CompactProgram A F K B)
    {v₀ : ℤ} (hv₀ : v₀ ∈ P.vintages) {x : CompactPlan A F K B} (hx : P.IsLPFeasible x) :
    P.aggregateVintagePlan (P.disaggregateCompactPlan v₀ x) = x := by
  rw [isLPFeasible_iff, isConstraintFeasible_iff, CompactPlan.isNonneg_iff] at hx
  rcases hx with ⟨⟨_, hCap⟩, hNonneg⟩; rw [isCapacityFeasible_iff_inter] at hCap
  refine CompactPlan.ext rfl rfl rfl ?_
  ext f k b; rw [aggregateVintagePlan_flow]
  change (∑ v ∈ P.vintages, disaggFlow P v₀ x f k b v) = x.flow f k b
  rcases hLook : lookupProducer P f k b with _ | ⟨y, a⟩
  · have hTerm : ∀ v ∈ P.vintages, disaggFlow P v₀ x f k b v =
        if v = v₀ then x.flow f k b else 0 := fun _ _ ↦ by unfold disaggFlow; rw [hLook]
    rw [Finset.sum_congr rfl hTerm, Finset.sum_ite_eq' P.vintages v₀ (fun _ ↦ x.flow f k b)]
    split_ifs; rfl
  · have hp : IsProducerFlowBlock P f k b y a := lookupProducer_mem hLook
    by_cases hS : 0 < ∑ v' ∈ P.activeVintages a y, x.availCompact a y v'
    · set S := ∑ v' ∈ P.activeVintages a y, x.availCompact a y v'
      have hTerm : ∀ v ∈ P.vintages, disaggFlow P v₀ x f k b v =
          if v ∈ P.activeVintages a y then x.flow f k b * (x.availCompact a y v / S) else 0 := by
        intro v _; unfold disaggFlow; rw [hLook]; dsimp only; split_ifs with hc hm hm
        · rfl
        · exact absurd hc.1 hm
        · exact absurd ⟨hm, hS⟩ hc
        · rfl
      have hFilt : {v ∈ P.vintages | v ∈ P.activeVintages a y} = P.activeVintages a y := by
        ext v; rw [Finset.mem_filter, mem_activeVintages]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩
      have hMul : ∀ v ∈ P.activeVintages a y, x.flow f k b * (x.availCompact a y v / S) =
          (x.flow f k b / S) * x.availCompact a y v := fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl hTerm, ← Finset.sum_filter, hFilt,
        Finset.sum_congr rfl hMul, ← Finset.mul_sum]
      exact div_mul_cancel₀ (x.flow f k b) (ne_of_gt hS)
    · have hZeroTerm : ∀ v ∈ P.vintages, disaggFlow P v₀ x f k b v = 0 := by
        intro v _; unfold disaggFlow; rw [hLook]; dsimp only; split_ifs with hc
        · exact absurd hc.2 hS
        · rfl
      rw [Finset.sum_eq_zero hZeroTerm]
      have hSeq : (∑ v ∈ P.activeVintages a y, x.availCompact a y v) = 0 :=
        le_antisymm (not_lt.mp hS) (Finset.sum_nonneg fun v' _ ↦ hNonneg.2.2.1 a y v')
      have hBound := hCap y hp.1 a hp.2.2.2.1 k hp.2.1 b hp.2.2.1
      rw [compactCapRHS_eq_mul_sum, hSeq, mul_zero] at hBound
      have hFlowLe : x.flow f k b ≤ ∑ f' ∈ P.outFlows a y, x.flow f' k b :=
        Finset.single_le_sum (fun f' _ ↦ hNonneg.2.2.2 f' k b) hp.2.2.2.2
      exact (le_antisymm (le_trans hFlowLe hBound) (hNonneg.2.2.2 f k b)).symm

/-- Proportional disaggregation maps any LP-feasible compact plan `x` to a post-commissioning
LP-feasible vintage plan of `P.toVintageProgram` when representative periods across years and
producer outgoing flows within each year are pairwise disjoint. -/
theorem isStrictLPFeasible_disaggregateCompactPlan (P : CompactProgram A F K B)
    (hRepDisj : ∀ y₁ ∈ P.years, ∀ y₂ ∈ P.years, y₁ ≠ y₂ →
      Disjoint (P.repPeriods y₁) (P.repPeriods y₂))
    (hFlowDisj : ∀ y ∈ P.years, ∀ a₁ ∈ P.compactInvAssets ∩ P.producerAssets y,
      ∀ a₂ ∈ P.compactInvAssets ∩ P.producerAssets y, a₁ ≠ a₂ →
        Disjoint (P.outFlows a₁ y) (P.outFlows a₂ y))
    (v₀ : ℤ) {x : CompactPlan A F K B} (hx : P.IsLPFeasible x) :
    P.toVintageProgram.IsStrictLPFeasible (P.disaggregateCompactPlan v₀ x) := by
  have hxNonneg : x.IsNonneg := (P.isLPFeasible_iff x).mp hx |>.2
  rcases (P.isConstraintFeasible_iff x).mp ((P.isLPFeasible_iff x).mp hx).1 with ⟨hBal, hCap⟩
  rw [VintageProgram.isStrictLPFeasible_iff]
  refine ⟨?_, P.isNonneg_disaggregateCompactPlan v₀ hxNonneg⟩
  rw [VintageProgram.isStrictConstraintFeasible_iff]; refine ⟨?_, ?_, ?_⟩
  · rw [VintageProgram.isStrictAvailUnitsBalanced_iff]; rw [isAvailUnitsBalanced_iff] at hBal
    intro a ha y hy v hv hdom
    rw [disaggregateCompactPlan_availVintage, hBal a ha y hy v hv hdom,
      availCompactRHS_def, VintageProgram.strictAvailVintageRHS_def,
      strictDecomWindow_toVintageProgram, toVintageProgram_initialUnits,
      disaggregateCompactPlan_inv, disaggregateCompactPlan_decomVintage]
  · rw [VintageProgram.isCapacityFeasible_iff]; rw [isCapacityFeasible_iff] at hCap
    rw [CompactPlan.isNonneg_iff] at hxNonneg; intro y hy a ha hp v hv hdom k hk b hb
    rw [toVintageProgram_outFlows, toVintageProgram_availability, toVintageProgram_capacity,
      disaggregateCompactPlan_availVintage]
    have haInter : a ∈ P.compactInvAssets ∩ P.producerAssets y := Finset.mem_inter.mpr ⟨ha, hp⟩
    have hvAct : v ∈ P.activeVintages a y := mem_activeVintages.mpr ⟨hv, hdom⟩
    set S := ∑ v' ∈ P.activeVintages a y, x.availCompact a y v'
    by_cases hS : 0 < S
    · have hEach : ∀ f ∈ P.outFlows a y, (P.disaggregateCompactPlan v₀ x).flowVintage f k b v =
          x.flow f k b * (x.availCompact a y v / S) := fun f hf ↦
        P.disaggregateCompactPlan_flowVintage_of_producer_pos hRepDisj hFlowDisj v₀ x hy haInter
          hk hb hf hvAct hS
      rw [Finset.sum_congr rfl hEach, ← Finset.sum_mul]
      have hShareNonneg : 0 ≤ x.availCompact a y v / S :=
        div_nonneg (hxNonneg.2.2.1 a y v) (le_of_lt hS)
      have hFlowBound := hCap y hy a ha hp k hk b hb; rw [compactCapRHS_eq_mul_sum] at hFlowBound
      calc (∑ f ∈ P.outFlows a y, x.flow f k b) * (x.availCompact a y v / S)
          ≤ (P.availability a k b * P.capacity a y * S) * (x.availCompact a y v / S) :=
            mul_le_mul_of_nonneg_right hFlowBound hShareNonneg
        _ = P.availability a k b * P.capacity a y * x.availCompact a y v := by
            rw [mul_assoc, mul_div_cancel₀ _ (ne_of_gt hS)]
    · have hEachZero : ∀ f ∈ P.outFlows a y,
          (P.disaggregateCompactPlan v₀ x).flowVintage f k b v = 0 := fun f hf ↦
        P.disaggregateCompactPlan_flowVintage_of_producer_eq_zero hRepDisj hFlowDisj v₀ x hy
          haInter hk hb hf (Or.inr hS)
      have hSeq : S = 0 :=
        le_antisymm (not_lt.mp hS) (Finset.sum_nonneg fun v' _ ↦ hxNonneg.2.2.1 a y v')
      have hvZero : x.availCompact a y v = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun v' _ ↦ hxNonneg.2.2.1 a y v').mp hSeq v hvAct
      rw [Finset.sum_eq_zero hEachZero, hvZero, mul_zero]
  · rw [VintageProgram.isInactiveFlowZero_iff]; intro y hy a ha hp v _ hndom k hk b hb f hf
    have haInter : a ∈ P.compactInvAssets ∩ P.producerAssets y := Finset.mem_inter.mpr ⟨ha, hp⟩
    have hvNotAct : v ∉ P.activeVintages a y := fun h ↦ hndom (mem_activeVintages.mp h).2
    exact P.disaggregateCompactPlan_flowVintage_of_producer_eq_zero hRepDisj hFlowDisj v₀ x hy
      haInter hk hb hf (Or.inl hvNotAct)

/-- Proportional disaggregation preserves total system cost for every LP-feasible compact plan. -/
theorem objective_disaggregateCompactPlan (P : CompactProgram A F K B)
    {v₀ : ℤ} (hv₀ : v₀ ∈ P.vintages) {x : CompactPlan A F K B} (hx : P.IsLPFeasible x) :
    P.toVintageProgram.objective (P.disaggregateCompactPlan v₀ x) = P.objective x := by
  rw [← P.objective_aggregateVintagePlan (P.disaggregateCompactPlan v₀ x),
    P.aggregateVintagePlan_disaggregateCompactPlan hv₀ hx]

/-- Under year-disjoint representative periods, asset-disjoint outgoing producer flows, and a
nonempty vintage set, the feasible objective image of `P.toVintageProgram` equals that of `P`. -/
theorem image_objective_toVintageProgram_eq (P : CompactProgram A F K B)
    (hVint : P.vintages.Nonempty)
    (hRepDisj : ∀ y₁ ∈ P.years, ∀ y₂ ∈ P.years, y₁ ≠ y₂ →
      Disjoint (P.repPeriods y₁) (P.repPeriods y₂))
    (hFlowDisj : ∀ y ∈ P.years, ∀ a₁ ∈ P.compactInvAssets ∩ P.producerAssets y,
      ∀ a₂ ∈ P.compactInvAssets ∩ P.producerAssets y, a₁ ≠ a₂ →
        Disjoint (P.outFlows a₁ y) (P.outFlows a₂ y)) :
    P.toVintageProgram.objective '' {z | P.toVintageProgram.IsStrictLPFeasible z} =
      P.objective '' {x | P.IsLPFeasible x} := by
  ext c; refine ⟨fun ⟨z, hz, hEq⟩ ↦ ⟨P.aggregateVintagePlan z, P.isLPFeasible_aggregateVintagePlan
    hz, hEq ▸ P.objective_aggregateVintagePlan z⟩, fun ⟨x, hx, hEq⟩ ↦ ?_⟩
  rcases hVint with ⟨v₀, hv₀⟩
  exact ⟨P.disaggregateCompactPlan v₀ x, P.isStrictLPFeasible_disaggregateCompactPlan hRepDisj
    hFlowDisj v₀ hx, hEq ▸ P.objective_disaggregateCompactPlan hv₀ hx⟩

/-- Least feasible objective values (`IsLeast`) of `P.toVintageProgram` and `P` coincide. -/
theorem isLeast_objective_toVintageProgram_iff (P : CompactProgram A F K B)
    (hVint : P.vintages.Nonempty)
    (hRepDisj : ∀ y₁ ∈ P.years, ∀ y₂ ∈ P.years, y₁ ≠ y₂ →
      Disjoint (P.repPeriods y₁) (P.repPeriods y₂))
    (hFlowDisj : ∀ y ∈ P.years, ∀ a₁ ∈ P.compactInvAssets ∩ P.producerAssets y,
      ∀ a₂ ∈ P.compactInvAssets ∩ P.producerAssets y, a₁ ≠ a₂ →
        Disjoint (P.outFlows a₁ y) (P.outFlows a₂ y)) (c : ℝ) :
    IsLeast (P.toVintageProgram.objective '' {z | P.toVintageProgram.IsStrictLPFeasible z}) c ↔
      IsLeast (P.objective '' {x | P.IsLPFeasible x}) c := by
  rw [P.image_objective_toVintageProgram_eq hVint hRepDisj hFlowDisj]

/-- Optimal `sInf` objective values of `P.toVintageProgram` and `P` coincide identically. -/
theorem sInf_objective_toVintageProgram_eq (P : CompactProgram A F K B)
    (hVint : P.vintages.Nonempty)
    (hRepDisj : ∀ y₁ ∈ P.years, ∀ y₂ ∈ P.years, y₁ ≠ y₂ →
      Disjoint (P.repPeriods y₁) (P.repPeriods y₂))
    (hFlowDisj : ∀ y ∈ P.years, ∀ a₁ ∈ P.compactInvAssets ∩ P.producerAssets y,
      ∀ a₂ ∈ P.compactInvAssets ∩ P.producerAssets y, a₁ ≠ a₂ →
        Disjoint (P.outFlows a₁ y) (P.outFlows a₂ y)) :
    sInf (P.toVintageProgram.objective '' {z | P.toVintageProgram.IsStrictLPFeasible z}) =
      sInf (P.objective '' {x | P.IsLPFeasible x}) :=
  congrArg sInf (P.image_objective_toVintageProgram_eq hVint hRepDisj hFlowDisj)

/-- Aggregating any post-commissioning optimal plan of `P.toVintageProgram` is optimal for `P`. -/
theorem isStrictOptimal_imp_isOptimal_aggregate (P : CompactProgram A F K B)
    (hVint : P.vintages.Nonempty)
    (hRepDisj : ∀ y₁ ∈ P.years, ∀ y₂ ∈ P.years, y₁ ≠ y₂ →
      Disjoint (P.repPeriods y₁) (P.repPeriods y₂))
    (hFlowDisj : ∀ y ∈ P.years, ∀ a₁ ∈ P.compactInvAssets ∩ P.producerAssets y,
      ∀ a₂ ∈ P.compactInvAssets ∩ P.producerAssets y, a₁ ≠ a₂ →
        Disjoint (P.outFlows a₁ y) (P.outFlows a₂ y))
    {z : VintagePlan A F K B} (hz : P.toVintageProgram.IsStrictOptimal z) :
    P.IsOptimal (P.aggregateVintagePlan z) := by
  rw [VintageProgram.isStrictOptimal_iff_isLeast] at hz; rw [isOptimal_iff_isLeast]
  refine ⟨P.isLPFeasible_aggregateVintagePlan hz.1, ?_⟩; rw [P.objective_aggregateVintagePlan z]
  exact (P.isLeast_objective_toVintageProgram_iff hVint hRepDisj hFlowDisj _).mp hz.2

/-- Disaggregating any optimal compact plan yields a post-commissioning optimal vintage plan. -/
theorem isStrictOptimal_disaggregateCompactPlan (P : CompactProgram A F K B)
    {v₀ : ℤ} (hv₀ : v₀ ∈ P.vintages)
    (hRepDisj : ∀ y₁ ∈ P.years, ∀ y₂ ∈ P.years, y₁ ≠ y₂ →
      Disjoint (P.repPeriods y₁) (P.repPeriods y₂))
    (hFlowDisj : ∀ y ∈ P.years, ∀ a₁ ∈ P.compactInvAssets ∩ P.producerAssets y,
      ∀ a₂ ∈ P.compactInvAssets ∩ P.producerAssets y, a₁ ≠ a₂ →
        Disjoint (P.outFlows a₁ y) (P.outFlows a₂ y))
    {x : CompactPlan A F K B} (hx : P.IsOptimal x) :
    P.toVintageProgram.IsStrictOptimal (P.disaggregateCompactPlan v₀ x) := by
  rw [isOptimal_iff_isLeast] at hx; rw [VintageProgram.isStrictOptimal_iff_isLeast]
  refine ⟨P.isStrictLPFeasible_disaggregateCompactPlan hRepDisj hFlowDisj v₀ hx.1, ?_⟩
  rw [P.objective_disaggregateCompactPlan hv₀ hx.1]
  exact (P.isLeast_objective_toVintageProgram_iff ⟨v₀, hv₀⟩ hRepDisj hFlowDisj _).mpr hx.2

/-- A compact investment plan is optimal for `P` if and only if it is the forward aggregation of a
post-commissioning optimal plan of `P.toVintageProgram`. -/
theorem isOptimal_iff_exists_isStrictOptimal (P : CompactProgram A F K B)
    (hVint : P.vintages.Nonempty)
    (hRepDisj : ∀ y₁ ∈ P.years, ∀ y₂ ∈ P.years, y₁ ≠ y₂ →
      Disjoint (P.repPeriods y₁) (P.repPeriods y₂))
    (hFlowDisj : ∀ y ∈ P.years, ∀ a₁ ∈ P.compactInvAssets ∩ P.producerAssets y,
      ∀ a₂ ∈ P.compactInvAssets ∩ P.producerAssets y, a₁ ≠ a₂ →
        Disjoint (P.outFlows a₁ y) (P.outFlows a₂ y)) (x : CompactPlan A F K B) :
    P.IsOptimal x ↔ ∃ z, P.toVintageProgram.IsStrictOptimal z ∧ P.aggregateVintagePlan z = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨z, hz, hEq⟩ ↦ hEq ▸
    P.isStrictOptimal_imp_isOptimal_aggregate hVint hRepDisj hFlowDisj hz⟩
  rcases hVint with ⟨v₀, hv₀⟩
  exact ⟨P.disaggregateCompactPlan v₀ x, P.isStrictOptimal_disaggregateCompactPlan hv₀ hRepDisj
    hFlowDisj hx, P.aggregateVintagePlan_disaggregateCompactPlan hv₀ ((P.isOptimal_iff x).mp hx).1⟩

end DisaggregationAndEquivalence
end CompactProgram

/-! ### Same-year decommissioning absorption in the vintage formulation -/

namespace VintageProgram
variable {A F K B : Type*} [DecidableEq A]

/-- Absorbs commissioning-year decommissioning `z.decomVintage a v v` into reduced net investment
`z.inv a v - z.decomVintage a v v` while zeroing diagonal decommissioning entries and preserving
available units and flows. -/
def absorbSameYearDecom (V : VintageProgram A F K B) (z : VintagePlan A F K B) :
    VintagePlan A F K B where
  inv a v :=
    if a ∈ V.vintageInvAssets ∧ v ∈ V.vintages ∧ v ∈ V.years ∧ (a, v, v) ∈ V.vintageDomain then
      z.inv a v - z.decomVintage a v v
    else z.inv a v
  decomVintage a i v :=
    if i = v ∧ a ∈ V.vintageInvAssets ∧ v ∈ V.vintages ∧ v ∈ V.years ∧
        (a, v, v) ∈ V.vintageDomain then 0
    else z.decomVintage a i v
  availVintage := z.availVintage
  flowVintage := z.flowVintage

/-- Definitional unfolding identity for `VintageProgram.absorbSameYearDecom`. -/
theorem absorbSameYearDecom_def (V : VintageProgram A F K B) (z : VintagePlan A F K B) :
    V.absorbSameYearDecom z =
      { inv := fun a v ↦
          if a ∈ V.vintageInvAssets ∧ v ∈ V.vintages ∧ v ∈ V.years ∧
              (a, v, v) ∈ V.vintageDomain then z.inv a v - z.decomVintage a v v else z.inv a v,
        decomVintage := fun a i v ↦
          if i = v ∧ a ∈ V.vintageInvAssets ∧ v ∈ V.vintages ∧ v ∈ V.years ∧
              (a, v, v) ∈ V.vintageDomain then 0 else z.decomVintage a i v,
        availVintage := z.availVintage, flowVintage := z.flowVintage } := by rfl

@[simp, grind =] theorem absorbSameYearDecom_availVintage (V : VintageProgram A F K B)
    (z : VintagePlan A F K B) : (V.absorbSameYearDecom z).availVintage = z.availVintage := by rfl
@[simp, grind =] theorem absorbSameYearDecom_flowVintage (V : VintageProgram A F K B)
    (z : VintagePlan A F K B) : (V.absorbSameYearDecom z).flowVintage = z.flowVintage := by rfl

/-- When active triples in `V.vintageDomain` respect causal ordering `v ≤ y` and same-year
decommissioning does not exceed same-year investment, `absorbSameYearDecom` transforms any
LP-feasible vintage plan (`v ≤ i ≤ y`) into a post-commissioning LP-feasible plan (`v < i ≤ y`). -/
theorem isStrictLPFeasible_absorbSameYearDecom (V : VintageProgram A F K B)
    {z : VintagePlan A F K B} (hz : V.IsLPFeasible z)
    (hCausal : ∀ a ∈ V.vintageInvAssets, ∀ y ∈ V.years, ∀ v ∈ V.vintages,
      (a, y, v) ∈ V.vintageDomain → v ≤ y)
    (hSameYearLe : ∀ a ∈ V.vintageInvAssets, ∀ v ∈ V.vintages, v ∈ V.years →
      (a, v, v) ∈ V.vintageDomain → z.decomVintage a v v ≤ z.inv a v) :
    V.IsStrictLPFeasible (V.absorbSameYearDecom z) := by
  rw [isLPFeasible_iff, isConstraintFeasible_iff, VintagePlan.isNonneg_iff] at hz
  rcases hz with ⟨⟨hBal, hCap, hInact⟩, hNonneg⟩
  have hCap' : V.IsCapacityFeasible (V.absorbSameYearDecom z) := by
    rw [isCapacityFeasible_iff, absorbSameYearDecom_availVintage, absorbSameYearDecom_flowVintage]
    exact (V.isCapacityFeasible_iff z).mp hCap
  have hInact' : V.IsInactiveFlowZero (V.absorbSameYearDecom z) := by
    rw [isInactiveFlowZero_iff, absorbSameYearDecom_flowVintage]
    exact (V.isInactiveFlowZero_iff z).mp hInact
  rw [isStrictLPFeasible_iff, isStrictConstraintFeasible_iff]
  refine ⟨⟨?_, hCap', hInact'⟩, ?_⟩
  · rw [isStrictAvailUnitsBalanced_iff]; rw [isAvailUnitsBalanced_iff] at hBal
    intro a ha y hy v hv hdom
    have hvy : v ≤ y := hCausal a ha y hy v hv hdom
    rw [absorbSameYearDecom_availVintage, hBal a ha y hy v hv hdom,
      availVintageRHS_def, strictAvailVintageRHS_def]
    have hOffDiag :
        (∑ i ∈ V.strictDecomWindow a y v, (V.absorbSameYearDecom z).decomVintage a i v) =
          ∑ i ∈ V.strictDecomWindow a y v, z.decomVintage a i v := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ v := ne_of_gt (mem_strictDecomWindow.mp hi).2.1.1
      rw [absorbSameYearDecom_def]; dsimp only; split_ifs with hcond
      · exact absurd hcond.1 hne
      · rfl
    rw [hOffDiag, absorbSameYearDecom_def]; dsimp only
    by_cases hDiag : v ∈ V.years ∧ (a, v, v) ∈ V.vintageDomain
    · have hCond : a ∈ V.vintageInvAssets ∧ v ∈ V.vintages ∧ v ∈ V.years ∧
          (a, v, v) ∈ V.vintageDomain := ⟨ha, hv, hDiag.1, hDiag.2⟩
      have hWinEq : V.decomWindow a y v = insert v (V.strictDecomWindow a y v) := by
        ext i; rw [mem_decomWindow, Finset.mem_insert, mem_strictDecomWindow]; constructor
        · rintro ⟨hiY, ⟨hvi, hiy⟩, hiDom⟩
          rcases lt_or_eq_of_le hvi with hlt | rfl
          · exact Or.inr ⟨hiY, ⟨hlt, hiy⟩, hiDom⟩
          · exact Or.inl rfl
        · rintro (rfl | ⟨hiY, ⟨hlt, hiy⟩, hiDom⟩)
          · exact ⟨hDiag.1, ⟨le_rfl, hvy⟩, hDiag.2⟩
          · exact ⟨hiY, ⟨le_of_lt hlt, hiy⟩, hiDom⟩
      have hvNotStrict : v ∉ V.strictDecomWindow a y v := fun h ↦
        lt_irrefl v (mem_strictDecomWindow.mp h).2.1.1
      rw [hWinEq, Finset.sum_insert hvNotStrict]; split_ifs; ring
    · have hWinEq : V.decomWindow a y v = V.strictDecomWindow a y v := by
        ext i; rw [mem_decomWindow, mem_strictDecomWindow]; constructor
        · rintro ⟨hiY, ⟨hvi, hiy⟩, hiDom⟩
          rcases lt_or_eq_of_le hvi with hlt | rfl
          · exact ⟨hiY, ⟨hlt, hiy⟩, hiDom⟩
          · exact absurd ⟨hiY, hiDom⟩ hDiag
        · rintro ⟨hiY, ⟨hlt, hiy⟩, hiDom⟩; exact ⟨hiY, ⟨le_of_lt hlt, hiy⟩, hiDom⟩
      rw [hWinEq]; split_ifs with hc
      · exact absurd ⟨hc.2.2.1, hc.2.2.2⟩ hDiag
      · rfl
  · rw [VintagePlan.isNonneg_iff]
    refine ⟨fun a v ↦ ?_, fun a i v ↦ ?_, hNonneg.2.2.1, hNonneg.2.2.2⟩
    · rw [absorbSameYearDecom_def]; dsimp only; split_ifs with hc
      · exact sub_nonneg.mpr (hSameYearLe a hc.1 v hc.2.1 hc.2.2.1 hc.2.2.2)
      · exact hNonneg.1 a v
    · rw [absorbSameYearDecom_def]; dsimp only; split_ifs
      · exact le_rfl
      · exact hNonneg.2.1 a i v

/-- Under non-negative unit investment costs and non-negative decommissioning variables,
absorbing same-year decommissioning never increases total system cost. -/
theorem objective_absorbSameYearDecom_le (V : VintageProgram A F K B)
    {z : VintagePlan A F K B} (hzNonneg : ∀ a y, 0 ≤ z.decomVintage a y y)
    (hCostNonneg : ∀ a ∈ V.assets, ∀ y ∈ V.years, 0 ≤ V.investmentCost a y * V.unitCapacity a) :
    V.objective (V.absorbSameYearDecom z) ≤ V.objective z := by
  rw [objective_def, objective_def]
  have hFixed : V.fixedObjective (V.absorbSameYearDecom z) = V.fixedObjective z := by
    rw [fixedObjective_def, fixedObjective_def, absorbSameYearDecom_availVintage]
  have hVar : V.varObjective (V.absorbSameYearDecom z) = V.varObjective z := by
    rw [varObjective_def, varObjective_def, absorbSameYearDecom_flowVintage]
  rw [hFixed, hVar]
  suffices hInv : V.invObjective (V.absorbSameYearDecom z) ≤ V.invObjective z by linarith
  rw [invObjective_def, invObjective_def]
  refine Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun y hy ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (hCostNonneg a ha y hy)
  rw [absorbSameYearDecom_def]; dsimp only; split_ifs
  · exact sub_le_self _ (hzNonneg a y)
  · exact le_rfl

end VintageProgram

/-! ### Rolling-window compact-to-simple reductions -/

namespace SimpleProgram
section Projection
variable {A F K B : Type*} (P : SimpleProgram A F K B)

/-- Projects a compact investment plan `x` to a simple investment plan by summing available units
over the rolling technical-lifetime window `P.invLifetimeWindow a y` and supplying `decomSimple`. -/
def projectCompactPlan (decomSimple : A → ℤ → ℝ) (x : CompactPlan A F K B) : SimplePlan A F K B :=
  { inv := x.inv, decomSimple := decomSimple,
    availSimple := fun a y ↦ ∑ v ∈ P.invLifetimeWindow a y, x.availCompact a y v,
    flow := x.flow }

/-- Definitional unfolding identity for `SimpleProgram.projectCompactPlan`. -/
theorem projectCompactPlan_def (decomSimple : A → ℤ → ℝ) (x : CompactPlan A F K B) :
    P.projectCompactPlan decomSimple x =
      { inv := x.inv, decomSimple := decomSimple,
        availSimple := fun a y ↦ ∑ v ∈ P.invLifetimeWindow a y, x.availCompact a y v,
        flow := x.flow } := by rfl

@[simp, grind =] theorem projectCompactPlan_inv (decomSimple : A → ℤ → ℝ)
    (x : CompactPlan A F K B) : (P.projectCompactPlan decomSimple x).inv = x.inv := by rfl
@[simp, grind =] theorem projectCompactPlan_decomSimple (decomSimple : A → ℤ → ℝ)
    (x : CompactPlan A F K B) :
    (P.projectCompactPlan decomSimple x).decomSimple = decomSimple := by rfl
@[simp, grind =] theorem projectCompactPlan_availSimple (decomSimple : A → ℤ → ℝ)
    (x : CompactPlan A F K B) (a : A) (y : ℤ) :
    (P.projectCompactPlan decomSimple x).availSimple a y =
      ∑ v ∈ P.invLifetimeWindow a y, x.availCompact a y v := by rfl
@[simp, grind =] theorem projectCompactPlan_flow (decomSimple : A → ℤ → ℝ)
    (x : CompactPlan A F K B) : (P.projectCompactPlan decomSimple x).flow = x.flow := by rfl

/-- Aggregated annual decommissioning schedule summing compact decommissioning across prior
planning vintages `v < i`. -/
def horizonDecomSimple (x : CompactPlan A F K B) (a : A) (i : ℤ) : ℝ :=
  ∑ v ∈ {v ∈ P.years | v < i}, x.decomCompact a i v

/-- Definitional unfolding identity for `SimpleProgram.horizonDecomSimple`. -/
theorem horizonDecomSimple_def (x : CompactPlan A F K B) (a : A) (i : ℤ) :
    P.horizonDecomSimple x a i = ∑ v ∈ {v ∈ P.years | v < i}, x.decomCompact a i v := by rfl

@[simp, grind =] theorem horizonDecomSimple_apply (x : CompactPlan A F K B) (a : A) (i : ℤ) :
    P.horizonDecomSimple x a i = ∑ v ∈ {v ∈ P.years | v < i}, x.decomCompact a i v := by rfl

/-- Projecting a non-negative compact plan with a non-negative simple decommissioning schedule
yields a non-negative simple plan. -/
theorem isNonneg_projectCompactPlan {decomSimple : A → ℤ → ℝ}
    (hDecomNonneg : ∀ a y, 0 ≤ decomSimple a y) {x : CompactPlan A F K B} (hx : x.IsNonneg) :
    (P.projectCompactPlan decomSimple x).IsNonneg := by
  rw [CompactPlan.isNonneg_iff] at hx; rw [SimplePlan.isNonneg_iff]
  exact ⟨hx.1, hDecomNonneg, fun a y ↦ Finset.sum_nonneg fun v _ ↦ hx.2.2.1 a y v, hx.2.2.2⟩

end Projection

section LifetimeReduction
variable {A F K B : Type*} [DecidableEq A]

/-- Canonical compact investment program associated with a simple program `P` and disaggregated
initial-unit schedule `initCompact`, activating `(a, y, v)` when `v ∈ P.invLifetimeWindow a y`. -/
def toLifetimeCompactProgram (P : SimpleProgram A F K B)
    (initCompact : A → ℤ → ℤ → ℝ) : CompactProgram A F K B :=
  { assets := P.assets, compactInvAssets := P.simpleInvAssets ∪ P.operationAssets,
    producerAssets := P.producerAssets, years := P.years,
    vintages := P.years ∪ (P.simpleInvAssets ∪ P.operationAssets).biUnion P.invYears,
    compactDomain := (P.simpleInvAssets ∪ P.operationAssets).biUnion fun a ↦
      P.years.biUnion fun y ↦ (P.invLifetimeWindow a y).image fun v ↦ (a, y, v),
    flows := P.flows, outFlows := P.outFlows, repPeriods := P.repPeriods, blocks := P.blocks,
    investmentCost := P.investmentCost, unitCapacity := P.unitCapacity,
    fixedCost := fun a y _ ↦ P.fixedCost a y, rpWeight := P.rpWeight,
    variableCost := P.variableCost, duration := P.duration, initialUnits := initCompact,
    availability := P.availability, capacity := P.capacity }

/-- Definitional unfolding identity for `SimpleProgram.toLifetimeCompactProgram`. -/
theorem toLifetimeCompactProgram_def (P : SimpleProgram A F K B) (initCompact : A → ℤ → ℤ → ℝ) :
    P.toLifetimeCompactProgram initCompact =
      { assets := P.assets, compactInvAssets := P.simpleInvAssets ∪ P.operationAssets,
        producerAssets := P.producerAssets, years := P.years,
        vintages := P.years ∪ (P.simpleInvAssets ∪ P.operationAssets).biUnion P.invYears,
        compactDomain := (P.simpleInvAssets ∪ P.operationAssets).biUnion fun a ↦
          P.years.biUnion fun y ↦ (P.invLifetimeWindow a y).image fun v ↦ (a, y, v),
        flows := P.flows, outFlows := P.outFlows, repPeriods := P.repPeriods, blocks := P.blocks,
        investmentCost := P.investmentCost, unitCapacity := P.unitCapacity,
        fixedCost := fun a y _ ↦ P.fixedCost a y, rpWeight := P.rpWeight,
        variableCost := P.variableCost, duration := P.duration, initialUnits := initCompact,
        availability := P.availability, capacity := P.capacity } := by rfl

/-- Membership characterization for `(P.toLifetimeCompactProgram initCompact).compactDomain`. -/
@[simp, grind =] theorem mem_compactDomain_toLifetimeCompactProgram (P : SimpleProgram A F K B)
    (initCompact : A → ℤ → ℤ → ℝ) {a : A} {y v : ℤ} :
    (a, y, v) ∈ (P.toLifetimeCompactProgram initCompact).compactDomain ↔
      a ∈ P.simpleInvAssets ∪ P.operationAssets ∧ y ∈ P.years ∧ v ∈ P.invLifetimeWindow a y := by
  rw [toLifetimeCompactProgram_def]
  simp only [Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
  exact ⟨fun ⟨a', ha', y', hy', v', hv', h₁, h₂, h₃⟩ ↦ h₁ ▸ h₂ ▸ h₃ ▸ ⟨ha', hy', hv'⟩,
    fun ⟨ha, hy, hv⟩ ↦ ⟨a, ha, y, hy, v, hv, rfl, rfl, rfl⟩⟩

/-- Active vintages of `(P.toLifetimeCompactProgram initCompact)` for `(a, y)` equal the simple
investment lifetime window `P.invLifetimeWindow a y`. -/
@[simp, grind =] theorem activeVintages_toLifetimeCompactProgram (P : SimpleProgram A F K B)
    (initCompact : A → ℤ → ℤ → ℝ) {a : A} (ha : a ∈ P.simpleInvAssets ∪ P.operationAssets)
    {y : ℤ} (hy : y ∈ P.years) :
    (P.toLifetimeCompactProgram initCompact).activeVintages a y = P.invLifetimeWindow a y := by
  ext v; rw [CompactProgram.mem_activeVintages, mem_compactDomain_toLifetimeCompactProgram]
  refine ⟨fun h ↦ h.2.2.2, fun hv ↦ ⟨?_, ha, hy, hv⟩⟩
  rw [toLifetimeCompactProgram_def]; dsimp only
  rw [Finset.mem_union, Finset.mem_biUnion]
  exact Or.inr ⟨a, ha, (P.mem_invLifetimeWindow.mp hv).1⟩

/-- Producer capacity feasibility transfers from `P.toLifetimeCompactProgram initCompact` to
`P.projectCompactPlan decomSimple x`. -/
theorem isCapacityFeasible_projectCompactPlan (P : SimpleProgram A F K B)
    (initCompact : A → ℤ → ℤ → ℝ) (decomSimple : A → ℤ → ℝ) {x : CompactPlan A F K B}
    (hCap : (P.toLifetimeCompactProgram initCompact).IsCapacityFeasible x) :
    P.IsCapacityFeasible (P.projectCompactPlan decomSimple x) := by
  rw [CompactProgram.isCapacityFeasible_iff] at hCap; rw [isCapacityFeasible_iff_inter]
  intro y hy a ha k hk b hb; rw [Finset.mem_inter] at ha
  have hBound := hCap y hy a ha.1 ha.2 k hk b hb
  rwa [CompactProgram.compactCapRHS_eq_mul_sum,
    P.activeVintages_toLifetimeCompactProgram initCompact ha.1 hy] at hBound

/-- When `P.assets = P.simpleInvAssets ∪ P.operationAssets`, projecting via `projectCompactPlan`
preserves the total system cost objective identically. -/
theorem objective_projectCompactPlan (P : SimpleProgram A F K B)
    (initCompact : A → ℤ → ℤ → ℝ) (decomSimple : A → ℤ → ℝ) (x : CompactPlan A F K B)
    (hAssets : P.assets = P.simpleInvAssets ∪ P.operationAssets) :
    P.objective (P.projectCompactPlan decomSimple x) =
      (P.toLifetimeCompactProgram initCompact).objective x := by
  rw [objective_def, CompactProgram.objective_def]
  have hInv : P.invObjective (P.projectCompactPlan decomSimple x) =
      (P.toLifetimeCompactProgram initCompact).invObjective x := by
    rw [invObjective_def, CompactProgram.invObjective_def, toLifetimeCompactProgram_def]; rfl
  have hVar : P.varObjective (P.projectCompactPlan decomSimple x) =
      (P.toLifetimeCompactProgram initCompact).varObjective x := by
    rw [varObjective_def, CompactProgram.varObjective_def, toLifetimeCompactProgram_def]; rfl
  suffices hFix : P.fixedObjective (P.projectCompactPlan decomSimple x) =
      (P.toLifetimeCompactProgram initCompact).fixedObjective x by rw [hInv, hFix, hVar]
  rw [fixedObjective_def, CompactProgram.fixedObjective_def, toLifetimeCompactProgram_def]
  dsimp only; rw [Finset.sum_biUnion]
  · rw [hAssets]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [projectCompactPlan_availSimple, Finset.mul_sum, Finset.sum_image]
      intro v₁ _ v₂ _ hEq; exact congrArg (fun t : A × ℤ × ℤ ↦ t.2.2) hEq
    · intro y₁ _ y₂ _ hne; simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image]
      rintro _ ⟨v₁, _, rfl⟩ ⟨v₂, _, hEq⟩; exact hne (congrArg (fun q : A × ℤ × ℤ ↦ q.2.1) hEq).symm
  · intro a₁ _ a₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_biUnion, Finset.mem_image]
    rintro _ ⟨y₁, _, v₁, _, rfl⟩ ⟨y₂, _, v₂, _, hEq⟩; exact hne (congrArg Prod.fst hEq).symm

/-- Zero-decommissioning exact reduction from `P.toLifetimeCompactProgram initCompact` to `P`. -/
theorem isConstraintFeasible_projectCompactPlan_zero (P : SimpleProgram A F K B)
    (initCompact : A → ℤ → ℤ → ℝ) {x : CompactPlan A F K B}
    (hx : (P.toLifetimeCompactProgram initCompact).IsConstraintFeasible x)
    (hDecom : x.decomCompact = 0)
    (hInit : ∀ a ∈ P.simpleInvAssets ∪ P.operationAssets, ∀ y ∈ P.years,
      P.initialUnits a y = ∑ v ∈ P.invLifetimeWindow a y, initCompact a y v) :
    P.IsConstraintFeasible (P.projectCompactPlan 0 x) := by
  rw [CompactProgram.isConstraintFeasible_iff] at hx; rw [isConstraintFeasible_iff]
  refine ⟨?_, P.isCapacityFeasible_projectCompactPlan initCompact 0 hx.2⟩
  rw [isAvailUnitsBalanced_iff_union]; rw [CompactProgram.isAvailUnitsBalanced_iff] at hx
  intro a ha y hy
  have hEach : ∀ v ∈ P.invLifetimeWindow a y,
      x.availCompact a y v = initCompact a y v + x.inv a v := by
    intro v hv
    have hvAct : v ∈ (P.toLifetimeCompactProgram initCompact).activeVintages a y := by
      rwa [P.activeVintages_toLifetimeCompactProgram initCompact ha hy]
    rw [CompactProgram.mem_activeVintages] at hvAct
    rw [hx.1 a ha y hy v hvAct.1 hvAct.2, CompactProgram.availCompactRHS_def, hDecom]
    simp only [Pi.zero_apply, Finset.sum_const_zero, sub_zero]; rfl
  rw [projectCompactPlan_availSimple, Finset.sum_congr rfl hEach, Finset.sum_add_distrib,
    availSimpleRHS_def, hInit a ha y hy, projectCompactPlan_inv, projectCompactPlan_decomSimple]
  simp only [Pi.zero_apply, Finset.sum_const_zero, sub_zero]

/-- Zero-decommissioning LP-feasibility reduction from `P.toLifetimeCompactProgram initCompact`. -/
theorem isLPFeasible_projectCompactPlan_zero (P : SimpleProgram A F K B)
    (initCompact : A → ℤ → ℤ → ℝ) {x : CompactPlan A F K B}
    (hx : (P.toLifetimeCompactProgram initCompact).IsLPFeasible x)
    (hDecom : x.decomCompact = 0)
    (hInit : ∀ a ∈ P.simpleInvAssets ∪ P.operationAssets, ∀ y ∈ P.years,
      P.initialUnits a y = ∑ v ∈ P.invLifetimeWindow a y, initCompact a y v) :
    P.IsLPFeasible (P.projectCompactPlan 0 x) := by
  rw [CompactProgram.isLPFeasible_iff] at hx; rw [isLPFeasible_iff]
  exact ⟨P.isConstraintFeasible_projectCompactPlan_zero initCompact hx.1 hDecom hInit,
    P.isNonneg_projectCompactPlan (fun _ _ ↦ le_rfl) hx.2⟩

/-- Horizon-spanning lifetime reduction from `P.toLifetimeCompactProgram initCompact` to `P`
using `P.horizonDecomSimple x`. -/
theorem isConstraintFeasible_projectCompactPlan_horizon (P : SimpleProgram A F K B)
    (initCompact : A → ℤ → ℤ → ℝ) {x : CompactPlan A F K B}
    (hx : (P.toLifetimeCompactProgram initCompact).IsConstraintFeasible x)
    (hSpan : ∀ a ∈ P.simpleInvAssets ∪ P.operationAssets, ∀ y ∈ P.years, ∀ i ∈ P.years,
      y - P.technicalLifetime a + 1 ≤ i)
    (hInvYears : ∀ a ∈ P.simpleInvAssets ∪ P.operationAssets, P.invYears a = P.years)
    (hInit : ∀ a ∈ P.simpleInvAssets ∪ P.operationAssets, ∀ y ∈ P.years,
      P.initialUnits a y = ∑ v ∈ P.invLifetimeWindow a y, initCompact a y v) :
    P.IsConstraintFeasible (P.projectCompactPlan (P.horizonDecomSimple x) x) := by
  rw [CompactProgram.isConstraintFeasible_iff] at hx; rw [isConstraintFeasible_iff]
  refine ⟨?_, P.isCapacityFeasible_projectCompactPlan initCompact (P.horizonDecomSimple x) hx.2⟩
  rw [isAvailUnitsBalanced_iff_union]; rw [CompactProgram.isAvailUnitsBalanced_iff] at hx
  intro a ha y hy
  have hInvWin : P.invLifetimeWindow a y = {v ∈ P.years | v ≤ y} := by
    ext v; rw [mem_invLifetimeWindow, hInvYears a ha, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hSpan a ha y hy v h.1, h.2⟩⟩
  have hDecomWin : P.decomLifetimeWindow a y = {i ∈ P.years | i ≤ y} := by
    ext i; rw [mem_decomLifetimeWindow, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hSpan a ha y hy i h.1, h.2⟩⟩
  have hEach : ∀ v ∈ P.invLifetimeWindow a y,
      x.availCompact a y v = initCompact a y v + x.inv a v -
        ∑ i ∈ {i ∈ P.years | v < i ∧ i ≤ y}, x.decomCompact a i v := by
    intro v hv
    have hvAct : v ∈ (P.toLifetimeCompactProgram initCompact).activeVintages a y := by
      rwa [P.activeVintages_toLifetimeCompactProgram initCompact ha hy]
    rw [CompactProgram.mem_activeVintages] at hvAct
    rw [hx.1 a ha y hy v hvAct.1 hvAct.2, CompactProgram.availCompactRHS_def]
    have hvY : v ∈ P.years := (Finset.mem_filter.mp (hInvWin ▸ hv)).1
    have hSubWin : (P.toLifetimeCompactProgram initCompact).decomCompactWindow a y v =
        {i ∈ P.years | v < i ∧ i ≤ y} := by
      ext i; rw [CompactProgram.mem_decomCompactWindow, mem_compactDomain_toLifetimeCompactProgram,
        Finset.mem_filter]
      refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨hiY, hvi, hiy⟩ ↦ ⟨hiY, ⟨hvi, hiy⟩, ha, hiY, ?_⟩⟩
      rw [mem_invLifetimeWindow, hInvYears a ha]; exact ⟨hvY, hSpan a ha i hiY v hvY, le_of_lt hvi⟩
    rw [hSubWin]; rfl
  have hDecomSwap :
      (∑ v ∈ {v ∈ P.years | v ≤ y}, ∑ i ∈ {i ∈ P.years | v < i ∧ i ≤ y}, x.decomCompact a i v) =
        ∑ i ∈ {i ∈ P.years | i ≤ y}, ∑ v ∈ {v ∈ P.years | v < i}, x.decomCompact a i v := by
    have hL :
        (∑ v ∈ {v ∈ P.years | v ≤ y}, ∑ i ∈ {i ∈ P.years | v < i ∧ i ≤ y}, x.decomCompact a i v) =
          ∑ v ∈ P.years, ∑ i ∈ P.years, if v < i ∧ i ≤ y then x.decomCompact a i v else 0 := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs with hvy
      · rw [Finset.sum_filter]
      · symm; refine Finset.sum_eq_zero fun i _ ↦ ?_; split_ifs with hviy
        · exact absurd (le_of_lt (lt_of_lt_of_le hviy.1 hviy.2)) hvy
        · rfl
    have hR : (∑ i ∈ {i ∈ P.years | i ≤ y}, ∑ v ∈ {v ∈ P.years | v < i}, x.decomCompact a i v) =
        ∑ i ∈ P.years, ∑ v ∈ P.years, if v < i ∧ i ≤ y then x.decomCompact a i v else 0 := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hiy
      · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hvlt : v < i <;> simp [hvlt, hiy]
      · symm; refine Finset.sum_eq_zero fun v _ ↦ ?_; split_ifs with hboth
        · exact absurd hboth.2 hiy
        · rfl
    rw [hL, hR, Finset.sum_comm]
  rw [projectCompactPlan_availSimple, Finset.sum_congr rfl hEach, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, availSimpleRHS_def, hInit a ha y hy, projectCompactPlan_inv,
    projectCompactPlan_decomSimple, hDecomWin]
  simp only [horizonDecomSimple_apply]; rw [← hDecomSwap, ← hInvWin]

/-- Horizon-spanning LP-feasibility reduction from `P.toLifetimeCompactProgram initCompact`. -/
theorem isLPFeasible_projectCompactPlan_horizon (P : SimpleProgram A F K B)
    (initCompact : A → ℤ → ℤ → ℝ) {x : CompactPlan A F K B}
    (hx : (P.toLifetimeCompactProgram initCompact).IsLPFeasible x)
    (hSpan : ∀ a ∈ P.simpleInvAssets ∪ P.operationAssets, ∀ y ∈ P.years, ∀ i ∈ P.years,
      y - P.technicalLifetime a + 1 ≤ i)
    (hInvYears : ∀ a ∈ P.simpleInvAssets ∪ P.operationAssets, P.invYears a = P.years)
    (hInit : ∀ a ∈ P.simpleInvAssets ∪ P.operationAssets, ∀ y ∈ P.years,
      P.initialUnits a y = ∑ v ∈ P.invLifetimeWindow a y, initCompact a y v) :
    P.IsLPFeasible (P.projectCompactPlan (P.horizonDecomSimple x) x) := by
  rw [CompactProgram.isLPFeasible_iff] at hx
  have hxNonneg := (CompactPlan.isNonneg_iff x).mp hx.2; rw [isLPFeasible_iff]
  refine ⟨P.isConstraintFeasible_projectCompactPlan_horizon initCompact hx.1 hSpan hInvYears hInit,
    P.isNonneg_projectCompactPlan (fun a i ↦ ?_) hx.2⟩
  rw [horizonDecomSimple_apply]; exact Finset.sum_nonneg fun v _ ↦ hxNonneg.2.1 a i v

end LifetimeReduction
end SimpleProgram

/-! ### Concrete non-degenerate intended-domain witnesses -/

section BenchmarkWitnesses

/-- Concrete two-asset (`false` for wind, `true` for solar), three-year (`{2030, 2040, 2050}`)
compact investment program with all six causal `(y, v)` vintage-year pairs per asset. -/
noncomputable def twoAssetBenchmarkProgram : CompactProgram Bool Bool ℤ Unit :=
  { assets := {false, true}, compactInvAssets := {false, true},
    producerAssets := fun _ ↦ {false, true}, years := {2030, 2040, 2050},
    vintages := {2030, 2040, 2050},
    compactDomain := ({false, true} : Finset Bool).biUnion fun a ↦
      ({(2030, 2030), (2040, 2030), (2040, 2040), (2050, 2030), (2050, 2040),
        (2050, 2050)} : Finset (ℤ × ℤ)).image fun yv ↦ (a, yv.1, yv.2),
    flows := {false, true}, outFlows := fun a _ ↦ {a}, repPeriods := fun y ↦ {y},
    blocks := fun _ ↦ {()}, investmentCost := fun a _ ↦ if a then 800 else 1000,
    unitCapacity := fun a ↦ if a then 50 else 100, fixedCost := fun a _ _ ↦ if a then 15 else 25,
    rpWeight := fun _ ↦ 1, variableCost := fun f _ ↦ if f then 2 else 3,
    duration := fun _ ↦ 8760, initialUnits := fun _ _ _ ↦ 0,
    availability := fun a _ _ ↦ if a then (1 / 4 : ℝ) else 2 / 5,
    capacity := fun a _ ↦ if a then 50 else 100 }

/-- Concrete strictly positive compact plan for `twoAssetBenchmarkProgram` investing two units per
asset in 2030 and dispatching positive generation flows in every operational year. -/
noncomputable def twoAssetBenchmarkPlan : CompactPlan Bool Bool ℤ Unit :=
  { inv := fun _ v ↦ if v = 2030 then 2 else 0, decomCompact := fun _ _ _ ↦ 0,
    availCompact := fun _ _ v ↦ if v = 2030 then 2 else 0,
    flow := fun f k _ ↦ if k ∈ ({2030, 2040, 2050} : Finset ℤ) then (if f then 10 else 20) else 0 }

/-- The vintage set of `twoAssetBenchmarkProgram` is nonempty. -/
theorem twoAssetBenchmark_vintages_nonempty : twoAssetBenchmarkProgram.vintages.Nonempty :=
  ⟨2030, by dsimp only [twoAssetBenchmarkProgram]; decide⟩

/-- Representative periods of `twoAssetBenchmarkProgram` are pairwise disjoint across years. -/
theorem twoAssetBenchmark_repPeriods_disjoint :
    ∀ y₁ ∈ twoAssetBenchmarkProgram.years, ∀ y₂ ∈ twoAssetBenchmarkProgram.years, y₁ ≠ y₂ →
      Disjoint (twoAssetBenchmarkProgram.repPeriods y₁)
        (twoAssetBenchmarkProgram.repPeriods y₂) :=
  fun _ _ _ _ hne ↦ Finset.disjoint_singleton.mpr hne

/-- Outgoing producer flows of `twoAssetBenchmarkProgram` are pairwise disjoint across assets. -/
theorem twoAssetBenchmark_outFlows_disjoint :
    ∀ y ∈ twoAssetBenchmarkProgram.years,
      ∀ a₁ ∈ twoAssetBenchmarkProgram.compactInvAssets ∩ twoAssetBenchmarkProgram.producerAssets y,
        ∀ a₂ ∈ twoAssetBenchmarkProgram.compactInvAssets ∩
            twoAssetBenchmarkProgram.producerAssets y, a₁ ≠ a₂ →
          Disjoint (twoAssetBenchmarkProgram.outFlows a₁ y)
            (twoAssetBenchmarkProgram.outFlows a₂ y) :=
  fun _ _ _ _ _ _ hne ↦ Finset.disjoint_singleton.mpr hne

/-- Effective per-unit capacities in `twoAssetBenchmarkProgram` are non-negative on active slots. -/
theorem twoAssetBenchmark_cap_nonneg :
    ∀ y ∈ twoAssetBenchmarkProgram.years,
      ∀ a ∈ twoAssetBenchmarkProgram.compactInvAssets ∩ twoAssetBenchmarkProgram.producerAssets y,
        ∀ k ∈ twoAssetBenchmarkProgram.repPeriods y, ∀ b ∈ twoAssetBenchmarkProgram.blocks k,
          0 ≤ twoAssetBenchmarkProgram.availability a k b *
            twoAssetBenchmarkProgram.capacity a y := by
  intro _ _ a _ _ _ _ _; cases a <;> norm_num [twoAssetBenchmarkProgram]

/-- Joint intended-domain non-vacuity witness: `twoAssetBenchmarkPlan` is LP-feasible for
`twoAssetBenchmarkProgram` with strictly positive investments, capacities, and flows. -/
theorem twoAssetBenchmark_isLPFeasible :
    twoAssetBenchmarkProgram.IsLPFeasible twoAssetBenchmarkPlan ∧
      0 < twoAssetBenchmarkPlan.inv false 2030 ∧ 0 < twoAssetBenchmarkPlan.inv true 2030 ∧
      0 < twoAssetBenchmarkPlan.flow false 2030 () ∧
      0 < twoAssetBenchmarkPlan.flow true 2030 () := by
  have hNonneg : twoAssetBenchmarkPlan.IsNonneg := by
    rw [CompactPlan.isNonneg_iff]
    refine ⟨fun _ _ ↦ ?_, fun _ _ _ ↦ by norm_num [twoAssetBenchmarkPlan], fun _ _ _ ↦ ?_,
      fun f _ _ ↦ ?_⟩
    · dsimp only [twoAssetBenchmarkPlan]; split_ifs <;> norm_num
    · dsimp only [twoAssetBenchmarkPlan]; split_ifs <;> norm_num
    · cases f <;> dsimp only [twoAssetBenchmarkPlan] <;> split_ifs <;> norm_num
  refine ⟨?_, by norm_num [twoAssetBenchmarkPlan], by norm_num [twoAssetBenchmarkPlan],
    by norm_num [twoAssetBenchmarkPlan], by norm_num [twoAssetBenchmarkPlan]⟩
  rw [CompactProgram.isLPFeasible_iff, CompactProgram.isConstraintFeasible_iff]
  refine ⟨⟨?_, ?_⟩, hNonneg⟩
  · rw [CompactProgram.isAvailUnitsBalanced_iff]; intro a _ y _ v _ _
    rw [CompactProgram.availCompactRHS_def]; dsimp only [twoAssetBenchmarkProgram,
      twoAssetBenchmarkPlan]; simp only [Finset.sum_const_zero, zero_add, sub_zero]
  · rw [CompactProgram.isCapacityFeasible_iff]; intro y hy a _ _ k hk b _
    rw [Finset.mem_singleton.mp hk]
    have hyMem : y ∈ ({2030, 2040, 2050} : Finset ℤ) := hy
    have hyCases : y = 2030 ∨ y = 2040 ∨ y = 2050 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hyMem
    have hAct2030 : 2030 ∈ twoAssetBenchmarkProgram.activeVintages a y := by
      rw [CompactProgram.mem_activeVintages]; dsimp only [twoAssetBenchmarkProgram]
      rcases hyCases with rfl | rfl | rfl <;> cases a <;> decide
    have hSumGe : 2 ≤ ∑ v' ∈ twoAssetBenchmarkProgram.activeVintages a y,
        twoAssetBenchmarkPlan.availCompact a y v' := by
      have hTerm : (2 : ℝ) = twoAssetBenchmarkPlan.availCompact a y 2030 := by
        norm_num [twoAssetBenchmarkPlan]
      rw [hTerm]; exact Finset.single_le_sum
        (fun v' _ ↦ ((CompactPlan.isNonneg_iff _).mp hNonneg).2.2.1 a y v') hAct2030
    rw [CompactProgram.compactCapRHS_eq_mul_sum]
    cases a
    · have hLHS : (∑ f ∈ twoAssetBenchmarkProgram.outFlows false y,
          twoAssetBenchmarkPlan.flow f y b) = 20 := by
        dsimp only [twoAssetBenchmarkProgram, twoAssetBenchmarkPlan]
        rw [Finset.sum_singleton, ite_eq_left_iff.mpr fun h ↦ absurd hyMem h]; norm_num
      have hFac : twoAssetBenchmarkProgram.availability false y b *
          twoAssetBenchmarkProgram.capacity false y = 40 := by norm_num [twoAssetBenchmarkProgram]
      rw [hLHS, hFac]; linarith
    · have hLHS : (∑ f ∈ twoAssetBenchmarkProgram.outFlows true y,
          twoAssetBenchmarkPlan.flow f y b) = 10 := by
        dsimp only [twoAssetBenchmarkProgram, twoAssetBenchmarkPlan]
        rw [Finset.sum_singleton, ite_eq_left_iff.mpr fun h ↦ absurd hyMem h]; norm_num
      have hFac : twoAssetBenchmarkProgram.availability true y b *
          twoAssetBenchmarkProgram.capacity true y = 25 / 2 := by
        norm_num [twoAssetBenchmarkProgram]
      rw [hLHS, hFac]; linarith

/-- Instantiation of exact optimal-value equality on `twoAssetBenchmarkProgram`. -/
theorem twoAssetBenchmark_sInf_eq :
    sInf (twoAssetBenchmarkProgram.toVintageProgram.objective ''
      {z | twoAssetBenchmarkProgram.toVintageProgram.IsStrictLPFeasible z}) =
      sInf (twoAssetBenchmarkProgram.objective ''
        {x | twoAssetBenchmarkProgram.IsLPFeasible x}) :=
  twoAssetBenchmarkProgram.sInf_objective_toVintageProgram_eq twoAssetBenchmark_vintages_nonempty
    twoAssetBenchmark_repPeriods_disjoint twoAssetBenchmark_outFlows_disjoint

/-- Single-asset, three-year (`{1, 2, 3}`) simple program with technical lifetime `L = 2`
witnessing divergence between simple rolling-window and compact vintage-tracked decommissioning. -/
noncomputable def earlyDecomSimpleProgram : SimpleProgram Unit Unit ℤ Unit :=
  { assets := {()}, simpleInvAssets := {()}, operationAssets := ∅, producerAssets := fun _ ↦ {()},
    years := {1, 2, 3}, invYears := fun _ ↦ {1, 2, 3}, flows := {()}, outFlows := fun _ _ ↦ {()},
    repPeriods := fun y ↦ {y}, blocks := fun _ ↦ {()}, investmentCost := fun _ _ ↦ 100,
    unitCapacity := fun _ ↦ 1, fixedCost := fun _ _ ↦ 10, rpWeight := fun _ ↦ 1,
    variableCost := fun _ _ ↦ 1, duration := fun _ ↦ 1, initialUnits := fun _ _ ↦ 0,
    technicalLifetime := fun _ ↦ 2, availability := fun _ _ _ ↦ 1, capacity := fun _ _ ↦ 1 }

/-- Associated finite-lifetime compact program for `earlyDecomSimpleProgram` with zero initial
units. -/
noncomputable def earlyDecomCompactProgram : CompactProgram Unit Unit ℤ Unit :=
  earlyDecomSimpleProgram.toLifetimeCompactProgram 0

/-- Compact plan investing 1 unit in year `1` and early-decommissioning that unit in year `2`. -/
noncomputable def earlyDecomCompactPlan : CompactPlan Unit Unit ℤ Unit :=
  { inv := fun _ v ↦ if v = 1 then 1 else 0,
    decomCompact := fun _ i v ↦ if i = 2 ∧ v = 1 then 1 else 0,
    availCompact := fun _ y v ↦ if y = 1 ∧ v = 1 then 1 else 0, flow := fun _ _ _ ↦ 0 }

private theorem mem_invLifetimeWindow_earlyDecom {y v : ℤ} :
    v ∈ earlyDecomSimpleProgram.invLifetimeWindow () y ↔
      (v = 1 ∨ v = 2 ∨ v = 3) ∧ y - 1 ≤ v ∧ v ≤ y := by
  rw [SimpleProgram.mem_invLifetimeWindow]; dsimp only [earlyDecomSimpleProgram]
  simp only [Finset.mem_insert, Finset.mem_singleton]; omega

private theorem earlyDecom_invWindow3 :
    earlyDecomSimpleProgram.invLifetimeWindow () 3 = {2, 3} := by
  ext i
  simp only [mem_invLifetimeWindow_earlyDecom, Finset.mem_insert, Finset.mem_singleton]; omega

private theorem earlyDecom_decomWindow3 :
    earlyDecomSimpleProgram.decomLifetimeWindow () 3 = {2, 3} := by
  ext i; simp only [SimpleProgram.mem_decomLifetimeWindow, earlyDecomSimpleProgram,
    Finset.mem_insert, Finset.mem_singleton]; omega

private theorem mem_decomCompactWindow_earlyDecom {y v i : ℤ} :
    i ∈ earlyDecomCompactProgram.decomCompactWindow () y v ↔
      (i = 1 ∨ i = 2 ∨ i = 3) ∧ (v < i ∧ i ≤ y) ∧
        (v = 1 ∨ v = 2 ∨ v = 3) ∧ i - 1 ≤ v ∧ v ≤ i := by
  rw [CompactProgram.mem_decomCompactWindow]
  change i ∈ (earlyDecomSimpleProgram.toLifetimeCompactProgram 0).years ∧ (v < i ∧ i ≤ y) ∧
    ((), i, v) ∈ (earlyDecomSimpleProgram.toLifetimeCompactProgram 0).compactDomain ↔ _
  rw [SimpleProgram.mem_compactDomain_toLifetimeCompactProgram, mem_invLifetimeWindow_earlyDecom,
    SimpleProgram.toLifetimeCompactProgram_def]; dsimp only [earlyDecomSimpleProgram]
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
    or_false, true_and]; tauto

private theorem earlyDecom_decomWindow_eq_empty {y v : ℤ} (hyv : y ≤ v) :
    earlyDecomCompactProgram.decomCompactWindow () y v = ∅ := by
  ext i; simp only [mem_decomCompactWindow_earlyDecom, Finset.notMem_empty, iff_false]
  rintro ⟨_, hvi, _⟩; omega

/-- `earlyDecomCompactPlan` is LP-feasible for `earlyDecomCompactProgram`. -/
theorem earlyDecomCompactPlan_isLPFeasible :
    earlyDecomCompactProgram.IsLPFeasible earlyDecomCompactPlan := by
  have hNonneg : earlyDecomCompactPlan.IsNonneg := by
    rw [CompactPlan.isNonneg_iff]
    refine ⟨fun _ _ ↦ ?_, fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_, fun _ _ _ ↦ le_rfl⟩ <;>
      · dsimp only [earlyDecomCompactPlan]; split_ifs <;> norm_num
  rw [CompactProgram.isLPFeasible_iff, CompactProgram.isConstraintFeasible_iff]
  refine ⟨⟨?_, ?_⟩, hNonneg⟩
  · rw [CompactProgram.isAvailUnitsBalanced_iff]; intro a _ y hy v _ hdom; cases a
    have hdom' : ((), y, v) ∈
        (earlyDecomSimpleProgram.toLifetimeCompactProgram 0).compactDomain := hdom
    rw [SimpleProgram.mem_compactDomain_toLifetimeCompactProgram] at hdom'
    have hvWin := mem_invLifetimeWindow_earlyDecom.mp hdom'.2.2
    have hyCases : y = 1 ∨ y = 2 ∨ y = 3 := by
      have hy' : y ∈ ({1, 2, 3} : Finset ℤ) := hy
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hy'
    rw [CompactProgram.availCompactRHS_def]
    rcases hyCases with rfl | rfl | rfl <;> rcases hvWin.1 with rfl | rfl | rfl <;> try omega
    · rw [earlyDecom_decomWindow_eq_empty le_rfl]; norm_num [earlyDecomCompactProgram,
        SimpleProgram.toLifetimeCompactProgram_def, earlyDecomCompactPlan]
    · have hW : earlyDecomCompactProgram.decomCompactWindow () 2 1 = {2} := by
        ext i; simp only [mem_decomCompactWindow_earlyDecom, Finset.mem_singleton]
        exact ⟨fun ⟨_, hvi, _⟩ ↦ by omega, by rintro rfl; decide⟩
      rw [hW]; norm_num [earlyDecomCompactProgram, SimpleProgram.toLifetimeCompactProgram_def,
        earlyDecomCompactPlan]
    · rw [earlyDecom_decomWindow_eq_empty le_rfl]; norm_num [earlyDecomCompactProgram,
        SimpleProgram.toLifetimeCompactProgram_def, earlyDecomCompactPlan]
    · have hW : earlyDecomCompactProgram.decomCompactWindow () 3 2 = {3} := by
        ext i; simp only [mem_decomCompactWindow_earlyDecom, Finset.mem_singleton]
        exact ⟨fun ⟨_, hvi, _⟩ ↦ by omega, by rintro rfl; decide⟩
      rw [hW]; norm_num [earlyDecomCompactProgram, SimpleProgram.toLifetimeCompactProgram_def,
        earlyDecomCompactPlan]
    · rw [earlyDecom_decomWindow_eq_empty le_rfl]; norm_num [earlyDecomCompactProgram,
        SimpleProgram.toLifetimeCompactProgram_def, earlyDecomCompactPlan]
  · rw [CompactProgram.isCapacityFeasible_iff]; intro y _ a _ _ k _ b _; cases a
    rw [CompactProgram.compactCapRHS_def]; simp only [earlyDecomCompactPlan, Finset.sum_const_zero]
    refine Finset.sum_nonneg fun v _ ↦ ?_
    rw [show earlyDecomCompactProgram = earlyDecomSimpleProgram.toLifetimeCompactProgram 0 from rfl,
      SimpleProgram.toLifetimeCompactProgram_def]
    dsimp only [earlyDecomSimpleProgram]; split_ifs <;> norm_num

/-- Total active available units in year `3` under `earlyDecomCompactPlan` equal `0`. -/
theorem earlyDecomCompactPlan_availYear3_eq_zero :
    (earlyDecomSimpleProgram.projectCompactPlan
      (earlyDecomSimpleProgram.horizonDecomSimple earlyDecomCompactPlan)
      earlyDecomCompactPlan).availSimple () 3 = 0 := by
  rw [SimpleProgram.projectCompactPlan_availSimple, earlyDecom_invWindow3]
  norm_num [earlyDecomCompactPlan]

/-- Under `earlyDecomSimpleProgram`, projecting `earlyDecomCompactPlan` with aggregated annual
decommissioning (`decomSimple () 2 = 1`) causes `availSimpleRHS` in year `3` to evaluate to
`-1 < 0`, because `inv () 1 = 1` ages out of the rolling `[2, 3]` window while `decomSimple () 2`
remains inside `[2, 3]`. -/
theorem earlyDecomSimple_availRHS_year3_eq_neg_one :
    let ySimple := earlyDecomSimpleProgram.projectCompactPlan
      (earlyDecomSimpleProgram.horizonDecomSimple earlyDecomCompactPlan) earlyDecomCompactPlan
    ySimple.decomSimple () 2 = 1 ∧
      earlyDecomSimpleProgram.availSimpleRHS ySimple () 3 = -1 ∧
      earlyDecomSimpleProgram.availSimpleRHS ySimple () 3 < 0 := by
  dsimp only
  have hDec2 : earlyDecomSimpleProgram.horizonDecomSimple earlyDecomCompactPlan () 2 = 1 := by
    rw [SimpleProgram.horizonDecomSimple_def]
    have hFilt : {v ∈ earlyDecomSimpleProgram.years | v < 2} = {1} := by
      ext v; simp only [Finset.mem_filter, earlyDecomSimpleProgram, Finset.mem_insert,
        Finset.mem_singleton]; omega
    rw [hFilt]; norm_num [earlyDecomCompactPlan]
  have hDec3 : earlyDecomSimpleProgram.horizonDecomSimple earlyDecomCompactPlan () 3 = 0 := by
    rw [SimpleProgram.horizonDecomSimple_def]
    have hFilt : {v ∈ earlyDecomSimpleProgram.years | v < 3} = {1, 2} := by
      ext v; simp only [Finset.mem_filter, earlyDecomSimpleProgram, Finset.mem_insert,
        Finset.mem_singleton]; omega
    rw [hFilt]; norm_num [earlyDecomCompactPlan]
  have hRHS : earlyDecomSimpleProgram.availSimpleRHS
      (earlyDecomSimpleProgram.projectCompactPlan
        (earlyDecomSimpleProgram.horizonDecomSimple earlyDecomCompactPlan)
        earlyDecomCompactPlan) () 3 = -1 := by
    rw [SimpleProgram.availSimpleRHS_def, earlyDecom_invWindow3, earlyDecom_decomWindow3,
      SimpleProgram.projectCompactPlan_inv, SimpleProgram.projectCompactPlan_decomSimple,
      Finset.sum_pair (by decide : (2 : ℤ) ≠ 3), Finset.sum_pair (by decide : (2 : ℤ) ≠ 3),
      hDec2, hDec3]
    norm_num [earlyDecomSimpleProgram, earlyDecomCompactPlan]
  exact ⟨hDec2, hRHS, by linarith⟩

/-- No LP-feasible simple plan for `earlyDecomSimpleProgram` can realize the investment trajectory
of `earlyDecomCompactPlan` together with `decomSimple () 2 = 1` and `decomSimple () 3 = 0`. -/
theorem earlyDecomSimple_not_isLPFeasible (s : SimplePlan Unit Unit ℤ Unit)
    (hInv : s.inv = earlyDecomCompactPlan.inv)
    (hDec2 : s.decomSimple () 2 = 1) (hDec3 : s.decomSimple () 3 = 0) :
    ¬earlyDecomSimpleProgram.IsLPFeasible s := by
  intro hs
  rw [SimpleProgram.isLPFeasible_iff, SimpleProgram.isConstraintFeasible_iff,
    SimpleProgram.isAvailUnitsBalanced_iff, SimplePlan.isNonneg_iff] at hs
  have hBal3 := hs.1.1 () (Or.inl (Finset.mem_singleton_self ())) 3
    (by dsimp only [earlyDecomSimpleProgram]; decide)
  have hNonneg3 := hs.2.2.2.1 () 3
  rw [SimpleProgram.availSimpleRHS_def, earlyDecom_invWindow3, earlyDecom_decomWindow3, hInv,
    Finset.sum_pair (by decide : (2 : ℤ) ≠ 3), Finset.sum_pair (by decide : (2 : ℤ) ≠ 3),
    hDec2, hDec3] at hBal3
  norm_num [earlyDecomSimpleProgram, earlyDecomCompactPlan] at hBal3; linarith

end BenchmarkWitnesses

end Papers.arxiv_2505_00379
