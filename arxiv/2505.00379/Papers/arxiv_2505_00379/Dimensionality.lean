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
public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Finset.Prod
public import Papers.arxiv_2505_00379.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dimensionality Analysis and Multi-Year Wind Benchmark

This module formalizes the active variable index sets, capacity-constraint index sets, exact
cardinality scaling formulas, dimensionality reduction theorems, and concrete three-decade wind
investment benchmark under standard Lean axioms for the simple, vintage, and compact multi-year
energy investment formulations (`arXiv:2505.00379v1`).

For a planning horizon `Y : Finset ℤ` of `n = Y.card` years, tracking investments by both
operational year `y ∈ Y` and commissioning vintage `v ∈ Y` with `v ≤ y` induces the upper-triangular
active-pair set `horizonActivePairs Y` of cardinality `n * (n + 1) / 2`, while post-commissioning
decommissioning (`v < y`) induces the strict triangular set `horizonStrictPairs Y` of cardinality
`n * (n - 1) / 2`. Eliminating the vintage index `v` from operational flow variables and producer
capacity constraints in the compact formulation restores the operational variable and constraint
counts of the simple formulation while preserving vintage-tracked unit accounting.

## Main declarations

* `Papers.arxiv_2505_00379.horizonActivePairs` and
  `Papers.arxiv_2505_00379.horizonStrictPairs`:
  triangular `(y, v)` horizon pair sets (`v ≤ y` and `v < y`) together with exact cardinality
  identities (`card_horizonActivePairs_eq_add`, `card_horizonStrictPairs`,
  `card_horizonActivePairs`, `card_lt_card_horizonActivePairs`).
* `SimpleProgram.invVarSet`, `SimpleProgram.decomVarSet`, `SimpleProgram.prodVarSet`,
  `SimpleProgram.capConstraintSet` (and `*Count` cardinalities):
  active variable and producer capacity-constraint index sets and closed-form count formulas for the
  simple investment formulation.
* `VintageProgram.invVarSet`, `VintageProgram.decomVarSet`, `VintageProgram.prodVarSet`,
  `VintageProgram.capConstraintSet` (and `*Count` cardinalities):
  active variable and vintage-disaggregated capacity-constraint index sets and closed-form count
  formulas for the vintage investment formulation.
* `CompactProgram.invVarSet`, `CompactProgram.accumVarSet`, `CompactProgram.decomVarSet`,
  `CompactProgram.prodVarSet`, `CompactProgram.capConstraintSet` (and `*Count` cardinalities):
  active variable and aggregated capacity-constraint index sets, closed-form count formulas,
  operational dimensionality match with `SimpleProgram`, and exact savings and strict dimensionality
  reduction theorems relative to `VintageProgram`.
* `Papers.arxiv_2505_00379.windYears2030to2050`, `windSimple2030`, `windVintage2030`,
  `windCompact2030`, and `windSimplePlan2030`, `windVintagePlan2030`, `windCompactPlan2030`:
  concrete non-degenerate wind-power programs over `{2030, 2040, 2050}` verifying the `(3, 3, 3, 3)`
  vs `(3, 6, 6, 6)` vs `(3, 6, 3, 3, 3)` variable/constraint counts and inhabited LP feasibility
  with strictly positive investments and flows in every planning year.

## Source correspondence

* Abstract, Section 1, and Section 3 (lines 47–55, 162–165): structural dimensionality comparison
  across the simple, vintage, and compact formulations (`CompactProgram.prodVarCount_eq_simple`,
  `CompactProgram.capConstraintCount_eq_simple`, `CompactProgram.capConstraintCount_lt_vintage`,
  `CompactProgram.prodVarCount_lt_vintage`).
* Section 2.1, Equations (1)–(3) (lines 65–78): `SimpleProgram.invVarSet`,
  `SimpleProgram.decomVarSet`, `SimpleProgram.prodVarSet`, `SimpleProgram.capConstraintSet`.
* Section 2.2 (lines 95–125): `horizonActivePairs`, `horizonStrictPairs`,
  `VintageProgram.invVarSet`, `VintageProgram.decomVarSet`, `VintageProgram.prodVarSet`,
  `VintageProgram.capConstraintSet`, and the `{2030, 2040, 2050}` wind-power benchmark
  (`windSimple2030`, `windVintage2030`, `windCompact2030`, lines 106–122).
* Section 2.3, Equations (4)–(6) (lines 128–150): `CompactProgram.invVarSet`,
  `CompactProgram.accumVarSet`, `CompactProgram.decomVarSet`, `CompactProgram.prodVarSet`,
  `CompactProgram.capConstraintSet`, `VintageProgram.capConstraintCount_eq_compact_add`,
  `VintageProgram.prodVarCount_eq_compact_add`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_00379

/-! ### Private combinatorial helpers for disjoint indexed fibers -/

private theorem mem_biUnion_singleton_product {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {f : α → Finset β} {p : α × β} :
    p ∈ (s.biUnion fun a ↦ ({a} : Finset α) ×ˢ f a) ↔ p.1 ∈ s ∧ p.2 ∈ f p.1 := by
  rcases p with ⟨a, b⟩; simp

private theorem card_biUnion_singleton_product {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → Finset β) :
    (s.biUnion fun a ↦ ({a} : Finset α) ×ˢ f a).card = ∑ a ∈ s, (f a).card := by
  rw [Finset.card_biUnion]
  · simp
  · intro a₁ _ a₂ _ hne
    exact Finset.disjoint_product.mpr (Or.inl (Finset.disjoint_singleton.mpr hne))

private theorem nat_le_sum_of_mem {α : Type*} {s : Finset α} (f : α → ℕ) {x : α} (hx : x ∈ s) :
    f x ≤ ∑ a ∈ s, f a := by
  classical
  rw [← Finset.add_sum_erase s f hx]
  exact Nat.le_add_right _ _

/-! ### Horizon triangular vintage-year index sets and exact scaling -/

/-- Active `(operationalYear, vintage)` pairs `(y, v)` in a finite planning horizon `Y` satisfying
`v ≤ y`. -/
def horizonActivePairs (Y : Finset ℤ) : Finset (ℤ × ℤ) :=
  (Y ×ˢ Y).filter (fun p ↦ p.2 ≤ p.1)
theorem horizonActivePairs_def (Y : Finset ℤ) :
    horizonActivePairs Y = (Y ×ˢ Y).filter (fun p ↦ p.2 ≤ p.1) := by rfl
@[simp, grind =] theorem mem_horizonActivePairs {Y : Finset ℤ} {p : ℤ × ℤ} :
    p ∈ horizonActivePairs Y ↔ p.1 ∈ Y ∧ p.2 ∈ Y ∧ p.2 ≤ p.1 := by
  rw [horizonActivePairs_def, Finset.mem_filter, Finset.mem_product, and_assoc]

/-- Post-commissioning `(operationalYear, vintage)` pairs `(y, v)` in a finite planning horizon `Y`
satisfying the strict inequality `v < y`. -/
def horizonStrictPairs (Y : Finset ℤ) : Finset (ℤ × ℤ) :=
  (Y ×ˢ Y).filter (fun p ↦ p.2 < p.1)
theorem horizonStrictPairs_def (Y : Finset ℤ) :
    horizonStrictPairs Y = (Y ×ˢ Y).filter (fun p ↦ p.2 < p.1) := by rfl
@[simp, grind =] theorem mem_horizonStrictPairs {Y : Finset ℤ} {p : ℤ × ℤ} :
    p ∈ horizonStrictPairs Y ↔ p.1 ∈ Y ∧ p.2 ∈ Y ∧ p.2 < p.1 := by
  rw [horizonStrictPairs_def, Finset.mem_filter, Finset.mem_product, and_assoc]

/-- Every post-commissioning pair `(y, v)` with `v < y` is also an active pair with `v ≤ y`. -/
theorem horizonStrictPairs_subset_horizonActivePairs (Y : Finset ℤ) :
    horizonStrictPairs Y ⊆ horizonActivePairs Y := by
  intro p hp; rw [mem_horizonStrictPairs] at hp
  exact mem_horizonActivePairs.mpr ⟨hp.1, hp.2.1, le_of_lt hp.2.2⟩

/-- Monotonicity of `horizonActivePairs` with respect to planning-horizon inclusion. -/
theorem horizonActivePairs_mono {Y₁ Y₂ : Finset ℤ} (h : Y₁ ⊆ Y₂) :
    horizonActivePairs Y₁ ⊆ horizonActivePairs Y₂ := by
  intro p hp; rw [mem_horizonActivePairs] at hp ⊢; exact ⟨h hp.1, h hp.2.1, hp.2.2⟩

/-- Monotonicity of `horizonStrictPairs` with respect to planning-horizon inclusion. -/
theorem horizonStrictPairs_mono {Y₁ Y₂ : Finset ℤ} (h : Y₁ ⊆ Y₂) :
    horizonStrictPairs Y₁ ⊆ horizonStrictPairs Y₂ := by
  intro p hp; rw [mem_horizonStrictPairs] at hp ⊢; exact ⟨h hp.1, h hp.2.1, hp.2.2⟩

/-- Decomposition of active `(y, v)` pairs into strict post-commissioning pairs (`v < y`) and
same-year commissioning pairs (`v = y`) on the diagonal `Y.diag`. -/
theorem horizonActivePairs_eq_union_diag (Y : Finset ℤ) :
    horizonActivePairs Y = horizonStrictPairs Y ∪ Y.diag := by
  ext ⟨y, v⟩
  simp only [mem_horizonActivePairs, Finset.mem_union, mem_horizonStrictPairs, Finset.mem_diag]
  constructor
  · rintro ⟨hy, hv, hvy⟩
    rcases lt_or_eq_of_le hvy with hlt | rfl
    · exact Or.inl ⟨hy, hv, hlt⟩
    · exact Or.inr ⟨hv, rfl⟩
  · rintro (⟨hy, hv, hlt⟩ | ⟨hy, hEq⟩)
    · exact ⟨hy, hv, le_of_lt hlt⟩
    · subst hEq; exact ⟨hy, hy, le_rfl⟩

/-- Disjointness of strict post-commissioning pairs (`v < y`) and diagonal pairs (`y = v`). -/
theorem disjoint_horizonStrictPairs_diag (Y : Finset ℤ) :
    Disjoint (horizonStrictPairs Y) Y.diag := by
  rw [Finset.disjoint_left]
  intro ⟨y, v⟩ hStrict hDiag
  rw [mem_horizonStrictPairs] at hStrict
  rw [Finset.mem_diag] at hDiag
  dsimp only at hStrict hDiag; omega

/-- The number of active `(y, v)` pairs equals the number of strict post-commissioning pairs plus
the number of planning years. -/
theorem card_horizonActivePairs_eq_add (Y : Finset ℤ) :
    (horizonActivePairs Y).card = (horizonStrictPairs Y).card + Y.card := by
  rw [horizonActivePairs_eq_union_diag,
    Finset.card_union_of_disjoint (disjoint_horizonStrictPairs_diag Y), Finset.diag_card]

/-- Twice the number of strict post-commissioning pairs `(y, v)` with `v < y` equals
`Y.card * (Y.card - 1)`. -/
theorem two_mul_card_horizonStrictPairs (Y : Finset ℤ) :
    2 * (horizonStrictPairs Y).card = Y.card * (Y.card - 1) := by
  let upper : Finset (ℤ × ℤ) := (Y ×ˢ Y).filter (fun p ↦ p.1 < p.2)
  have hDisj : Disjoint (horizonStrictPairs Y) upper := by
    rw [Finset.disjoint_left]
    intro ⟨y, v⟩ h₁ h₂
    rw [mem_horizonStrictPairs] at h₁
    simp only [upper, Finset.mem_filter] at h₂
    exact lt_asymm h₁.2.2 h₂.2
  have hUnion : horizonStrictPairs Y ∪ upper = Y.offDiag := by
    ext ⟨y, v⟩
    simp only [Finset.mem_union, mem_horizonStrictPairs, upper, Finset.mem_filter,
      Finset.mem_product, Finset.mem_offDiag]
    exact ⟨fun h ↦ h.elim (fun ⟨hy, hv, hlt⟩ ↦ ⟨hy, hv, ne_of_gt hlt⟩)
        (fun ⟨⟨hy, hv⟩, hgt⟩ ↦ ⟨hy, hv, ne_of_lt hgt⟩),
      fun ⟨hy, hv, hne⟩ ↦ (lt_or_gt_of_ne hne).elim
        (fun hgt ↦ Or.inr ⟨⟨hy, hv⟩, hgt⟩) (fun hlt ↦ Or.inl ⟨hy, hv, hlt⟩)⟩
  have hSwap : (horizonStrictPairs Y).card = upper.card := by
    refine Finset.card_equiv (Equiv.prodComm ℤ ℤ) fun ⟨y, v⟩ ↦ ?_
    simp only [mem_horizonStrictPairs, upper, Finset.mem_filter, Finset.mem_product,
      Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, and_left_comm, and_assoc]
  have hOff : (horizonStrictPairs Y).card + upper.card = Y.offDiag.card := by
    rw [← Finset.card_union_of_disjoint hDisj, hUnion]
  rw [← hSwap, Finset.offDiag_card, ← Nat.mul_sub_one] at hOff
  linarith

/-- Parity of `Y.card * (Y.card - 1)` for any finite horizon `Y`. -/
private theorem even_card_mul_pred (Y : Finset ℤ) : Even (Y.card * (Y.card - 1)) :=
  ⟨(horizonStrictPairs Y).card, by linarith [two_mul_card_horizonStrictPairs Y]⟩

/-- Exact closed-form cardinality `Y.card * (Y.card - 1) / 2` of `horizonStrictPairs Y`. -/
theorem card_horizonStrictPairs (Y : Finset ℤ) :
    (horizonStrictPairs Y).card = Y.card * (Y.card - 1) / 2 := by
  rw [← two_mul_card_horizonStrictPairs Y, Nat.mul_div_right _ (by positivity)]

/-- Twice the number of active `(y, v)` pairs with `v ≤ y` equals `Y.card * (Y.card + 1)`. -/
theorem two_mul_card_horizonActivePairs (Y : Finset ℤ) :
    2 * (horizonActivePairs Y).card = Y.card * (Y.card + 1) := by
  have hAdd := card_horizonActivePairs_eq_add Y
  have hStrict := two_mul_card_horizonStrictPairs Y
  rcases Nat.eq_zero_or_pos Y.card with h0 | hpos
  · rw [h0] at hAdd hStrict ⊢; omega
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [hm] at hAdd hStrict ⊢
    have hSub : m + 1 - 1 = m := rfl
    rw [hSub] at hStrict; nlinarith

/-- Parity of `Y.card * (Y.card + 1)` for any finite horizon `Y`. -/
private theorem even_card_mul_succ (Y : Finset ℤ) : Even (Y.card * (Y.card + 1)) :=
  ⟨(horizonActivePairs Y).card, by linarith [two_mul_card_horizonActivePairs Y]⟩

/-- Exact closed-form cardinality `Y.card * (Y.card + 1) / 2` of `horizonActivePairs Y`. -/
theorem card_horizonActivePairs (Y : Finset ℤ) :
    (horizonActivePairs Y).card = Y.card * (Y.card + 1) / 2 := by
  rw [← two_mul_card_horizonActivePairs Y, Nat.mul_div_right _ (by positivity)]

/-- Whenever a planning horizon contains at least two distinct years, there are strictly more active
`(y, v)` vintage-year pairs than single-year indices. -/
theorem card_lt_card_horizonActivePairs {Y : Finset ℤ} (hY : 2 ≤ Y.card) :
    Y.card < (horizonActivePairs Y).card := by
  have hTwo := two_mul_card_horizonActivePairs Y; nlinarith

/-! ### Active variable and constraint index sets for `SimpleProgram` -/

namespace SimpleProgram

section InvAndDecom
variable {A F K B : Type*} [DecidableEq A]

/-- Active investment variable index set `{(a, y) | a ∈ P.simpleInvAssets ∧ y ∈ P.invYears a}` for
the simple investment formulation. -/
def invVarSet (P : SimpleProgram A F K B) : Finset (A × ℤ) :=
  P.simpleInvAssets.biUnion fun a ↦ ({a} : Finset A) ×ˢ P.invYears a
theorem invVarSet_def (P : SimpleProgram A F K B) :
    P.invVarSet = P.simpleInvAssets.biUnion fun a ↦ ({a} : Finset A) ×ˢ P.invYears a := by rfl
@[simp, grind =] theorem mem_invVarSet {P : SimpleProgram A F K B} {p : A × ℤ} :
    p ∈ P.invVarSet ↔ p.1 ∈ P.simpleInvAssets ∧ p.2 ∈ P.invYears p.1 := by
  rw [invVarSet_def, mem_biUnion_singleton_product]

/-- Number of active investment variables in `SimpleProgram`. -/
def invVarCount (P : SimpleProgram A F K B) : ℕ := P.invVarSet.card
theorem invVarCount_def (P : SimpleProgram A F K B) : P.invVarCount = P.invVarSet.card := by rfl

/-- Closed-form sum formula for `SimpleProgram.invVarCount`. -/
theorem invVarCount_eq_sum (P : SimpleProgram A F K B) :
    P.invVarCount = ∑ a ∈ P.simpleInvAssets, (P.invYears a).card := by
  rw [invVarCount_def, invVarSet_def, card_biUnion_singleton_product]

/-- Product formula for `SimpleProgram.invVarCount` when all simple-investment assets share a common
investment-year set `Y`. -/
theorem invVarCount_eq_mul {P : SimpleProgram A F K B} {Y : Finset ℤ}
    (hY : ∀ a ∈ P.simpleInvAssets, P.invYears a = Y) :
    P.invVarCount = P.simpleInvAssets.card * Y.card := by
  rw [invVarCount_eq_sum, Finset.sum_congr rfl fun a ha ↦ by rw [hY a ha],
    Finset.sum_const, smul_eq_mul]

/-- Active simple-decommissioning variable index set
`(P.simpleInvAssets ∪ P.operationAssets) ×ˢ P.years`. -/
def decomVarSet (P : SimpleProgram A F K B) : Finset (A × ℤ) :=
  (P.simpleInvAssets ∪ P.operationAssets) ×ˢ P.years
theorem decomVarSet_def (P : SimpleProgram A F K B) :
    P.decomVarSet = (P.simpleInvAssets ∪ P.operationAssets) ×ˢ P.years := by rfl
@[simp, grind =] theorem mem_decomVarSet {P : SimpleProgram A F K B} {p : A × ℤ} :
    p ∈ P.decomVarSet ↔ p.1 ∈ P.simpleInvAssets ∪ P.operationAssets ∧ p.2 ∈ P.years := by
  rw [decomVarSet_def, Finset.mem_product]

/-- Number of active decommissioning variables in `SimpleProgram`. -/
def decomVarCount (P : SimpleProgram A F K B) : ℕ := P.decomVarSet.card
theorem decomVarCount_def (P : SimpleProgram A F K B) :
    P.decomVarCount = P.decomVarSet.card := by rfl

/-- Closed-form product formula for `SimpleProgram.decomVarCount`. -/
theorem decomVarCount_eq_mul (P : SimpleProgram A F K B) :
    P.decomVarCount = (P.simpleInvAssets ∪ P.operationAssets).card * P.years.card := by
  rw [decomVarCount_def, decomVarSet_def, Finset.card_product]

end InvAndDecom

section CapConstraints
variable {A F K B : Type*} [DecidableEq A] [DecidableEq K] [DecidableEq B]

/-- Active producer capacity-constraint index set `(y, a, k, b)` for `SimpleProgram`. -/
def capConstraintSet (P : SimpleProgram A F K B) : Finset (ℤ × A × K × B) :=
  P.years.biUnion fun y ↦ ({y} : Finset ℤ) ×ˢ
    (((P.simpleInvAssets ∪ P.operationAssets) ∩ P.producerAssets y).biUnion fun a ↦
      ({a} : Finset A) ×ˢ ((P.repPeriods y).biUnion fun k ↦ ({k} : Finset K) ×ˢ P.blocks k))
theorem capConstraintSet_def (P : SimpleProgram A F K B) :
    P.capConstraintSet =
      P.years.biUnion fun y ↦ ({y} : Finset ℤ) ×ˢ
        (((P.simpleInvAssets ∪ P.operationAssets) ∩ P.producerAssets y).biUnion fun a ↦
          ({a} : Finset A) ×ˢ
            ((P.repPeriods y).biUnion fun k ↦ ({k} : Finset K) ×ˢ P.blocks k)) := by rfl
@[simp, grind =] theorem mem_capConstraintSet {P : SimpleProgram A F K B} {t : ℤ × A × K × B} :
    t ∈ P.capConstraintSet ↔
      t.1 ∈ P.years ∧
        t.2.1 ∈ (P.simpleInvAssets ∪ P.operationAssets) ∩ P.producerAssets t.1 ∧
        t.2.2.1 ∈ P.repPeriods t.1 ∧
        t.2.2.2 ∈ P.blocks t.2.2.1 := by
  simp only [capConstraintSet_def, mem_biUnion_singleton_product]

/-- Number of producer capacity constraints in `SimpleProgram`. -/
def capConstraintCount (P : SimpleProgram A F K B) : ℕ := P.capConstraintSet.card
theorem capConstraintCount_def (P : SimpleProgram A F K B) :
    P.capConstraintCount = P.capConstraintSet.card := by rfl

/-- Closed-form sum formula for `SimpleProgram.capConstraintCount`. -/
theorem capConstraintCount_eq_sum (P : SimpleProgram A F K B) :
    P.capConstraintCount =
      ∑ y ∈ P.years,
        ∑ _a ∈ (P.simpleInvAssets ∪ P.operationAssets) ∩ P.producerAssets y,
          ∑ k ∈ P.repPeriods y, (P.blocks k).card := by
  simp only [capConstraintCount_def, capConstraintSet_def, card_biUnion_singleton_product]

end CapConstraints

section ProdVars
variable {A F K B : Type*} [DecidableEq A] [DecidableEq F] [DecidableEq K] [DecidableEq B]

/-- Active producer flow variable index set `(y, a, f, k, b)` for `SimpleProgram`. -/
def prodVarSet (P : SimpleProgram A F K B) : Finset (ℤ × A × F × K × B) :=
  P.years.biUnion fun y ↦ ({y} : Finset ℤ) ×ˢ
    (((P.simpleInvAssets ∪ P.operationAssets) ∩ P.producerAssets y).biUnion fun a ↦
      ({a} : Finset A) ×ˢ ((P.outFlows a y).biUnion fun f ↦ ({f} : Finset F) ×ˢ
        ((P.repPeriods y).biUnion fun k ↦ ({k} : Finset K) ×ˢ P.blocks k)))
theorem prodVarSet_def (P : SimpleProgram A F K B) :
    P.prodVarSet =
      P.years.biUnion fun y ↦ ({y} : Finset ℤ) ×ˢ
        (((P.simpleInvAssets ∪ P.operationAssets) ∩ P.producerAssets y).biUnion fun a ↦
          ({a} : Finset A) ×ˢ ((P.outFlows a y).biUnion fun f ↦ ({f} : Finset F) ×ˢ
            ((P.repPeriods y).biUnion fun k ↦ ({k} : Finset K) ×ˢ P.blocks k))) := by rfl
@[simp, grind =] theorem mem_prodVarSet {P : SimpleProgram A F K B} {t : ℤ × A × F × K × B} :
    t ∈ P.prodVarSet ↔
      t.1 ∈ P.years ∧
        t.2.1 ∈ (P.simpleInvAssets ∪ P.operationAssets) ∩ P.producerAssets t.1 ∧
        t.2.2.1 ∈ P.outFlows t.2.1 t.1 ∧
        t.2.2.2.1 ∈ P.repPeriods t.1 ∧
        t.2.2.2.2 ∈ P.blocks t.2.2.2.1 := by
  simp only [prodVarSet_def, mem_biUnion_singleton_product]

/-- Number of active producer flow variables in `SimpleProgram`. -/
def prodVarCount (P : SimpleProgram A F K B) : ℕ := P.prodVarSet.card
theorem prodVarCount_def (P : SimpleProgram A F K B) : P.prodVarCount = P.prodVarSet.card := by rfl

/-- Closed-form sum formula for `SimpleProgram.prodVarCount`. -/
theorem prodVarCount_eq_sum (P : SimpleProgram A F K B) :
    P.prodVarCount =
      ∑ y ∈ P.years,
        ∑ a ∈ (P.simpleInvAssets ∪ P.operationAssets) ∩ P.producerAssets y,
          (P.outFlows a y).card * ∑ k ∈ P.repPeriods y, (P.blocks k).card := by
  simp only [prodVarCount_def, prodVarSet_def, card_biUnion_singleton_product,
    Finset.sum_const, smul_eq_mul]

end ProdVars

end SimpleProgram

/-! ### Active variable and constraint index sets for `VintageProgram` -/

namespace VintageProgram

section InvAndDecom
variable {A F K B : Type*}

/-- Active investment variable index set `P.vintageInvAssets ×ˢ P.vintages` for `VintageProgram`. -/
def invVarSet (P : VintageProgram A F K B) : Finset (A × ℤ) := P.vintageInvAssets ×ˢ P.vintages
theorem invVarSet_def (P : VintageProgram A F K B) :
    P.invVarSet = P.vintageInvAssets ×ˢ P.vintages := by rfl
@[simp, grind =] theorem mem_invVarSet {P : VintageProgram A F K B} {p : A × ℤ} :
    p ∈ P.invVarSet ↔ p.1 ∈ P.vintageInvAssets ∧ p.2 ∈ P.vintages := by
  rw [invVarSet_def, Finset.mem_product]

/-- Number of active investment variables in `VintageProgram`. -/
def invVarCount (P : VintageProgram A F K B) : ℕ := P.invVarSet.card
theorem invVarCount_def (P : VintageProgram A F K B) : P.invVarCount = P.invVarSet.card := by rfl

/-- Closed-form product formula for `VintageProgram.invVarCount`. -/
theorem invVarCount_eq_mul (P : VintageProgram A F K B) :
    P.invVarCount = P.vintageInvAssets.card * P.vintages.card := by
  rw [invVarCount_def, invVarSet_def, Finset.card_product]

/-- Closed-form asset-sum formula for `VintageProgram.invVarCount`. -/
theorem invVarCount_eq_sum (P : VintageProgram A F K B) :
    P.invVarCount = ∑ _a ∈ P.vintageInvAssets, P.vintages.card := by
  rw [invVarCount_eq_mul, Finset.sum_const, smul_eq_mul]

/-- Active vintage-decommissioning variable index set `P.vintageDomain` (one variable per active
`(a, y, v)` triple). -/
def decomVarSet (P : VintageProgram A F K B) : Finset (A × ℤ × ℤ) := P.vintageDomain
theorem decomVarSet_def (P : VintageProgram A F K B) : P.decomVarSet = P.vintageDomain := by rfl
@[simp, grind =] theorem mem_decomVarSet {P : VintageProgram A F K B} {t : A × ℤ × ℤ} :
    t ∈ P.decomVarSet ↔ t ∈ P.vintageDomain := by rfl

/-- Number of active decommissioning variables in `VintageProgram`. -/
def decomVarCount (P : VintageProgram A F K B) : ℕ := P.decomVarSet.card
theorem decomVarCount_def (P : VintageProgram A F K B) :
    P.decomVarCount = P.decomVarSet.card := by rfl

/-- Cardinality identity `P.decomVarCount = P.vintageDomain.card`. -/
theorem decomVarCount_eq_card (P : VintageProgram A F K B) :
    P.decomVarCount = P.vintageDomain.card := by rfl

/-- Exact triangular scaling of `VintageProgram.decomVarCount` when `vintageDomain` is the product
of `vintageInvAssets` with `horizonActivePairs P.years`. -/
theorem decomVarCount_eq_horizonActivePairs {P : VintageProgram A F K B}
    (hd : P.vintageDomain = P.vintageInvAssets ×ˢ horizonActivePairs P.years) :
    P.decomVarCount = P.vintageInvAssets.card * (P.years.card * (P.years.card + 1) / 2) := by
  rw [decomVarCount_eq_card, hd, Finset.card_product, card_horizonActivePairs]

end InvAndDecom

section DecomSum
variable {A F K B : Type*} [DecidableEq A]

/-- Decomposition of `VintageProgram.decomVarCount` as a sum of `(P.activeVintages a y).card`
across assets and operational years when `vintageDomain` lies inside
`P.vintageInvAssets ×ˢ (P.years ×ˢ P.vintages)`. -/
theorem decomVarCount_eq_sum {P : VintageProgram A F K B}
    (hd : P.vintageDomain ⊆ P.vintageInvAssets ×ˢ (P.years ×ˢ P.vintages)) :
    P.decomVarCount =
      ∑ a ∈ P.vintageInvAssets, ∑ y ∈ P.years, (P.activeVintages a y).card := by
  have hEq : P.vintageDomain =
      P.vintageInvAssets.biUnion fun a ↦ ({a} : Finset A) ×ˢ
        (P.years.biUnion fun y ↦ ({y} : Finset ℤ) ×ˢ P.activeVintages a y) := by
    ext ⟨a, y, v⟩
    simp only [mem_biUnion_singleton_product, mem_activeVintages]
    refine ⟨fun h ↦ ?_, fun h ↦ h.2.2.2⟩
    have hSub := Finset.mem_product.mp (hd h)
    have hSub₂ := Finset.mem_product.mp hSub.2
    exact ⟨hSub.1, hSub₂.1, hSub₂.2, h⟩
  simp only [decomVarCount_eq_card, hEq, card_biUnion_singleton_product]

end DecomSum

section CapConstraints
variable {A F K B : Type*} [DecidableEq A] [DecidableEq K] [DecidableEq B]

/-- Active vintage-indexed producer capacity-constraint set `(y, a, v, k, b)` for `VintageProgram`.
-/
def capConstraintSet (P : VintageProgram A F K B) : Finset (ℤ × A × ℤ × K × B) :=
  P.years.biUnion fun y ↦ ({y} : Finset ℤ) ×ˢ
    ((P.vintageInvAssets ∩ P.producerAssets y).biUnion fun a ↦ ({a} : Finset A) ×ˢ
      ((P.activeVintages a y).biUnion fun v ↦ ({v} : Finset ℤ) ×ˢ
        ((P.repPeriods y).biUnion fun k ↦ ({k} : Finset K) ×ˢ P.blocks k)))
theorem capConstraintSet_def (P : VintageProgram A F K B) :
    P.capConstraintSet =
      P.years.biUnion fun y ↦ ({y} : Finset ℤ) ×ˢ
        ((P.vintageInvAssets ∩ P.producerAssets y).biUnion fun a ↦ ({a} : Finset A) ×ˢ
          ((P.activeVintages a y).biUnion fun v ↦ ({v} : Finset ℤ) ×ˢ
            ((P.repPeriods y).biUnion fun k ↦ ({k} : Finset K) ×ˢ P.blocks k))) := by rfl
@[simp, grind =]
theorem mem_capConstraintSet {P : VintageProgram A F K B} {t : ℤ × A × ℤ × K × B} :
    t ∈ P.capConstraintSet ↔
      t.1 ∈ P.years ∧
        t.2.1 ∈ P.vintageInvAssets ∩ P.producerAssets t.1 ∧
        t.2.2.1 ∈ P.activeVintages t.2.1 t.1 ∧
        t.2.2.2.1 ∈ P.repPeriods t.1 ∧
        t.2.2.2.2 ∈ P.blocks t.2.2.2.1 := by
  simp only [capConstraintSet_def, mem_biUnion_singleton_product]

/-- Number of vintage-indexed producer capacity constraints in `VintageProgram`. -/
def capConstraintCount (P : VintageProgram A F K B) : ℕ := P.capConstraintSet.card
theorem capConstraintCount_def (P : VintageProgram A F K B) :
    P.capConstraintCount = P.capConstraintSet.card := by rfl

/-- Closed-form sum formula for `VintageProgram.capConstraintCount`. -/
theorem capConstraintCount_eq_sum (P : VintageProgram A F K B) :
    P.capConstraintCount =
      ∑ y ∈ P.years,
        ∑ a ∈ P.vintageInvAssets ∩ P.producerAssets y,
          (P.activeVintages a y).card * ∑ k ∈ P.repPeriods y, (P.blocks k).card := by
  simp only [capConstraintCount_def, capConstraintSet_def, card_biUnion_singleton_product,
    Finset.sum_const, smul_eq_mul]

end CapConstraints

section ProdVars
variable {A F K B : Type*} [DecidableEq A] [DecidableEq F] [DecidableEq K] [DecidableEq B]

/-- Active vintage-indexed producer flow variable set `(y, a, v, f, k, b)` for `VintageProgram`. -/
def prodVarSet (P : VintageProgram A F K B) : Finset (ℤ × A × ℤ × F × K × B) :=
  P.years.biUnion fun y ↦ ({y} : Finset ℤ) ×ˢ
    ((P.vintageInvAssets ∩ P.producerAssets y).biUnion fun a ↦ ({a} : Finset A) ×ˢ
      ((P.activeVintages a y).biUnion fun v ↦ ({v} : Finset ℤ) ×ˢ
        ((P.outFlows a y).biUnion fun f ↦ ({f} : Finset F) ×ˢ
          ((P.repPeriods y).biUnion fun k ↦ ({k} : Finset K) ×ˢ P.blocks k))))
theorem prodVarSet_def (P : VintageProgram A F K B) :
    P.prodVarSet =
      P.years.biUnion fun y ↦ ({y} : Finset ℤ) ×ˢ
        ((P.vintageInvAssets ∩ P.producerAssets y).biUnion fun a ↦ ({a} : Finset A) ×ˢ
          ((P.activeVintages a y).biUnion fun v ↦ ({v} : Finset ℤ) ×ˢ
            ((P.outFlows a y).biUnion fun f ↦ ({f} : Finset F) ×ˢ
              ((P.repPeriods y).biUnion fun k ↦ ({k} : Finset K) ×ˢ P.blocks k)))) := by rfl
@[simp, grind =]
theorem mem_prodVarSet {P : VintageProgram A F K B} {t : ℤ × A × ℤ × F × K × B} :
    t ∈ P.prodVarSet ↔
      t.1 ∈ P.years ∧
        t.2.1 ∈ P.vintageInvAssets ∩ P.producerAssets t.1 ∧
        t.2.2.1 ∈ P.activeVintages t.2.1 t.1 ∧
        t.2.2.2.1 ∈ P.outFlows t.2.1 t.1 ∧
        t.2.2.2.2.1 ∈ P.repPeriods t.1 ∧
        t.2.2.2.2.2 ∈ P.blocks t.2.2.2.2.1 := by
  simp only [prodVarSet_def, mem_biUnion_singleton_product]

/-- Number of active vintage-indexed producer flow variables in `VintageProgram`. -/
def prodVarCount (P : VintageProgram A F K B) : ℕ := P.prodVarSet.card
theorem prodVarCount_def (P : VintageProgram A F K B) : P.prodVarCount = P.prodVarSet.card := by rfl

/-- Closed-form sum formula for `VintageProgram.prodVarCount`. -/
theorem prodVarCount_eq_sum (P : VintageProgram A F K B) :
    P.prodVarCount =
      ∑ y ∈ P.years,
        ∑ a ∈ P.vintageInvAssets ∩ P.producerAssets y,
          (P.activeVintages a y).card * (P.outFlows a y).card *
            ∑ k ∈ P.repPeriods y, (P.blocks k).card := by
  simp only [prodVarCount_def, prodVarSet_def, card_biUnion_singleton_product,
    Finset.sum_const, smul_eq_mul, mul_assoc]

end ProdVars

end VintageProgram

/-! ### Active variable and constraint index sets for `CompactProgram` -/

namespace CompactProgram

section InvAccumDecom
variable {A F K B : Type*}

/-- Active investment variable index set `P.compactInvAssets ×ˢ P.vintages` for `CompactProgram`. -/
def invVarSet (P : CompactProgram A F K B) : Finset (A × ℤ) := P.compactInvAssets ×ˢ P.vintages
theorem invVarSet_def (P : CompactProgram A F K B) :
    P.invVarSet = P.compactInvAssets ×ˢ P.vintages := by rfl
@[simp, grind =] theorem mem_invVarSet {P : CompactProgram A F K B} {p : A × ℤ} :
    p ∈ P.invVarSet ↔ p.1 ∈ P.compactInvAssets ∧ p.2 ∈ P.vintages := by
  rw [invVarSet_def, Finset.mem_product]

/-- Number of active investment variables in `CompactProgram`. -/
def invVarCount (P : CompactProgram A F K B) : ℕ := P.invVarSet.card
theorem invVarCount_def (P : CompactProgram A F K B) : P.invVarCount = P.invVarSet.card := by rfl

/-- Closed-form product formula for `CompactProgram.invVarCount`. -/
theorem invVarCount_eq_mul (P : CompactProgram A F K B) :
    P.invVarCount = P.compactInvAssets.card * P.vintages.card := by
  rw [invVarCount_def, invVarSet_def, Finset.card_product]

/-- Closed-form asset-sum formula for `CompactProgram.invVarCount`. -/
theorem invVarCount_eq_sum (P : CompactProgram A F K B) :
    P.invVarCount = ∑ _a ∈ P.compactInvAssets, P.vintages.card := by
  rw [invVarCount_eq_mul, Finset.sum_const, smul_eq_mul]

/-- Active accumulated available-units variable index set `P.compactDomain` for `CompactProgram`. -/
def accumVarSet (P : CompactProgram A F K B) : Finset (A × ℤ × ℤ) := P.compactDomain
theorem accumVarSet_def (P : CompactProgram A F K B) : P.accumVarSet = P.compactDomain := by rfl
@[simp, grind =] theorem mem_accumVarSet {P : CompactProgram A F K B} {t : A × ℤ × ℤ} :
    t ∈ P.accumVarSet ↔ t ∈ P.compactDomain := by rfl

/-- Number of active accumulated available-units variables in `CompactProgram`. -/
def accumVarCount (P : CompactProgram A F K B) : ℕ := P.accumVarSet.card
theorem accumVarCount_def (P : CompactProgram A F K B) :
    P.accumVarCount = P.accumVarSet.card := by rfl

/-- Cardinality identity `P.accumVarCount = P.compactDomain.card`. -/
theorem accumVarCount_eq_card (P : CompactProgram A F K B) :
    P.accumVarCount = P.compactDomain.card := by rfl

/-- Exact triangular scaling of `CompactProgram.accumVarCount` when `compactDomain` is the product
of `compactInvAssets` with `horizonActivePairs P.years`. -/
theorem accumVarCount_eq_horizonActivePairs {P : CompactProgram A F K B}
    (hd : P.compactDomain = P.compactInvAssets ×ˢ horizonActivePairs P.years) :
    P.accumVarCount = P.compactInvAssets.card * (P.years.card * (P.years.card + 1) / 2) := by
  rw [accumVarCount_eq_card, hd, Finset.card_product, card_horizonActivePairs]

/-- Active post-commissioning decommissioning variable index set
`{t ∈ P.compactDomain | t.2.2 < t.2.1}` (`v < i`) for `CompactProgram`. -/
def decomVarSet (P : CompactProgram A F K B) : Finset (A × ℤ × ℤ) :=
  P.compactDomain.filter fun t ↦ t.2.2 < t.2.1
theorem decomVarSet_def (P : CompactProgram A F K B) :
    P.decomVarSet = P.compactDomain.filter fun t ↦ t.2.2 < t.2.1 := by rfl
@[simp, grind =] theorem mem_decomVarSet {P : CompactProgram A F K B} {t : A × ℤ × ℤ} :
    t ∈ P.decomVarSet ↔ t ∈ P.compactDomain ∧ t.2.2 < t.2.1 := by
  rw [decomVarSet_def, Finset.mem_filter]

/-- Number of active post-commissioning decommissioning variables in `CompactProgram`. -/
def decomVarCount (P : CompactProgram A F K B) : ℕ := P.decomVarSet.card
theorem decomVarCount_def (P : CompactProgram A F K B) :
    P.decomVarCount = P.decomVarSet.card := by rfl

/-- Every post-commissioning decommissioning triple in `CompactProgram` belongs to `accumVarSet`. -/
theorem decomVarSet_subset_accumVarSet (P : CompactProgram A F K B) :
    P.decomVarSet ⊆ P.accumVarSet := by
  rw [decomVarSet_def, accumVarSet_def]; exact Finset.filter_subset _ _

/-- In `CompactProgram`, the number of post-commissioning decommissioning variables never exceeds
the number of accumulated available-units variables. -/
theorem decomVarCount_le_accumVarCount (P : CompactProgram A F K B) :
    P.decomVarCount ≤ P.accumVarCount :=
  Finset.card_le_card (decomVarSet_subset_accumVarSet P)

/-- Strict inequality `P.decomVarCount < P.accumVarCount` whenever `P.compactDomain` contains at
least one commissioning-year diagonal entry `(a, v, v)`. -/
theorem decomVarCount_lt_accumVarCount {P : CompactProgram A F K B} {a : A} {v : ℤ}
    (h : (a, v, v) ∈ P.compactDomain) :
    P.decomVarCount < P.accumVarCount := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (decomVarSet_subset_accumVarSet P)]
  exact ⟨(a, v, v), h, fun hMem ↦ lt_irrefl v (mem_decomVarSet.mp hMem).2⟩

/-- Identification of `CompactProgram.decomVarSet` with `compactInvAssets ×ˢ horizonStrictPairs`
when `compactDomain = compactInvAssets ×ˢ horizonActivePairs P.years`. -/
theorem decomVarSet_eq_horizonStrictPairs {P : CompactProgram A F K B}
    (hd : P.compactDomain = P.compactInvAssets ×ˢ horizonActivePairs P.years) :
    P.decomVarSet = P.compactInvAssets ×ˢ horizonStrictPairs P.years := by
  ext ⟨a, y, v⟩
  simp only [mem_decomVarSet, hd, Finset.mem_product, mem_horizonActivePairs,
    mem_horizonStrictPairs]
  exact ⟨fun ⟨⟨ha, hy, hv, _⟩, hlt⟩ ↦ ⟨ha, hy, hv, hlt⟩,
    fun ⟨ha, hy, hv, hlt⟩ ↦ ⟨⟨ha, hy, hv, le_of_lt hlt⟩, hlt⟩⟩

/-- Exact strict-triangular scaling of `CompactProgram.decomVarCount` when `compactDomain` is the
product of `compactInvAssets` with `horizonActivePairs P.years`. -/
theorem decomVarCount_eq_horizonStrictPairs {P : CompactProgram A F K B}
    (hd : P.compactDomain = P.compactInvAssets ×ˢ horizonActivePairs P.years) :
    P.decomVarCount = P.compactInvAssets.card * (P.years.card * (P.years.card - 1) / 2) := by
  rw [decomVarCount_def, decomVarSet_eq_horizonStrictPairs hd, Finset.card_product,
    card_horizonStrictPairs]

end InvAccumDecom

section DomainSums
variable {A F K B : Type*} [DecidableEq A]

/-- Sum formula for `CompactProgram.accumVarCount` across assets and operational years when
`compactDomain ⊆ P.compactInvAssets ×ˢ (P.years ×ˢ P.vintages)`. -/
theorem accumVarCount_eq_sum {P : CompactProgram A F K B}
    (hd : P.compactDomain ⊆ P.compactInvAssets ×ˢ (P.years ×ˢ P.vintages)) :
    P.accumVarCount =
      ∑ a ∈ P.compactInvAssets, ∑ y ∈ P.years, (P.activeVintages a y).card := by
  have hEq : P.compactDomain =
      P.compactInvAssets.biUnion fun a ↦ ({a} : Finset A) ×ˢ
        (P.years.biUnion fun y ↦ ({y} : Finset ℤ) ×ˢ P.activeVintages a y) := by
    ext ⟨a, y, v⟩
    simp only [mem_biUnion_singleton_product, mem_activeVintages]
    refine ⟨fun h ↦ ?_, fun h ↦ h.2.2.2⟩
    have hSub := Finset.mem_product.mp (hd h)
    have hSub₂ := Finset.mem_product.mp hSub.2
    exact ⟨hSub.1, hSub₂.1, hSub₂.2, h⟩
  simp only [accumVarCount_eq_card, hEq, card_biUnion_singleton_product]

/-- Sum formula for `CompactProgram.decomVarCount` across assets and operational years when
`compactDomain ⊆ P.compactInvAssets ×ˢ (P.years ×ˢ P.vintages)`. -/
theorem decomVarCount_eq_sum {P : CompactProgram A F K B}
    (hd : P.compactDomain ⊆ P.compactInvAssets ×ˢ (P.years ×ˢ P.vintages)) :
    P.decomVarCount =
      ∑ a ∈ P.compactInvAssets,
        ∑ y ∈ P.years, ((P.activeVintages a y).filter (· < y)).card := by
  have hEq : P.decomVarSet =
      P.compactInvAssets.biUnion fun a ↦ ({a} : Finset A) ×ˢ
        (P.years.biUnion fun y ↦ ({y} : Finset ℤ) ×ˢ ((P.activeVintages a y).filter (· < y))) := by
    ext ⟨a, y, v⟩
    simp only [mem_decomVarSet, mem_biUnion_singleton_product, Finset.mem_filter,
      mem_activeVintages]
    refine ⟨fun ⟨h, hlt⟩ ↦ ?_, fun h ↦ ⟨h.2.2.1.2, h.2.2.2⟩⟩
    have hSub := Finset.mem_product.mp (hd h)
    have hSub₂ := Finset.mem_product.mp hSub.2
    exact ⟨hSub.1, hSub₂.1, ⟨hSub₂.2, h⟩, hlt⟩
  simp only [decomVarCount_def, hEq, card_biUnion_singleton_product]

end DomainSums

section CapConstraints
variable {A F K B : Type*} [DecidableEq A] [DecidableEq K] [DecidableEq B]

/-- Active vintage-free producer capacity-constraint index set `(y, a, k, b)` for
`CompactProgram`. -/
def capConstraintSet (P : CompactProgram A F K B) : Finset (ℤ × A × K × B) :=
  P.years.biUnion fun y ↦ ({y} : Finset ℤ) ×ˢ
    ((P.compactInvAssets ∩ P.producerAssets y).biUnion fun a ↦
      ({a} : Finset A) ×ˢ ((P.repPeriods y).biUnion fun k ↦ ({k} : Finset K) ×ˢ P.blocks k))
theorem capConstraintSet_def (P : CompactProgram A F K B) :
    P.capConstraintSet =
      P.years.biUnion fun y ↦ ({y} : Finset ℤ) ×ˢ
        ((P.compactInvAssets ∩ P.producerAssets y).biUnion fun a ↦
          ({a} : Finset A) ×ˢ
            ((P.repPeriods y).biUnion fun k ↦ ({k} : Finset K) ×ˢ P.blocks k)) := by rfl
@[simp, grind =] theorem mem_capConstraintSet {P : CompactProgram A F K B} {t : ℤ × A × K × B} :
    t ∈ P.capConstraintSet ↔
      t.1 ∈ P.years ∧
        t.2.1 ∈ P.compactInvAssets ∩ P.producerAssets t.1 ∧
        t.2.2.1 ∈ P.repPeriods t.1 ∧
        t.2.2.2 ∈ P.blocks t.2.2.1 := by
  simp only [capConstraintSet_def, mem_biUnion_singleton_product]

/-- Number of producer capacity constraints in `CompactProgram`. -/
def capConstraintCount (P : CompactProgram A F K B) : ℕ := P.capConstraintSet.card
theorem capConstraintCount_def (P : CompactProgram A F K B) :
    P.capConstraintCount = P.capConstraintSet.card := by rfl

/-- Closed-form sum formula for `CompactProgram.capConstraintCount`. -/
theorem capConstraintCount_eq_sum (P : CompactProgram A F K B) :
    P.capConstraintCount =
      ∑ y ∈ P.years,
        ∑ _a ∈ P.compactInvAssets ∩ P.producerAssets y,
          ∑ k ∈ P.repPeriods y, (P.blocks k).card := by
  simp only [capConstraintCount_def, capConstraintSet_def, card_biUnion_singleton_product]

end CapConstraints

section ProdVars
variable {A F K B : Type*} [DecidableEq A] [DecidableEq F] [DecidableEq K] [DecidableEq B]

/-- Active vintage-free producer flow variable index set `(y, a, f, k, b)` for `CompactProgram`. -/
def prodVarSet (P : CompactProgram A F K B) : Finset (ℤ × A × F × K × B) :=
  P.years.biUnion fun y ↦ ({y} : Finset ℤ) ×ˢ
    ((P.compactInvAssets ∩ P.producerAssets y).biUnion fun a ↦
      ({a} : Finset A) ×ˢ ((P.outFlows a y).biUnion fun f ↦ ({f} : Finset F) ×ˢ
        ((P.repPeriods y).biUnion fun k ↦ ({k} : Finset K) ×ˢ P.blocks k)))
theorem prodVarSet_def (P : CompactProgram A F K B) :
    P.prodVarSet =
      P.years.biUnion fun y ↦ ({y} : Finset ℤ) ×ˢ
        ((P.compactInvAssets ∩ P.producerAssets y).biUnion fun a ↦
          ({a} : Finset A) ×ˢ ((P.outFlows a y).biUnion fun f ↦ ({f} : Finset F) ×ˢ
            ((P.repPeriods y).biUnion fun k ↦ ({k} : Finset K) ×ˢ P.blocks k))) := by rfl
@[simp, grind =] theorem mem_prodVarSet {P : CompactProgram A F K B} {t : ℤ × A × F × K × B} :
    t ∈ P.prodVarSet ↔
      t.1 ∈ P.years ∧
        t.2.1 ∈ P.compactInvAssets ∩ P.producerAssets t.1 ∧
        t.2.2.1 ∈ P.outFlows t.2.1 t.1 ∧
        t.2.2.2.1 ∈ P.repPeriods t.1 ∧
        t.2.2.2.2 ∈ P.blocks t.2.2.2.1 := by
  simp only [prodVarSet_def, mem_biUnion_singleton_product]

/-- Number of active vintage-free producer flow variables in `CompactProgram`. -/
def prodVarCount (P : CompactProgram A F K B) : ℕ := P.prodVarSet.card
theorem prodVarCount_def (P : CompactProgram A F K B) : P.prodVarCount = P.prodVarSet.card := by rfl

/-- Closed-form sum formula for `CompactProgram.prodVarCount`. -/
theorem prodVarCount_eq_sum (P : CompactProgram A F K B) :
    P.prodVarCount =
      ∑ y ∈ P.years,
        ∑ a ∈ P.compactInvAssets ∩ P.producerAssets y,
          (P.outFlows a y).card * ∑ k ∈ P.repPeriods y, (P.blocks k).card := by
  simp only [prodVarCount_def, prodVarSet_def, card_biUnion_singleton_product,
    Finset.sum_const, smul_eq_mul]

end ProdVars

end CompactProgram

/-! ### General dimensionality comparison and reduction theorems -/

section Comparisons
variable {A F K B : Type*}

/-- When `CompactProgram` and `SimpleProgram` share operational index structure and
`Pc.compactInvAssets = Ps.simpleInvAssets ∪ Ps.operationAssets`, their producer capacity-constraint
index sets coincide identically. -/
theorem CompactProgram.capConstraintSet_eq_simple [DecidableEq A] [DecidableEq K] [DecidableEq B]
    {Pc : CompactProgram A F K B} {Ps : SimpleProgram A F K B}
    (hy : Pc.years = Ps.years) (ha : Pc.compactInvAssets = Ps.simpleInvAssets ∪ Ps.operationAssets)
    (hp : Pc.producerAssets = Ps.producerAssets) (hr : Pc.repPeriods = Ps.repPeriods)
    (hb : Pc.blocks = Ps.blocks) : Pc.capConstraintSet = Ps.capConstraintSet := by
  simp only [CompactProgram.capConstraintSet_def, SimpleProgram.capConstraintSet_def,
    hy, ha, hp, hr, hb]

/-- Exact equality of producer capacity-constraint counts between `CompactProgram` and
`SimpleProgram` on shared operational index data. -/
theorem CompactProgram.capConstraintCount_eq_simple [DecidableEq A] [DecidableEq K] [DecidableEq B]
    {Pc : CompactProgram A F K B} {Ps : SimpleProgram A F K B}
    (hy : Pc.years = Ps.years) (ha : Pc.compactInvAssets = Ps.simpleInvAssets ∪ Ps.operationAssets)
    (hp : Pc.producerAssets = Ps.producerAssets) (hr : Pc.repPeriods = Ps.repPeriods)
    (hb : Pc.blocks = Ps.blocks) : Pc.capConstraintCount = Ps.capConstraintCount := by
  rw [CompactProgram.capConstraintCount_def, SimpleProgram.capConstraintCount_def,
    CompactProgram.capConstraintSet_eq_simple hy ha hp hr hb]

/-- When `CompactProgram` and `SimpleProgram` share operational index structure and
`Pc.compactInvAssets = Ps.simpleInvAssets ∪ Ps.operationAssets`, their producer flow variable index
sets coincide identically. -/
theorem CompactProgram.prodVarSet_eq_simple
    [DecidableEq A] [DecidableEq F] [DecidableEq K] [DecidableEq B]
    {Pc : CompactProgram A F K B} {Ps : SimpleProgram A F K B}
    (hy : Pc.years = Ps.years) (ha : Pc.compactInvAssets = Ps.simpleInvAssets ∪ Ps.operationAssets)
    (hp : Pc.producerAssets = Ps.producerAssets) (ho : Pc.outFlows = Ps.outFlows)
    (hr : Pc.repPeriods = Ps.repPeriods) (hb : Pc.blocks = Ps.blocks) :
    Pc.prodVarSet = Ps.prodVarSet := by
  simp only [CompactProgram.prodVarSet_def, SimpleProgram.prodVarSet_def,
    hy, ha, hp, ho, hr, hb]

/-- Exact equality of producer flow variable counts between `CompactProgram` and `SimpleProgram` on
shared operational index data. -/
theorem CompactProgram.prodVarCount_eq_simple
    [DecidableEq A] [DecidableEq F] [DecidableEq K] [DecidableEq B]
    {Pc : CompactProgram A F K B} {Ps : SimpleProgram A F K B}
    (hy : Pc.years = Ps.years) (ha : Pc.compactInvAssets = Ps.simpleInvAssets ∪ Ps.operationAssets)
    (hp : Pc.producerAssets = Ps.producerAssets) (ho : Pc.outFlows = Ps.outFlows)
    (hr : Pc.repPeriods = Ps.repPeriods) (hb : Pc.blocks = Ps.blocks) :
    Pc.prodVarCount = Ps.prodVarCount := by
  rw [CompactProgram.prodVarCount_def, SimpleProgram.prodVarCount_def,
    CompactProgram.prodVarSet_eq_simple hy ha hp ho hr hb]

/-- Equality of investment variable index sets between `CompactProgram` and `VintageProgram` on
matching investment assets and vintage years. -/
theorem CompactProgram.invVarSet_eq_vintage
    {Pc : CompactProgram A F K B} {Pv : VintageProgram A F K B}
    (ha : Pc.compactInvAssets = Pv.vintageInvAssets) (hv : Pc.vintages = Pv.vintages) :
    Pc.invVarSet = Pv.invVarSet := by
  rw [CompactProgram.invVarSet_def, VintageProgram.invVarSet_def, ha, hv]

/-- Equality of investment variable counts between `CompactProgram` and `VintageProgram` on
matching investment assets and vintage years. -/
theorem CompactProgram.invVarCount_eq_vintage
    {Pc : CompactProgram A F K B} {Pv : VintageProgram A F K B}
    (ha : Pc.compactInvAssets = Pv.vintageInvAssets) (hv : Pc.vintages = Pv.vintages) :
    Pc.invVarCount = Pv.invVarCount := by
  rw [CompactProgram.invVarCount_def, VintageProgram.invVarCount_def,
    CompactProgram.invVarSet_eq_vintage ha hv]

/-- Equality of `CompactProgram.accumVarCount` and `VintageProgram.decomVarCount` when both
formulations share the same active `(a, y, v)` domain. -/
theorem CompactProgram.accumVarCount_eq_vintage_decomVarCount
    {Pc : CompactProgram A F K B} {Pv : VintageProgram A F K B}
    (hd : Pc.compactDomain = Pv.vintageDomain) : Pc.accumVarCount = Pv.decomVarCount := by
  rw [CompactProgram.accumVarCount_eq_card, VintageProgram.decomVarCount_eq_card, hd]

/-- Post-commissioning decommissioning in `CompactProgram` uses no more decommissioning variables
than `VintageProgram` on the same active `(a, y, v)` domain. -/
theorem CompactProgram.decomVarCount_le_vintage_decomVarCount
    {Pc : CompactProgram A F K B} {Pv : VintageProgram A F K B}
    (hd : Pc.compactDomain = Pv.vintageDomain) : Pc.decomVarCount ≤ Pv.decomVarCount := by
  rw [← CompactProgram.accumVarCount_eq_vintage_decomVarCount hd]
  exact CompactProgram.decomVarCount_le_accumVarCount Pc

/-- Strict decommissioning-variable reduction `Pc.decomVarCount < Pv.decomVarCount` whenever the
shared active domain contains at least one commissioning-year diagonal triple `(a, v, v)`. -/
theorem CompactProgram.decomVarCount_lt_vintage_decomVarCount
    {Pc : CompactProgram A F K B} {Pv : VintageProgram A F K B}
    (hd : Pc.compactDomain = Pv.vintageDomain) {a : A} {v : ℤ}
    (hDiag : (a, v, v) ∈ Pc.compactDomain) : Pc.decomVarCount < Pv.decomVarCount := by
  rw [← CompactProgram.accumVarCount_eq_vintage_decomVarCount hd]
  exact CompactProgram.decomVarCount_lt_accumVarCount hDiag

/-- Pointwise agreement of `activeVintages` between `CompactProgram` and `VintageProgram` when
`vintages` and active `(a, y, v)` domains agree. -/
theorem CompactProgram.activeVintages_eq_vintage [DecidableEq A]
    {Pc : CompactProgram A F K B} {Pv : VintageProgram A F K B}
    (hv : Pc.vintages = Pv.vintages) (hd : Pc.compactDomain = Pv.vintageDomain)
    (a : A) (y : ℤ) : Pc.activeVintages a y = Pv.activeVintages a y := by
  ext v; rw [CompactProgram.mem_activeVintages, VintageProgram.mem_activeVintages, hv, hd]

/-- Same-year commissioning triples `(a, y, y) ∈ Pc.compactDomain` with `y ∈ Pc.vintages` witness
nonemptiness of `Pc.activeVintages a y`. -/
theorem CompactProgram.activeVintages_nonempty_of_diag [DecidableEq A]
    {Pc : CompactProgram A F K B} {a : A} {y : ℤ}
    (hv : y ∈ Pc.vintages) (hd : (a, y, y) ∈ Pc.compactDomain) :
    (Pc.activeVintages a y).Nonempty :=
  ⟨y, CompactProgram.mem_activeVintages.mpr ⟨hv, hd⟩⟩

/-- Exact capacity-constraint savings identity: eliminating the vintage index in `CompactProgram`
reduces `VintageProgram.capConstraintCount` by `((Pc.activeVintages a y).card - 1)` times the number
of operational blocks in each `(y, a)` pair. -/
theorem VintageProgram.capConstraintCount_eq_compact_add
    [DecidableEq A] [DecidableEq K] [DecidableEq B]
    {Pc : CompactProgram A F K B} {Pv : VintageProgram A F K B}
    (hy : Pc.years = Pv.years) (hv : Pc.vintages = Pv.vintages)
    (ha : Pc.compactInvAssets = Pv.vintageInvAssets) (hd : Pc.compactDomain = Pv.vintageDomain)
    (hp : Pc.producerAssets = Pv.producerAssets) (hr : Pc.repPeriods = Pv.repPeriods)
    (hb : Pc.blocks = Pv.blocks)
    (hActive : ∀ y ∈ Pc.years, ∀ a ∈ Pc.compactInvAssets ∩ Pc.producerAssets y,
      (Pc.activeVintages a y).Nonempty) :
    Pv.capConstraintCount =
      Pc.capConstraintCount +
        ∑ y ∈ Pc.years,
          ∑ a ∈ Pc.compactInvAssets ∩ Pc.producerAssets y,
            ((Pc.activeVintages a y).card - 1) * ∑ k ∈ Pc.repPeriods y, (Pc.blocks k).card := by
  rw [VintageProgram.capConstraintCount_eq_sum, CompactProgram.capConstraintCount_eq_sum,
    ← hy, ← ha, ← hp, ← hr, ← hb, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y hyMem ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a haMem ↦ ?_
  rw [← CompactProgram.activeVintages_eq_vintage hv hd a y]
  have hSub : 1 + ((Pc.activeVintages a y).card - 1) = (Pc.activeVintages a y).card :=
    Nat.add_sub_of_le (Finset.Nonempty.card_pos (hActive y hyMem a haMem))
  set Bsum := ∑ k ∈ Pc.repPeriods y, (Pc.blocks k).card
  calc
    (Pc.activeVintages a y).card * Bsum
        = (1 + ((Pc.activeVintages a y).card - 1)) * Bsum := by rw [hSub]
    _ = Bsum + ((Pc.activeVintages a y).card - 1) * Bsum := by ring

/-- Monotonicity `Pc.capConstraintCount ≤ Pv.capConstraintCount` whenever every active producer
asset in operational year `y` has at least one active vintage. -/
theorem CompactProgram.capConstraintCount_le_vintage
    [DecidableEq A] [DecidableEq K] [DecidableEq B]
    {Pc : CompactProgram A F K B} {Pv : VintageProgram A F K B}
    (hy : Pc.years = Pv.years) (hv : Pc.vintages = Pv.vintages)
    (ha : Pc.compactInvAssets = Pv.vintageInvAssets) (hd : Pc.compactDomain = Pv.vintageDomain)
    (hp : Pc.producerAssets = Pv.producerAssets) (hr : Pc.repPeriods = Pv.repPeriods)
    (hb : Pc.blocks = Pv.blocks)
    (hActive : ∀ y ∈ Pc.years, ∀ a ∈ Pc.compactInvAssets ∩ Pc.producerAssets y,
      (Pc.activeVintages a y).Nonempty) :
    Pc.capConstraintCount ≤ Pv.capConstraintCount := by
  rw [VintageProgram.capConstraintCount_eq_compact_add hy hv ha hd hp hr hb hActive]
  exact Nat.le_add_right _ _

/-- Strict producer capacity-constraint reduction `Pc.capConstraintCount < Pv.capConstraintCount`
whenever at least one operational year `y` and producer asset `a` has two or more active vintages
and at least one operational time block. -/
theorem CompactProgram.capConstraintCount_lt_vintage
    [DecidableEq A] [DecidableEq K] [DecidableEq B]
    {Pc : CompactProgram A F K B} {Pv : VintageProgram A F K B}
    (hy : Pc.years = Pv.years) (hv : Pc.vintages = Pv.vintages)
    (ha : Pc.compactInvAssets = Pv.vintageInvAssets) (hd : Pc.compactDomain = Pv.vintageDomain)
    (hp : Pc.producerAssets = Pv.producerAssets) (hr : Pc.repPeriods = Pv.repPeriods)
    (hb : Pc.blocks = Pv.blocks)
    (hActive : ∀ y ∈ Pc.years, ∀ a ∈ Pc.compactInvAssets ∩ Pc.producerAssets y,
      (Pc.activeVintages a y).Nonempty)
    {y : ℤ} (hyMem : y ∈ Pc.years) {a : A} (haMem : a ∈ Pc.compactInvAssets ∩ Pc.producerAssets y)
    (hTwo : 2 ≤ (Pc.activeVintages a y).card)
    {k : K} (hkMem : k ∈ Pc.repPeriods y) {b : B} (hbMem : b ∈ Pc.blocks k) :
    Pc.capConstraintCount < Pv.capConstraintCount := by
  rw [VintageProgram.capConstraintCount_eq_compact_add hy hv ha hd hp hr hb hActive]
  suffices hPos :
      0 < ∑ y' ∈ Pc.years, ∑ a' ∈ Pc.compactInvAssets ∩ Pc.producerAssets y',
        ((Pc.activeVintages a' y').card - 1) * ∑ k' ∈ Pc.repPeriods y', (Pc.blocks k').card by omega
  have hbPos : 1 ≤ (Pc.blocks k).card := Finset.card_pos.mpr ⟨b, hbMem⟩
  have hkPos : 1 ≤ ∑ k' ∈ Pc.repPeriods y, (Pc.blocks k').card :=
    le_trans hbPos (nat_le_sum_of_mem (fun k' ↦ (Pc.blocks k').card) hkMem)
  have hTermPos :
      0 < ((Pc.activeVintages a y).card - 1) * ∑ k' ∈ Pc.repPeriods y, (Pc.blocks k').card :=
    Nat.mul_pos (by omega) (by omega)
  have hInnerPos :
      0 < ∑ a' ∈ Pc.compactInvAssets ∩ Pc.producerAssets y,
        ((Pc.activeVintages a' y).card - 1) * ∑ k' ∈ Pc.repPeriods y, (Pc.blocks k').card :=
    lt_of_lt_of_le hTermPos (nat_le_sum_of_mem
      (fun a' ↦ ((Pc.activeVintages a' y).card - 1) *
        ∑ k' ∈ Pc.repPeriods y, (Pc.blocks k').card) haMem)
  exact lt_of_lt_of_le hInnerPos (nat_le_sum_of_mem
    (fun y' ↦ ∑ a' ∈ Pc.compactInvAssets ∩ Pc.producerAssets y',
      ((Pc.activeVintages a' y').card - 1) *
        ∑ k' ∈ Pc.repPeriods y', (Pc.blocks k').card) hyMem)

/-- Exact production-variable savings identity: eliminating the vintage index in `CompactProgram`
reduces `VintageProgram.prodVarCount` by `((Pc.activeVintages a y).card - 1)` times the outgoing
flow-block count in each `(y, a)` pair. -/
theorem VintageProgram.prodVarCount_eq_compact_add
    [DecidableEq A] [DecidableEq F] [DecidableEq K] [DecidableEq B]
    {Pc : CompactProgram A F K B} {Pv : VintageProgram A F K B}
    (hy : Pc.years = Pv.years) (hv : Pc.vintages = Pv.vintages)
    (ha : Pc.compactInvAssets = Pv.vintageInvAssets) (hd : Pc.compactDomain = Pv.vintageDomain)
    (hp : Pc.producerAssets = Pv.producerAssets) (ho : Pc.outFlows = Pv.outFlows)
    (hr : Pc.repPeriods = Pv.repPeriods) (hb : Pc.blocks = Pv.blocks)
    (hActive : ∀ y ∈ Pc.years, ∀ a ∈ Pc.compactInvAssets ∩ Pc.producerAssets y,
      (Pc.activeVintages a y).Nonempty) :
    Pv.prodVarCount =
      Pc.prodVarCount +
        ∑ y ∈ Pc.years,
          ∑ a ∈ Pc.compactInvAssets ∩ Pc.producerAssets y,
            ((Pc.activeVintages a y).card - 1) * (Pc.outFlows a y).card *
              ∑ k ∈ Pc.repPeriods y, (Pc.blocks k).card := by
  rw [VintageProgram.prodVarCount_eq_sum, CompactProgram.prodVarCount_eq_sum,
    ← hy, ← ha, ← hp, ← ho, ← hr, ← hb, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y hyMem ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a haMem ↦ ?_
  rw [← CompactProgram.activeVintages_eq_vintage hv hd a y]
  have hSub : 1 + ((Pc.activeVintages a y).card - 1) = (Pc.activeVintages a y).card :=
    Nat.add_sub_of_le (Finset.Nonempty.card_pos (hActive y hyMem a haMem))
  set Fcard := (Pc.outFlows a y).card
  set Bsum := ∑ k ∈ Pc.repPeriods y, (Pc.blocks k).card
  calc
    (Pc.activeVintages a y).card * Fcard * Bsum
        = (1 + ((Pc.activeVintages a y).card - 1)) * Fcard * Bsum := by rw [hSub]
    _ = Fcard * Bsum + ((Pc.activeVintages a y).card - 1) * Fcard * Bsum := by ring

/-- Monotonicity `Pc.prodVarCount ≤ Pv.prodVarCount` whenever every active producer asset in
operational year `y` has at least one active vintage. -/
theorem CompactProgram.prodVarCount_le_vintage
    [DecidableEq A] [DecidableEq F] [DecidableEq K] [DecidableEq B]
    {Pc : CompactProgram A F K B} {Pv : VintageProgram A F K B}
    (hy : Pc.years = Pv.years) (hv : Pc.vintages = Pv.vintages)
    (ha : Pc.compactInvAssets = Pv.vintageInvAssets) (hd : Pc.compactDomain = Pv.vintageDomain)
    (hp : Pc.producerAssets = Pv.producerAssets) (ho : Pc.outFlows = Pv.outFlows)
    (hr : Pc.repPeriods = Pv.repPeriods) (hb : Pc.blocks = Pv.blocks)
    (hActive : ∀ y ∈ Pc.years, ∀ a ∈ Pc.compactInvAssets ∩ Pc.producerAssets y,
      (Pc.activeVintages a y).Nonempty) :
    Pc.prodVarCount ≤ Pv.prodVarCount := by
  rw [VintageProgram.prodVarCount_eq_compact_add hy hv ha hd hp ho hr hb hActive]
  exact Nat.le_add_right _ _

/-- Strict production-variable reduction `Pc.prodVarCount < Pv.prodVarCount` whenever at least one
operational year `y` and producer asset `a` has two or more active vintages, at least one outgoing
flow, and at least one operational time block. -/
theorem CompactProgram.prodVarCount_lt_vintage
    [DecidableEq A] [DecidableEq F] [DecidableEq K] [DecidableEq B]
    {Pc : CompactProgram A F K B} {Pv : VintageProgram A F K B}
    (hy : Pc.years = Pv.years) (hv : Pc.vintages = Pv.vintages)
    (ha : Pc.compactInvAssets = Pv.vintageInvAssets) (hd : Pc.compactDomain = Pv.vintageDomain)
    (hp : Pc.producerAssets = Pv.producerAssets) (ho : Pc.outFlows = Pv.outFlows)
    (hr : Pc.repPeriods = Pv.repPeriods) (hb : Pc.blocks = Pv.blocks)
    (hActive : ∀ y ∈ Pc.years, ∀ a ∈ Pc.compactInvAssets ∩ Pc.producerAssets y,
      (Pc.activeVintages a y).Nonempty)
    {y : ℤ} (hyMem : y ∈ Pc.years) {a : A} (haMem : a ∈ Pc.compactInvAssets ∩ Pc.producerAssets y)
    (hTwo : 2 ≤ (Pc.activeVintages a y).card) (hfNonempty : (Pc.outFlows a y).Nonempty)
    {k : K} (hkMem : k ∈ Pc.repPeriods y) {b : B} (hbMem : b ∈ Pc.blocks k) :
    Pc.prodVarCount < Pv.prodVarCount := by
  rw [VintageProgram.prodVarCount_eq_compact_add hy hv ha hd hp ho hr hb hActive]
  suffices hPos :
      0 < ∑ y' ∈ Pc.years, ∑ a' ∈ Pc.compactInvAssets ∩ Pc.producerAssets y',
        ((Pc.activeVintages a' y').card - 1) * (Pc.outFlows a' y').card *
          ∑ k' ∈ Pc.repPeriods y', (Pc.blocks k').card by omega
  have hfPos : 1 ≤ (Pc.outFlows a y).card := Finset.Nonempty.card_pos hfNonempty
  have hbPos : 1 ≤ (Pc.blocks k).card := Finset.card_pos.mpr ⟨b, hbMem⟩
  have hkPos : 1 ≤ ∑ k' ∈ Pc.repPeriods y, (Pc.blocks k').card :=
    le_trans hbPos (nat_le_sum_of_mem (fun k' ↦ (Pc.blocks k').card) hkMem)
  have hTermPos :
      0 < ((Pc.activeVintages a y).card - 1) * (Pc.outFlows a y).card *
        ∑ k' ∈ Pc.repPeriods y, (Pc.blocks k').card :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hInnerPos :
      0 < ∑ a' ∈ Pc.compactInvAssets ∩ Pc.producerAssets y,
        ((Pc.activeVintages a' y).card - 1) * (Pc.outFlows a' y).card *
          ∑ k' ∈ Pc.repPeriods y, (Pc.blocks k').card :=
    lt_of_lt_of_le hTermPos (nat_le_sum_of_mem
      (fun a' ↦ ((Pc.activeVintages a' y).card - 1) * (Pc.outFlows a' y).card *
        ∑ k' ∈ Pc.repPeriods y, (Pc.blocks k').card) haMem)
  exact lt_of_lt_of_le hInnerPos (nat_le_sum_of_mem
    (fun y' ↦ ∑ a' ∈ Pc.compactInvAssets ∩ Pc.producerAssets y',
      ((Pc.activeVintages a' y').card - 1) * (Pc.outFlows a' y').card *
        ∑ k' ∈ Pc.repPeriods y', (Pc.blocks k').card) hyMem)

end Comparisons

/-! ### Three-decade wind-power benchmark over `{2030, 2040, 2050}` -/

/-- Three-decade planning horizon `{2030, 2040, 2050}` for the wind-power investment benchmark. -/
def windYears2030to2050 : Finset ℤ := {2030, 2040, 2050}
theorem windYears2030to2050_def : windYears2030to2050 = ({2030, 2040, 2050} : Finset ℤ) := by rfl

/-- The benchmark horizon `windYears2030to2050` has exactly `3` planning years. -/
theorem card_windYears2030to2050 : windYears2030to2050.card = 3 := by
  rw [windYears2030to2050_def]; decide

/-- The benchmark horizon `windYears2030to2050` has `6` active `(y, v)` pairs with `v ≤ y`. -/
theorem card_horizonActivePairs_windYears2030to2050 :
    (horizonActivePairs windYears2030to2050).card = 6 := by
  rw [card_horizonActivePairs, card_windYears2030to2050]

/-- The benchmark horizon `windYears2030to2050` has `3` strict post-commissioning `(y, v)` pairs
with `v < y`. -/
theorem card_horizonStrictPairs_windYears2030to2050 :
    (horizonStrictPairs windYears2030to2050).card = 3 := by
  rw [card_horizonStrictPairs, card_windYears2030to2050]

/-- Simple investment program for a single wind-power asset over `{2030, 2040, 2050}` with 30-year
technical lifetime, 100 MW unit capacity, availability factor `3/5`, one representative period `{y}`
per operational year `y`, and one operational block `{()}`. -/
noncomputable def windSimple2030 : SimpleProgram Unit Unit ℤ Unit :=
  { assets := {()}, simpleInvAssets := {()}, operationAssets := ∅, producerAssets := fun _ ↦ {()},
    years := windYears2030to2050, invYears := fun _ ↦ windYears2030to2050,
    flows := {()}, outFlows := fun _ _ ↦ {()}, repPeriods := fun y ↦ {y}, blocks := fun _ ↦ {()},
    investmentCost := fun _ _ ↦ 1200, unitCapacity := fun _ ↦ 100, fixedCost := fun _ _ ↦ 25,
    rpWeight := fun _ ↦ 1, variableCost := fun _ _ ↦ 2, duration := fun _ ↦ 8760,
    initialUnits := fun _ _ ↦ 0, technicalLifetime := fun _ ↦ 30,
    availability := fun _ _ _ ↦ 3 / 5, capacity := fun _ _ ↦ 100 }

/-- Vintage investment program for the wind-power benchmark over `{2030, 2040, 2050}` tracking all
`6` active `(y, v)` pairs with `v ≤ y`. -/
noncomputable def windVintage2030 : VintageProgram Unit Unit ℤ Unit :=
  { assets := {()}, vintageInvAssets := {()}, producerAssets := fun _ ↦ {()},
    years := windYears2030to2050, vintages := windYears2030to2050,
    vintageDomain := ({()} : Finset Unit) ×ˢ horizonActivePairs windYears2030to2050,
    flows := {()}, outFlows := fun _ _ ↦ {()}, repPeriods := fun y ↦ {y}, blocks := fun _ ↦ {()},
    investmentCost := fun _ _ ↦ 1200, unitCapacity := fun _ ↦ 100, fixedCost := fun _ _ _ ↦ 25,
    rpWeight := fun _ ↦ 1, variableCost := fun _ _ _ ↦ 2, duration := fun _ ↦ 8760,
    initialUnits := fun _ _ _ ↦ 0, availability := fun _ _ _ _ ↦ 3 / 5,
    capacity := fun _ _ _ ↦ 100 }

/-- Compact investment program for the wind-power benchmark over `{2030, 2040, 2050}` tracking
vintage-specific available units on `horizonActivePairs` while eliminating vintage from flows and
capacity constraints. -/
noncomputable def windCompact2030 : CompactProgram Unit Unit ℤ Unit :=
  { assets := {()}, compactInvAssets := {()}, producerAssets := fun _ ↦ {()},
    years := windYears2030to2050, vintages := windYears2030to2050,
    compactDomain := ({()} : Finset Unit) ×ˢ horizonActivePairs windYears2030to2050,
    flows := {()}, outFlows := fun _ _ ↦ {()}, repPeriods := fun y ↦ {y}, blocks := fun _ ↦ {()},
    investmentCost := fun _ _ ↦ 1200, unitCapacity := fun _ ↦ 100, fixedCost := fun _ _ _ ↦ 25,
    rpWeight := fun _ ↦ 1, variableCost := fun _ _ ↦ 2, duration := fun _ ↦ 8760,
    initialUnits := fun _ _ _ ↦ 0, availability := fun _ _ _ ↦ 3 / 5,
    capacity := fun _ _ ↦ 100 }

/-- `windSimple2030` has `3` investment variables. -/
theorem windSimple2030_invVarCount : windSimple2030.invVarCount = 3 := by
  rw [SimpleProgram.invVarCount_eq_sum]
  change ∑ _a ∈ ({()} : Finset Unit), windYears2030to2050.card = 3
  rw [Finset.sum_singleton, card_windYears2030to2050]

/-- `windSimple2030` has `3` decommissioning variables. -/
theorem windSimple2030_decomVarCount : windSimple2030.decomVarCount = 3 := by
  rw [SimpleProgram.decomVarCount_eq_mul]
  change (({()} : Finset Unit) ∪ ∅).card * windYears2030to2050.card = 3
  rw [Finset.union_empty, Finset.card_singleton, one_mul, card_windYears2030to2050]

/-- `windSimple2030` has `3` production variables. -/
theorem windSimple2030_prodVarCount : windSimple2030.prodVarCount = 3 := by
  rw [SimpleProgram.prodVarCount_eq_sum]
  change ∑ y ∈ windYears2030to2050, ∑ _a ∈ (({()} : Finset Unit) ∪ ∅) ∩ {()},
    ({()} : Finset Unit).card * ∑ _k ∈ ({y} : Finset ℤ), ({()} : Finset Unit).card = 3
  simp [card_windYears2030to2050]

/-- `windSimple2030` has `3` producer capacity constraints. -/
theorem windSimple2030_capConstraintCount : windSimple2030.capConstraintCount = 3 := by
  rw [SimpleProgram.capConstraintCount_eq_sum]
  change ∑ y ∈ windYears2030to2050, ∑ _a ∈ (({()} : Finset Unit) ∪ ∅) ∩ {()},
    ∑ _k ∈ ({y} : Finset ℤ), ({()} : Finset Unit).card = 3
  simp [card_windYears2030to2050]

/-- `windVintage2030` has `3` investment variables. -/
theorem windVintage2030_invVarCount : windVintage2030.invVarCount = 3 := by
  rw [VintageProgram.invVarCount_eq_mul]
  change ({()} : Finset Unit).card * windYears2030to2050.card = 3
  rw [Finset.card_singleton, one_mul, card_windYears2030to2050]

/-- `windVintage2030` has `6` decommissioning variables (one per active vintage-year pair). -/
theorem windVintage2030_decomVarCount : windVintage2030.decomVarCount = 6 := by
  rw [VintageProgram.decomVarCount_eq_horizonActivePairs rfl]
  change ({()} : Finset Unit).card *
    (windYears2030to2050.card * (windYears2030to2050.card + 1) / 2) = 6
  rw [Finset.card_singleton, card_windYears2030to2050]

private theorem windCompact2030_activeVintages_eq (y : ℤ) :
    windCompact2030.activeVintages () y =
      if y ∈ windYears2030to2050 then windYears2030to2050.filter (· ≤ y) else ∅ := by
  ext v; rw [CompactProgram.mem_activeVintages]
  change v ∈ windYears2030to2050 ∧ ((), y, v) ∈ ({()} : Finset Unit) ×ˢ
    horizonActivePairs windYears2030to2050 ↔ _
  simp only [Finset.mem_product, Finset.mem_singleton, true_and, mem_horizonActivePairs]
  split_ifs with hy <;> simp [hy, and_comm]

/-- `windCompact2030` has `3` investment variables. -/
theorem windCompact2030_invVarCount : windCompact2030.invVarCount = 3 := by
  rw [CompactProgram.invVarCount_eq_mul]
  change ({()} : Finset Unit).card * windYears2030to2050.card = 3
  rw [Finset.card_singleton, one_mul, card_windYears2030to2050]

/-- `windCompact2030` has `6` accumulated available-units variables. -/
theorem windCompact2030_accumVarCount : windCompact2030.accumVarCount = 6 := by
  rw [CompactProgram.accumVarCount_eq_horizonActivePairs rfl]
  change ({()} : Finset Unit).card *
    (windYears2030to2050.card * (windYears2030to2050.card + 1) / 2) = 6
  rw [Finset.card_singleton, card_windYears2030to2050]

/-- `windCompact2030` has `3` post-commissioning decommissioning variables (`v < i`). -/
theorem windCompact2030_decomVarCount : windCompact2030.decomVarCount = 3 := by
  rw [CompactProgram.decomVarCount_eq_horizonStrictPairs rfl]
  change ({()} : Finset Unit).card *
    (windYears2030to2050.card * (windYears2030to2050.card - 1) / 2) = 3
  rw [Finset.card_singleton, card_windYears2030to2050]

/-- `windCompact2030` has `3` production variables (matching `windSimple2030`). -/
theorem windCompact2030_prodVarCount : windCompact2030.prodVarCount = 3 := by
  rw [CompactProgram.prodVarCount_eq_simple (Ps := windSimple2030) rfl
    (by simp [windCompact2030, windSimple2030]) rfl rfl rfl rfl]
  exact windSimple2030_prodVarCount

/-- `windCompact2030` has `3` producer capacity constraints (matching `windSimple2030`). -/
theorem windCompact2030_capConstraintCount : windCompact2030.capConstraintCount = 3 := by
  rw [CompactProgram.capConstraintCount_eq_simple (Ps := windSimple2030) rfl
    (by simp [windCompact2030, windSimple2030]) rfl rfl rfl]
  exact windSimple2030_capConstraintCount

/-- `windVintage2030` has `6` production variables (one per active `(y, v)` pair). -/
theorem windVintage2030_prodVarCount : windVintage2030.prodVarCount = 6 := by
  have hAv : ∀ y, windVintage2030.activeVintages () y = windCompact2030.activeVintages () y :=
    fun y ↦ (CompactProgram.activeVintages_eq_vintage rfl rfl () y).symm
  have hSum : windVintage2030.prodVarCount =
      ∑ y ∈ windYears2030to2050, (windYears2030to2050.filter (· ≤ y)).card := by
    rw [VintageProgram.prodVarCount_eq_sum]
    change ∑ y ∈ windYears2030to2050, ∑ a ∈ ({()} : Finset Unit) ∩ {()},
      (windVintage2030.activeVintages a y).card * ({()} : Finset Unit).card *
        ∑ _k ∈ ({y} : Finset ℤ), ({()} : Finset Unit).card = _
    exact Finset.sum_congr rfl fun y hy ↦ by simp [hAv y, windCompact2030_activeVintages_eq y, hy]
  rw [hSum, windYears2030to2050_def]; decide

/-- `windVintage2030` has `6` producer capacity constraints (one per active `(y, v)` pair). -/
theorem windVintage2030_capConstraintCount : windVintage2030.capConstraintCount = 6 := by
  have hAv : ∀ y, windVintage2030.activeVintages () y = windCompact2030.activeVintages () y :=
    fun y ↦ (CompactProgram.activeVintages_eq_vintage rfl rfl () y).symm
  have hSum : windVintage2030.capConstraintCount =
      ∑ y ∈ windYears2030to2050, (windYears2030to2050.filter (· ≤ y)).card := by
    rw [VintageProgram.capConstraintCount_eq_sum]
    change ∑ y ∈ windYears2030to2050, ∑ a ∈ ({()} : Finset Unit) ∩ {()},
      (windVintage2030.activeVintages a y).card *
        ∑ _k ∈ ({y} : Finset ℤ), ({()} : Finset Unit).card = _
    exact Finset.sum_congr rfl fun y hy ↦ by simp [hAv y, windCompact2030_activeVintages_eq y, hy]
  rw [hSum, windYears2030to2050_def]; decide

/-! ### Explicit non-degenerate LP-feasible plans on the wind benchmark -/

/-- Non-zero LP-feasible simple investment plan commissioning `1` wind unit (100 MW) in each of
`2030, 2040, 2050` without early decommissioning and dispatching `40`, `80`, and `120` MW of wind
power across the three decades. -/
noncomputable def windSimplePlan2030 : SimplePlan Unit Unit ℤ Unit where
  inv := fun _ y ↦ if y ∈ windYears2030to2050 then 1 else 0
  decomSimple := fun _ _ ↦ 0
  availSimple := fun _ y ↦
    if y = 2030 then 1 else if y = 2040 then 2 else if y = 2050 then 3 else 0
  flow := fun _ k _ ↦
    if k = 2030 then 40 else if k = 2040 then 80 else if k = 2050 then 120 else 0

/-- Strictly positive wind investment in every benchmark year for `windSimplePlan2030`. -/
theorem windSimplePlan2030_inv_pos {y : ℤ} (hy : y ∈ windYears2030to2050) :
    0 < windSimplePlan2030.inv () y := by
  simp only [windSimplePlan2030, hy, ↓reduceIte]; norm_num

/-- Strictly positive wind power flow in every benchmark year for `windSimplePlan2030`. -/
theorem windSimplePlan2030_flow_pos {y : ℤ} (hy : y ∈ windYears2030to2050) :
    0 < windSimplePlan2030.flow () y () := by
  rw [windYears2030to2050_def] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl <;> (simp only [windSimplePlan2030]; norm_num)

/-- Full LP feasibility of `windSimplePlan2030` for `windSimple2030`. -/
theorem windSimple2030_isLPFeasible : windSimple2030.IsLPFeasible windSimplePlan2030 := by
  rw [SimpleProgram.isLPFeasible_iff, SimpleProgram.isConstraintFeasible_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [SimpleProgram.isAvailUnitsBalanced_iff]
    intro a _ y hy; cases a; change y ∈ windYears2030to2050 at hy
    rw [SimpleProgram.availSimpleRHS_def, SimpleProgram.invLifetimeWindow_def]
    have hDecomZero :
        ∑ i ∈ windSimple2030.decomLifetimeWindow () y, windSimplePlan2030.decomSimple () i = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ rfl
    rw [hDecomZero, sub_zero]
    change windSimplePlan2030.availSimple () y =
      0 + ∑ i ∈ {i ∈ windYears2030to2050 | y - 30 + 1 ≤ i ∧ i ≤ y},
        (if i ∈ windYears2030to2050 then (1 : ℝ) else 0)
    rw [zero_add]
    have hSumCard :
        (∑ i ∈ {i ∈ windYears2030to2050 | y - 30 + 1 ≤ i ∧ i ≤ y},
          (if i ∈ windYears2030to2050 then (1 : ℝ) else 0)) =
          (({i ∈ windYears2030to2050 | y - 30 + 1 ≤ i ∧ i ≤ y} : Finset ℤ).card : ℝ) := by
      calc
        _ = ∑ _i ∈ {i ∈ windYears2030to2050 | y - 30 + 1 ≤ i ∧ i ≤ y}, (1 : ℝ) :=
          Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).1]
        _ = _ := by simp
    rw [hSumCard]; rw [windYears2030to2050_def] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · have hC : ({i ∈ windYears2030to2050 | 2030 - 30 + 1 ≤ i ∧ i ≤ 2030}).card = 1 := by
        rw [windYears2030to2050_def]; decide
      rw [hC]; simp only [windSimplePlan2030]; norm_num
    · have hC : ({i ∈ windYears2030to2050 | 2040 - 30 + 1 ≤ i ∧ i ≤ 2040}).card = 2 := by
        rw [windYears2030to2050_def]; decide
      rw [hC]; simp only [windSimplePlan2030]; norm_num
    · have hC : ({i ∈ windYears2030to2050 | 2050 - 30 + 1 ≤ i ∧ i ≤ 2050}).card = 3 := by
        rw [windYears2030to2050_def]; decide
      rw [hC]; simp only [windSimplePlan2030]; norm_num
  · rw [SimpleProgram.isCapacityFeasible_iff]
    intro y hy a _ _ k hk b _; cases a; cases b; change y ∈ windYears2030to2050 at hy
    change k ∈ ({y} : Finset ℤ) at hk; rw [Finset.mem_singleton] at hk; subst k
    change (∑ _f ∈ ({()} : Finset Unit), windSimplePlan2030.flow () y ()) ≤
      (3 / 5 : ℝ) * 100 * windSimplePlan2030.availSimple () y
    rw [Finset.sum_singleton]; rw [windYears2030to2050_def] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> (simp only [windSimplePlan2030]; norm_num)
  · rw [SimplePlan.isNonneg_iff]
    refine ⟨fun _ y ↦ ?_, fun _ _ ↦ le_rfl, fun _ y ↦ ?_, fun _ k _ ↦ ?_⟩ <;>
      (simp only [windSimplePlan2030]; split_ifs <;> norm_num)

/-- Non-zero LP-feasible vintage investment plan commissioning `1` wind unit in each of
`2030, 2040, 2050` and dispatching `40` MW on every active `(y, v)` pair (`v ≤ y`). -/
noncomputable def windVintagePlan2030 : VintagePlan Unit Unit ℤ Unit where
  inv := fun _ v ↦ if v ∈ windYears2030to2050 then 1 else 0
  decomVintage := fun _ _ _ ↦ 0
  availVintage := fun _ y v ↦
    if (y, v) ∈ horizonActivePairs windYears2030to2050 then 1 else 0
  flowVintage := fun _ k _ v ↦
    if (k, v) ∈ horizonActivePairs windYears2030to2050 then 40 else 0

/-- Strictly positive wind investment in every benchmark year for `windVintagePlan2030`. -/
theorem windVintagePlan2030_inv_pos {v : ℤ} (hv : v ∈ windYears2030to2050) :
    0 < windVintagePlan2030.inv () v := by
  simp only [windVintagePlan2030, hv, ↓reduceIte]; norm_num

/-- Strictly positive vintage wind power flow on every active `(y, v)` pair (including `(y, y)` in
all three planning years `2030, 2040, 2050`) for `windVintagePlan2030`. -/
theorem windVintagePlan2030_flowVintage_pos {y v : ℤ}
    (hyv : (y, v) ∈ horizonActivePairs windYears2030to2050) :
    0 < windVintagePlan2030.flowVintage () y () v := by
  simp only [windVintagePlan2030, hyv, ↓reduceIte]; norm_num

private theorem windActive_avail_balance {y v : ℤ} (S : Finset ℤ)
    (hv : v ∈ windYears2030to2050)
    (hDom : ((), y, v) ∈ ({()} : Finset Unit) ×ˢ horizonActivePairs windYears2030to2050) :
    (if (y, v) ∈ horizonActivePairs windYears2030to2050 then (1 : ℝ) else 0) =
      0 + (if v ∈ windYears2030to2050 then 1 else 0) - ∑ _i ∈ S, (0 : ℝ) := by
  have hPair : (y, v) ∈ horizonActivePairs windYears2030to2050 := (Finset.mem_product.mp hDom).2
  simp [hPair, hv]

/-- Full LP feasibility of `windVintagePlan2030` for `windVintage2030` under general
decommissioning (`v ≤ i ≤ y`). -/
theorem windVintage2030_isLPFeasible : windVintage2030.IsLPFeasible windVintagePlan2030 := by
  rw [VintageProgram.isLPFeasible_iff, VintageProgram.isConstraintFeasible_iff]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [VintageProgram.isAvailUnitsBalanced_iff]
    intro a _ y _ v hv hDom; cases a
    rw [VintageProgram.availVintageRHS_def]
    exact windActive_avail_balance (windVintage2030.decomWindow () y v) hv hDom
  · rw [VintageProgram.isCapacityFeasible_iff]
    intro y _ a _ _ v _ hDom k hk b _; cases a; cases b
    change k ∈ ({y} : Finset ℤ) at hk; rw [Finset.mem_singleton] at hk; subst k
    change ((), y, v) ∈ ({()} : Finset Unit) ×ˢ horizonActivePairs windYears2030to2050 at hDom
    have hPair : (y, v) ∈ horizonActivePairs windYears2030to2050 := (Finset.mem_product.mp hDom).2
    change (∑ _f ∈ ({()} : Finset Unit),
        (if (y, v) ∈ horizonActivePairs windYears2030to2050 then (40 : ℝ) else 0)) ≤
      (3 / 5 : ℝ) * 100 *
        (if (y, v) ∈ horizonActivePairs windYears2030to2050 then 1 else 0)
    simp only [Finset.sum_singleton, hPair, ↓reduceIte]; norm_num
  · rw [VintageProgram.isInactiveFlowZero_iff]
    intro y _ a _ _ v _ hNotDom k hk b _ f _; cases a; cases b; cases f
    change k ∈ ({y} : Finset ℤ) at hk; rw [Finset.mem_singleton] at hk; subst k
    have hNotPair : (y, v) ∉ horizonActivePairs windYears2030to2050 := fun hPair ↦
      hNotDom (Finset.mem_product.mpr ⟨Finset.mem_singleton_self (), hPair⟩)
    change (if (y, v) ∈ horizonActivePairs windYears2030to2050 then (40 : ℝ) else 0) = 0
    simp [hNotPair]
  · rw [VintagePlan.isNonneg_iff]
    refine ⟨fun _ v ↦ ?_, fun _ _ _ ↦ le_rfl, fun _ y v ↦ ?_, fun _ k _ v ↦ ?_⟩ <;>
      (simp only [windVintagePlan2030]; split_ifs <;> norm_num)

/-- Full LP feasibility of `windVintagePlan2030` for `windVintage2030` under post-commissioning
decommissioning (`v < i ≤ y`). -/
theorem windVintage2030_isStrictLPFeasible :
    windVintage2030.IsStrictLPFeasible windVintagePlan2030 := by
  have hBase := windVintage2030_isLPFeasible
  rw [VintageProgram.isLPFeasible_iff, VintageProgram.isConstraintFeasible_iff] at hBase
  rw [VintageProgram.isStrictLPFeasible_iff, VintageProgram.isStrictConstraintFeasible_iff]
  refine ⟨⟨?_, hBase.1.2.1, hBase.1.2.2⟩, hBase.2⟩
  rw [VintageProgram.isStrictAvailUnitsBalanced_iff]
  intro a _ y _ v hv hDom; cases a
  rw [VintageProgram.strictAvailVintageRHS_def]
  exact windActive_avail_balance (windVintage2030.strictDecomWindow () y v) hv hDom

/-- Non-zero LP-feasible compact investment plan commissioning `1` wind unit in each of
`2030, 2040, 2050`, maintaining `1` active unit on all `6` active `(y, v)` pairs, and dispatching
vintage-aggregated flows of `40`, `80`, and `120` MW across the three planning years. -/
noncomputable def windCompactPlan2030 : CompactPlan Unit Unit ℤ Unit where
  inv := fun _ v ↦ if v ∈ windYears2030to2050 then 1 else 0
  decomCompact := fun _ _ _ ↦ 0
  availCompact := fun _ y v ↦
    if (y, v) ∈ horizonActivePairs windYears2030to2050 then 1 else 0
  flow := fun _ k _ ↦
    if k = 2030 then 40 else if k = 2040 then 80 else if k = 2050 then 120 else 0

/-- Strictly positive wind investment in every benchmark year for `windCompactPlan2030`. -/
theorem windCompactPlan2030_inv_pos {v : ℤ} (hv : v ∈ windYears2030to2050) :
    0 < windCompactPlan2030.inv () v := by
  simp only [windCompactPlan2030, hv, ↓reduceIte]; norm_num

/-- Strictly positive wind power flow in every benchmark year for `windCompactPlan2030`. -/
theorem windCompactPlan2030_flow_pos {y : ℤ} (hy : y ∈ windYears2030to2050) :
    0 < windCompactPlan2030.flow () y () := by
  rw [windYears2030to2050_def] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl <;> (simp only [windCompactPlan2030]; norm_num)

/-- Full LP feasibility of `windCompactPlan2030` for `windCompact2030`. -/
theorem windCompact2030_isLPFeasible : windCompact2030.IsLPFeasible windCompactPlan2030 := by
  rw [CompactProgram.isLPFeasible_iff, CompactProgram.isConstraintFeasible_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [CompactProgram.isAvailUnitsBalanced_iff]
    intro a _ y _ v hv hDom; cases a
    rw [CompactProgram.availCompactRHS_def]
    exact windActive_avail_balance (windCompact2030.decomCompactWindow () y v) hv hDom
  · rw [CompactProgram.isCapacityFeasible_iff]
    intro y hy a _ _ k hk b _; cases a; cases b; change y ∈ windYears2030to2050 at hy
    change k ∈ ({y} : Finset ℤ) at hk; rw [Finset.mem_singleton] at hk; subst k
    rw [CompactProgram.compactCapRHS_eq_mul_sum]
    have hSum :
        ∑ v ∈ windCompact2030.activeVintages () y, windCompactPlan2030.availCompact () y v =
          ((windYears2030to2050.filter (· ≤ y)).card : ℝ) := by
      calc
        ∑ v ∈ windCompact2030.activeVintages () y, windCompactPlan2030.availCompact () y v
            = ∑ _v ∈ windCompact2030.activeVintages () y, (1 : ℝ) := by
              refine Finset.sum_congr rfl fun v hvMem ↦ ?_
              rw [CompactProgram.mem_activeVintages] at hvMem
              have hDom : ((), y, v) ∈ ({()} : Finset Unit) ×ˢ
                  horizonActivePairs windYears2030to2050 := hvMem.2
              have hPair : (y, v) ∈ horizonActivePairs windYears2030to2050 :=
                (Finset.mem_product.mp hDom).2
              change (if (y, v) ∈ horizonActivePairs windYears2030to2050 then (1 : ℝ) else 0) = 1
              simp [hPair]
        _ = ((windCompact2030.activeVintages () y).card : ℝ) := by simp
        _ = ((windYears2030to2050.filter (· ≤ y)).card : ℝ) := by
              rw [windCompact2030_activeVintages_eq y]; simp [hy]
    rw [hSum]
    change (∑ _f ∈ ({()} : Finset Unit), windCompactPlan2030.flow () y ()) ≤
      (3 / 5 : ℝ) * 100 * ((windYears2030to2050.filter (· ≤ y)).card : ℝ)
    rw [Finset.sum_singleton]; rw [windYears2030to2050_def] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · have hC : (windYears2030to2050.filter (· ≤ 2030)).card = 1 := by
        rw [windYears2030to2050_def]; decide
      rw [hC]; simp only [windCompactPlan2030]; norm_num
    · have hC : (windYears2030to2050.filter (· ≤ 2040)).card = 2 := by
        rw [windYears2030to2050_def]; decide
      rw [hC]; simp only [windCompactPlan2030]; norm_num
    · have hC : (windYears2030to2050.filter (· ≤ 2050)).card = 3 := by
        rw [windYears2030to2050_def]; decide
      rw [hC]; simp only [windCompactPlan2030]; norm_num
  · rw [CompactPlan.isNonneg_iff]
    refine ⟨fun _ v ↦ ?_, fun _ _ _ ↦ le_rfl, fun _ y v ↦ ?_, fun _ k _ ↦ ?_⟩ <;>
      (simp only [windCompactPlan2030]; split_ifs <;> norm_num)

end Papers.arxiv_2505_00379
