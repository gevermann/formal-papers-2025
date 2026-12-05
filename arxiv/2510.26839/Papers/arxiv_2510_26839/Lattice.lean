module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Chan, "Internalizing Extensions in
   Lattices of Type Theories", arXiv:2510.26839, https://arxiv.org/abs/2510.26839. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Core
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Defs.Lattice
public import Papers.arxiv_2510_26839.DCOI
public import Papers.arxiv_2510_26839.Extensions

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Bounds.Basic

/-!
# Lattices of Type Theories, Inconsistency Propagation, Strictness Leakage, and 2LTT

This module formalizes Figure 1 (`\label{fig:lattice}`, `main.tex:462-485`), Section 4
(`\label{sec:lattice}`, `main.tex:753-858`), and the Section 6.1 comparison with Two-Level Type
Theory (`\label{sec:multi}`, `main.tex:1033-1061`) of Jonathan Chan, *"Internalizing Extensions
in Lattices of Type Theories"* (`arXiv:2510.26839`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `Papers.arxiv_2510_26839.Compatible`, `Papers.arxiv_2510_26839.HasJoin`: compatibility
  (existence of an encompassing theory) and joinability (`IsLUB {x, y}`) in a poset/semilattice
  (`main.tex:482-485, 782-797`).
* `Papers.arxiv_2510_26839.ExtensionFeature`, `Papers.arxiv_2510_26839.TheoryNode`: the
  9-node compatibility meet-semilattice of Figure 1 (`main.tex:462-475`) realized by subset
  inclusion of enabled extension features (`main.tex:757-758`).
* `Papers.arxiv_2510_26839.InfInvertedSemilattice`: infinite non-complete meet-semilattice
  witnessing the sharpness of the finite-semilattice hypothesis in the inverted-order analysis
  (`main.tex:850-857`).

## Main results

* `Papers.arxiv_2510_26839.compatible_iff_hasJoin_of_finite`,
  `Papers.arxiv_2510_26839.inverted_order_compatibility_obstruction`,
  `Papers.arxiv_2510_26839.inverted_order_join_obstruction`,
  `Papers.arxiv_2510_26839.infinite_semilattice_join_not_downward_closed`: order-theoretic
  analysis of the inverted `SProp ≤ Prop ≤ UIP` lattice remark (`main.tex:850-857`).
* `Papers.arxiv_2510_26839.theoryNode_features_inf`,
  `Papers.arxiv_2510_26839.fig1_uip_ua_incompatible`,
  `Papers.arxiv_2510_26839.fig1_eqSProp_uaSProp_incompatible`: meet-semilattice and
  compatibility/join verification of Figure 1 (`main.tex:462-485, 782-797`).
* `Papers.arxiv_2510_26839.cross_theory_k_refl_at_ua`: cross-theory derivability of
  `refl :^{ua} K P refl d ≡^{uip} d` despite incompatibility of `uip` and `ua`
  (`main.tex:799-809`).
* `Papers.arxiv_2510_26839.inconsistency_propagates_to_bot`,
  `Papers.arxiv_2510_26839.inconsistency_propagates_globally`: global propagation of an
  inconsistency at any level across the entire lattice under unrestricted `absurd` and
  subsumption (`main.tex:811-821`).
* `Papers.arxiv_2510_26839.sameLevel_absurd_contains_inconsistency`,
  `Papers.arxiv_2510_26839.valueRestricted_absurd_contains_divergence`: consistency
  containment under same-level and value-restricted `absurd` (`main.tex:824-832`).
* `Papers.arxiv_2510_26839.strictness_leaks_downward`,
  `Papers.arxiv_2510_26839.inverted_order_strictness_contained`: downward leakage of
  definitional strictness via subsumption + downgrading (`main.tex:834-846`) and containment
  when strictness is placed below non-strictness (`main.tex:847-854`).
* `Papers.arxiv_2510_26839.twoLTT_strict_implies_inner`,
  `Papers.arxiv_2510_26839.twoLTT_inner_not_implies_strict`,
  `Papers.arxiv_2510_26839.twoLTT_no_faithful_uip_conversion`: 2LTT equality comparison
  (`main.tex:1033-1061`).
-/

public section

namespace Papers.arxiv_2510_26839

open CategoryTheory

universe u

/-! ### Part A: Compatibility, joinability, and the inverted-order obstruction
(`main.tex:782-797, 847-858`) -/

/-- Two theories `x, y` in a poset `L` are compatible if there exists an encompassing theory
`u` extending both (`main.tex:482-485, 786-789`). -/
def Compatible {L : Type u} [PartialOrder L] (x y : L) : Prop :=
  ∃ u : L, x ≤ u ∧ y ≤ u

/-- Two theories `x, y` in a poset `L` are joinable if `{x, y}` has a least upper bound
(`main.tex:786-789`). -/
def HasJoin {L : Type u} [PartialOrder L] (x y : L) : Prop :=
  ∃ j : L, IsLUB ({x, y} : Set L) j

/-- Compatibility is downward-closed in every partial order. -/
theorem compatible_of_le_left {L : Type u} [PartialOrder L] {x' x y : L}
    (hle : x' ≤ x) (h : Compatible x y) : Compatible x' y := by
  obtain ⟨u, hxu, hyu⟩ := h
  exact ⟨u, le_trans hle hxu, hyu⟩

/-- Joinability always implies compatibility. -/
theorem compatible_of_hasJoin {L : Type u} [PartialOrder L] {x y : L}
    (h : HasJoin x y) : Compatible x y := by
  obtain ⟨j, hj⟩ := h
  exact ⟨j, hj.1 (by simp), hj.1 (by simp)⟩

/-- In any finite meet-semilattice, compatibility is equivalent to joinability: the least
upper bound is the meet of the finite nonempty set of all common upper bounds. -/
theorem compatible_iff_hasJoin_of_finite {L : Type u} [SemilatticeInf L] [Finite L]
    (x y : L) : Compatible x y ↔ HasJoin x y := by
  constructor
  · intro hcomp
    classical
    let _ : Fintype L := Fintype.ofFinite L
    let U : Finset L := Finset.univ.filter fun u ↦ x ≤ u ∧ y ≤ u
    have hU : U.Nonempty := by
      obtain ⟨u, hxu, hyu⟩ := hcomp
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hxu, hyu⟩⟩
    refine ⟨U.inf' hU id, ?_, ?_⟩
    · intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      refine Finset.le_inf' hU id fun u hu ↦ ?_
      obtain ⟨_, hxu, hyu⟩ := Finset.mem_filter.mp hu
      rcases hz with rfl | rfl
      · exact hxu
      · exact hyu
    · intro u hu
      have hxu : x ≤ u := hu (by simp)
      have hyu : y ≤ u := hu (by simp)
      have hmem : u ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hxu, hyu⟩
      exact Finset.inf'_le id hmem
  · exact compatible_of_hasJoin

/-- In any finite meet-semilattice, joinability is downward-closed. -/
theorem hasJoin_of_le_of_finite {L : Type u} [SemilatticeInf L] [Finite L]
    {x' x y : L} (hle : x' ≤ x) (h : HasJoin x y) : HasJoin x' y :=
  (compatible_iff_hasJoin_of_finite x' y).mp
    (compatible_of_le_left hle (compatible_of_hasJoin h))

/-- Order-theoretic obstruction to the inverted-order remark (`main.tex:850-857`): in any
partial order with `sprop ≤ prop`, if `ua` is compatible with (or joinable with) `prop`, then
`ua` is necessarily compatible with `sprop` below it. -/
theorem inverted_order_compatibility_obstruction {L : Type u} [PartialOrder L]
    {sprop prop ua : L} (hle : sprop ≤ prop) (h : Compatible ua prop) :
    Compatible ua sprop := by
  obtain ⟨u, hua, hprop⟩ := h
  exact ⟨u, hua, le_trans hle hprop⟩

/-- Finite meet-semilattice obstruction to `main.tex:855-857`: in any finite meet-semilattice
with `sprop ≤ prop`, if `ua` is joinable with `prop`, then `ua` is also joinable with `sprop`. -/
theorem inverted_order_join_obstruction {L : Type u} [SemilatticeInf L] [Finite L]
    {sprop prop ua : L} (hle : sprop ≤ prop) (h : HasJoin ua prop) :
    HasJoin ua sprop := by
  have hcomp : Compatible ua sprop :=
    inverted_order_compatibility_obstruction hle (compatible_of_hasJoin h)
  exact (compatible_iff_hasJoin_of_finite ua sprop).mp hcomp

/-- Infinite non-complete meet-semilattice demonstrating the sharpness of `[Finite L]` in
`inverted_order_join_obstruction` (`main.tex:850-857`): `sprop < prop < uip`, `{ua, prop}`
has join `top`, `{ua, uip}` is incompatible, and `{ua, sprop}` has infinitely many descending
common upper bounds `chain n` with no least upper bound. -/
inductive InfInvertedSemilattice : Type where
  | bot
  | sprop
  | prop
  | uip
  | ua
  | chain (n : ℕ)
  | top
  deriving DecidableEq

/-- Partial order relation on `InfInvertedSemilattice`. -/
def InfInvertedSemilattice.le : InfInvertedSemilattice → InfInvertedSemilattice → Prop
  | .bot, _ => True
  | .sprop, .sprop | .sprop, .prop | .sprop, .uip | .sprop, .chain _ | .sprop, .top => True
  | .prop, .prop | .prop, .uip | .prop, .top => True
  | .uip, .uip => True
  | .ua, .ua | .ua, .chain _ | .ua, .top => True
  | .chain m, .chain n => n ≤ m
  | .chain _, .top => True
  | .top, .top => True
  | _, _ => False

/-- Meet operation on `InfInvertedSemilattice`. -/
def InfInvertedSemilattice.inf :
    InfInvertedSemilattice → InfInvertedSemilattice → InfInvertedSemilattice
  | .bot, _ | _, .bot => .bot
  | .top, .uip | .uip, .top => .prop
  | .top, x | x, .top => x
  | .sprop, .ua | .ua, .sprop => .bot
  | .sprop, _ | _, .sprop => .sprop
  | .prop, .prop | .prop, .uip | .uip, .prop => .prop
  | .prop, .chain _ | .chain _, .prop => .sprop
  | .prop, .ua | .ua, .prop => .bot
  | .uip, .uip => .uip
  | .uip, .chain _ | .chain _, .uip => .sprop
  | .uip, .ua | .ua, .uip => .bot
  | .ua, .ua | .ua, .chain _ | .chain _, .ua => .ua
  | .chain m, .chain n => .chain (max m n)

/-- Verified `SemilatticeInf` instance on `InfInvertedSemilattice`. -/
instance instSemilatticeInfInverted : SemilatticeInf InfInvertedSemilattice where
  le := InfInvertedSemilattice.le
  le_refl a := by cases a <;> simp [InfInvertedSemilattice.le]
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> simp_all [InfInvertedSemilattice.le]
    omega
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> simp_all [InfInvertedSemilattice.le]
    omega
  inf := InfInvertedSemilattice.inf
  inf_le_left a b := by
    cases a <;> cases b <;> simp [InfInvertedSemilattice.inf, InfInvertedSemilattice.le]
  inf_le_right a b := by
    cases a <;> cases b <;> simp [InfInvertedSemilattice.inf, InfInvertedSemilattice.le]
  le_inf a b c hab hac := by
    cases a <;> cases b <;> cases c <;>
      simp_all [InfInvertedSemilattice.inf, InfInvertedSemilattice.le]

/-- Sharpness theorem for `inverted_order_join_obstruction`: in the infinite non-complete
meet-semilattice `InfInvertedSemilattice`, `sprop < prop < uip`, `ua` and `prop` have join
`top`, `ua` and `uip` are incompatible, and `ua` and `sprop` have no least upper bound (even
though they remain compatible via `top` and every `chain n`). -/
theorem infinite_semilattice_join_not_downward_closed :
    InfInvertedSemilattice.sprop < InfInvertedSemilattice.prop ∧
    InfInvertedSemilattice.prop < InfInvertedSemilattice.uip ∧
    HasJoin InfInvertedSemilattice.ua InfInvertedSemilattice.prop ∧
    ¬ Compatible InfInvertedSemilattice.ua InfInvertedSemilattice.uip ∧
    ¬ HasJoin InfInvertedSemilattice.ua InfInvertedSemilattice.sprop ∧
    Compatible InfInvertedSemilattice.ua InfInvertedSemilattice.sprop := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨trivial, fun h ↦ h⟩
  · exact ⟨trivial, fun h ↦ h⟩
  · refine ⟨.top, ?_, ?_⟩
    · intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl <;> trivial
    · intro u hu
      have hua : InfInvertedSemilattice.ua ≤ u := hu (by simp)
      have hprop : InfInvertedSemilattice.prop ≤ u := hu (by simp)
      cases u <;> simp_all [LE.le, InfInvertedSemilattice.le]
  · rintro ⟨u, hua, huip⟩
    cases u <;> simp_all [LE.le, InfInvertedSemilattice.le]
  · rintro ⟨j, hj⟩
    have hua : InfInvertedSemilattice.ua ≤ j := hj.1 (by simp)
    have hsprop : InfInvertedSemilattice.sprop ≤ j := hj.1 (by simp)
    cases j with
    | chain n =>
        have hle : InfInvertedSemilattice.chain n ≤ InfInvertedSemilattice.chain (n + 1) :=
          hj.2 (fun z hz ↦ by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
            rcases hz with rfl | rfl <;> trivial)
        change n + 1 ≤ n at hle
        omega
    | top =>
        have hle : InfInvertedSemilattice.top ≤ InfInvertedSemilattice.chain 0 :=
          hj.2 (fun z hz ↦ by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
            rcases hz with rfl | rfl <;> trivial)
        exact hle
    | _ => simp_all [LE.le, InfInvertedSemilattice.le]
  · exact ⟨.top, trivial, trivial⟩

/-! ### Part B: Concrete compatibility meet-semilattice of Figure 1 (`main.tex:462-485, 755-798`) -/

/-- Atomic type-theoretic extensions appearing in Figure 1 (`main.tex:462-475`). -/
inductive ExtensionFeature : Type where
  | impProp
  | strictProp
  | uip
  | eqInSProp
  | funext
  | propext
  | univalence
  deriving DecidableEq

/-- The nine consistent theories in the compatibility graph of Figure 1 (`main.tex:462-475`). -/
inductive TheoryNode : Type where
  | base
  | prop
  | sprop
  | uip
  | eqSProp
  | funext
  | propext
  | ua
  | uaSProp
  deriving DecidableEq

/-- Exact set of enabled extension features associated to each theory node in Figure 1
(`main.tex:462-485, 757-758`). -/
def TheoryNode.features : TheoryNode → Finset ExtensionFeature
  | .base => ∅
  | .prop => {.impProp}
  | .sprop => {.impProp, .strictProp}
  | .uip => {.uip}
  | .eqSProp => {.impProp, .strictProp, .uip, .eqInSProp}
  | .funext => {.funext}
  | .propext => {.impProp, .propext}
  | .ua => {.funext, .univalence}
  | .uaSProp => {.impProp, .strictProp, .funext, .propext, .univalence}

/-- Meet (intersection of enabled extensions) on `TheoryNode` (`main.tex:782-785`). -/
def TheoryNode.inf : TheoryNode → TheoryNode → TheoryNode
  | .base, _ | _, .base => .base
  | .prop, .prop | .prop, .sprop | .prop, .eqSProp | .prop, .propext | .prop, .uaSProp => .prop
  | .sprop, .prop | .eqSProp, .prop | .propext, .prop | .uaSProp, .prop => .prop
  | .sprop, .sprop | .sprop, .eqSProp | .sprop, .uaSProp => .sprop
  | .eqSProp, .sprop | .uaSProp, .sprop => .sprop
  | .eqSProp, .uaSProp | .uaSProp, .eqSProp => .sprop
  | .sprop, .propext | .propext, .sprop => .prop
  | .eqSProp, .propext | .propext, .eqSProp => .prop
  | .propext, .propext | .propext, .uaSProp | .uaSProp, .propext => .propext
  | .uip, .uip | .uip, .eqSProp | .eqSProp, .uip => .uip
  | .eqSProp, .eqSProp => .eqSProp
  | .funext, .funext | .funext, .ua | .funext, .uaSProp => .funext
  | .ua, .funext | .uaSProp, .funext => .funext
  | .ua, .ua | .ua, .uaSProp | .uaSProp, .ua => .ua
  | .uaSProp, .uaSProp => .uaSProp
  | _, _ => .base

/-- `TheoryNode.features` is injective: distinct nodes enable distinct extension sets. -/
theorem theoryNode_features_injective : Function.Injective TheoryNode.features := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- The meet operation on `TheoryNode` corresponds exactly to set intersection of enabled
extensions (`main.tex:782-785`). -/
theorem theoryNode_features_inf (a b : TheoryNode) :
    (a.inf b).features = a.features ∩ b.features := by
  cases a <;> cases b <;> decide

/-- Verified `SemilatticeInf` instance on `TheoryNode`, ordered by subset inclusion of enabled
extension features (`main.tex:462-485, 757-758, 782-785`). -/
instance instSemilatticeInfTheoryNode : SemilatticeInf TheoryNode where
  le a b := a.features ⊆ b.features
  le_refl a := Finset.Subset.refl _
  le_trans _ _ _ := Finset.Subset.trans
  le_antisymm _ _ h₁ h₂ := theoryNode_features_injective (Finset.Subset.antisymm h₁ h₂)
  inf := TheoryNode.inf
  inf_le_left a b := by
    rw [theoryNode_features_inf]
    exact Finset.inter_subset_left
  inf_le_right a b := by
    rw [theoryNode_features_inf]
    exact Finset.inter_subset_right
  le_inf a b c hab hac := by
    rw [theoryNode_features_inf]
    exact Finset.subset_inter hab hac

/-- Order characterization on `TheoryNode` in terms of enabled extension sets. -/
theorem theoryNode_le_iff (a b : TheoryNode) : a ≤ b ↔ a.features ⊆ b.features := by
  rfl

/-- Bottom theory `base` (empty set of extensions, `main.tex:759-760`). -/
instance instOrderBotTheoryNode : OrderBot TheoryNode where
  bot := .base
  bot_le a := by
    rw [theoryNode_le_iff]
    exact Finset.empty_subset a.features

/-- Finiteness of `TheoryNode`. -/
instance instFintypeTheoryNode : Fintype TheoryNode where
  elems := {.base, .prop, .sprop, .uip, .eqSProp, .funext, .propext, .ua, .uaSProp}
  complete x := by cases x <;> simp

/-- Verification of every arrow in Figure 1 (`main.tex:464-470`). -/
theorem fig1_order_relations :
    TheoryNode.base ≤ .prop ∧ TheoryNode.base ≤ .uip ∧ TheoryNode.base ≤ .funext ∧
    TheoryNode.prop ≤ .sprop ∧ TheoryNode.prop ≤ .propext ∧
    TheoryNode.funext ≤ .ua ∧
    TheoryNode.uip ≤ .eqSProp ∧ TheoryNode.sprop ≤ .eqSProp ∧
    TheoryNode.sprop ≤ .uaSProp ∧ TheoryNode.propext ≤ .uaSProp ∧
    TheoryNode.ua ≤ .uaSProp := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [theoryNode_le_iff]; decide)

/-- `UIP` and `UA` have no common upper bound (and hence no join) in Figure 1
(`main.tex:482-485, 788-789`). -/
theorem fig1_uip_ua_incompatible :
    ¬ Compatible TheoryNode.uip TheoryNode.ua ∧ ¬ HasJoin TheoryNode.uip TheoryNode.ua := by
  have hnc : ¬ Compatible TheoryNode.uip TheoryNode.ua := by
    rintro ⟨u, h₁, h₂⟩
    rw [theoryNode_le_iff] at h₁ h₂
    cases u <;> (revert h₁ h₂; decide)
  exact ⟨hnc, fun hj ↦ hnc (compatible_of_hasJoin hj)⟩

/-- `· ≡ · : SProp` and `UA + SProp` have no encompassing theory in Figure 1
(`main.tex:466, 482-485`). -/
theorem fig1_eqSProp_uaSProp_incompatible :
    ¬ Compatible TheoryNode.eqSProp TheoryNode.uaSProp := by
  rintro ⟨u, h₁, h₂⟩
  rw [theoryNode_le_iff] at h₁ h₂
  cases u <;> (revert h₁ h₂; decide)

/-- Verified key joins and meets in Figure 1 (`main.tex:462-475, 782-789`). -/
theorem fig1_joins_and_meets :
    IsLUB ({TheoryNode.uip, .sprop} : Set TheoryNode) .eqSProp ∧
    IsLUB ({TheoryNode.ua, .sprop} : Set TheoryNode) .uaSProp ∧
    TheoryNode.eqSProp ⊓ TheoryNode.uaSProp = .sprop ∧
    TheoryNode.sprop ⊓ TheoryNode.propext = .prop := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, rfl, rfl⟩
  · intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> (rw [theoryNode_le_iff]; decide)
  · intro u hu
    have h₁ : TheoryNode.uip ≤ u := hu (by simp)
    have h₂ : TheoryNode.sprop ≤ u := hu (by simp)
    rw [theoryNode_le_iff] at h₁ h₂ ⊢
    cases u <;> (revert h₁ h₂; decide)
  · intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> (rw [theoryNode_le_iff]; decide)
  · intro u hu
    have h₁ : TheoryNode.ua ≤ u := hu (by simp)
    have h₂ : TheoryNode.sprop ≤ u := hu (by simp)
    rw [theoryNode_le_iff] at h₁ h₂ ⊢
    cases u <;> (revert h₁ h₂; decide)

/-! ### Part C: Section 4 DCOI extension properties (`main.tex:761-858`) -/

/-- Extension constants for the cross-theory Axiom K example (`main.tex:767, 806-808`):
a `K`-eliminator enabled at `TheoryNode.uip`, plus a sample proof witness `d₀` of type `P refl`
(modeled here as `Nat` for a concrete base-level type). -/
inductive KExtConst : Type where
  | axK
  | d0
  deriving DecidableEq

/-- Extension environment enabling `K` at `TheoryNode.uip` with its computational reduction
rule `K P refl d =^{ℓ} d` at all observer levels `ℓ ≤ uip` (`main.tex:767, 803-808`). -/
def kExtEnv : ExtEnv TheoryNode KExtConst where
  constLevel
    | .axK => .uip
    | .d0 => .base
  constType
    | .axK => .arrow .uip .nat .nat
    | .d0 => .nat
  constVal _ := True
  extEq _ ℓ a b :=
    ℓ ≤ .uip ∧ a = .app .uip (.const .axK) (.const .d0) ∧ b = .const .d0

/-- Cross-theory metatheory theorem (`main.tex:799-809`): even though `uip` and `ua` are
incompatible (`¬ Compatible TheoryNode.uip TheoryNode.ua`), the computational reduction of
`K` at `uip` is provable by `refl` at level `ua`:
`[] ⊢ refl :^{ua} (K d₀^{uip} ≡^{uip} d₀)`. -/
theorem cross_theory_k_refl_at_ua :
    HasType .unrestricted kExtEnv [] TheoryNode.ua .refl
      (.eqTy .uip (.app .uip (.const .axK) (.const .d0)) (.const .d0)) := by
  have hd : HasType .unrestricted kExtEnv [] TheoryNode.uip (.const KExtConst.d0) .nat :=
    .const KExtConst.d0 bot_le
  have hK : HasType .unrestricted kExtEnv [] TheoryNode.uip
      (.const KExtConst.axK) (.arrow .uip .nat .nat) :=
    .const KExtConst.axK le_rfl
  have hKd : HasType .unrestricted kExtEnv [] TheoryNode.uip
      (.app .uip (.const KExtConst.axK) (.const KExtConst.d0)) .nat :=
    hasType_app_arrow hK hd
  have hind : Indist kExtEnv [] TheoryNode.uip
      (.app .uip (.const .axK) (.const .d0)) (.const .d0) :=
    .ext_eq ⟨le_rfl, rfl, rfl⟩
  exact .refl hind hKd hd

/-- Global inconsistency propagation to the bottom theory (`main.tex:811-815`): in standard
DCOI (`AbsurdMode.unrestricted`), an inconsistency at any level `ℓ₀` propagates via `absurd`
to the bottom theory `⊥`. -/
theorem inconsistency_propagates_to_bot {L : Type u} {Const : Type*}
    [PartialOrder L] [OrderBot L] {E : ExtEnv L Const} {Γ : DcoiCtx L Const}
    (hinc : ∃ (ℓ₀ : L) (b : DcoiTerm L Const),
      HasType .unrestricted E Γ ℓ₀ b .bot) :
    ∃ b' : DcoiTerm L Const, HasType .unrestricted E Γ ⊥ b' .bot := by
  obtain ⟨_, b, hb⟩ := hinc
  exact ⟨.absurd b, .absurd_unrestricted_prop rfl hb (.bot Γ ⊥)⟩

/-- Global inconsistency propagation across the entire lattice (`main.tex:811-821`): in
standard DCOI (`AbsurdMode.unrestricted`), an inconsistency at any single level `ℓ₀` propagates
down to `⊥` via `absurd` and up to every level `ℓ : L` via `hasType_subsumption`, rendering
every theory in the lattice inconsistent and inhabiting every well-formed type `A`. -/
theorem inconsistency_propagates_globally {L : Type u} {Const : Type*}
    [PartialOrder L] [OrderBot L] {E : ExtEnv L Const} {Γ : DcoiCtx L Const}
    (hinc : ∃ (ℓ₀ : L) (b : DcoiTerm L Const),
      HasType .unrestricted E Γ ℓ₀ b .bot) :
    (∀ ℓ : L, ∃ b' : DcoiTerm L Const, HasType .unrestricted E Γ ℓ b' .bot) ∧
    (∀ (ℓ ℓ_A : L) (A : DcoiTerm L Const) (i : ℕ),
      HasType .unrestricted E Γ ℓ_A A (.sort i) →
      ∃ t : DcoiTerm L Const, HasType .unrestricted E Γ ℓ t A) := by
  obtain ⟨bBot, hbBot⟩ := inconsistency_propagates_to_bot hinc
  refine ⟨fun ℓ ↦ ⟨bBot, hasType_subsumption hbBot bot_le⟩, fun ℓ _ A _ hA ↦ ?_⟩
  exact ⟨.absurd bBot, .absurd_unrestricted rfl hbBot hA⟩

/-- Extension environment adding an inconsistent constant `boom : ⊥` (treated as a value) at
level `ℓ_bad`. -/
def boomEnv {L : Type u} (ℓ_bad : L) : ExtEnv L Unit where
  constLevel _ := ℓ_bad
  constType _ := .bot
  constVal _ := True
  extEq _ _ _ _ := False

/-- Mitigation 1 (`main.tex:825-826`): restricting `absurd` to `AbsurdMode.sameLevel` prevents
an inconsistency `boom :^{ℓ_bad} ⊥` at level `ℓ_bad` from propagating to any level `ℓ` with
`¬ (ℓ_bad ≤ ℓ)` (such as `⊥` or any incompatible branch), while `ℓ_bad` itself is inconsistent. -/
theorem sameLevel_absurd_contains_inconsistency {L : Type u} [PartialOrder L]
    (ℓ_bad ℓ : L) (hnle : ¬ (ℓ_bad ≤ ℓ)) :
    (∃ b : DcoiTerm L Unit, HasType .sameLevel (boomEnv ℓ_bad) [] ℓ_bad b .bot) ∧
    ¬ ∃ b : DcoiTerm L Unit, HasType .sameLevel (boomEnv ℓ_bad) [] ℓ b .bot := by
  refine ⟨⟨.const (), .const () le_rfl⟩, ?_⟩
  exact hasType_consistent_at_level (fun x : L ↦ x ≤ ℓ) (fun _ _ h₁ h₂ ↦ le_trans h₁ h₂)
    (Or.inr (Or.inl rfl))
    (fun _ hle _ ↦ False.elim (hnle hle))
    (fun _ _ _ _ h ↦ False.elim h) le_rfl

/-- Concrete witness for Mitigation 1 on Figure 1: even if `uip` is made inconsistent, `base`
and `ua` remain consistent under same-level `absurd`. -/
theorem sameLevel_fig1_ua_consistent :
    ¬ ∃ b : DcoiTerm TheoryNode Unit,
        HasType .sameLevel (boomEnv TheoryNode.uip) [] TheoryNode.ua b .bot := by
  have hnle : ¬ (TheoryNode.uip ≤ TheoryNode.ua) := by
    change ¬ (TheoryNode.uip.features ⊆ TheoryNode.ua.features)
    decide
  exact (sameLevel_absurd_contains_inconsistency TheoryNode.uip TheoryNode.ua hnle).2

/-- Extension environment adding a non-value (diverging) falsehood `loop : ⊥` (`constVal = False`)
at level `ℓ_bad` (`main.tex:827-832`). -/
def loopEnv {L : Type u} (ℓ_bad : L) : ExtEnv L Unit where
  constLevel _ := ℓ_bad
  constType _ := .bot
  constVal _ := False
  extEq _ _ _ _ := False

/-- Mitigation 2 (`main.tex:827-832`): imposing a value restriction (`AbsurdMode.valueRestricted`)
on `absurd` prevents a non-value/diverging term `loop :^{ℓ_bad} ⊥` from propagating to any level
`ℓ` with `¬ (ℓ_bad ≤ ℓ)`, keeping lower and incompatible theories consistent. -/
theorem valueRestricted_absurd_contains_divergence {L : Type u} [PartialOrder L]
    (ℓ_bad ℓ : L) (hnle : ¬ (ℓ_bad ≤ ℓ)) :
    (∃ b : DcoiTerm L Unit,
      HasType .valueRestricted (loopEnv ℓ_bad) [] ℓ_bad b .bot ∧
      ¬ b.IsValue (loopEnv ℓ_bad).constVal) ∧
    ¬ ∃ b : DcoiTerm L Unit, HasType .valueRestricted (loopEnv ℓ_bad) [] ℓ b .bot := by
  refine ⟨⟨.const (), .const () le_rfl, ?_⟩, ?_⟩
  · simp [loopEnv]
  · exact hasType_consistent_at_level (fun x : L ↦ x ≤ ℓ) (fun _ _ h₁ h₂ ↦ le_trans h₁ h₂)
      (Or.inr (Or.inr ⟨rfl, fun _ hv ↦ False.elim hv, fun _ _ _ _ h ↦ False.elim h⟩))
      (fun _ hle _ ↦ False.elim (hnle hle))
      (fun _ _ _ _ h ↦ False.elim h) le_rfl

/-- Definitional equality / strictness downward leakage theorem (`main.tex:834-846`):
whenever `E.extEq` is downward-closed (so `indist_downgrade` holds) and `Prop` is definitionally
proof-irrelevant at a higher level `ℓ₁`, subsumption + downgrading force `Prop` to be
definitionally proof-irrelevant at every lower level `ℓ₀ ≤ ℓ₁` (and propositionally
proof-irrelevant via `refl` at every level `ℓ`). -/
theorem strictness_leaks_downward {L : Type u} {Const : Type*} [PartialOrder L]
    {mode : AbsurdMode} {E : ExtEnv L Const}
    (hExtDown : ∀ Γ ℓ₀ ℓ₁ a b, ℓ₀ ≤ ℓ₁ → E.extEq Γ ℓ₁ a b → E.extEq Γ ℓ₀ a b)
    {ℓ₀ ℓ₁ : L} (hle : ℓ₀ ≤ ℓ₁)
    (hStrict : ∀ (Γ : DcoiCtx L Const) (P p q : DcoiTerm L Const),
      HasType mode E Γ ℓ₁ P .prop →
      HasType mode E Γ ℓ₁ p P →
      HasType mode E Γ ℓ₁ q P →
      Indist E Γ ℓ₁ p q)
    {Γ : DcoiCtx L Const} {P p q : DcoiTerm L Const}
    (hP : HasType mode E Γ ℓ₀ P .prop)
    (hp : HasType mode E Γ ℓ₀ p P)
    (hq : HasType mode E Γ ℓ₀ q P) :
    Indist E Γ ℓ₀ p q ∧
    ∀ ℓ : L, HasType mode E Γ ℓ .refl (.eqTy ℓ₀ p q) := by
  have hP₁ : HasType mode E Γ ℓ₁ P .prop := hasType_subsumption hP hle
  have hp₁ : HasType mode E Γ ℓ₁ p P := hasType_subsumption hp hle
  have hq₁ : HasType mode E Γ ℓ₁ q P := hasType_subsumption hq hle
  have hind₁ : Indist E Γ ℓ₁ p q := hStrict Γ P p q hP₁ hp₁ hq₁
  have hind₀ : Indist E Γ ℓ₀ p q := indist_downgrade hExtDown hind₁ hle
  exact ⟨hind₀, fun _ ↦ .refl hind₀ hp hq⟩

/-- Inverted-order environment over `TwoLevel` (`L < H`) placing strict definitional collapse
at the lower level `L` while leaving the higher level `H` non-strict (`main.tex:847-854`). -/
def strictLowEnv : ExtEnv TwoLevel PEmpty where
  constLevel c := c.elim
  constType c := c.elim
  constVal c := c.elim
  extEq _ ℓ _ _ := ℓ = .L

/-- Strictness containment under inverted order (`main.tex:847-854`): `strictLowEnv` is
downward-closed (satisfying `indist_downgrade`), collapses `0` and `1` at the lower strict
level `L`, and keeps them distinguishable at the higher non-strict level `H`. -/
theorem inverted_order_strictness_contained (Γ : DcoiCtx TwoLevel PEmpty) :
    (∀ Γ' ℓ₀ ℓ₁ a b, ℓ₀ ≤ ℓ₁ → strictLowEnv.extEq Γ' ℓ₁ a b → strictLowEnv.extEq Γ' ℓ₀ a b) ∧
    Indist strictLowEnv Γ TwoLevel.L .zero (.succ .zero) ∧
    ¬ Indist strictLowEnv Γ TwoLevel.H .zero (.succ .zero) := by
  have hdown : ∀ Γ' ℓ₀ ℓ₁ a b, ℓ₀ ≤ ℓ₁ →
      strictLowEnv.extEq Γ' ℓ₁ a b → strictLowEnv.extEq Γ' ℓ₀ a b := by
    intro _ ℓ₀ ℓ₁ _ _ hle hEq
    subst hEq
    cases ℓ₀
    · rfl
    · exact False.elim ((not_le_of_gt twoLevel_L_lt_H) hle)
  have hL : Indist strictLowEnv Γ TwoLevel.L .zero (.succ .zero) := .ext_eq rfl
  have hH : ¬ Indist strictLowEnv Γ TwoLevel.H .zero (.succ .zero) := by
    intro h
    have hzero : ∀ {Γ' : DcoiCtx TwoLevel PEmpty} {ℓ : TwoLevel}
        {a b : DcoiTerm TwoLevel PEmpty},
        Indist strictLowEnv Γ' ℓ a b → ℓ = TwoLevel.H → (a = .zero ↔ b = .zero) := by
      intro Γ' ℓ a b hind hℓ
      induction hind with
      | refl _ _ _ => exact Iff.rfl
      | symm _ ih => exact (ih hℓ).symm
      | trans _ _ ih₁ ih₂ => exact (ih₁ hℓ).trans (ih₂ hℓ)
      | ext_eq he =>
          subst hℓ
          exact False.elim (by cases he)
      | _ => simp
    have hEq := (hzero h rfl).mp rfl
    cases hEq
  exact ⟨hdown, hL, hH⟩

/-! ### Part D: Section 6.1 — Two-Level Type Theory (2LTT) comparison (`main.tex:1033-1061`) -/

/-- A concrete non-UIP inner groupoid for the 2LTT comparison (`main.tex:1033-1061`): pairs
`(b, X)` of a boolean tag and an object of `Core Type`, with inner paths `(b₁, X) ⟶ (b₂, Y)`
given by equivalences `X ⟶ Y` (ignoring the outer strict tag `b`). -/
structure TwoLTTInner : Type 1 where
  /-- Outer strict tag distinguishing strictly unequal but inner-equivalent objects. -/
  tag : Bool
  /-- Underlying type object in the univalent groupoid `Core Type`. -/
  carrier : Core Type

/-- `Groupoid` structure on `TwoLTTInner` inherited from `Core Type`. -/
instance instGroupoidTwoLTTInner : Groupoid TwoLTTInner where
  Hom x y := x.carrier ⟶ y.carrier
  id x := 𝟙 x.carrier
  comp f g := f ≫ g
  inv f := Groupoid.inv f
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h
  inv_comp f := Groupoid.inv_comp f
  comp_inv f := Groupoid.comp_inv f

/-- In a 2LTT conversion model (`↑ : C → Outer` injective on objects, where `C` is a groupoid
modeling the inner homotopical theory and `Eq` on `Outer` is the outer strict equality),
outer strict equality implies inner equality (`main.tex:1058`). -/
theorem twoLTT_strict_implies_inner {C : Type*} [Groupoid C] {Outer : Type*}
    (up : C → Outer) (hup : Function.Injective up) {x y : C}
    (hstrict : up x = up y) : Nonempty (x ⟶ y) := by
  have hxy : x = y := hup hstrict
  subst hxy
  exact ⟨𝟙 x⟩

/-- Converse failure in 2LTT (`main.tex:1059`): in the non-UIP inner groupoid `TwoLTTInner`,
`⟨true, ⟨Bool⟩⟩` and `⟨false, ⟨Bool⟩⟩` are inner-equivalent (`Nonempty (x ⟶ y)`) yet strictly
unequal (`x ≠ y`). -/
theorem twoLTT_inner_not_implies_strict :
    ¬ GroupoidUIP TwoLTTInner ∧
    Nonempty ((⟨true, ⟨Bool⟩⟩ : TwoLTTInner) ⟶ ⟨false, ⟨Bool⟩⟩) ∧
    (⟨true, ⟨Bool⟩⟩ : TwoLTTInner) ≠ ⟨false, ⟨Bool⟩⟩ := by
  refine ⟨?_, ⟨𝟙 (⟨Bool⟩ : Core Type)⟩, ?_⟩
  · intro hUIP
    rw [groupoidUIP_iff] at hUIP
    apply coreType_not_uip.1
    rw [groupoidUIP_iff]
    intro a b p q
    exact hUIP (a := TwoLTTInner.mk true a) (b := TwoLTTInner.mk true b) p q
  · intro hEq
    exact true_ne_false_of_strongElim (congrArg TwoLTTInner.tag hEq)

/-- Converting inner equalities of a univalent inner theory (`Core Type`) faithfully into an
outer strict equality satisfying UIP is impossible (`main.tex:1041-1043`): there is no
faithful functor from `Core Type` into any groupoid satisfying `GroupoidUIP`. -/
theorem twoLTT_no_faithful_uip_conversion (Outer : Type*) [Groupoid Outer]
    (hUIP : GroupoidUIP Outer) (F : Core Type ⥤ Outer) [F.Faithful] : False := by
  apply coreType_not_uip.1
  rw [groupoidUIP_iff]
  intro a b p q
  exact F.map_injective ((groupoidUIP_iff Outer).mp hUIP (F.map p) (F.map q))

end Papers.arxiv_2510_26839
