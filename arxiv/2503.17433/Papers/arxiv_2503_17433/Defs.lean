module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "Congruences
   on posets, relatively pseudocomplemented and Boolean posets", arXiv:2503.17433,
   https://arxiv.org/abs/2503.17433v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Heyting.Basic
public import Mathlib.Order.Lattice.Congruence
public import Mathlib.Order.Minimal
public import Mathlib.Order.OrderIsoNat
public import Mathlib.Order.PFilter
public import Mathlib.Order.RelIso.Set
public import Mathlib.Order.WellFounded

import Mathlib.Tactic.FinCases

/-!
# Foundations for Poset Congruences, Relatively Pseudocomplemented Posets, and Boolean Posets

This module provides the foundational definitions, order-theoretic typeclasses, congruence
structures, and concrete finite poset carriers for the formalization of Ivan Chajda and Helmut
Länger, *"Congruences on posets, relatively pseudocomplemented and Boolean posets"*
(`arXiv:2503.17433v1`).

## Main declarations

- **Extremal bound operators**: `maxLowerBounds` ($\mathrm{Max}\,L(a, b)$), `minUpperBounds`
  ($\mathrm{Min}\,U(a, b)$), `maxLowerBoundsTriple`, `minUpperBoundsSet`, and their membership,
  commutativity, idempotence, lattice specialization, and chain-condition nonemptiness lemmas.
- **Order isomorphisms, chain conditions, and operator compatibility**:
  `partialOrderOfOrderIsoBijection`, `orderIsoOfOrderIsoBijection`,
  `wellFoundedGT_iff_isEmpty_orderEmbedding`, `wellFoundedLT_iff_isEmpty_dual_orderEmbedding`,
  `finite_wellFoundedGT_and_wellFoundedLT`, `IsCompatibleOp`, `IsCompatibleUnary`,
  `IsCompatibleBinary`, `IsCompatibleBinOp`, `IsCompatibleTernaryOp`, `diagSetoid`, `univSetoid`.
- **Congruence structures and poset classes**: `PosetCon`, `PosetCon.eqClass`, `PosetCon.classes`,
  `PosetCon.ker`, `latticeConEquivPosetCon`, `IsRelPseudocomplementedPoset`,
  `RelPseudocomplementedCon`, `IsDistribPoset`, `IsComplementedPoset`, `IsBooleanPoset`,
  `BooleanPosetCon`.
- **Finite poset carriers**: `PosetSix`, `PosetEight`, `PosetTen`, and `PosetTwelve` with their
  partial-order, bounded-order, relative-pseudocomplementation, and Boolean-poset instances.

## Source correspondence

- Section 2 (Preliminaries): `maxLowerBounds`, `minUpperBounds`,
  `partialOrderOfOrderIsoBijection`, `orderIsoOfOrderIsoBijection`,
  `wellFoundedGT_iff_isEmpty_orderEmbedding`, `wellFoundedLT_iff_isEmpty_dual_orderEmbedding`,
  `finite_wellFoundedGT_and_wellFoundedLT`, `IsCompatibleOp`, `IsCompatibleUnary`,
  `IsCompatibleBinary`, `IsCompatibleBinOp`, `IsCompatibleTernaryOp`, `diagSetoid`, `univSetoid`.
- Section 3, Definition 3.1: `PosetCon`, `PosetCon.eqClass`, `PosetCon.classes`, `PosetCon.ker`,
  `latticeConEquivPosetCon`.
- Section 3, Example 3.4 (Figure 1) & Section 4, Example 4.1: `PosetSix`.
- Section 4, Definition of relatively pseudocomplemented posets & Definition 4.3:
  `IsRelPseudocomplementedPoset`, `RelPseudocomplementedCon`.
- Section 4, Example 4.7 (Figure 3): `PosetEight`.
- Section 5, Definitions of distributive, complemented, and Boolean posets & Definition 5.1:
  `IsDistribPoset`, `IsComplementedPoset`, `IsBooleanPoset`, `BooleanPosetCon`.
- Section 5, Example 5.2 (Figure 4) & Example 5.3 (Figure 6): `PosetTen`, `PosetTwelve`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_17433

/-! ### Extremal lower and upper bound operators -/

section ExtremalBounds

variable {P : Type*} [PartialOrder P]

/-- Maximal elements of the common lower cone `lowerBounds {a, b}`. -/
def maxLowerBounds (a b : P) : Set P :=
  {m | Maximal (· ∈ lowerBounds {a, b}) m}

/-- Definitional unfolding of `maxLowerBounds`. -/
theorem maxLowerBounds_def (a b : P) :
    maxLowerBounds a b = {m | Maximal (· ∈ lowerBounds {a, b}) m} :=
  rfl

/-- Membership characterization for `maxLowerBounds`. -/
@[simp, grind =]
theorem mem_maxLowerBounds_iff {a b m : P} :
    m ∈ maxLowerBounds a b ↔ m ≤ a ∧ m ≤ b ∧ ∀ z, z ≤ a → z ≤ b → m ≤ z → z = m := by
  simp only [maxLowerBounds_def, Set.mem_ofPred_eq, maximal_iff, mem_lowerBounds,
    Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  grind

/-- Every element of `maxLowerBounds a b` is a common lower bound of `a` and `b`. -/
theorem maxLowerBounds_subset_lowerBounds (a b : P) :
    maxLowerBounds a b ⊆ lowerBounds {a, b} :=
  fun _ hm ↦ hm.prop

/-- Symmetry of `maxLowerBounds` in its two arguments. -/
theorem maxLowerBounds_comm (a b : P) :
    maxLowerBounds a b = maxLowerBounds b a := by
  ext m
  simp only [mem_maxLowerBounds_iff]
  grind

/-- Diagonal evaluation `maxLowerBounds a a = {a}`. -/
@[simp]
theorem maxLowerBounds_self (a : P) :
    maxLowerBounds a a = {a} := by
  ext m
  simp only [mem_maxLowerBounds_iff, Set.mem_singleton_iff]
  constructor
  · exact fun ⟨hma, _, hmax⟩ ↦ (hmax a le_rfl le_rfl hma).symm
  · rintro rfl
    exact ⟨le_rfl, le_rfl, fun _ hza _ haz ↦ le_antisymm hza haz⟩

/-- When `a ≤ b`, `maxLowerBounds a b = {a}`. -/
@[simp]
theorem maxLowerBounds_eq_singleton_of_le {a b : P} (hab : a ≤ b) :
    maxLowerBounds a b = {a} := by
  ext m
  simp only [mem_maxLowerBounds_iff, Set.mem_singleton_iff]
  constructor
  · exact fun ⟨hma, _, hmax⟩ ↦ (hmax a le_rfl hab hma).symm
  · rintro rfl
    exact ⟨le_rfl, hab, fun _ hza _ hma ↦ le_antisymm hza hma⟩

/-- When `b ≤ a`, `maxLowerBounds a b = {b}`. -/
@[simp]
theorem maxLowerBounds_eq_singleton_of_ge {a b : P} (hba : b ≤ a) :
    maxLowerBounds a b = {b} := by
  rw [maxLowerBounds_comm, maxLowerBounds_eq_singleton_of_le hba]

/-- When `{a, b}` has a greatest lower bound `m`, `maxLowerBounds a b = {m}`. -/
theorem maxLowerBounds_eq_singleton_of_isGLB {a b m : P} (h : IsGLB {a, b} m) :
    maxLowerBounds a b = {m} := by
  ext x
  simp only [maxLowerBounds_def, Set.mem_ofPred_eq, Set.mem_singleton_iff, h.maximal_iff]

/-- Minimal elements of the common upper cone `upperBounds {a, b}`. -/
def minUpperBounds (a b : P) : Set P :=
  {m | Minimal (· ∈ upperBounds {a, b}) m}

/-- Definitional unfolding of `minUpperBounds`. -/
theorem minUpperBounds_def (a b : P) :
    minUpperBounds a b = {m | Minimal (· ∈ upperBounds {a, b}) m} :=
  rfl

/-- Membership characterization for `minUpperBounds`. -/
@[simp, grind =]
theorem mem_minUpperBounds_iff {a b m : P} :
    m ∈ minUpperBounds a b ↔ a ≤ m ∧ b ≤ m ∧ ∀ z, a ≤ z → b ≤ z → z ≤ m → z = m := by
  simp only [minUpperBounds_def, Set.mem_ofPred_eq, minimal_iff, mem_upperBounds,
    Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  grind

/-- Every element of `minUpperBounds a b` is a common upper bound of `a` and `b`. -/
theorem minUpperBounds_subset_upperBounds (a b : P) :
    minUpperBounds a b ⊆ upperBounds {a, b} :=
  fun _ hm ↦ hm.prop

/-- Symmetry of `minUpperBounds` in its two arguments. -/
theorem minUpperBounds_comm (a b : P) :
    minUpperBounds a b = minUpperBounds b a := by
  ext m
  simp only [mem_minUpperBounds_iff]
  grind

/-- Diagonal evaluation `minUpperBounds a a = {a}`. -/
@[simp]
theorem minUpperBounds_self (a : P) :
    minUpperBounds a a = {a} := by
  ext m
  simp only [mem_minUpperBounds_iff, Set.mem_singleton_iff]
  constructor
  · exact fun ⟨ham, _, hmin⟩ ↦ (hmin a le_rfl le_rfl ham).symm
  · rintro rfl
    exact ⟨le_rfl, le_rfl, fun _ haz _ hza ↦ le_antisymm hza haz⟩

/-- When `a ≤ b`, `minUpperBounds a b = {b}`. -/
@[simp]
theorem minUpperBounds_eq_singleton_of_le {a b : P} (hab : a ≤ b) :
    minUpperBounds a b = {b} := by
  ext m
  simp only [mem_minUpperBounds_iff, Set.mem_singleton_iff]
  constructor
  · exact fun ⟨_, hbm, hmin⟩ ↦ (hmin b hab le_rfl hbm).symm
  · rintro rfl
    exact ⟨hab, le_rfl, fun _ _ hzb hmb ↦ le_antisymm hmb hzb⟩

/-- When `b ≤ a`, `minUpperBounds a b = {a}`. -/
@[simp]
theorem minUpperBounds_eq_singleton_of_ge {a b : P} (hba : b ≤ a) :
    minUpperBounds a b = {a} := by
  rw [minUpperBounds_comm, minUpperBounds_eq_singleton_of_le hba]

/-- When `{a, b}` has a least upper bound `m`, `minUpperBounds a b = {m}`. -/
theorem minUpperBounds_eq_singleton_of_isLUB {a b m : P} (h : IsLUB {a, b} m) :
    minUpperBounds a b = {m} := by
  ext x
  simp only [minUpperBounds_def, Set.mem_ofPred_eq, Set.mem_singleton_iff, h.minimal_iff]

/-- Under the ascending chain condition, every nonempty lower cone `lowerBounds {a, b}` has a
maximal element. -/
theorem maxLowerBounds_nonempty_of_wellFoundedGT [WellFoundedGT P] {a b : P}
    (hne : (lowerBounds {a, b}).Nonempty) : (maxLowerBounds a b).Nonempty :=
  exists_maximal_of_wellFoundedGT (· ∈ lowerBounds {a, b}) hne

/-- Under the descending chain condition, every nonempty upper cone `upperBounds {a, b}` has a
minimal element. -/
theorem minUpperBounds_nonempty_of_wellFoundedLT [WellFoundedLT P] {a b : P}
    (hne : (upperBounds {a, b}).Nonempty) : (minUpperBounds a b).Nonempty :=
  exists_minimal_of_wellFoundedLT (· ∈ upperBounds {a, b}) hne

/-- Maximal elements of the triple lower cone `lowerBounds {a, b, c}`. -/
def maxLowerBoundsTriple (a b c : P) : Set P :=
  {m | Maximal (· ∈ lowerBounds {a, b, c}) m}

/-- Definitional unfolding of `maxLowerBoundsTriple`. -/
theorem maxLowerBoundsTriple_def (a b c : P) :
    maxLowerBoundsTriple a b c = {m | Maximal (· ∈ lowerBounds {a, b, c}) m} :=
  rfl

/-- Membership characterization for `maxLowerBoundsTriple`. -/
@[simp, grind =]
theorem mem_maxLowerBoundsTriple_iff {a b c m : P} :
    m ∈ maxLowerBoundsTriple a b c ↔
      m ≤ a ∧ m ≤ b ∧ m ≤ c ∧ ∀ z, z ≤ a → z ≤ b → z ≤ c → m ≤ z → z = m := by
  simp only [maxLowerBoundsTriple_def, Set.mem_ofPred_eq, maximal_iff, mem_lowerBounds,
    Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  grind

/-- Minimal elements of the upper cone `upperBounds A` of an arbitrary subset `A`. -/
def minUpperBoundsSet (A : Set P) : Set P :=
  {m | Minimal (· ∈ upperBounds A) m}

/-- Definitional unfolding of `minUpperBoundsSet`. -/
theorem minUpperBoundsSet_def (A : Set P) :
    minUpperBoundsSet A = {m | Minimal (· ∈ upperBounds A) m} :=
  rfl

/-- Membership characterization for `minUpperBoundsSet`. -/
@[simp, grind =]
theorem mem_minUpperBoundsSet_iff {A : Set P} {m : P} :
    m ∈ minUpperBoundsSet A ↔ m ∈ upperBounds A ∧ ∀ z ∈ upperBounds A, z ≤ m → z = m := by
  simp only [minUpperBoundsSet_def, Set.mem_ofPred_eq, minimal_iff]
  exact ⟨fun ⟨hm, h⟩ ↦ ⟨hm, fun z hz hzm ↦ (h hz hzm).symm⟩,
    fun ⟨hm, h⟩ ↦ ⟨hm, fun z hz hzm ↦ (h z hz hzm).symm⟩⟩

end ExtremalBounds

section LatticeExtremals

variable {L : Type*} [Lattice L]

/-- In a lattice, `maxLowerBounds a b` reduces to `{a ⊓ b}`. -/
@[simp]
theorem maxLowerBounds_lattice (a b : L) :
    maxLowerBounds a b = {a ⊓ b} :=
  maxLowerBounds_eq_singleton_of_isGLB isGLB_pair

/-- In a lattice, `minUpperBounds a b` reduces to `{a ⊔ b}`. -/
@[simp]
theorem minUpperBounds_lattice (a b : L) :
    minUpperBounds a b = {a ⊔ b} :=
  minUpperBounds_eq_singleton_of_isLUB isLUB_pair

end LatticeExtremals

/-! ### Order isomorphisms from bijections and chain conditions -/

section OrderIsoAndChains

/-- A bijection `f : P₁ ≃ P` onto a partial order `P` satisfying `x ≤ y ↔ f x ≤ f y` induces a
`PartialOrder` structure on `P₁` extending its existing relation `≤`. -/
@[instance_reducible]
def partialOrderOfOrderIsoBijection {P₁ P : Type*} [LE P₁] [PartialOrder P]
    (f : P₁ ≃ P) (hf : ∀ x y : P₁, x ≤ y ↔ f x ≤ f y) : PartialOrder P₁ where
  le := (· ≤ ·)
  le_refl x := (hf x x).mpr le_rfl
  le_trans x y z hxy hyz := (hf x z).mpr (((hf x y).mp hxy).trans ((hf y z).mp hyz))
  le_antisymm x y hxy hyx := f.injective (le_antisymm ((hf x y).mp hxy) ((hf y x).mp hyx))

/-- A bijection `f : P₁ ≃ P` onto a partial order `P` satisfying `x ≤ y ↔ f x ≤ f y` is an order
isomorphism `P₁ ≃o P`. -/
def orderIsoOfOrderIsoBijection {P₁ P : Type*} [LE P₁] [PartialOrder P]
    (f : P₁ ≃ P) (hf : ∀ x y : P₁, x ≤ y ↔ f x ≤ f y) : P₁ ≃o P where
  toEquiv := f
  map_rel_iff' := by
    intro a b
    exact (hf a b).symm

/-- The ascending chain condition (`WellFoundedGT P`) is equivalent to having no order embedding
`ℕ ↪o P` (no infinite strictly ascending chain). -/
theorem wellFoundedGT_iff_isEmpty_orderEmbedding {P : Type*} [PartialOrder P] :
    WellFoundedGT P ↔ IsEmpty (ℕ ↪o P) := by
  rw [WellFoundedGT, RelEmbedding.wellFounded_iff_isEmpty]
  exact ⟨fun ⟨h⟩ ↦ ⟨fun f ↦ h f.ltEmbedding.swap⟩,
    fun ⟨h⟩ ↦ ⟨fun f ↦ h (OrderEmbedding.ofStrictMono f fun _ _ hab ↦ f.map_rel_iff.mpr hab)⟩⟩

/-- The descending chain condition (`WellFoundedLT P`) is equivalent to having no order embedding
`ℕᵒᵈ ↪o P` (no infinite strictly descending chain). -/
theorem wellFoundedLT_iff_isEmpty_dual_orderEmbedding {P : Type*} [PartialOrder P] :
    WellFoundedLT P ↔ IsEmpty (ℕᵒᵈ ↪o P) := by
  rw [WellFoundedLT, RelEmbedding.wellFounded_iff_isEmpty]
  constructor
  · rintro ⟨h⟩
    refine ⟨fun f ↦ h ⟨⟨fun n : ℕ ↦ f (OrderDual.toDual n), fun m n hmn ↦ ?_⟩, ?_⟩⟩
    · exact OrderDual.toDual.injective (f.injective hmn)
    · intro a b
      exact f.lt_iff_lt (a := OrderDual.toDual a) (b := OrderDual.toDual b)
  · rintro ⟨h⟩
    refine ⟨fun f ↦ h (OrderEmbedding.ofStrictMono (fun x : ℕᵒᵈ ↦ f (OrderDual.ofDual x)) ?_)⟩
    intro a b hab
    exact f.map_rel_iff.mpr hab

/-- Every finite partial order satisfies both the ascending and descending chain conditions. -/
theorem finite_wellFoundedGT_and_wellFoundedLT {P : Type*} [PartialOrder P] [Finite P] :
    WellFoundedGT P ∧ WellFoundedLT P :=
  ⟨inferInstance, inferInstance⟩

end OrderIsoAndChains

/-! ### Operator compatibility and extremal equivalence relations -/

section Compatibility

variable {P : Type*}

/-- Compatibility of a binary relation `R` with an `n`-ary set-valued operator
`Q : (Fin n → P) → Set P`. -/
def IsCompatibleOp (R : P → P → Prop) {n : ℕ} (Q : (Fin n → P) → Set P) : Prop :=
  ∀ a b : Fin n → P, (∀ i, R (a i) (b i)) → ∃ u ∈ Q a, ∃ v ∈ Q b, R u v

/-- Definitional unfolding of `IsCompatibleOp`. -/
theorem isCompatibleOp_def (R : P → P → Prop) {n : ℕ} (Q : (Fin n → P) → Set P) :
    IsCompatibleOp R Q =
      (∀ a b : Fin n → P, (∀ i, R (a i) (b i)) → ∃ u ∈ Q a, ∃ v ∈ Q b, R u v) :=
  rfl

/-- Compatibility of a binary relation `R` with a unary operation `f : P → P`. -/
def IsCompatibleUnary (R : P → P → Prop) (f : P → P) : Prop :=
  ∀ a b : P, R a b → R (f a) (f b)

/-- Definitional unfolding of `IsCompatibleUnary`. -/
theorem isCompatibleUnary_def (R : P → P → Prop) (f : P → P) :
    IsCompatibleUnary R f = ∀ a b : P, R a b → R (f a) (f b) :=
  rfl

/-- Unary operation compatibility agrees with `IsCompatibleOp` on singleton-valued unary
operators. -/
theorem isCompatibleUnary_iff_isCompatibleOp (R : P → P → Prop) (f : P → P) :
    IsCompatibleUnary R f ↔ IsCompatibleOp R (fun v : Fin 1 → P ↦ {f (v 0)}) := by
  constructor
  · intro hf a b hab
    exact ⟨f (a 0), rfl, f (b 0), rfl, hf (a 0) (b 0) (hab 0)⟩
  · intro hop a b hab
    obtain ⟨u, rfl, v, rfl, huv⟩ := hop (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ hab)
    exact huv

/-- Compatibility of a binary relation `R` with a binary operation `f : P → P → P`. -/
def IsCompatibleBinary (R : P → P → Prop) (f : P → P → P) : Prop :=
  ∀ a₁ b₁ a₂ b₂ : P, R a₁ b₁ → R a₂ b₂ → R (f a₁ a₂) (f b₁ b₂)

/-- Definitional unfolding of `IsCompatibleBinary`. -/
theorem isCompatibleBinary_def (R : P → P → Prop) (f : P → P → P) :
    IsCompatibleBinary R f = ∀ a₁ b₁ a₂ b₂ : P, R a₁ b₁ → R a₂ b₂ → R (f a₁ a₂) (f b₁ b₂) :=
  rfl

/-- Compatibility of a binary relation `R` with a binary set-valued operator
`Q : P → P → Set P`. -/
def IsCompatibleBinOp (R : P → P → Prop) (Q : P → P → Set P) : Prop :=
  ∀ a₁ b₁ a₂ b₂ : P, R a₁ b₁ → R a₂ b₂ → ∃ u ∈ Q a₁ a₂, ∃ v ∈ Q b₁ b₂, R u v

/-- Definitional unfolding of `IsCompatibleBinOp`. -/
theorem isCompatibleBinOp_def (R : P → P → Prop) (Q : P → P → Set P) :
    IsCompatibleBinOp R Q =
      (∀ a₁ b₁ a₂ b₂ : P, R a₁ b₁ → R a₂ b₂ → ∃ u ∈ Q a₁ a₂, ∃ v ∈ Q b₁ b₂, R u v) :=
  rfl

/-- Binary set-valued operator compatibility agrees with `IsCompatibleOp` for `n = 2`. -/
theorem isCompatibleBinOp_iff_isCompatibleOp (R : P → P → Prop) (Q : P → P → Set P) :
    IsCompatibleBinOp R Q ↔ IsCompatibleOp R (fun v : Fin 2 → P ↦ Q (v 0) (v 1)) := by
  constructor
  · intro hQ a b hab
    exact hQ (a 0) (b 0) (a 1) (b 1) (hab 0) (hab 1)
  · intro hop a₁ b₁ a₂ b₂ h₁ h₂
    refine hop ![a₁, a₂] ![b₁, b₂] ?_
    intro i
    fin_cases i <;> assumption

/-- Compatibility of a binary relation `R` with a ternary set-valued operator
`T : P → P → P → Set P`. -/
def IsCompatibleTernaryOp (R : P → P → Prop) (T : P → P → P → Set P) : Prop :=
  ∀ a₁ b₁ a₂ b₂ a₃ b₃ : P,
    R a₁ b₁ → R a₂ b₂ → R a₃ b₃ → ∃ u ∈ T a₁ a₂ a₃, ∃ v ∈ T b₁ b₂ b₃, R u v

/-- Definitional unfolding of `IsCompatibleTernaryOp`. -/
theorem isCompatibleTernaryOp_def (R : P → P → Prop) (T : P → P → P → Set P) :
    IsCompatibleTernaryOp R T =
      (∀ a₁ b₁ a₂ b₂ a₃ b₃ : P,
        R a₁ b₁ → R a₂ b₂ → R a₃ b₃ → ∃ u ∈ T a₁ a₂ a₃, ∃ v ∈ T b₁ b₂ b₃, R u v) :=
  rfl

/-- The diagonal equivalence relation `Δ` on a type `M`. -/
def diagSetoid (M : Type*) : Setoid M :=
  ⊥

/-- Definitional unfolding of `diagSetoid`. -/
theorem diagSetoid_def (M : Type*) : diagSetoid M = (⊥ : Setoid M) :=
  rfl

/-- Evaluation of `diagSetoid`. -/
@[simp, grind =]
theorem diagSetoid_apply {M : Type*} (x y : M) : diagSetoid M x y ↔ x = y :=
  Iff.rfl

/-- The universal equivalence relation `∇` on a type `M`. -/
def univSetoid (M : Type*) : Setoid M :=
  ⊤

/-- Definitional unfolding of `univSetoid`. -/
theorem univSetoid_def (M : Type*) : univSetoid M = (⊤ : Setoid M) :=
  rfl

/-- Evaluation of `univSetoid`. -/
@[simp, grind =]
theorem univSetoid_apply {M : Type*} (x y : M) : univSetoid M x y ↔ True :=
  Iff.rfl

end Compatibility

/-! ### Poset congruences, relatively pseudocomplemented posets, and Boolean posets -/

/-- A congruence on a partial order `(P, ≤)` is an equivalence relation compatible with the binary
operators `maxLowerBounds` ($\mathrm{Max}\,L$) and `minUpperBounds` ($\mathrm{Min}\,U$). -/
@[ext]
structure PosetCon (P : Type*) [PartialOrder P] extends Setoid P where
  /-- Compatibility with `maxLowerBounds`. -/
  maxL : ∀ {a₁ b₁ a₂ b₂ : P}, r a₁ b₁ → r a₂ b₂ →
    ∃ u ∈ maxLowerBounds a₁ a₂, ∃ v ∈ maxLowerBounds b₁ b₂, r u v
  /-- Compatibility with `minUpperBounds`. -/
  minU : ∀ {a₁ b₁ a₂ b₂ : P}, r a₁ b₁ → r a₂ b₂ →
    ∃ u ∈ minUpperBounds a₁ a₂, ∃ v ∈ minUpperBounds b₁ b₂, r u v

namespace PosetCon

section Basic

variable {P : Type*} [PartialOrder P] (Θ Φ : PosetCon P)

/-- Coercion from `PosetCon P` to its underlying binary relation. -/
instance : CoeFun (PosetCon P) (fun _ ↦ P → P → Prop) where
  coe c := c.r

/-- Reflexivity of a poset congruence. -/
@[refl]
theorem refl (x : P) : Θ x x :=
  Θ.iseqv.refl x

/-- Symmetry of a poset congruence. -/
@[symm]
theorem symm {x y : P} (h : Θ x y) : Θ y x :=
  Θ.iseqv.symm h

/-- Transitivity of a poset congruence. -/
@[trans]
theorem trans {x y z : P} (h₁ : Θ x y) (h₂ : Θ y z) : Θ x z :=
  Θ.iseqv.trans h₁ h₂

/-- The congruence class `[a]Θ := {x : P | Θ a x}`. -/
def eqClass (a : P) : Set P :=
  {x : P | Θ a x}

/-- Definitional unfolding of `PosetCon.eqClass`. -/
theorem eqClass_def (a : P) : Θ.eqClass a = {x : P | Θ a x} :=
  rfl

/-- Membership characterization for `PosetCon.eqClass`. -/
@[simp, grind =]
theorem mem_eqClass_iff {a x : P} : x ∈ Θ.eqClass a ↔ Θ a x :=
  Iff.rfl

/-- Every element belongs to its own congruence class. -/
theorem mem_eqClass_self (a : P) : a ∈ Θ.eqClass a :=
  Θ.refl a

/-- Two elements have the same congruence class if and only if they are congruent. -/
theorem eqClass_eq_iff {a b : P} : Θ.eqClass a = Θ.eqClass b ↔ Θ a b := by
  constructor
  · intro h
    have hb : b ∈ Θ.eqClass a := h ▸ Θ.mem_eqClass_self b
    exact hb
  · intro hab
    ext x
    exact ⟨fun hax ↦ Θ.trans (Θ.symm hab) hax, fun hbx ↦ Θ.trans hab hbx⟩

/-- The set `P / Θ` of all congruence classes of `Θ`. -/
def classes : Set (Set P) :=
  {C : Set P | ∃ a : P, C = Θ.eqClass a}

/-- Definitional unfolding of `PosetCon.classes`. -/
theorem classes_def : Θ.classes = {C : Set P | ∃ a : P, C = Θ.eqClass a} :=
  rfl

/-- Membership characterization for `PosetCon.classes`. -/
@[simp, grind =]
theorem mem_classes_iff {C : Set P} : C ∈ Θ.classes ↔ ∃ a : P, C = Θ.eqClass a :=
  Iff.rfl

/-- Every congruence class belongs to `Θ.classes`. -/
theorem eqClass_mem_classes (a : P) : Θ.eqClass a ∈ Θ.classes :=
  ⟨a, rfl⟩

/-- Inclusion partial order on `PosetCon P`. -/
instance : PartialOrder (PosetCon P) where
  le c₁ c₂ := ∀ ⦃x y : P⦄, c₁ x y → c₂ x y
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁₂ h₂₃ _ _ h := h₂₃ (h₁₂ h)
  le_antisymm c₁ c₂ h₁₂ h₂₁ :=
    PosetCon.ext (funext fun _ ↦ funext fun _ ↦ propext ⟨fun h ↦ h₁₂ h, fun h ↦ h₂₁ h⟩)

/-- Definitional unfolding of `≤` on `PosetCon P`. -/
theorem le_def : Θ ≤ Φ ↔ ∀ ⦃x y : P⦄, Θ x y → Φ x y :=
  Iff.rfl

/-- The kernel `[1]Θ` of a congruence `Θ` on a poset with greatest element `1`. -/
def ker [OrderTop P] : Set P :=
  Θ.eqClass ⊤

/-- Definitional unfolding of `PosetCon.ker`. -/
theorem ker_def [OrderTop P] : Θ.ker = Θ.eqClass ⊤ :=
  rfl

/-- Membership characterization for `PosetCon.ker`. -/
@[simp, grind =]
theorem mem_ker_iff [OrderTop P] {x : P} : x ∈ Θ.ker ↔ Θ ⊤ x :=
  Iff.rfl

/-- The top element always belongs to `Θ.ker`. -/
theorem top_mem_ker [OrderTop P] : (⊤ : P) ∈ Θ.ker :=
  Θ.refl ⊤

/-- The diagonal congruence `Δ` when `maxLowerBounds` and `minUpperBounds` are everywhere
nonempty. -/
def diag (hL : ∀ x y : P, (maxLowerBounds x y).Nonempty)
    (hU : ∀ x y : P, (minUpperBounds x y).Nonempty) : PosetCon P where
  toSetoid := diagSetoid P
  maxL := by
    rintro a₁ b₁ a₂ b₂ rfl rfl
    obtain ⟨u, hu⟩ := hL a₁ a₂
    exact ⟨u, hu, u, hu, rfl⟩
  minU := by
    rintro a₁ b₁ a₂ b₂ rfl rfl
    obtain ⟨u, hu⟩ := hU a₁ a₂
    exact ⟨u, hu, u, hu, rfl⟩

/-- The universal congruence `∇` when `maxLowerBounds` and `minUpperBounds` are everywhere
nonempty. -/
def univ (hL : ∀ x y : P, (maxLowerBounds x y).Nonempty)
    (hU : ∀ x y : P, (minUpperBounds x y).Nonempty) : PosetCon P where
  toSetoid := univSetoid P
  maxL {a₁ b₁ a₂ b₂} _ _ := by
    obtain ⟨u, hu⟩ := hL a₁ a₂
    obtain ⟨v, hv⟩ := hL b₁ b₂
    exact ⟨u, hu, v, hv, trivial⟩
  minU {a₁ b₁ a₂ b₂} _ _ := by
    obtain ⟨u, hu⟩ := hU a₁ a₂
    obtain ⟨v, hv⟩ := hU b₁ b₂
    exact ⟨u, hu, v, hv, trivial⟩

end Basic

end PosetCon

/-- On any lattice `L`, `LatticeCon L` is in bijection with `PosetCon L` via the identity on
underlying equivalence relations, preserving and reflecting inclusion. -/
def latticeConEquivPosetCon {L : Type*} [Lattice L] : LatticeCon L ≃ PosetCon L where
  toFun c :=
    { toSetoid := c.toSetoid
      maxL := fun h₁ h₂ ↦ ⟨_, by simp, _, by simp, c.inf h₁ h₂⟩
      minU := fun h₁ h₂ ↦ ⟨_, by simp, _, by simp, c.sup h₁ h₂⟩ }
  invFun c :=
    { toSetoid := c.toSetoid
      inf := fun h₁ h₂ ↦ by
        obtain ⟨u, hu, v, hv, huv⟩ := c.maxL h₁ h₂
        simp only [maxLowerBounds_lattice, Set.mem_singleton_iff] at hu hv
        rwa [← hu, ← hv]
      sup := fun h₁ h₂ ↦ by
        obtain ⟨u, hu, v, hv, huv⟩ := c.minU h₁ h₂
        simp only [minUpperBounds_lattice, Set.mem_singleton_iff] at hu hv
        rwa [← hu, ← hv] }
  left_inv c := by cases c; rfl
  right_inv c := by cases c; rfl

/-- Inclusion of lattice congruences matches inclusion of poset congruences under
`latticeConEquivPosetCon`. -/
theorem latticeConEquivPosetCon_le_iff {L : Type*} [Lattice L] (c₁ c₂ : LatticeCon L) :
    (∀ x y : L, c₁.r x y → c₂.r x y) ↔
      latticeConEquivPosetCon c₁ ≤ latticeConEquivPosetCon c₂ :=
  Iff.rfl

/-- A partial order `(P, ≤)` equipped with a binary operation `⇨` is *relatively
pseudocomplemented* if `z ≤ x ⇨ y ↔ L(x, z) ≤ y` for all `x, y, z : P`. -/
class IsRelPseudocomplementedPoset (P : Type*) [PartialOrder P] [HImp P] : Prop where
  /-- Residuation characterization of relative pseudocomplementation. -/
  le_himp_iff_lowerBounds : ∀ x y z : P, z ≤ x ⇨ y ↔ ∀ w ∈ lowerBounds {x, z}, w ≤ y

/-- Every generalized Heyting algebra (in particular every Heyting or Boolean algebra) is a
relatively pseudocomplemented poset. -/
theorem GeneralizedHeytingAlgebra.isRelPseudocomplementedPoset {L : Type*}
    [GeneralizedHeytingAlgebra L] : IsRelPseudocomplementedPoset L where
  le_himp_iff_lowerBounds x y z := by
    rw [le_himp_iff]
    simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    exact ⟨fun hzx w hw ↦ (le_inf hw.2 hw.1).trans hzx,
      fun h ↦ h (z ⊓ x) ⟨inf_le_right, inf_le_left⟩⟩

/-- A congruence on a relatively pseudocomplemented poset `(P, ≤, *)` is a poset congruence on
`(P, ≤)` compatible with relative pseudocomplementation `⇨`. -/
@[ext]
structure RelPseudocomplementedCon (P : Type*) [PartialOrder P] [HImp P]
    extends PosetCon P where
  /-- Compatibility with relative pseudocomplementation `⇨`. -/
  himp : ∀ {a₁ b₁ a₂ b₂ : P}, r a₁ b₁ → r a₂ b₂ → r (a₁ ⇨ a₂) (b₁ ⇨ b₂)

namespace RelPseudocomplementedCon

variable {P : Type*} [PartialOrder P] [HImp P]

/-- Coercion from `RelPseudocomplementedCon P` to its underlying binary relation. -/
instance : CoeFun (RelPseudocomplementedCon P) (fun _ ↦ P → P → Prop) where
  coe c := c.r

/-- Inclusion partial order on `RelPseudocomplementedCon P`. -/
instance : PartialOrder (RelPseudocomplementedCon P) where
  le c₁ c₂ := ∀ ⦃x y : P⦄, c₁ x y → c₂ x y
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁₂ h₂₃ _ _ h := h₂₃ (h₁₂ h)
  le_antisymm c₁ c₂ h₁₂ h₂₁ :=
    RelPseudocomplementedCon.ext
      (funext fun _ ↦ funext fun _ ↦ propext ⟨fun h ↦ h₁₂ h, fun h ↦ h₂₁ h⟩)

end RelPseudocomplementedCon

/-- A partial order `(P, ≤)` is *distributive* if `L(U(x, y), z) = LU(L(x, z), L(y, z))` for all
`x, y, z : P`. -/
class IsDistribPoset (P : Type*) [PartialOrder P] : Prop where
  /-- Cone distributivity identity `(D1)`. -/
  distrib_d1 : ∀ x y z : P,
    lowerBounds (insert z (upperBounds {x, y})) =
      lowerBounds (upperBounds (lowerBounds {x, z} ∪ lowerBounds {y, z}))

/-- A bounded partial order `(P, ≤, ', 0, 1)` equipped with a unary operation `ᶜ` is
*complemented* if `U(x, xᶜ) = {1}` and `L(x, xᶜ) = {0}` for all `x : P`. -/
class IsComplementedPoset (P : Type*) [PartialOrder P] [BoundedOrder P] [Compl P] : Prop where
  /-- Upper cone of `{x, xᶜ}` is `{⊤}`. -/
  upperBounds_compl : ∀ x : P, upperBounds {x, xᶜ} = {⊤}
  /-- Lower cone of `{x, xᶜ}` is `{⊥}`. -/
  lowerBounds_compl : ∀ x : P, lowerBounds {x, xᶜ} = {⊥}

/-- A *Boolean poset* is a distributive complemented bounded poset. -/
class IsBooleanPoset (P : Type*) [PartialOrder P] [BoundedOrder P] [Compl P] : Prop
    extends IsDistribPoset P, IsComplementedPoset P

/-- Every Boolean algebra is a Boolean poset. -/
theorem BooleanAlgebra.isBooleanPoset {B : Type*} [BooleanAlgebra B] : IsBooleanPoset B where
  distrib_d1 x y z := by
    ext t
    simp only [mem_lowerBounds, Set.mem_insert_iff, mem_upperBounds, Set.mem_union,
      Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
    constructor
    · rintro ⟨htz, ht⟩ u hu
      have hxz : x ⊓ z ≤ u := hu (x ⊓ z) (Or.inl ⟨inf_le_left, inf_le_right⟩)
      have hyz : y ⊓ z ≤ u := hu (y ⊓ z) (Or.inr ⟨inf_le_left, inf_le_right⟩)
      have hsup : (x ⊔ y) ⊓ z ≤ u := by
        rw [inf_sup_right]
        exact sup_le hxz hyz
      exact (le_inf (ht (x ⊔ y) ⟨le_sup_left, le_sup_right⟩) htz).trans hsup
    · intro ht
      have h1 : t ≤ (x ⊓ z) ⊔ (y ⊓ z) := by
        apply ht ((x ⊓ z) ⊔ (y ⊓ z))
        rintro w (⟨hwx, hwz⟩ | ⟨hwy, hwz⟩)
        · exact (le_inf hwx hwz).trans le_sup_left
        · exact (le_inf hwy hwz).trans le_sup_right
      rw [← inf_sup_right] at h1
      exact ⟨h1.trans inf_le_right,
        fun u ⟨hxu, hyu⟩ ↦ (h1.trans inf_le_left).trans (sup_le hxu hyu)⟩
  upperBounds_compl x := by
    ext u
    simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm le_top (sup_compl_eq_top (x := x) ▸ sup_le h1 h2),
      fun h ↦ h ▸ ⟨le_top, le_top⟩⟩
  lowerBounds_compl x := by
    ext u
    simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm (inf_compl_eq_bot (a := x) ▸ le_inf h1 h2) bot_le,
      fun h ↦ h ▸ ⟨bot_le, bot_le⟩⟩

/-- A congruence on a Boolean poset `(P, ≤, ', 0, 1)` is a poset congruence on `(P, ≤)` compatible
with complementation `ᶜ`. -/
@[ext]
structure BooleanPosetCon (P : Type*) [PartialOrder P] [Compl P] extends PosetCon P where
  /-- Compatibility with complementation `ᶜ`. -/
  compl : ∀ {a b : P}, r a b → r aᶜ bᶜ

namespace BooleanPosetCon

variable {P : Type*} [PartialOrder P] [Compl P]

/-- Coercion from `BooleanPosetCon P` to its underlying binary relation. -/
instance : CoeFun (BooleanPosetCon P) (fun _ ↦ P → P → Prop) where
  coe c := c.r

/-- Inclusion partial order on `BooleanPosetCon P`. -/
instance : PartialOrder (BooleanPosetCon P) where
  le c₁ c₂ := ∀ ⦃x y : P⦄, c₁ x y → c₂ x y
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁₂ h₂₃ _ _ h := h₂₃ (h₁₂ h)
  le_antisymm c₁ c₂ h₁₂ h₂₁ :=
    BooleanPosetCon.ext
      (funext fun _ ↦ funext fun _ ↦ propext ⟨fun h ↦ h₁₂ h, fun h ↦ h₂₁ h⟩)

end BooleanPosetCon

/-! ### Concrete finite posets from the paper -/

private lemma distrib_d1_of_four_bit {P : Type*} [PartialOrder P]
    (mask : P → Nat) (atom coatom : Fin 4 → P)
    (h_le : ∀ x y : P, x ≤ y ↔ ∀ i : Fin 4, (mask x).testBit i.1 = true →
      (mask y).testBit i.1 = true)
    (h_atom : ∀ (i : Fin 4) (x : P), atom i ≤ x ↔ (mask x).testBit i.1 = true)
    (h_coatom : ∀ (i : Fin 4) (x : P), x ≤ coatom i ↔ (mask x).testBit i.1 = false) :
    ∀ x y z : P,
      lowerBounds (insert z (upperBounds {x, y})) =
        lowerBounds (upperBounds (lowerBounds {x, z} ∪ lowerBounds {y, z})) := by
  have h_lb : ∀ x y v : P,
      (∀ w ∈ lowerBounds {x, y}, w ≤ v) ↔
        ∀ i : Fin 4, (mask x).testBit i.1 = true → (mask y).testBit i.1 = true →
          (mask v).testBit i.1 = true := by
    intro x y v
    simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    constructor
    · intro h i hx hy
      exact (h_atom i v).mp (h (atom i) ⟨(h_atom i x).mpr hx, (h_atom i y).mpr hy⟩)
    · intro h w ⟨hwx, hwy⟩
      rw [h_le]
      intro i hiw
      exact h i ((h_le w x).mp hwx i hiw) ((h_le w y).mp hwy i hiw)
  have h_lub : ∀ x y t : P,
      t ∈ lowerBounds (upperBounds {x, y}) ↔
        ∀ i : Fin 4, (mask t).testBit i.1 = true →
          ((mask x).testBit i.1 = true ∨ (mask y).testBit i.1 = true) := by
    intro x y t
    simp only [mem_lowerBounds, mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq]
    constructor
    · intro h i hit
      by_contra hnot
      rw [not_or, Bool.not_eq_true, Bool.not_eq_true] at hnot
      have hle := h (coatom i) ⟨(h_coatom i x).mpr hnot.1, (h_coatom i y).mpr hnot.2⟩
      have hfalse := (h_coatom i t).mp hle
      rw [hit] at hfalse
      cases hfalse
    · intro h u ⟨hxu, hyu⟩
      rw [h_le]
      intro i hit
      rcases h i hit with hix | hiy
      · exact (h_le x u).mp hxu i hix
      · exact (h_le y u).mp hyu i hiy
  intro x y z
  ext t
  simp only [mem_lowerBounds, Set.mem_insert_iff, forall_eq_or_imp]
  constructor
  · rintro ⟨htz, ht⟩ u hu
    have hxz := (h_lb x z u).mp fun {w} hw ↦ hu (Or.inl hw)
    have hyz := (h_lb y z u).mp fun {w} hw ↦ hu (Or.inr hw)
    have htu := (h_lub x y t).mp ht
    rw [h_le]
    intro i hit
    rcases htu i hit with hix | hiy
    · exact hxz i hix ((h_le t z).mp htz i hit)
    · exact hyz i hiy ((h_le t z).mp htz i hit)
  · intro ht
    have hsub : ∀ i : Fin 4, (mask t).testBit i.1 = true →
        (((mask x).testBit i.1 = true ∨ (mask y).testBit i.1 = true) ∧
          (mask z).testBit i.1 = true) := by
      intro i hit
      by_contra hnot
      have hle := ht (coatom i) fun {w} hw ↦ by
        rcases hw with hw | hw
        · exact (h_coatom i w).mpr <| Bool.eq_false_iff.mpr fun hiw ↦
            hnot ⟨Or.inl ((h_le w x).mp (hw (Set.mem_insert x {z})) i hiw),
              (h_le w z).mp (hw (Set.mem_insert_of_mem x rfl)) i hiw⟩
        · exact (h_coatom i w).mpr <| Bool.eq_false_iff.mpr fun hiw ↦
            hnot ⟨Or.inr ((h_le w y).mp (hw (Set.mem_insert y {z})) i hiw),
              (h_le w z).mp (hw (Set.mem_insert_of_mem y rfl)) i hiw⟩
      have hfalse := (h_coatom i t).mp hle
      rw [hit] at hfalse
      cases hfalse
    refine ⟨(h_le t z).mpr fun i hit ↦ (hsub i hit).2,
      (h_lub x y t).mpr fun i hit ↦ (hsub i hit).1⟩

/-- Six-element non-lattice bounded poset `0 < {a, b} < {c, d} < 1` (Figure 1). -/
inductive PosetSix : Type
  | zero | a | b | c | d | one
  deriving DecidableEq

namespace PosetSix

instance : Fintype PosetSix :=
  Fintype.ofList [zero, a, b, c, d, one] (by intro x; cases x <;> simp)

/-- Order-embedding bitmask realization of `PosetSix`. -/
def toMask : PosetSix → Nat
  | zero => 0
  | a => 1
  | b => 2
  | c => 7
  | d => 11
  | one => 15

/-- Injectivity of `PosetSix.toMask`. -/
theorem toMask_injective : Function.Injective toMask := by
  intro x y h
  cases x <;> cases y <;> cases h <;> rfl

instance : PartialOrder PosetSix where
  le x y := (x.toMask ||| y.toMask) = y.toMask
  le_refl x := Nat.or_self x.toMask
  le_trans x y z hxy hyz := by
    rw [← hyz, ← Nat.or_assoc, hxy]
  le_antisymm x y hxy hyx := by
    apply toMask_injective
    rw [← hyx, Nat.or_comm, hxy]

instance : DecidableLE PosetSix :=
  fun x y ↦ Nat.decEq (x.toMask ||| y.toMask) y.toMask

instance : BoundedOrder PosetSix where
  top := one
  le_top x := by cases x <;> decide
  bot := zero
  bot_le x := by cases x <;> decide

/-- Binary relative pseudocomplementation `*` on `PosetSix` (Example 4.1). -/
def himpOp : PosetSix → PosetSix → PosetSix
  | zero, _ => one
  | a, zero => b
  | a, a => one
  | a, b => b
  | a, _ => one
  | b, zero => a
  | b, a => a
  | b, b => one
  | b, _ => one
  | c, zero => zero
  | c, a => a
  | c, b => b
  | c, c => one
  | c, d => d
  | c, one => one
  | d, zero => zero
  | d, a => a
  | d, b => b
  | d, c => c
  | d, d => one
  | d, one => one
  | one, y => y

instance : HImp PosetSix :=
  ⟨himpOp⟩

/-- `PosetSix` is a relatively pseudocomplemented poset. -/
instance : IsRelPseudocomplementedPoset PosetSix where
  le_himp_iff_lowerBounds x y z := by
    have h : ∀ u v w : PosetSix, u ≤ w ⇨ v ↔ ∀ t : PosetSix, t ≤ w ∧ t ≤ u → t ≤ v := by
      decide
    rw [h]
    simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]

end PosetSix

/-- Eight-element relatively pseudocomplemented poset `0 < {a, b} < {c, d} < {e, f} < 1`
(Figure 3). -/
inductive PosetEight : Type
  | zero | a | b | c | d | e | f | one
  deriving DecidableEq

namespace PosetEight

instance : Fintype PosetEight :=
  Fintype.ofList [zero, a, b, c, d, e, f, one] (by intro x; cases x <;> simp)

/-- Order-embedding bitmask realization of `PosetEight`. -/
def toMask : PosetEight → Nat
  | zero => 0
  | a => 1
  | b => 2
  | c => 7
  | d => 11
  | e => 31
  | f => 47
  | one => 63

/-- Injectivity of `PosetEight.toMask`. -/
theorem toMask_injective : Function.Injective toMask := by
  intro x y h
  cases x <;> cases y <;> cases h <;> rfl

instance : PartialOrder PosetEight where
  le x y := (x.toMask ||| y.toMask) = y.toMask
  le_refl x := Nat.or_self x.toMask
  le_trans x y z hxy hyz := by
    rw [← hyz, ← Nat.or_assoc, hxy]
  le_antisymm x y hxy hyx := by
    apply toMask_injective
    rw [← hyx, Nat.or_comm, hxy]

instance : DecidableLE PosetEight :=
  fun x y ↦ Nat.decEq (x.toMask ||| y.toMask) y.toMask

instance : BoundedOrder PosetEight where
  top := one
  le_top x := by cases x <;> decide
  bot := zero
  bot_le x := by cases x <;> decide

/-- Binary relative pseudocomplementation `*` on `PosetEight` (Example 4.7). -/
def himpOp : PosetEight → PosetEight → PosetEight
  | zero, _ => one
  | a, zero => b
  | a, b => b
  | a, _ => one
  | b, zero => a
  | b, a => a
  | b, _ => one
  | c, zero => zero
  | c, a => a
  | c, b => b
  | c, d => d
  | c, _ => one
  | d, zero => zero
  | d, a => a
  | d, b => b
  | d, c => c
  | d, _ => one
  | e, zero => zero
  | e, a => a
  | e, b => b
  | e, c => c
  | e, d => d
  | e, f => f
  | e, _ => one
  | f, zero => zero
  | f, a => a
  | f, b => b
  | f, c => c
  | f, d => d
  | f, e => e
  | f, _ => one
  | one, y => y

instance : HImp PosetEight :=
  ⟨himpOp⟩

/-- `PosetEight` is a relatively pseudocomplemented poset. -/
instance : IsRelPseudocomplementedPoset PosetEight where
  le_himp_iff_lowerBounds x y z := by
    have h : ∀ u v w : PosetEight, u ≤ w ⇨ v ↔ ∀ t : PosetEight, t ≤ w ∧ t ≤ u → t ≤ v := by
      decide
    rw [h]
    simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]

end PosetEight

/-- Ten-element Boolean poset (Figure 4). -/
inductive PosetTen : Type
  | zero | a | b | c | d | d' | c' | b' | a' | one
  deriving DecidableEq

namespace PosetTen

instance : Fintype PosetTen :=
  Fintype.ofList [zero, a, b, c, d, d', c', b', a', one] (by intro x; cases x <;> simp)

/-- Order-embedding bitmask realization of `PosetTen`. -/
def toMask : PosetTen → Nat
  | zero => 0
  | a => 1
  | b => 2
  | c => 4
  | d => 8
  | d' => 7
  | c' => 11
  | b' => 13
  | a' => 14
  | one => 15

/-- Injectivity of `PosetTen.toMask`. -/
theorem toMask_injective : Function.Injective toMask := by
  intro x y h
  cases x <;> cases y <;> cases h <;> rfl

instance : PartialOrder PosetTen where
  le x y := (x.toMask ||| y.toMask) = y.toMask
  le_refl x := Nat.or_self x.toMask
  le_trans x y z hxy hyz := by
    rw [← hyz, ← Nat.or_assoc, hxy]
  le_antisymm x y hxy hyx := by
    apply toMask_injective
    rw [← hyx, Nat.or_comm, hxy]

instance : DecidableLE PosetTen :=
  fun x y ↦ Nat.decEq (x.toMask ||| y.toMask) y.toMask

instance : BoundedOrder PosetTen where
  top := one
  le_top x := by cases x <;> decide
  bot := zero
  bot_le x := by cases x <;> decide

/-- Complementation operation on `PosetTen`. -/
def complOp : PosetTen → PosetTen
  | zero => one
  | a => a'
  | b => b'
  | c => c'
  | d => d'
  | d' => d
  | c' => c
  | b' => b
  | a' => a
  | one => zero

instance : Compl PosetTen :=
  ⟨complOp⟩

/-- `PosetTen` is a complemented poset. -/
instance : IsComplementedPoset PosetTen where
  upperBounds_compl x := by
    ext u
    simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    revert x u; decide
  lowerBounds_compl x := by
    ext u
    simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    revert x u; decide

private def atomOf : Fin 4 → PosetTen
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

private def coatomOf : Fin 4 → PosetTen
  | 0 => a'
  | 1 => b'
  | 2 => c'
  | 3 => d'

private lemma le_iff_testBit :
    ∀ x y : PosetTen, x ≤ y ↔ ∀ i : Fin 4, x.toMask.testBit i.1 = true →
      y.toMask.testBit i.1 = true := by
  decide

private lemma atomOf_le_iff (i : Fin 4) (x : PosetTen) :
    atomOf i ≤ x ↔ x.toMask.testBit i.1 = true := by
  fin_cases i <;> cases x <;> decide

private lemma le_coatomOf_iff (i : Fin 4) (x : PosetTen) :
    x ≤ coatomOf i ↔ x.toMask.testBit i.1 = false := by
  fin_cases i <;> cases x <;> decide

/-- `PosetTen` is a distributive poset. -/
instance : IsDistribPoset PosetTen where
  distrib_d1 := distrib_d1_of_four_bit toMask atomOf coatomOf le_iff_testBit atomOf_le_iff
    le_coatomOf_iff

/-- `PosetTen` is a Boolean poset. -/
instance : IsBooleanPoset PosetTen where

end PosetTen

/-- Twelve-element Boolean poset (Figure 6). -/
inductive PosetTwelve : Type
  | zero | a | b | c | d | e | e' | d' | c' | b' | a' | one
  deriving DecidableEq

namespace PosetTwelve

instance : Fintype PosetTwelve :=
  Fintype.ofList [zero, a, b, c, d, e, e', d', c', b', a', one] (by intro x; cases x <;> simp)

/-- Order-embedding bitmask realization of `PosetTwelve`. -/
def toMask : PosetTwelve → Nat
  | zero => 0
  | a => 1
  | b => 2
  | c => 4
  | d => 8
  | e => 3
  | e' => 12
  | d' => 7
  | c' => 11
  | b' => 13
  | a' => 14
  | one => 15

/-- Injectivity of `PosetTwelve.toMask`. -/
theorem toMask_injective : Function.Injective toMask := by
  intro x y h
  cases x <;> cases y <;> cases h <;> rfl

instance : PartialOrder PosetTwelve where
  le x y := (x.toMask ||| y.toMask) = y.toMask
  le_refl x := Nat.or_self x.toMask
  le_trans x y z hxy hyz := by
    rw [← hyz, ← Nat.or_assoc, hxy]
  le_antisymm x y hxy hyx := by
    apply toMask_injective
    rw [← hyx, Nat.or_comm, hxy]

instance : DecidableLE PosetTwelve :=
  fun x y ↦ Nat.decEq (x.toMask ||| y.toMask) y.toMask

instance : BoundedOrder PosetTwelve where
  top := one
  le_top x := by cases x <;> decide
  bot := zero
  bot_le x := by cases x <;> decide

/-- Complementation operation on `PosetTwelve`. -/
def complOp : PosetTwelve → PosetTwelve
  | zero => one
  | a => a'
  | b => b'
  | c => c'
  | d => d'
  | e => e'
  | e' => e
  | d' => d
  | c' => c
  | b' => b
  | a' => a
  | one => zero

instance : Compl PosetTwelve :=
  ⟨complOp⟩

/-- `PosetTwelve` is a complemented poset. -/
instance : IsComplementedPoset PosetTwelve where
  upperBounds_compl x := by
    ext u
    simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    revert x u; decide
  lowerBounds_compl x := by
    ext u
    simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    revert x u; decide

private def atomOf : Fin 4 → PosetTwelve
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

private def coatomOf : Fin 4 → PosetTwelve
  | 0 => a'
  | 1 => b'
  | 2 => c'
  | 3 => d'

private lemma le_iff_testBit :
    ∀ x y : PosetTwelve, x ≤ y ↔ ∀ i : Fin 4, x.toMask.testBit i.1 = true →
      y.toMask.testBit i.1 = true := by
  decide

private lemma atomOf_le_iff (i : Fin 4) (x : PosetTwelve) :
    atomOf i ≤ x ↔ x.toMask.testBit i.1 = true := by
  fin_cases i <;> cases x <;> decide

private lemma le_coatomOf_iff (i : Fin 4) (x : PosetTwelve) :
    x ≤ coatomOf i ↔ x.toMask.testBit i.1 = false := by
  fin_cases i <;> cases x <;> decide

/-- `PosetTwelve` is a distributive poset. -/
instance : IsDistribPoset PosetTwelve where
  distrib_d1 := distrib_d1_of_four_bit toMask atomOf coatomOf le_iff_testBit atomOf_le_iff
    le_coatomOf_iff

/-- `PosetTwelve` is a Boolean poset. -/
instance : IsBooleanPoset PosetTwelve where

end PosetTwelve

end Papers.arxiv_2503_17433
