module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic van der Zypen, "${\Omega\choose T}\neq
   {\Omega\choose \Gamma}$", arXiv:2509.00032 (v1), https://arxiv.org/abs/2509.00032v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Topology.Order.LowerSetOrdinal
public import PaperLib.Topology.SelectionPrinciples.ThickCovers

/-!
# General $t$-Cover Collapse on Lower-Set Spaces and the Space $(\aleph_1, \tau)$

First module of the Lean 4 formalization (under standard Lean axioms) of Dominic van der Zypen,
*${\Omega \choose T}\neq {\Omega \choose \Gamma}$* (`arXiv:2509.00032v1`), answering Problem 2.3
from Boaz Tsaban's 2003 *Selection Principles in Mathematics* bulletin.

In this module we establish:
1. The general collapse `tOpenCovers α = properOpenCovers α` (and hence
   `tOpenCovers α = omegaOpenCovers α` and
   `HasSubcoverSelection (omegaOpenCovers α) (tOpenCovers α)`) on any nonempty linearly ordered
   space equipped with its lower-set topology `Topology.IsLowerSet`.
2. The canonical space `Papers.arxiv_2509_00032.AlephOneDownSet` modeling $\aleph_1$ with its
   down-set topology $\tau = \aleph_1 \cup \{\aleph_1\}$, its order-type, cardinality, and
   cofinality invariants ($\mathrm{type} = \omega_1$, $|\aleph_1| = \aleph_1$,
   $\mathrm{cof}(\omega_1) = \aleph_1 > \aleph_0$), the classification of open sets as `Set.univ`
   or principal initial segments `Set.Iio β`, and an order-preserving homeomorphism identifying it
   with `Topology.WithLowerSet (Set.Iio (Ordinal.omega 1))`.

## Main declarations

- **General $t$-cover collapse on linearly ordered lower-set topologies**:
  - `Papers.arxiv_2509_00032.IsLowerSet.pointStar_sdiff_pointStar_eq_empty_of_le`
  - `Papers.arxiv_2509_00032.IsLowerSet.isTCover_of_mem_properOpenCovers`
  - `Papers.arxiv_2509_00032.IsLowerSet.tOpenCovers_eq_properOpenCovers`
  - `Papers.arxiv_2509_00032.IsLowerSet.tOpenCovers_eq_omegaOpenCovers`
  - `Papers.arxiv_2509_00032.IsLowerSet.hasSubcoverSelection_omegaOpenCovers_tOpenCovers`
- **Canonical space $(\aleph_1, \tau)$ (`Papers.arxiv_2509_00032.AlephOneDownSet`)**:
  - `Papers.arxiv_2509_00032.AlephOneDownSet`,
    `Papers.arxiv_2509_00032.alephOneDownSet_def`
  - `Papers.arxiv_2509_00032.AlephOneDownSet.instTopologicalSpace`,
    `Papers.arxiv_2509_00032.AlephOneDownSet.instLinearOrder`,
    `Papers.arxiv_2509_00032.AlephOneDownSet.instWellFoundedLT`,
    `Papers.arxiv_2509_00032.AlephOneDownSet.instIsLowerSet`,
    `Papers.arxiv_2509_00032.AlephOneDownSet.instNontrivial`,
    `Papers.arxiv_2509_00032.AlephOneDownSet.instNoMaxOrder`,
    `Papers.arxiv_2509_00032.AlephOneDownSet.instUncountable`,
    `Papers.arxiv_2509_00032.AlephOneDownSet.instOrderBot`,
    `Papers.arxiv_2509_00032.AlephOneDownSet.instInhabited`
  - `Papers.arxiv_2509_00032.AlephOneDownSet.ofOrdinal`,
    `Papers.arxiv_2509_00032.AlephOneDownSet.toOrdinal`,
    `Papers.arxiv_2509_00032.AlephOneDownSet.zero`,
    `Papers.arxiv_2509_00032.AlephOneDownSet.omega`
  - `Papers.arxiv_2509_00032.typeLT_alephOneDownSet`,
    `Papers.arxiv_2509_00032.card_alephOneDownSet`,
    `Papers.arxiv_2509_00032.cof_typeLT_alephOneDownSet`,
    `Papers.arxiv_2509_00032.aleph0_lt_cof_typeLT_alephOneDownSet`
  - `Papers.arxiv_2509_00032.isOpen_alephOneDownSet_iff`,
    `Papers.arxiv_2509_00032.isOpen_alephOneDownSet_iff_eq_univ_or_exists_eq_Iio`,
    `Papers.arxiv_2509_00032.isOpen_and_ne_univ_alephOneDownSet_iff`,
    `Papers.arxiv_2509_00032.existsUnique_eq_Iio_of_isOpen_ne_univ_alephOneDownSet`,
    `Papers.arxiv_2509_00032.isOpen_and_ne_univ_alephOneDownSet_iff_existsUnique`
  - `Papers.arxiv_2509_00032.alephOneDownSetOrderIsoIio`,
    `Papers.arxiv_2509_00032.alephOneDownSetHomeomorphIio`

## Source correspondence

- Source paper: Dominic van der Zypen, *${\Omega \choose T}\neq {\Omega \choose \Gamma}$*,
  `arXiv:2509.00032v1` (`omega_t_vs_omega_gamma.tex`).
- Section 1, Definition 1.1 and Subsections 1.1–1.2 (lines 38–75): imported from
  `PaperLib.Topology.SelectionPrinciples.Covers` and
  `PaperLib.Topology.SelectionPrinciples.ThickCovers`.
- Section 2, space $(\aleph_1, \tau)$ with $\tau = \aleph_1 \cup \{\aleph_1\}$ (lines 78–80):
  `AlephOneDownSet`, `isOpen_alephOneDownSet_iff_eq_univ_or_exists_eq_Iio`,
  `isOpen_and_ne_univ_alephOneDownSet_iff`, `alephOneDownSetHomeomorphIio`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` and
`Papers.arxiv_2509_00032.SelectionSeparation` for two minor typographical notes in intermediate
proof lines of Proposition 2.1.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2509_00032

open Set TopologicalSpace Topology
open scoped Topology.WithLowerSet

/-! ### General $t$-cover collapse on linearly ordered lower-set spaces -/

namespace IsLowerSet

section Preorder
variable {α : Type*} [Preorder α] [TopologicalSpace α] [Topology.IsLowerSet α]

/-- In a preordered space equipped with the lower-set topology, if `x ≤ y`, then every open set in
`𝒰` containing `y` also contains `x`, so `pointStar 𝒰 y \ pointStar 𝒰 x = ∅`. -/
theorem pointStar_sdiff_pointStar_eq_empty_of_le {𝒰 : Set (Set α)} (hopen : ∀ U ∈ 𝒰, IsOpen U)
    {x y : α} (hxy : x ≤ y) :
    pointStar 𝒰 y \ pointStar 𝒰 x = ∅ := by
  rw [pointStar_def, pointStar_def]
  exact Topology.IsLowerSet.star_sdiff_eq_empty_of_le hopen hxy

end Preorder

section LinearOrder
variable {α : Type*} [Nonempty α] [LinearOrder α] [TopologicalSpace α] [Topology.IsLowerSet α]

/-- On any nonempty linearly ordered space equipped with the lower-set topology, every proper open
cover is a $t$-cover. -/
theorem isTCover_of_mem_properOpenCovers {𝒰 : Set (Set α)} (h𝒰 : 𝒰 ∈ properOpenCovers α) :
    IsTCover 𝒰 := by
  obtain ⟨hopen, _⟩ := mem_properOpenCovers_iff.mp h𝒰
  refine isTCover_iff.mpr
    ⟨Topology.IsLowerSet.isLargeCover_of_mem_properOpenCovers h𝒰, fun x y ↦ ?_⟩
  rcases le_total x y with hxy | hyx
  · right
    rw [pointStar_sdiff_pointStar_eq_empty_of_le hopen hxy]
    exact Set.finite_empty
  · left
    rw [pointStar_sdiff_pointStar_eq_empty_of_le hopen hyx]
    exact Set.finite_empty

variable (α) in
/-- On any nonempty linearly ordered space equipped with the lower-set topology, open $t$-covers
coincide with proper open covers: `tOpenCovers α = properOpenCovers α`. -/
theorem tOpenCovers_eq_properOpenCovers : tOpenCovers α = properOpenCovers α := by
  refine Set.Subset.antisymm
    ((tOpenCovers_subset_largeOpenCovers α).trans (largeOpenCovers_subset_properOpenCovers α))
    fun 𝒰 h𝒰 ↦ ?_
  exact mem_tOpenCovers_iff.mpr
    ⟨(mem_properOpenCovers_iff.mp h𝒰).1, isTCover_of_mem_properOpenCovers h𝒰⟩

variable (α) in
/-- On any nonempty linearly ordered space equipped with the lower-set topology, open $t$-covers
coincide with open $\omega$-covers: `tOpenCovers α = omegaOpenCovers α`. -/
theorem tOpenCovers_eq_omegaOpenCovers : tOpenCovers α = omegaOpenCovers α := by
  rw [tOpenCovers_eq_properOpenCovers, Topology.IsLowerSet.omegaOpenCovers_eq_properOpenCovers]

end LinearOrder

section Selection
variable (α : Type*) [LinearOrder α] [TopologicalSpace α] [Topology.IsLowerSet α]

/-- Every linearly ordered space equipped with the lower-set topology satisfies the subcover
selection principle $\binom{\Omega(\alpha)}{\mathrm{T}(\alpha)}$. -/
theorem hasSubcoverSelection_omegaOpenCovers_tOpenCovers :
    HasSubcoverSelection (omegaOpenCovers α) (tOpenCovers α) := by
  rcases isEmpty_or_nonempty α with _ | _
  · have hempty : omegaOpenCovers α = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun 𝒰 h𝒰 ↦ ?_
      obtain ⟨_, homega⟩ := mem_omegaOpenCovers_iff.mp h𝒰
      obtain ⟨_, huniv⟩ := isProperCover_iff.mp (isOmegaCover_iff.mp homega).1
      have h𝒰_empty : 𝒰 = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.mpr fun U hU ↦ ?_
        have hU_univ : U = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ isEmptyElim x
        exact huniv (hU_univ ▸ hU)
      exact not_isOmegaCover_empty (h𝒰_empty ▸ homega)
    rw [hempty]
    exact hasSubcoverSelection_empty_left _
  · rw [tOpenCovers_eq_omegaOpenCovers]
    exact HasSubcoverSelection.refl _

end Selection

end IsLowerSet

/-! ### The canonical space $(\aleph_1, \tau)$ (`AlephOneDownSet`, Section 2, lines 78–80) -/

/-- The topological space $(\aleph_1, \tau)$ consisting of the first uncountable ordinal
`(Ordinal.omega 1).ToType` equipped with its lower-set (down-set) topology `Topology.WithLowerSet`,
whose open sets are $\aleph_1$ together with all principal initial segments $[0, \beta)$ for
$\beta < \omega_1$. -/
def AlephOneDownSet : Type u := WithLowerSet (Ordinal.omega.{u} 1).ToType

/-- Definitional characterization of `AlephOneDownSet`. -/
theorem alephOneDownSet_def :
    AlephOneDownSet.{u} = WithLowerSet (Ordinal.omega.{u} 1).ToType := rfl

namespace AlephOneDownSet

/-- Lower-set topological structure on `AlephOneDownSet`. -/
instance instTopologicalSpace : TopologicalSpace AlephOneDownSet.{u} :=
  inferInstanceAs (TopologicalSpace (WithLowerSet (Ordinal.omega.{u} 1).ToType))

/-- Canonical well-ordered linear order on `AlephOneDownSet`. -/
noncomputable instance instLinearOrder : LinearOrder AlephOneDownSet.{u} :=
  inferInstanceAs (LinearOrder (WithLowerSet (Ordinal.omega.{u} 1).ToType))

/-- Strict `<` on `AlephOneDownSet` is well-founded. -/
instance instWellFoundedLT : WellFoundedLT AlephOneDownSet.{u} :=
  inferInstanceAs (WellFoundedLT (WithLowerSet (Ordinal.omega.{u} 1).ToType))

/-- The topology on `AlephOneDownSet` is the lower-set topology of its linear order. -/
instance instIsLowerSet : Topology.IsLowerSet AlephOneDownSet.{u} :=
  inferInstanceAs (Topology.IsLowerSet (WithLowerSet (Ordinal.omega.{u} 1).ToType))

/-- `AlephOneDownSet` has at least two distinct points. -/
instance instNontrivial : Nontrivial AlephOneDownSet.{u} :=
  WithLowerSet.nontrivial_withLowerSet_omega_one

/-- `AlephOneDownSet` has no greatest element. -/
instance instNoMaxOrder : NoMaxOrder AlephOneDownSet.{u} :=
  WithLowerSet.noMaxOrder_withLowerSet_omega_one

/-- `AlephOneDownSet` is uncountable. -/
instance instUncountable : Uncountable AlephOneDownSet.{u} :=
  WithLowerSet.uncountable_withLowerSet_omega_one

/-- The element of `AlephOneDownSet` indexed by a countable ordinal `o < Ordinal.omega 1` via
`Ordinal.enum`. -/
noncomputable def ofOrdinal (o : Ordinal.{u}) (ho : o < Ordinal.omega.{u} 1) :
    AlephOneDownSet.{u} :=
  WithLowerSet.toLowerSet
    (Ordinal.enum (α := (Ordinal.omega.{u} 1).ToType) (· < ·)
      ⟨o, (Ordinal.type_toType _).symm ▸ ho⟩)

/-- Definitional formula for `AlephOneDownSet.ofOrdinal`. -/
theorem ofOrdinal_def (o : Ordinal.{u}) (ho : o < Ordinal.omega.{u} 1) :
    ofOrdinal o ho =
      WithLowerSet.toLowerSet
        (Ordinal.enum (α := (Ordinal.omega.{u} 1).ToType) (· < ·)
          ⟨o, (Ordinal.type_toType _).symm ▸ ho⟩) := rfl

/-- The countable ordinal `< Ordinal.omega 1` represented by an element of `AlephOneDownSet`. -/
noncomputable def toOrdinal (α : AlephOneDownSet.{u}) : Ordinal.{u} :=
  Ordinal.typein (α := (Ordinal.omega.{u} 1).ToType) (· < ·) (WithLowerSet.ofLowerSet α)

/-- Definitional formula for `AlephOneDownSet.toOrdinal`. -/
theorem toOrdinal_def (α : AlephOneDownSet.{u}) :
    α.toOrdinal =
      Ordinal.typein (α := (Ordinal.omega.{u} 1).ToType) (· < ·) (WithLowerSet.ofLowerSet α) :=
  rfl

/-- Every element of `AlephOneDownSet` has ordinal index strictly below `Ordinal.omega 1`. -/
theorem toOrdinal_lt (α : AlephOneDownSet.{u}) : α.toOrdinal < Ordinal.omega.{u} 1 :=
  Ordinal.typein_lt_self (WithLowerSet.ofLowerSet α)

/-- `AlephOneDownSet.ofOrdinal` strictly preserves `<`. -/
@[simp, grind =]
theorem ofOrdinal_lt_ofOrdinal {o₁ o₂ : Ordinal.{u}}
    (h₁ : o₁ < Ordinal.omega.{u} 1) (h₂ : o₂ < Ordinal.omega.{u} 1) :
    ofOrdinal o₁ h₁ < ofOrdinal o₂ h₂ ↔ o₁ < o₂ := by
  change Ordinal.enum (α := (Ordinal.omega.{u} 1).ToType) (· < ·) _ <
    Ordinal.enum (α := (Ordinal.omega.{u} 1).ToType) (· < ·) _ ↔ o₁ < o₂
  rw [Ordinal.enum_lt_enum (r := (· < ·)), Subtype.mk_lt_mk]

/-- `AlephOneDownSet.ofOrdinal` preserves and reflects `≤`. -/
@[simp, grind =]
theorem ofOrdinal_le_ofOrdinal {o₁ o₂ : Ordinal.{u}}
    (h₁ : o₁ < Ordinal.omega.{u} 1) (h₂ : o₂ < Ordinal.omega.{u} 1) :
    ofOrdinal o₁ h₁ ≤ ofOrdinal o₂ h₂ ↔ o₁ ≤ o₂ := by
  rw [← not_lt, ofOrdinal_lt_ofOrdinal, not_lt]

/-- `AlephOneDownSet.ofOrdinal` is injective on ordinals below `Ordinal.omega 1`. -/
@[simp, grind =]
theorem ofOrdinal_inj {o₁ o₂ : Ordinal.{u}}
    (h₁ : o₁ < Ordinal.omega.{u} 1) (h₂ : o₂ < Ordinal.omega.{u} 1) :
    ofOrdinal o₁ h₁ = ofOrdinal o₂ h₂ ↔ o₁ = o₂ := by
  rw [le_antisymm_iff, ofOrdinal_le_ofOrdinal, ofOrdinal_le_ofOrdinal, ← le_antisymm_iff]

/-- `AlephOneDownSet.toOrdinal` is a left inverse to `AlephOneDownSet.ofOrdinal`. -/
@[simp, grind =]
theorem toOrdinal_ofOrdinal (o : Ordinal.{u}) (ho : o < Ordinal.omega.{u} 1) :
    (ofOrdinal o ho).toOrdinal = o :=
  Ordinal.typein_enum (r := (· < ·)) _

/-- `AlephOneDownSet.ofOrdinal` is a right inverse to `AlephOneDownSet.toOrdinal`. -/
@[simp, grind =]
theorem ofOrdinal_toOrdinal (α : AlephOneDownSet.{u}) :
    ofOrdinal α.toOrdinal α.toOrdinal_lt = α :=
  WithLowerSet.ofLowerSet.injective
    (Ordinal.enum_typein (r := (· < ·)) (WithLowerSet.ofLowerSet α))

/-- The least element $0 \in \aleph_1$ of `AlephOneDownSet`. -/
noncomputable def zero : AlephOneDownSet.{u} :=
  ofOrdinal 0 (Ordinal.omega_pos 1)

/-- Definitional formula for `AlephOneDownSet.zero`. -/
theorem zero_def : (zero : AlephOneDownSet.{u}) = ofOrdinal 0 (Ordinal.omega_pos 1) := rfl

/-- Least-element structure on `AlephOneDownSet`, with `⊥ = AlephOneDownSet.zero`. -/
noncomputable instance instOrderBot : OrderBot AlephOneDownSet.{u} where
  bot := zero
  bot_le α := by
    rw [← ofOrdinal_toOrdinal α, zero, ofOrdinal_le_ofOrdinal]
    exact zero_le

/-- Default inhabitant `⊥` on `AlephOneDownSet`. -/
noncomputable instance instInhabited : Inhabited AlephOneDownSet.{u} := ⟨⊥⟩

/-- `AlephOneDownSet.zero` coincides with `⊥`. -/
@[simp, grind =]
theorem zero_eq_bot : (zero : AlephOneDownSet.{u}) = ⊥ := rfl

/-- The first infinite ordinal $\omega_0 \in \aleph_1$ inside `AlephOneDownSet`. -/
noncomputable def omega : AlephOneDownSet.{u} :=
  ofOrdinal Ordinal.omega0 Ordinal.omega0_lt_omega_one

/-- Definitional formula for `AlephOneDownSet.omega`. -/
theorem omega_def :
    (omega : AlephOneDownSet.{u}) = ofOrdinal Ordinal.omega0 Ordinal.omega0_lt_omega_one := rfl

/-- In `AlephOneDownSet`, $0 < \omega_0$. -/
theorem zero_lt_omega : (zero : AlephOneDownSet.{u}) < omega := by
  rw [zero, omega, ofOrdinal_lt_ofOrdinal]
  exact Ordinal.omega0_pos

end AlephOneDownSet

/-! ### Order-type, cardinality, open sets, and `Set.Iio (Ordinal.omega 1)` homeomorphism -/

/-- The order type of `AlephOneDownSet` under `<` is $\omega_1$. -/
@[simp]
theorem typeLT_alephOneDownSet :
    Ordinal.type (α := AlephOneDownSet.{u}) (· < ·) = Ordinal.omega.{u} 1 :=
  (WithLowerSet.ofLowerSetOrderIso
    (α := (Ordinal.omega.{u} 1).ToType)).ordinalType_congr.trans
    (Ordinal.type_toType (Ordinal.omega.{u} 1))

/-- The cardinality of `AlephOneDownSet` is $\aleph_1$. -/
@[simp]
theorem card_alephOneDownSet : Cardinal.mk AlephOneDownSet.{u} = Cardinal.aleph 1 := by
  rw [← Ordinal.card_type (· < ·), typeLT_alephOneDownSet, Ordinal.card_omega]

/-- The cofinality of the order type of `AlephOneDownSet` is $\aleph_1$. -/
@[grind =]
theorem cof_typeLT_alephOneDownSet :
    (Ordinal.type (α := AlephOneDownSet.{u}) (· < ·)).cof = Cardinal.aleph 1 := by
  rw [typeLT_alephOneDownSet, Cardinal.cof_omega_one]

/-- The cofinality of the order type of `AlephOneDownSet` is strictly greater than $\aleph_0$
(expressing regularity/uncountable cofinality of $\aleph_1$). -/
theorem aleph0_lt_cof_typeLT_alephOneDownSet :
    Cardinal.aleph0 < (Ordinal.type (α := AlephOneDownSet.{u}) (· < ·)).cof := by
  rw [cof_typeLT_alephOneDownSet, Cardinal.aleph0_lt_aleph]
  exact zero_lt_one

/-- Open sets in `AlephOneDownSet` are precisely downward-closed subsets (`IsLowerSet`). -/
theorem isOpen_alephOneDownSet_iff {U : Set AlephOneDownSet.{u}} :
    IsOpen U ↔ IsLowerSet U :=
  Topology.IsLowerSet.isOpen_iff_isLowerSet

/-- Open sets in `AlephOneDownSet` are either the whole space `Set.univ` or principal initial
segments `Set.Iio β`, matching $\tau = \aleph_1 \cup \{\aleph_1\}$. -/
theorem isOpen_alephOneDownSet_iff_eq_univ_or_exists_eq_Iio {U : Set AlephOneDownSet.{u}} :
    IsOpen U ↔ U = Set.univ ∨ ∃ β : AlephOneDownSet.{u}, U = Set.Iio β :=
  Topology.IsLowerSet.isOpen_iff_eq_univ_or_exists_eq_Iio

/-- Proper open subsets of `AlephOneDownSet` (members of $\tau \setminus \{\aleph_1\}$) are
precisely the principal initial segments `Set.Iio β` for $\beta \in \aleph_1$. -/
theorem isOpen_and_ne_univ_alephOneDownSet_iff {U : Set AlephOneDownSet.{u}} :
    IsOpen U ∧ U ≠ Set.univ ↔ ∃ β : AlephOneDownSet.{u}, U = Set.Iio β := by
  refine ⟨fun ⟨hU, hne⟩ ↦
    (isOpen_alephOneDownSet_iff_eq_univ_or_exists_eq_Iio.mp hU).resolve_left hne, ?_⟩
  rintro ⟨β, rfl⟩
  exact ⟨isOpen_alephOneDownSet_iff_eq_univ_or_exists_eq_Iio.mpr (Or.inr ⟨β, rfl⟩),
    fun hEq ↦ lt_irrefl β (show β ∈ Set.Iio β from hEq.symm ▸ Set.mem_univ β)⟩

/-- Every proper open subset of `AlephOneDownSet` is represented as `Set.Iio β` for a unique
`β : AlephOneDownSet`. -/
theorem existsUnique_eq_Iio_of_isOpen_ne_univ_alephOneDownSet
    {U : Set AlephOneDownSet.{u}} (hU : IsOpen U) (hne : U ≠ Set.univ) :
    ∃! β : AlephOneDownSet.{u}, U = Set.Iio β :=
  Topology.IsLowerSet.existsUnique_eq_Iio_of_isOpen_ne_univ hU hne

/-- Characterization of proper open subsets of `AlephOneDownSet` by unique initial-segment
endpoints. -/
theorem isOpen_and_ne_univ_alephOneDownSet_iff_existsUnique {U : Set AlephOneDownSet.{u}} :
    IsOpen U ∧ U ≠ Set.univ ↔ ∃! β : AlephOneDownSet.{u}, U = Set.Iio β :=
  ⟨fun ⟨hU, hne⟩ ↦ existsUnique_eq_Iio_of_isOpen_ne_univ_alephOneDownSet hU hne,
    fun h ↦ isOpen_and_ne_univ_alephOneDownSet_iff.mpr h.exists⟩

/-- Canonical order isomorphism between `AlephOneDownSet` (in `Type u`) and
`Topology.WithLowerSet (Set.Iio (Ordinal.omega 1))` (in `Type (u + 1)`). -/
noncomputable def alephOneDownSetOrderIsoIio :
    AlephOneDownSet.{u} ≃o WithLowerSet (Set.Iio (Ordinal.omega.{u} 1)) where
  toFun α := WithLowerSet.toLowerSet ⟨α.toOrdinal, Set.mem_Iio.mpr α.toOrdinal_lt⟩
  invFun x :=
    AlephOneDownSet.ofOrdinal (WithLowerSet.ofLowerSet x).1
      (Set.mem_Iio.mp (WithLowerSet.ofLowerSet x).2)
  left_inv α := AlephOneDownSet.ofOrdinal_toOrdinal α
  right_inv x := by
    apply WithLowerSet.ofLowerSet.injective
    rw [WithLowerSet.ofLowerSet_toLowerSet]
    ext
    exact AlephOneDownSet.toOrdinal_ofOrdinal _ _
  map_rel_iff' := by
    intro α β
    change (⟨α.toOrdinal, Set.mem_Iio.mpr α.toOrdinal_lt⟩ : Set.Iio (Ordinal.omega.{u} 1)) ≤
      ⟨β.toOrdinal, Set.mem_Iio.mpr β.toOrdinal_lt⟩ ↔ α ≤ β
    rw [Subtype.mk_le_mk,
      ← AlephOneDownSet.ofOrdinal_le_ofOrdinal α.toOrdinal_lt β.toOrdinal_lt,
      AlephOneDownSet.ofOrdinal_toOrdinal, AlephOneDownSet.ofOrdinal_toOrdinal]

/-- Canonical order-preserving homeomorphism identifying `AlephOneDownSet` with
`Topology.WithLowerSet (Set.Iio (Ordinal.omega 1))`. -/
noncomputable def alephOneDownSetHomeomorphIio :
    AlephOneDownSet.{u} ≃ₜ WithLowerSet (Set.Iio (Ordinal.omega.{u} 1)) where
  toEquiv := alephOneDownSetOrderIsoIio.toEquiv
  continuous_toFun :=
    Topology.IsLowerSet.monotone_iff_continuous.mp alephOneDownSetOrderIsoIio.monotone
  continuous_invFun :=
    Topology.IsLowerSet.monotone_iff_continuous.mp alephOneDownSetOrderIsoIio.symm.monotone

/-- The underlying function of `alephOneDownSetHomeomorphIio` is `alephOneDownSetOrderIsoIio`. -/
@[simp]
theorem coe_alephOneDownSetHomeomorphIio :
    (alephOneDownSetHomeomorphIio.{u} :
      AlephOneDownSet.{u} → WithLowerSet (Set.Iio (Ordinal.omega.{u} 1))) =
      alephOneDownSetOrderIsoIio.{u} := rfl

/-- The underlying inverse of `alephOneDownSetHomeomorphIio` is
`alephOneDownSetOrderIsoIio.symm`. -/
@[simp]
theorem coe_alephOneDownSetHomeomorphIio_symm :
    (alephOneDownSetHomeomorphIio.{u}.symm :
      WithLowerSet (Set.Iio (Ordinal.omega.{u} 1)) → AlephOneDownSet.{u}) =
      alephOneDownSetOrderIsoIio.{u}.symm := rfl

/-- `alephOneDownSetHomeomorphIio` sends `AlephOneDownSet.ofOrdinal o ho` to
`WithLowerSet.toLowerSet ⟨o, ho⟩`. -/
@[simp, grind =]
theorem alephOneDownSetHomeomorphIio_ofOrdinal
    (o : Ordinal.{u}) (ho : o < Ordinal.omega.{u} 1) :
    alephOneDownSetHomeomorphIio (AlephOneDownSet.ofOrdinal o ho) =
      WithLowerSet.toLowerSet ⟨o, Set.mem_Iio.mpr ho⟩ := by
  apply WithLowerSet.ofLowerSet.injective
  change (⟨(AlephOneDownSet.ofOrdinal o ho).toOrdinal, _⟩ : Set.Iio (Ordinal.omega.{u} 1)) =
    ⟨o, Set.mem_Iio.mpr ho⟩
  ext
  exact AlephOneDownSet.toOrdinal_ofOrdinal o ho

/-- `alephOneDownSetHomeomorphIio.symm` sends `WithLowerSet.toLowerSet ⟨o, ho⟩` to
`AlephOneDownSet.ofOrdinal o ho`. -/
@[simp, grind =]
theorem alephOneDownSetHomeomorphIio_symm_toLowerSet
    (o : Ordinal.{u}) (ho : o ∈ Set.Iio (Ordinal.omega.{u} 1)) :
    alephOneDownSetHomeomorphIio.symm (WithLowerSet.toLowerSet ⟨o, ho⟩) =
      AlephOneDownSet.ofOrdinal o (Set.mem_Iio.mp ho) := rfl

/-- `alephOneDownSetHomeomorphIio` preserves and reflects `≤`. -/
@[grind =]
theorem alephOneDownSetHomeomorphIio_le_iff {α β : AlephOneDownSet.{u}} :
    alephOneDownSetHomeomorphIio α ≤ alephOneDownSetHomeomorphIio β ↔ α ≤ β :=
  alephOneDownSetOrderIsoIio.le_iff_le

/-- `alephOneDownSetHomeomorphIio` preserves and reflects `<`. -/
@[grind =]
theorem alephOneDownSetHomeomorphIio_lt_iff {α β : AlephOneDownSet.{u}} :
    alephOneDownSetHomeomorphIio α < alephOneDownSetHomeomorphIio β ↔ α < β :=
  alephOneDownSetOrderIsoIio.lt_iff_lt

end Papers.arxiv_2509_00032

end
