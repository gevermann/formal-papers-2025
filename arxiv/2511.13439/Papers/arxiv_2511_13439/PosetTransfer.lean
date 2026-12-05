module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Klanderman, Chloe Lewis, Harlea
   Monson, Koki Shibata, Danika Van Niel, "Characterizing Transfer Systems for Non-Abelian
   Groups", arXiv:2511.13439 (v2), https://arxiv.org/abs/2511.13439v2. Original paper copyright
   (c) 2025-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Algebra.Group.Subgroup.Order
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Order.CompleteLattice.Defs
public import Mathlib.Order.Irreducible
public import Mathlib.Order.ModularLattice
public import Mathlib.SetTheory.Cardinal.NatCard

import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.SetLike.Fintype
import Mathlib.Order.Preorder.Finite

/-!
# Poset Transfer Systems, Modularity, Short Edges, and the Subgroup Conjugacy Poset

This module establishes the order-theoretic and subgroup-lattice foundations for transfer systems
on finite groups:

1. **Poset transfer systems and bottom-vertex removal**: `PosetTransferSystem`, its complete
   lattice structure, meet-semilattice specialization `PosetTransferSystem.ofSemilatticeInf`,
   and the order isomorphism `PosetTransferSystem.removeBotOrderIso` removing the bottom element
   of a bounded-below lattice.
2. **Modularity, pentagon avoidance, and short edges**: `EmbedsPentagon`, Dedekind's pentagon
   characterization `isModularLattice_iff_not_embedsPentagon`, preservation of covering relations
   under restriction in modular lattices `inf_covBy_of_covBy_of_le_of_not_le`, modularity of
   abelian subgroup lattices `isModularLattice_subgroup_of_commGroup`, and subgroup short edges
   `IsShortEdge`.
3. **Meet-irreducible subgroups, conjugacy poset, and lossless groups**: `IsMeetIrreducible` and
   its equivalence with `InfIrred` and unique short-edge covers, the conjugacy action on
   meet-irreducible subgroups, the subconjugacy poset `ConjClass G`, and `IsLossless` / `IsLossy`.

## Main declarations

- `Papers.arxiv_2511_13439.PosetTransferSystem`,
  `Papers.arxiv_2511_13439.PosetTransferSystem.ofSemilatticeInf`,
  `Papers.arxiv_2511_13439.PosetTransferSystem.restrict_inf`,
  `Papers.arxiv_2511_13439.noBotLattice`,
  `Papers.arxiv_2511_13439.PosetTransferSystem.removeBotOrderIso`
- `Papers.arxiv_2511_13439.EmbedsPentagon`,
  `Papers.arxiv_2511_13439.isModularLattice_iff_not_embedsPentagon`,
  `Papers.arxiv_2511_13439.inf_covBy_of_covBy_of_le_of_not_le`,
  `Papers.arxiv_2511_13439.isModularLattice_subgroup_of_commGroup`,
  `Papers.arxiv_2511_13439.IsShortEdge`,
  `Papers.arxiv_2511_13439.IsShortEdge.inf_of_le_of_not_le`
- `Papers.arxiv_2511_13439.IsMeetIrreducible`,
  `Papers.arxiv_2511_13439.isMeetIrreducible_iff_infIrred`,
  `Papers.arxiv_2511_13439.isMeetIrreducible_of_isCoatom`,
  `Papers.arxiv_2511_13439.isMeetIrreducible_iff_existsUnique_isShortEdge`,
  `Papers.arxiv_2511_13439.ConjClass`, `Papers.arxiv_2511_13439.mkConjClass`,
  `Papers.arxiv_2511_13439.IsLossless`, `Papers.arxiv_2511_13439.IsLossy`,
  `Papers.arxiv_2511_13439.isLossless_of_commGroup`

## Source correspondence

- `Characterizing_Transfer_Systems_for_Non_Abelian_Groups.tex`
  (arXiv:2511.13439v2):
  - Modularity and pentagon $N_5$ (`\label{fig: nonmod lattice}`, lines 124–145):
    `EmbedsPentagon`, `isModularLattice_iff_not_embedsPentagon`,
    `isModularLattice_subgroup_of_commGroup`.
  - `\label{def: covering relation}` and modular short-edge restriction (lines 147–154):
    `IsShortEdge`, `inf_covBy_of_covBy_of_le_of_not_le`, `IsShortEdge.inf_of_le_of_not_le`.
  - Lossless and lossy groups (`[Lossless, Definition 2.6]`, lines 173–178):
    `IsLossless`, `IsLossy`, `isLossless_of_commGroup`, `ConjClass`.
  - Meet-irreducible subgroups (lines 612–626): `IsMeetIrreducible`,
    `isMeetIrreducible_iff_infIrred`, `isMeetIrreducible_of_isCoatom`,
    `isMeetIrreducible_iff_existsUnique_isShortEdge`.
  - `\label{lem: remove vertex}` (lines 629–631): `noBotLattice`,
    `PosetTransferSystem.removeBotOrderIso`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_13439

open scoped Pointwise

/-! ### 1. Poset Transfer Systems and Bottom-Vertex Removal -/

/-- A transfer system on a partially ordered set `P`: a reflexive, transitive subrelation of `≤`
closed under pullbacks to maximal lower bounds. -/
@[ext]
structure PosetTransferSystem (P : Type*) [PartialOrder P] where
  /-- The binary transfer relation on `P`. -/
  rel : P → P → Prop
  /-- Every transfer edge respects the underlying partial order. -/
  le_of_rel : ∀ {x y : P}, rel x y → x ≤ y
  /-- Reflexivity of the transfer relation. -/
  refl : ∀ x : P, rel x x
  /-- Transitivity (composition) of the transfer relation. -/
  trans : ∀ {x y z : P}, rel x y → rel y z → rel x z
  /-- Closure under restriction to any maximal lower bound of `x` and `z`. -/
  restrict_maximal : ∀ {x y z w : P}, rel x y → z ≤ y →
    Maximal (fun u ↦ u ≤ x ∧ u ≤ z) w → rel w z

/-- In a meet-semilattice, the unique maximal lower bound of `x` and `z` is `x ⊓ z`. -/
theorem maximal_le_and_le_iff {P : Type*} [SemilatticeInf P] {x z w : P} :
    Maximal (fun u ↦ u ≤ x ∧ u ≤ z) w ↔ w = x ⊓ z := by
  constructor
  · rintro ⟨⟨hwx, hwz⟩, hmax⟩
    exact le_antisymm (le_inf hwx hwz) (hmax ⟨inf_le_left, inf_le_right⟩ (le_inf hwx hwz))
  · rintro rfl
    exact ⟨⟨inf_le_left, inf_le_right⟩, fun _ hu _ ↦ le_inf hu.1 hu.2⟩

/-- When the bottom element of a lattice `P` is meet-irreducible, removing `⊥` leaves a
lattice. -/
@[instance_reducible]
def noBotLattice {P : Type*} [Lattice P] [OrderBot P] (h_irred : InfIrred (⊥ : P)) :
    Lattice {x : P // x ≠ ⊥} :=
  Subtype.lattice
    (fun _ _ hx _ hxy ↦ hx (le_bot_iff.mp (hxy ▸ le_sup_left)))
    (fun _ _ hx hy hxy ↦ (h_irred.2 hxy).elim hx hy)

/-- Join in `noBotLattice` agrees with join in the ambient lattice `P`. -/
theorem noBotLattice_sup {P : Type*} [Lattice P] [OrderBot P] (h_irred : InfIrred (⊥ : P))
    (x y : {x : P // x ≠ ⊥}) :
    let _ := noBotLattice h_irred
    ((x ⊔ y : {x : P // x ≠ ⊥}) : P) = (x : P) ⊔ (y : P) := rfl

/-- Meet in `noBotLattice` agrees with meet in the ambient lattice `P`. -/
theorem noBotLattice_inf {P : Type*} [Lattice P] [OrderBot P] (h_irred : InfIrred (⊥ : P))
    (x y : {x : P // x ≠ ⊥}) :
    let _ := noBotLattice h_irred
    ((x ⊓ y : {x : P // x ≠ ⊥}) : P) = (x : P) ⊓ (y : P) := rfl

namespace PosetTransferSystem

section PartialOrder

variable {P : Type*} [PartialOrder P]

/-- Inclusion ordering on `PosetTransferSystem P`. -/
instance instPartialOrder : PartialOrder (PosetTransferSystem P) where
  le T₁ T₂ := ∀ x y : P, T₁.rel x y → T₂.rel x y
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁₂ h₂₃ x y h := h₂₃ x y (h₁₂ x y h)
  le_antisymm _ _ h₁₂ h₂₁ := by ext x y; exact ⟨h₁₂ x y, h₂₁ x y⟩

/-- Definitional expansion of `≤` on `PosetTransferSystem P`. -/
theorem le_def {T₁ T₂ : PosetTransferSystem P} :
    (T₁ ≤ T₂) = (∀ x y : P, T₁.rel x y → T₂.rel x y) := rfl

@[simp, grind =]
theorem le_iff {T₁ T₂ : PosetTransferSystem P} :
    T₁ ≤ T₂ ↔ ∀ x y : P, T₁.rel x y → T₂.rel x y := Iff.rfl

/-- Pointwise intersection of a family of poset transfer systems. -/
instance instInfSet : InfSet (PosetTransferSystem P) where
  sInf S :=
    { rel := fun x y ↦ x ≤ y ∧ ∀ T ∈ S, T.rel x y
      le_of_rel := fun h ↦ h.1
      refl := fun x ↦ ⟨le_rfl, fun T _ ↦ T.refl x⟩
      trans := fun h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, fun T hT ↦ T.trans (h₁.2 T hT) (h₂.2 T hT)⟩
      restrict_maximal := fun hxy hzy hw ↦
        ⟨hw.1.2, fun T hT ↦ T.restrict_maximal (hxy.2 T hT) hzy hw⟩ }

/-- Complete lattice structure on `PosetTransferSystem P`. -/
instance instCompleteLattice : CompleteLattice (PosetTransferSystem P) where
  bot :=
    { rel := fun x y ↦ x = y
      le_of_rel := le_of_eq
      refl := fun _ ↦ rfl
      trans := Eq.trans
      restrict_maximal := fun hxy hzy hw ↦ by
        subst hxy; exact le_antisymm hw.1.2 (hw.2 ⟨hzy, le_rfl⟩ hw.1.2) }
  bot_le _ _ _ h := h ▸ PosetTransferSystem.refl _ _
  top :=
    { rel := fun x y ↦ x ≤ y, le_of_rel := id, refl := le_refl, trans := le_trans,
      restrict_maximal := fun _ _ hw ↦ hw.1.2 }
  le_top T _ _ h := T.le_of_rel h
  inf T₁ T₂ :=
    { rel := fun x y ↦ T₁.rel x y ∧ T₂.rel x y, le_of_rel := fun h ↦ T₁.le_of_rel h.1,
      refl := fun x ↦ ⟨T₁.refl x, T₂.refl x⟩,
      trans := fun h₁ h₂ ↦ ⟨T₁.trans h₁.1 h₂.1, T₂.trans h₁.2 h₂.2⟩,
      restrict_maximal := fun hxy hzy hw ↦
        ⟨T₁.restrict_maximal hxy.1 hzy hw, T₂.restrict_maximal hxy.2 hzy hw⟩ }
  inf_le_left _ _ _ _ h := h.1
  inf_le_right _ _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ x y h := ⟨h₁ x y h, h₂ x y h⟩
  __ := completeLatticeOfInf (PosetTransferSystem P) fun S ↦
    ⟨fun _ hT _ _ h ↦ h.2 _ hT,
      fun T hT _ _ h ↦ And.intro (T.le_of_rel h) (fun U hU ↦ hT hU _ _ h)⟩

@[simp, grind =] theorem bot_rel (x y : P) : (⊥ : PosetTransferSystem P).rel x y ↔ x = y := Iff.rfl
@[simp, grind =] theorem top_rel (x y : P) : (⊤ : PosetTransferSystem P).rel x y ↔ x ≤ y := Iff.rfl
@[simp, grind =] theorem inf_rel (T₁ T₂ : PosetTransferSystem P) (x y : P) :
    (T₁ ⊓ T₂).rel x y ↔ T₁.rel x y ∧ T₂.rel x y := Iff.rfl
@[simp, grind =] theorem sInf_rel (S : Set (PosetTransferSystem P)) (x y : P) :
    (sInf S).rel x y ↔ x ≤ y ∧ ∀ T ∈ S, T.rel x y := Iff.rfl

/-- Evaluation of `sInf` on a nonempty family of poset transfer systems. -/
theorem sInf_rel_of_nonempty {S : Set (PosetTransferSystem P)} (hS : S.Nonempty) (x y : P) :
    (sInf S).rel x y ↔ ∀ T ∈ S, T.rel x y := by
  obtain ⟨T₀, hT₀⟩ := hS; exact ⟨fun h ↦ h.2, fun h ↦ ⟨T₀.le_of_rel (h T₀ hT₀), h⟩⟩

end PartialOrder

section SemilatticeInf

variable {P : Type*} [SemilatticeInf P]

/-- Constructor for `PosetTransferSystem` on a meet-semilattice using meet-restriction. -/
def ofSemilatticeInf (rel : P → P → Prop) (le_of_rel : ∀ {x y : P}, rel x y → x ≤ y)
    (refl : ∀ x : P, rel x x) (trans : ∀ {x y z : P}, rel x y → rel y z → rel x z)
    (restrict_inf : ∀ {x y z : P}, rel x y → z ≤ y → rel (x ⊓ z) z) :
    PosetTransferSystem P where
  rel := rel
  le_of_rel := le_of_rel
  refl := refl
  trans := trans
  restrict_maximal := fun hxy hzy hw ↦ by
    rw [maximal_le_and_le_iff.mp hw]; exact restrict_inf hxy hzy

@[simp, grind =]
theorem ofSemilatticeInf_rel (rel : P → P → Prop) (le_of_rel : ∀ {x y : P}, rel x y → x ≤ y)
    (refl : ∀ x : P, rel x x) (trans : ∀ {x y z : P}, rel x y → rel y z → rel x z)
    (restrict_inf : ∀ {x y z : P}, rel x y → z ≤ y → rel (x ⊓ z) z) (x y : P) :
    (ofSemilatticeInf rel le_of_rel refl trans restrict_inf).rel x y ↔ rel x y := Iff.rfl

/-- Meet-restriction property of a poset transfer system on a meet-semilattice. -/
theorem restrict_inf (T : PosetTransferSystem P) {x y z : P} (hxy : T.rel x y) (hzy : z ≤ y) :
    T.rel (x ⊓ z) z :=
  T.restrict_maximal hxy hzy (maximal_le_and_le_iff.mpr rfl)

end SemilatticeInf

/-- Order isomorphism between poset transfer systems on a bounded-below lattice `P` containing
all edges out of `⊥` and poset transfer systems on `P \ {⊥}`. -/
def removeBotOrderIso (P : Type*) [Lattice P] [OrderBot P] :
    {T : PosetTransferSystem P // ∀ a : P, T.rel ⊥ a} ≃o
      PosetTransferSystem {x : P // x ≠ ⊥} where
  toFun T :=
    { rel := fun u v ↦ T.1.rel u.1 v.1, le_of_rel := fun h ↦ T.1.le_of_rel h,
      refl := fun u ↦ T.1.refl u.1, trans := fun h₁ h₂ ↦ T.1.trans h₁ h₂,
      restrict_maximal := fun {u _ w z} huv hwv hz ↦ by
        by_cases hinf : u.1 ⊓ w.1 = ⊥
        · exact (z.2 (le_bot_iff.mp ((le_inf hz.1.1 hz.1.2).trans_eq hinf))).elim
        · have hzw : z.1 = u.1 ⊓ w.1 := le_antisymm (le_inf hz.1.1 hz.1.2)
            (hz.2 (y := ⟨u.1 ⊓ w.1, hinf⟩) ⟨inf_le_left, inf_le_right⟩ (le_inf hz.1.1 hz.1.2))
          rw [hzw]; exact T.1.restrict_inf huv hwv }
  invFun T' :=
    ⟨ofSemilatticeInf
        (fun x y ↦ x ≤ y ∧ ∀ (hx : x ≠ ⊥) (hy : y ≠ ⊥), T'.rel ⟨x, hx⟩ ⟨y, hy⟩)
        (fun h ↦ h.1) (fun x ↦ ⟨le_rfl, fun hx _ ↦ T'.refl ⟨x, hx⟩⟩)
        (fun hxy hyz ↦ ⟨hxy.1.trans hyz.1, fun hx hz ↦
          T'.trans (hxy.2 hx (fun h ↦ hx (le_bot_iff.mp (h ▸ hxy.1))))
            (hyz.2 (fun h ↦ hx (le_bot_iff.mp (h ▸ hxy.1))) hz)⟩)
        (fun {x y z} hxy hzy ↦ ⟨inf_le_right, fun hxz hz ↦ T'.restrict_maximal
          (hxy.2 (fun h ↦ hxz (le_bot_iff.mp (h ▸ inf_le_left)))
            (fun h ↦ hz (le_bot_iff.mp (h ▸ hzy))))
          hzy ⟨⟨inf_le_left, inf_le_right⟩, fun _ hu _ ↦ le_inf hu.1 hu.2⟩⟩),
      fun _ ↦ ⟨bot_le, fun h _ ↦ (h rfl).elim⟩⟩
  left_inv T := by
    apply Subtype.ext; ext x y
    refine ⟨fun ⟨hxy, hrel⟩ ↦ ?_, fun hrel ↦ ⟨T.1.le_of_rel hrel, fun _ _ ↦ hrel⟩⟩
    by_cases hx : x = ⊥
    · subst hx; exact T.2 y
    · exact hrel hx fun h ↦ hx (le_bot_iff.mp (h ▸ hxy))
  right_inv T' := by ext u v; exact ⟨fun h ↦ h.2 u.2 v.2, fun h ↦ ⟨T'.le_of_rel h, fun _ _ ↦ h⟩⟩
  map_rel_iff' {T₁ T₂} := by
    refine ⟨fun h x y hrel ↦ ?_, fun h u v hrel ↦ h u.1 v.1 hrel⟩
    by_cases hx : x = ⊥
    · subst hx; exact T₂.2 y
    · exact h ⟨x, hx⟩ ⟨y, fun hbot ↦ hx (le_bot_iff.mp (hbot ▸ T₁.1.le_of_rel hrel))⟩ hrel

@[simp, grind =]
theorem removeBotOrderIso_apply_rel {P : Type*} [Lattice P] [OrderBot P]
    (T : {T : PosetTransferSystem P // ∀ a : P, T.rel ⊥ a}) (u v : {x : P // x ≠ ⊥}) :
    (removeBotOrderIso P T).rel u v ↔ T.1.rel u.1 v.1 := Iff.rfl

@[simp, grind =]
theorem removeBotOrderIso_symm_apply_rel {P : Type*} [Lattice P] [OrderBot P]
    (T' : PosetTransferSystem {x : P // x ≠ ⊥}) (x y : P) :
    ((removeBotOrderIso P).symm T').1.rel x y ↔
      x ≤ y ∧ ∀ (hx : x ≠ ⊥) (hy : y ≠ ⊥), T'.rel ⟨x, hx⟩ ⟨y, hy⟩ := Iff.rfl

end PosetTransferSystem

/-! ### 2. Modularity, the Pentagon `N₅`, and Short-Edge Restriction -/

/-- A lattice `L` embeds the pentagon `N₅` if there exist elements `o < b < a < i` and
`o < c < i` such that `b ⊔ c = i` and `a ⊓ c = o`. -/
def EmbedsPentagon (L : Type*) [Lattice L] : Prop :=
  ∃ o b a c i : L, o < b ∧ b < a ∧ a < i ∧ o < c ∧ c < i ∧ b ⊔ c = i ∧ a ⊓ c = o

/-- Definitional equation for `EmbedsPentagon`. -/
theorem embedsPentagon_def (L : Type*) [Lattice L] :
    EmbedsPentagon L =
      (∃ o b a c i : L, o < b ∧ b < a ∧ a < i ∧ o < c ∧ c < i ∧ b ⊔ c = i ∧ a ⊓ c = o) := rfl

@[simp, grind =]
theorem embedsPentagon_iff (L : Type*) [Lattice L] :
    EmbedsPentagon L ↔
      ∃ o b a c i : L, o < b ∧ b < a ∧ a < i ∧ o < c ∧ c < i ∧ b ⊔ c = i ∧ a ⊓ c = o := Iff.rfl

/-- Dedekind's pentagon theorem: a lattice is modular if and only if it does not embed `N₅`. -/
theorem isModularLattice_iff_not_embedsPentagon {L : Type*} [Lattice L] :
    IsModularLattice L ↔ ¬ EmbedsPentagon L := by
  constructor
  · rintro hmod ⟨o, b, a, c, i, hob, hba, hai, _, _, hbc, hac⟩
    have hm : (b ⊔ c) ⊓ a = b ⊔ c ⊓ a := @sup_inf_assoc_of_le L _ hmod b c a hba.le
    rw [hbc, inf_of_le_right hai.le, inf_comm c a, hac, sup_of_le_left hob.le] at hm
    exact hba.ne hm.symm
  · intro hno
    refine ⟨fun {x} y z hxz ↦ ?_⟩
    by_contra hlt
    have hle : x ⊔ y ⊓ z ≤ (x ⊔ y) ⊓ z :=
      sup_le (le_inf le_sup_left hxz) (le_inf (inf_le_left.trans le_sup_right) inf_le_right)
    have hba : x ⊔ y ⊓ z < (x ⊔ y) ⊓ z := lt_of_le_not_ge hle hlt
    refine hno ⟨y ⊓ z, x ⊔ y ⊓ z, (x ⊔ y) ⊓ z, y, x ⊔ y, ?_, hba, ?_, ?_, ?_, ?_, ?_⟩
    · refine lt_of_le_of_ne le_sup_right fun heq ↦ hba.ne ?_
      have hx : x ≤ y := (le_sup_left.trans heq.symm.le).trans inf_le_left
      rw [← heq, sup_of_le_right hx]
    · refine lt_of_le_of_ne inf_le_left fun heq ↦ hba.ne ?_
      have hyz : y ≤ z := le_sup_right.trans (heq.symm.le.trans inf_le_right)
      rw [inf_of_le_left hyz, heq]
    · refine lt_of_le_of_ne inf_le_left fun heq ↦ hba.ne ?_
      have hyz : y ≤ z := heq.symm.le.trans inf_le_right
      rw [inf_of_le_left (sup_le hxz hyz), inf_of_le_left hyz]
    · refine lt_of_le_of_ne le_sup_right fun heq ↦ hba.not_ge ?_
      rw [← heq]; exact le_sup_right
    · rw [sup_assoc, sup_of_le_right (inf_le_left : y ⊓ z ≤ y)]
    · rw [inf_assoc, inf_comm z y, inf_of_le_right (inf_le_left.trans le_sup_right)]

/-- In a modular lattice, restricting a covering edge `x ⋖ y` along `z ≤ y` with `¬ z ≤ x`
produces a covering edge `x ⊓ z ⋖ z`. -/
theorem inf_covBy_of_covBy_of_le_of_not_le {L : Type*} [Lattice L] [IsModularLattice L]
    {x y z : L} (hxy : x ⋖ y) (hzy : z ≤ y) (hnzx : ¬ z ≤ x) : x ⊓ z ⋖ z := by
  have hlt : x < x ⊔ z := left_lt_sup.mpr hnzx
  have hsup : x ⊔ z = y := (sup_le hxy.le hzy).eq_of_not_lt fun h ↦ hxy.2 hlt h
  rw [← hsup] at hxy
  exact inf_covBy_of_covBy_sup_left hxy

/-- The subgroup lattice of a commutative group is modular. -/
theorem isModularLattice_subgroup_of_commGroup (G : Type*) [CommGroup G] :
    IsModularLattice (Subgroup G) :=
  inferInstance

/-- A short edge in the subgroup lattice of `G` is a covering relation `K ⋖ H`. -/
def IsShortEdge {G : Type*} [Group G] (K H : Subgroup G) : Prop := K ⋖ H

/-- Definitional equation for `IsShortEdge`. -/
theorem isShortEdge_def {G : Type*} [Group G] (K H : Subgroup G) :
    IsShortEdge K H = (K ⋖ H) := rfl

@[simp, grind =]
theorem isShortEdge_iff {G : Type*} [Group G] {K H : Subgroup G} :
    IsShortEdge K H ↔ K ⋖ H := Iff.rfl

/-- When the subgroup lattice of `G` is modular, restricting a short edge `K ⋖ H` along `L ≤ H`
with `¬ L ≤ K` yields a short edge `K ⊓ L ⋖ L`. -/
theorem IsShortEdge.inf_of_le_of_not_le {G : Type*} [Group G] [IsModularLattice (Subgroup G)]
    {K H L : Subgroup G} (hKH : IsShortEdge K H) (hLH : L ≤ H) (hnLK : ¬ L ≤ K) :
    IsShortEdge (K ⊓ L) L :=
  inf_covBy_of_covBy_of_le_of_not_le hKH hLH hnLK

/-! ### 3. Meet-Irreducible Subgroups, Conjugacy Poset, and Lossless Groups -/

/-- A subgroup `H < ⊤` is meet-irreducible if it is not the intersection of two distinct
proper subgroups strictly containing `H`. -/
def IsMeetIrreducible {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  H < ⊤ ∧ ¬ ∃ K L : Subgroup G, K ≠ L ∧ H < K ∧ K < ⊤ ∧ H < L ∧ L < ⊤ ∧ K ⊓ L = H

/-- Definitional equation for `IsMeetIrreducible`. -/
theorem isMeetIrreducible_def {G : Type*} [Group G] (H : Subgroup G) :
    IsMeetIrreducible H =
      (H < ⊤ ∧ ¬ ∃ K L : Subgroup G, K ≠ L ∧ H < K ∧ K < ⊤ ∧ H < L ∧ L < ⊤ ∧ K ⊓ L = H) := rfl

@[simp, grind =]
theorem isMeetIrreducible_iff_infIrred {G : Type*} [Group G] {H : Subgroup G} :
    IsMeetIrreducible H ↔ InfIrred H := by
  constructor
  · rintro ⟨hH, hno⟩
    refine ⟨fun hmax ↦ hH.ne (top_le_iff.mp (hmax le_top)), fun K L hKL ↦ ?_⟩
    by_contra hne
    push Not at hne
    have hK_top : K ≠ ⊤ := fun htop ↦ hne.2 (by rw [← hKL, htop, top_inf_eq])
    have hL_top : L ≠ ⊤ := fun htop ↦ hne.1 (by rw [← hKL, htop, inf_top_eq])
    have hKL_ne : K ≠ L := fun hEq ↦ hne.1 (by rw [← hKL, hEq, inf_idem])
    exact hno ⟨K, L, hKL_ne, lt_of_le_of_ne (hKL ▸ inf_le_left) (Ne.symm hne.1),
      lt_top_iff_ne_top.mpr hK_top, lt_of_le_of_ne (hKL ▸ inf_le_right) (Ne.symm hne.2),
      lt_top_iff_ne_top.mpr hL_top, hKL⟩
  · rintro ⟨hmax, hirr⟩
    refine ⟨lt_top_iff_ne_top.mpr fun htop ↦ hmax (htop ▸ isMax_top), ?_⟩
    rintro ⟨K, L, _, hHK, _, hHL, _, hKL⟩
    rcases hirr hKL with hEq | hEq
    · exact hHK.ne hEq.symm
    · exact hHL.ne hEq.symm

/-- Every maximal subgroup (coatom of `Subgroup G`) is meet-irreducible. -/
theorem isMeetIrreducible_of_isCoatom {G : Type*} [Group G] {H : Subgroup G}
    (hH : IsCoatom H) : IsMeetIrreducible H := by
  rw [isMeetIrreducible_iff_infIrred]
  refine ⟨fun hmax ↦ hH.1 (top_le_iff.mp (hmax le_top)), fun K L hKL ↦ ?_⟩
  by_contra! hne
  have hK : K = ⊤ := hH.2 K (lt_of_le_of_ne (hKL ▸ inf_le_left) hne.1.symm)
  have hL : L = ⊤ := hH.2 L (lt_of_le_of_ne (hKL ▸ inf_le_right) hne.2.symm)
  exact hH.1 (by rw [← hKL, hK, hL, inf_idem])

private lemma exists_covBy_le_of_lt {G : Type*} [Group G] [Finite G] {H M : Subgroup G}
    (hHM : H < M) : ∃ K : Subgroup G, H ⋖ K ∧ K ≤ M := by
  induction M using WellFoundedLT.induction with
  | ind M ih =>
    by_cases h : ∃ N : Subgroup G, H < N ∧ N < M
    · obtain ⟨N, hHN, hNM⟩ := h
      obtain ⟨K, hKcov, hKN⟩ := ih N hNM hHN
      exact ⟨K, hKcov, hKN.trans hNM.le⟩
    · push Not at h
      exact ⟨M, ⟨hHM, fun N hHN hNM ↦ h N hHN hNM⟩, le_rfl⟩

/-- In a finite group, a proper subgroup `H < ⊤` is meet-irreducible if and only if it is the
source of a unique short edge in `Subgroup G`. -/
theorem isMeetIrreducible_iff_existsUnique_isShortEdge {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} (hH : H < ⊤) :
    IsMeetIrreducible H ↔ ∃! K : Subgroup G, IsShortEdge H K := by
  rw [isMeetIrreducible_iff_infIrred]
  constructor
  · intro h_irred
    obtain ⟨K, hHK, _⟩ := exists_covBy_le_of_lt hH
    refine ⟨K, hHK, fun L (hHL : H ⋖ L) ↦ ?_⟩
    have hKL_eq : K ⊓ L = K := by
      by_contra hne
      have hlt : K ⊓ L < K := lt_of_le_of_ne inf_le_left hne
      have hle : H ≤ K ⊓ L := le_inf hHK.lt.le hHL.lt.le
      have hinf_eq : K ⊓ L = H :=
        eq_of_le_of_not_lt' hle fun hgt ↦ hHK.2 hgt hlt
      rcases h_irred.2 hinf_eq with rfl | rfl
      · exact hHK.lt.false
      · exact hHL.lt.false
    have hK_le_L : K ≤ L := inf_eq_left.mp hKL_eq
    exact (eq_of_le_of_not_lt hK_le_L fun hKL ↦ hHL.2 hHK.lt hKL).symm
  · rintro ⟨K, hHK, huniq⟩
    refine ⟨fun hmax ↦ hH.ne (top_le_iff.mp (hmax le_top)), fun M₁ M₂ hinf ↦ ?_⟩
    by_contra! hne
    obtain ⟨K₁, hK₁, hK₁M₁⟩ :=
      exists_covBy_le_of_lt (lt_of_le_of_ne (hinf ▸ inf_le_left) hne.1.symm)
    obtain ⟨K₂, hK₂, hK₂M₂⟩ :=
      exists_covBy_le_of_lt (lt_of_le_of_ne (hinf ▸ inf_le_right) hne.2.symm)
    have h₁ : K₁ = K := huniq K₁ hK₁
    have h₂ : K₂ = K := huniq K₂ hK₂
    exact hHK.lt.not_ge ((le_inf (h₁ ▸ hK₁M₁) (h₂ ▸ hK₂M₂)).trans hinf.le)

private lemma conjAct_smul_top {G : Type*} [Group G] (g : ConjAct G) :
    g • (⊤ : Subgroup G) = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ ⟨g⁻¹ • x, trivial, smul_inv_smul g x⟩

/-- Conjugation preserves meet-irreducibility of subgroups. -/
theorem infIrred_conjAct_smul {G : Type*} [Group G] (g : ConjAct G) {H : Subgroup G}
    (hH : InfIrred H) : InfIrred (g • H) := by
  refine ⟨fun hmax ↦ hH.1 ?_, fun K L hKL ↦ ?_⟩
  · have htop : g • H = ⊤ := top_le_iff.mp (hmax le_top)
    have hHtop : H = ⊤ := by rw [← inv_smul_smul g H, htop, conjAct_smul_top]
    exact hHtop ▸ isMax_top
  · have hinv : (g⁻¹ • K) ⊓ (g⁻¹ • L) = H := by rw [← Subgroup.smul_inf, hKL, inv_smul_smul]
    rcases hH.2 hinv with hEq | hEq
    · left; rw [← smul_inv_smul g K, hEq]
    · right; rw [← smul_inv_smul g L, hEq]

/-- Scoped conjugation action of `ConjAct G` on meet-irreducible subgroups of `G`. -/
scoped instance instMulActionConjActInfIrred (G : Type*) [Group G] :
    MulAction (ConjAct G) {H : Subgroup G // InfIrred H} where
  smul g H := ⟨g • H.1, infIrred_conjAct_smul g H.2⟩
  one_smul H := Subtype.ext (one_smul (ConjAct G) H.1)
  mul_smul g₁ g₂ H := Subtype.ext (mul_smul g₁ g₂ H.1)

/-- Coercion rule for `ConjAct G` acting on `{H : Subgroup G // InfIrred H}`. -/
@[scoped simp]
theorem val_conjAct_smul_infIrred {G : Type*} [Group G] (g : ConjAct G)
    (H : {H : Subgroup G // InfIrred H}) :
    ((g • H : {H : Subgroup G // InfIrred H}) : Subgroup G) = g • (H : Subgroup G) := rfl

/-- The type of conjugacy classes of subgroups of `G`. -/
def ConjClass (G : Type*) [Group G] : Type _ :=
  MulAction.orbitRel.Quotient (ConjAct G) (Subgroup G)

/-- The canonical projection sending a subgroup `H ≤ G` to its conjugacy class. -/
def mkConjClass {G : Type*} [Group G] (H : Subgroup G) : ConjClass G := Quotient.mk'' H

namespace ConjClass

variable {G : Type*} [Group G]

/-- Surjectivity of `mkConjClass`. -/
theorem mkConjClass_surjective : Function.Surjective (mkConjClass (G := G)) :=
  Quotient.mk''_surjective

/-- Every conjugacy class of subgroups has a representative subgroup. -/
theorem exists_rep (c : ConjClass G) : ∃ H : Subgroup G, mkConjClass H = c :=
  Quotient.exists_rep c

/-- A chosen representative subgroup in a conjugacy class `c`. -/
noncomputable def rep (c : ConjClass G) : Subgroup G := Classical.choose (exists_rep c)

@[simp]
theorem mkConjClass_rep (c : ConjClass G) : mkConjClass (rep c) = c :=
  Classical.choose_spec (exists_rep c)

@[simp]
theorem mkConjClass_smul (g : ConjAct G) (H : Subgroup G) :
    mkConjClass (g • H) = mkConjClass H :=
  Quotient.eq''.mpr ⟨g, rfl⟩

/-- Conjugating a subgroup by an element of `G` preserves its conjugacy class. -/
theorem mkConjClass_toConjAct_smul (g : G) (H : Subgroup G) :
    mkConjClass (ConjAct.toConjAct g • H) = mkConjClass H :=
  mkConjClass_smul (ConjAct.toConjAct g) H

/-- Two subgroups have the same conjugacy class if and only if they are conjugate. -/
theorem mkConjClass_eq_iff {K H : Subgroup G} :
    mkConjClass K = mkConjClass H ↔ ∃ g : G, ConjAct.toConjAct g • K = H := by
  change (Quotient.mk'' K : MulAction.orbitRel.Quotient (ConjAct G) (Subgroup G)) =
      Quotient.mk'' H ↔ _
  rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨(ConjAct.ofConjAct g)⁻¹, by rw [map_inv, ConjAct.toConjAct_ofConjAct, inv_smul_smul]⟩
  · rintro ⟨g, rfl⟩
    exact ⟨ConjAct.toConjAct g⁻¹, by rw [map_inv, inv_smul_smul]⟩

/-- Conjugate subgroups have the same cardinality. -/
theorem card_eq_of_mkConjClass_eq {K H : Subgroup G} (h : mkConjClass K = mkConjClass H) :
    Nat.card K = Nat.card H := by
  obtain ⟨g, rfl⟩ := mkConjClass_eq_iff.mp h
  exact Nat.card_congr (Subgroup.equivSMul (ConjAct.toConjAct g) K).toEquiv

/-- For a finite group `G`, the type of subgroup conjugacy classes is finite. -/
instance instFinite [Finite G] : Finite (ConjClass G) :=
  Finite.of_surjective mkConjClass mkConjClass_surjective

/-- Subconjugacy partial order on `ConjClass G` for a finite group `G`. -/
instance instPartialOrder [Finite G] : PartialOrder (ConjClass G) where
  le c₁ c₂ := ∃ K H : Subgroup G, mkConjClass K = c₁ ∧ mkConjClass H = c₂ ∧ K ≤ H
  le_refl c := by obtain ⟨H, rfl⟩ := exists_rep c; exact ⟨H, H, rfl, rfl, le_rfl⟩
  le_trans _ _ _ := by
    rintro ⟨K₁, H₁, rfl, hH₁, h₁⟩ ⟨K₂, H₂, hK₂, rfl, h₂⟩
    obtain ⟨g, hg⟩ := mkConjClass_eq_iff.mp (hH₁.trans hK₂.symm)
    rw [← hg] at h₂
    exact ⟨ConjAct.toConjAct g • K₁, H₂, mkConjClass_toConjAct_smul g K₁, rfl,
      (Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr h₁).trans h₂⟩
  le_antisymm _ _ := by
    rintro ⟨K₁, H₁, rfl, rfl, h₁⟩ ⟨K₂, H₂, hK₂, hH₂, h₂⟩
    have hcard₂ : Nat.card H₁ ≤ Nat.card K₁ := by
      rw [← card_eq_of_mkConjClass_eq hK₂, ← card_eq_of_mkConjClass_eq hH₂]
      exact Subgroup.card_le_of_le h₂
    rw [Subgroup.eq_of_le_of_card_ge h₁ hcard₂]

/-- Definitional expansion of `≤` on `ConjClass G`. -/
theorem le_def [Finite G] {c₁ c₂ : ConjClass G} :
    (c₁ ≤ c₂) = (∃ K H : Subgroup G, mkConjClass K = c₁ ∧ mkConjClass H = c₂ ∧ K ≤ H) := rfl

/-- Characterization of `≤` on `ConjClass G`. -/
theorem le_iff [Finite G] {c₁ c₂ : ConjClass G} :
    c₁ ≤ c₂ ↔ ∃ K H : Subgroup G, mkConjClass K = c₁ ∧ mkConjClass H = c₂ ∧ K ≤ H := Iff.rfl

@[simp]
theorem mkConjClass_le_iff [Finite G] {K H : Subgroup G} :
    mkConjClass K ≤ mkConjClass H ↔ ∃ g : G, ConjAct.toConjAct g • K ≤ H := by
  constructor
  · rintro ⟨K', H', hK', hH', hle⟩
    obtain ⟨g₁, hg₁⟩ := mkConjClass_eq_iff.mp hK'.symm
    obtain ⟨g₂, hg₂⟩ := mkConjClass_eq_iff.mp hH'
    refine ⟨g₂ * g₁, ?_⟩
    rw [map_mul, mul_smul, hg₁, ← hg₂]
    exact Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hle
  · rintro ⟨g, hle⟩
    exact ⟨ConjAct.toConjAct g • K, H, mkConjClass_toConjAct_smul g K, rfl, hle⟩

end ConjClass

/-- A group `G` is lossless if whenever `K ≤ H` and a conjugate `g • K` also lies in `H`,
there is an element `h` in the normalizer of `H` realizing the same conjugate `h • K = g • K`. -/
def IsLossless (G : Type*) [Group G] : Prop :=
  ∀ ⦃K H : Subgroup G⦄ (g : G),
    K ≤ H → ConjAct.toConjAct g • K ≤ H →
      ∃ h ∈ Subgroup.normalizer (H : Set G), ConjAct.toConjAct h • K = ConjAct.toConjAct g • K

/-- Definitional equation for `IsLossless`. -/
theorem isLossless_def (G : Type*) [Group G] :
    IsLossless G =
      (∀ ⦃K H : Subgroup G⦄ (g : G),
        K ≤ H → ConjAct.toConjAct g • K ≤ H →
          ∃ h ∈ Subgroup.normalizer (H : Set G),
            ConjAct.toConjAct h • K = ConjAct.toConjAct g • K) := rfl

@[simp, grind =]
theorem isLossless_iff (G : Type*) [Group G] :
    IsLossless G ↔
      ∀ ⦃K H : Subgroup G⦄ (g : G),
        K ≤ H → ConjAct.toConjAct g • K ≤ H →
          ∃ h ∈ Subgroup.normalizer (H : Set G),
            ConjAct.toConjAct h • K = ConjAct.toConjAct g • K := Iff.rfl

/-- A group is lossy if it is not lossless. -/
def IsLossy (G : Type*) [Group G] : Prop := ¬ IsLossless G

/-- Definitional equation for `IsLossy`. -/
theorem isLossy_def (G : Type*) [Group G] : IsLossy G = ¬ IsLossless G := rfl

@[simp, grind =]
theorem isLossy_iff (G : Type*) [Group G] : IsLossy G ↔ ¬ IsLossless G := Iff.rfl

/-- Every commutative group is lossless. -/
theorem isLossless_of_commGroup (G : Type*) [CommGroup G] : IsLossless G := by
  rw [isLossless_iff]
  intro K H g _ _
  exact ⟨g, Subgroup.mem_normalizer_iff.mpr fun _ ↦ by simp, rfl⟩

end Papers.arxiv_2511_13439
