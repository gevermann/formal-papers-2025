module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, Zurab Janelidze, Graham
   Manuell, "Frobenius reciprocity, modular connections, lattice isomorphism theorem and
   abstract principal ideals", arXiv:2502.06010, https://arxiv.org/abs/2502.06010. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Monad.Cartesian
public import Mathlib.CategoryTheory.Category.GaloisConnection
public import Mathlib.CategoryTheory.Limits.Preorder
public import Mathlib.Order.ModularLattice
public import Papers.arxiv_2502_06010.Connections

import PaperLib.Order.TransferLattice.Defs
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Tactic.TFAE

/-!
# Modular Connections, Equivalences (LM0)--(LM3) / (RM0)--(RM3), and Categorical Form

This module formalizes Section 3 ("Modular connections") and the categorical remark (Section 4,
lines 244--246) of Goswami, Janelidze, and Manuell (`arXiv:2502.06010`).

## Main declarations

- `SatisfiesLM1`, `SatisfiesLM2`, `SatisfiesLM3`, `SatisfiesLM0`, `SatisfiesLM0Eq`:
  Grandis's left modular laws on an adjoint connection or Galois connection `(f, g)`.
- `SatisfiesRM1`, `SatisfiesRM2`, `SatisfiesRM3`, `SatisfiesRM0`, `SatisfiesRM0Eq`:
  Grandis's dual right modular laws on `(f, g)`.
- `IsModularConnection`: Grandis modular connections between bounded lattices (satisfying both
  `(RM0)` and `(LM0)`).
- `satisfiesLM_tfae`, `satisfiesLM_tfae_of_orderTop`,
  `AdjointConnection.satisfiesLM_tfae`, `AdjointConnection.satisfiesLM_tfae_of_orderTop`:
  equivalence of `(LM1)`, `(LM2)`, and `(LM3)` on arbitrary posets, and further equivalence with
  `(LM0)` when `P` has a top element.
- `satisfiesRM_tfae`, `satisfiesRM_tfae_of_orderBot`,
  `AdjointConnection.satisfiesRM_tfae`, `AdjointConnection.satisfiesRM_tfae_of_orderBot`:
  dual equivalence of `(RM1)`, `(RM2)`, `(RM3)`, and (when `Q` has `⊥`) `(RM0)`.
- `satisfiesLM2_iff_isCartesianNatTrans_counit`,
  `satisfiesLM0_iff_isCartesianNatTrans_counit`,
  `satisfiesRM0Eq_iff_isNullary_toMonad`: categorical characterization of `(LM2)` /
  `(LM0)` as cartesianness of the adjunction counit and `(RM0)` as nullarity of the induced
  monad.

## Source correspondence

- `paper.tex`, Section 3 (`Modular connections`, lines 119--156)
  and Section 4 Remark (lines 244--246):
  - Modular connection laws `(RM0)`, `(LM0)` (lines 121--125): `SatisfiesRM0`, `SatisfiesRM0Eq`,
    `SatisfiesLM0`, `SatisfiesLM0Eq`, `IsModularConnection`.
  - First unnumbered Theorem (lines 134--143): `satisfiesLM_tfae`,
    `satisfiesLM_tfae_of_orderTop`, `AdjointConnection.satisfiesLM_tfae`,
    `AdjointConnection.satisfiesLM_tfae_of_orderTop`.
  - Second unnumbered Theorem (lines 147--156): `satisfiesRM_tfae`,
    `satisfiesRM_tfae_of_orderBot`, `AdjointConnection.satisfiesRM_tfae`,
    `AdjointConnection.satisfiesRM_tfae_of_orderBot`.
  - Remark on cartesian counit and nullary monad (lines 244--246):
    `satisfiesLM2_iff_isCartesianNatTrans_counit`,
    `satisfiesLM0_iff_isCartesianNatTrans_counit`,
    `satisfiesRM0Eq_iff_isNullary_toMonad`.

## Formalization Notes

In `paper.tex:149` (statement of `(RM1)`), the existential witness is written `a ∈ P` instead of
`d ∈ Q`; formalized cleanly as `∃ d : Q, b = g d`.
-/

public section

namespace Papers.arxiv_2502_06010

open CategoryTheory CategoryTheory.Limits OrderDual

universe u v

section ModularDefinitions

section

variable {P : Type u} {Q : Type v}

/-- Condition `(LM1)`: the direct image of `f : P → Q` is down-closed, i.e., `c ≤ f b` implies
`c = f a` for some `a : P`. -/
def SatisfiesLM1 [LE Q] (f : P → Q) : Prop :=
  ∀ ⦃c : Q⦄ ⦃b : P⦄, c ≤ f b → ∃ a : P, c = f a

/-- Definitional unfolding of `SatisfiesLM1`. -/
lemma satisfiesLM1_def [LE Q] (f : P → Q) :
    SatisfiesLM1 f = ∀ ⦃c : Q⦄ ⦃b : P⦄, c ≤ f b → ∃ a : P, c = f a := by
  rfl

/-- Characterization of `SatisfiesLM1`. -/
@[simp, grind =]
lemma satisfiesLM1_iff [LE Q] {f : P → Q} :
    SatisfiesLM1 f ↔ ∀ ⦃c : Q⦄ ⦃b : P⦄, c ≤ f b → ∃ a : P, c = f a := by
  rfl

/-- Condition `(LM2)`: whenever `c ≤ d` in `Q`, `f (g c)` is the greatest lower bound of
`{c, f (g d)}`. -/
def SatisfiesLM2 [Preorder Q] (f : P → Q) (g : Q → P) : Prop :=
  ∀ ⦃c d : Q⦄, c ≤ d → IsGLB {c, f (g d)} (f (g c))

/-- Characterization of `SatisfiesLM2`. -/
@[simp, grind =]
lemma satisfiesLM2_iff [Preorder Q] {f : P → Q} {g : Q → P} :
    SatisfiesLM2 f g ↔ ∀ ⦃c d : Q⦄, c ≤ d → IsGLB {c, f (g d)} (f (g c)) := by
  rfl

/-- Condition `(LM3)`: whenever `m` is a greatest lower bound of `{c, d}` in `Q`, `f (g m)` is
a greatest lower bound of `{c, f (g d)}`. -/
def SatisfiesLM3 [Preorder Q] (f : P → Q) (g : Q → P) : Prop :=
  ∀ ⦃c d m : Q⦄, IsGLB {c, d} m → IsGLB {c, f (g d)} (f (g m))

/-- Characterization of `SatisfiesLM3`. -/
@[simp, grind =]
lemma satisfiesLM3_iff [Preorder Q] {f : P → Q} {g : Q → P} :
    SatisfiesLM3 f g ↔ ∀ ⦃c d m : Q⦄, IsGLB {c, d} m → IsGLB {c, f (g d)} (f (g m)) := by
  rfl

/-- Condition `(LM0)` on posets where `P` has a top element: for every `y : Q`, `f (g y)` is the
greatest lower bound of `{y, f ⊤}`. -/
def SatisfiesLM0 [Preorder Q] [LE P] [OrderTop P] (f : P → Q) (g : Q → P) : Prop :=
  ∀ y : Q, IsGLB {y, f ⊤} (f (g y))

/-- Characterization of `SatisfiesLM0`. -/
@[simp, grind =]
lemma satisfiesLM0_iff [Preorder Q] [LE P] [OrderTop P] {f : P → Q} {g : Q → P} :
    SatisfiesLM0 f g ↔ ∀ y : Q, IsGLB {y, f ⊤} (f (g y)) := by
  rfl

/-- Equational form `(LM0)` when `P` has a top element and `Q` has binary meets:
`f (g y) = y ⊓ f ⊤` for all `y : Q`. -/
def SatisfiesLM0Eq [LE P] [OrderTop P] [SemilatticeInf Q] (f : P → Q) (g : Q → P) : Prop :=
  ∀ y : Q, f (g y) = y ⊓ f ⊤

/-- Characterization of `SatisfiesLM0Eq`. -/
@[simp, grind =]
lemma satisfiesLM0Eq_iff [LE P] [OrderTop P] [SemilatticeInf Q] {f : P → Q} {g : Q → P} :
    SatisfiesLM0Eq f g ↔ ∀ y : Q, f (g y) = y ⊓ f ⊤ := by
  rfl

/-- On a meet-semilattice `Q`, `SatisfiesLM0` coincides with `SatisfiesLM0Eq`. -/
theorem satisfiesLM0_iff_satisfiesLM0Eq [LE P] [OrderTop P] [SemilatticeInf Q]
    (f : P → Q) (g : Q → P) :
    SatisfiesLM0 f g ↔ SatisfiesLM0Eq f g := by
  refine ⟨fun h y ↦ (h y).unique isGLB_pair, fun h y ↦ ?_⟩
  rw [h y]
  exact isGLB_pair

/-- Condition `(RM1)`: the direct image of `g : Q → P` is up-closed, i.e., `g c ≤ b` implies
`b = g d` for some `d : Q`. -/
def SatisfiesRM1 [LE P] (g : Q → P) : Prop :=
  ∀ ⦃b : P⦄ ⦃c : Q⦄, g c ≤ b → ∃ d : Q, b = g d

/-- Characterization of `SatisfiesRM1`. -/
@[simp, grind =]
lemma satisfiesRM1_iff [LE P] {g : Q → P} :
    SatisfiesRM1 g ↔ ∀ ⦃b : P⦄ ⦃c : Q⦄, g c ≤ b → ∃ d : Q, b = g d := by
  rfl

/-- Condition `(RM2)`: whenever `a ≤ b` in `P`, `g (f b)` is the least upper bound of
`{b, g (f a)}`. -/
def SatisfiesRM2 [Preorder P] (f : P → Q) (g : Q → P) : Prop :=
  ∀ ⦃a b : P⦄, a ≤ b → IsLUB {b, g (f a)} (g (f b))

/-- Characterization of `SatisfiesRM2`. -/
@[simp, grind =]
lemma satisfiesRM2_iff [Preorder P] {f : P → Q} {g : Q → P} :
    SatisfiesRM2 f g ↔ ∀ ⦃a b : P⦄, a ≤ b → IsLUB {b, g (f a)} (g (f b)) := by
  rfl

/-- Condition `(RM3)`: whenever `s` is a least upper bound of `{a, b}` in `P`, `g (f s)` is
a least upper bound of `{a, g (f b)}`. -/
def SatisfiesRM3 [Preorder P] (f : P → Q) (g : Q → P) : Prop :=
  ∀ ⦃a b s : P⦄, IsLUB {a, b} s → IsLUB {a, g (f b)} (g (f s))

/-- Characterization of `SatisfiesRM3`. -/
@[simp, grind =]
lemma satisfiesRM3_iff [Preorder P] {f : P → Q} {g : Q → P} :
    SatisfiesRM3 f g ↔ ∀ ⦃a b s : P⦄, IsLUB {a, b} s → IsLUB {a, g (f b)} (g (f s)) := by
  rfl

/-- Condition `(RM0)` on posets where `Q` has a bottom element: for every `x : P`, `g (f x)` is
the least upper bound of `{x, g ⊥}`. -/
def SatisfiesRM0 [Preorder P] [LE Q] [OrderBot Q] (f : P → Q) (g : Q → P) : Prop :=
  ∀ x : P, IsLUB {x, g ⊥} (g (f x))

/-- Characterization of `SatisfiesRM0`. -/
@[simp, grind =]
lemma satisfiesRM0_iff [Preorder P] [LE Q] [OrderBot Q] {f : P → Q} {g : Q → P} :
    SatisfiesRM0 f g ↔ ∀ x : P, IsLUB {x, g ⊥} (g (f x)) := by
  rfl

/-- Equational form `(RM0)` when `P` has binary joins and `Q` has a bottom element:
`g (f x) = x ⊔ g ⊥` for all `x : P`. -/
def SatisfiesRM0Eq [SemilatticeSup P] [LE Q] [OrderBot Q] (f : P → Q) (g : Q → P) : Prop :=
  ∀ x : P, g (f x) = x ⊔ g ⊥

/-- Characterization of `SatisfiesRM0Eq`. -/
@[simp, grind =]
lemma satisfiesRM0Eq_iff [SemilatticeSup P] [LE Q] [OrderBot Q] {f : P → Q} {g : Q → P} :
    SatisfiesRM0Eq f g ↔ ∀ x : P, g (f x) = x ⊔ g ⊥ := by
  rfl

/-- On a join-semilattice `P`, `SatisfiesRM0` coincides with `SatisfiesRM0Eq`. -/
theorem satisfiesRM0_iff_satisfiesRM0Eq [SemilatticeSup P] [LE Q] [OrderBot Q]
    (f : P → Q) (g : Q → P) :
    SatisfiesRM0 f g ↔ SatisfiesRM0Eq f g := by
  refine ⟨fun h x ↦ (h x).unique isLUB_pair, fun h x ↦ ?_⟩
  rw [h x]
  exact isLUB_pair

/-- An adjoint connection `R : AdjointConnection P Q` between bounded lattices `P` and `Q`
(in Grandis's setting, bounded modular lattices) is **modular** if it satisfies both `(RM0)` and
`(LM0)`. -/
def IsModularConnection [Lattice P] [BoundedOrder P] [Lattice Q] [BoundedOrder Q]
    (R : AdjointConnection P Q) : Prop :=
  SatisfiesRM0Eq R.leftAdj R.rightAdj ∧ SatisfiesLM0Eq R.leftAdj R.rightAdj

/-- Characterization of `IsModularConnection`. -/
@[simp, grind =]
lemma isModularConnection_iff [Lattice P] [BoundedOrder P] [Lattice Q] [BoundedOrder Q]
    {R : AdjointConnection P Q} :
    IsModularConnection R ↔
      SatisfiesRM0Eq R.leftAdj R.rightAdj ∧ SatisfiesLM0Eq R.leftAdj R.rightAdj := by
  rfl

end

end ModularDefinitions

section DualityLemmas

variable {P : Type u} {Q : Type v}

/-- `SatisfiesRM1` for `g : Q → P` is equivalent to `SatisfiesLM1` for the order-dual map
`toDual ∘ g ∘ ofDual`. -/
theorem satisfiesRM1_iff_dual [LE P] (g : Q → P) :
    SatisfiesRM1 g ↔ SatisfiesLM1 (OrderDual.toDual ∘ g ∘ OrderDual.ofDual) := by
  constructor
  · intro h c' b' hle
    have hle' : g (OrderDual.ofDual b') ≤ OrderDual.ofDual c' :=
      OrderDual.le_toDual.mp hle
    obtain ⟨d, hd⟩ := h hle'
    exact ⟨OrderDual.toDual d,
      by simpa [Function.comp_apply] using congrArg OrderDual.toDual hd⟩
  · intro h b c hle
    have hle' : OrderDual.toDual b ≤
        (OrderDual.toDual ∘ g ∘ OrderDual.ofDual) (OrderDual.toDual c) :=
      OrderDual.le_toDual.mpr hle
    obtain ⟨d', hd'⟩ := h hle'
    exact ⟨OrderDual.ofDual d',
      by simpa [Function.comp_apply] using congrArg OrderDual.ofDual hd'⟩

private lemma pair_image_toDual {α : Type*} (a b : α) :
    OrderDual.ofDual ⁻¹' ({a, b} : Set α) = {OrderDual.toDual a, OrderDual.toDual b} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h)
    · left; exact congrArg OrderDual.toDual h
    · right; exact congrArg OrderDual.toDual h
  · rintro (rfl | rfl)
    · left; rfl
    · right; rfl

/-- `SatisfiesRM2` for `(f, g)` is equivalent to `SatisfiesLM2` for the dual pair. -/
theorem satisfiesRM2_iff_dual [Preorder P] (f : P → Q) (g : Q → P) :
    SatisfiesRM2 f g ↔
      SatisfiesLM2 (OrderDual.toDual ∘ g ∘ OrderDual.ofDual)
        (OrderDual.toDual ∘ f ∘ OrderDual.ofDual) := by
  constructor
  · intro h c' d' hle
    have hlub := h (OrderDual.ofDual_le_ofDual.mpr hle)
    have hglb := hlub.dual
    rw [pair_image_toDual] at hglb
    simpa [Function.comp_apply, OrderDual.toDual_ofDual] using hglb
  · intro h a b hle
    have hglb := h (OrderDual.toDual_le_toDual.mpr hle)
    simp only [Function.comp_apply, OrderDual.ofDual_toDual] at hglb
    rw [← pair_image_toDual] at hglb
    exact hglb

/-- `SatisfiesRM3` for `(f, g)` is equivalent to `SatisfiesLM3` for the dual pair. -/
theorem satisfiesRM3_iff_dual [Preorder P] (f : P → Q) (g : Q → P) :
    SatisfiesRM3 f g ↔
      SatisfiesLM3 (OrderDual.toDual ∘ g ∘ OrderDual.ofDual)
        (OrderDual.toDual ∘ f ∘ OrderDual.ofDual) := by
  constructor
  · intro h a' b' s' hs
    have hs' : IsGLB (OrderDual.ofDual ⁻¹' {OrderDual.ofDual a', OrderDual.ofDual b'}) s' := by
      simpa [pair_image_toDual, OrderDual.toDual_ofDual] using hs
    have hlub := h (a := OrderDual.ofDual a') (b := OrderDual.ofDual b')
      (s := OrderDual.ofDual s') hs'
    have hglb := hlub.dual
    rw [pair_image_toDual] at hglb
    simpa [Function.comp_apply, OrderDual.toDual_ofDual] using hglb
  · intro h a b s hs
    have hglb := hs.dual
    rw [pair_image_toDual] at hglb
    have hres := h hglb
    simp only [Function.comp_apply, OrderDual.ofDual_toDual] at hres
    rw [← pair_image_toDual] at hres
    exact hres

/-- `SatisfiesRM0` for `(f, g)` is equivalent to `SatisfiesLM0` for the dual pair. -/
theorem satisfiesRM0_iff_dual [Preorder P] [LE Q] [OrderBot Q] (f : P → Q) (g : Q → P) :
    SatisfiesRM0 f g ↔
      SatisfiesLM0 (OrderDual.toDual ∘ g ∘ OrderDual.ofDual)
        (OrderDual.toDual ∘ f ∘ OrderDual.ofDual) := by
  constructor
  · intro h x'
    have hglb := (h (OrderDual.ofDual x')).dual
    rw [pair_image_toDual] at hglb
    simpa [Function.comp_apply, OrderDual.toDual_ofDual, OrderDual.toDual_bot] using hglb
  · intro h x
    have hglb := h (OrderDual.toDual x)
    simp only [Function.comp_apply, OrderDual.ofDual_toDual, OrderDual.ofDual_top] at hglb
    change IsGLB {OrderDual.toDual x, OrderDual.toDual (g ⊥)} (OrderDual.toDual (g (f x))) at hglb
    rw [← pair_image_toDual] at hglb
    exact hglb

end DualityLemmas

section ModularTheorems

variable {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]

/-- **Section 3 Theorem (part 1)**: for any Galois connection `(f, g)` between posets `P` and
`Q`, conditions `(LM1)`, `(LM2)`, and `(LM3)` are equivalent. -/
theorem satisfiesLM_tfae {f : P → Q} {g : Q → P}
    (gc : GaloisConnection f g) :
    [SatisfiesLM1 f, SatisfiesLM2 f g, SatisfiesLM3 f g].TFAE := by
  tfae_have 1 → 3 := by
    intro h1 c d m hm
    refine ⟨fun u hu ↦ ?_, fun z hz ↦ ?_⟩
    · rcases hu with hu | hu
      · rw [hu]
        exact (gc.l_u_le m).trans (hm.1 (Set.mem_insert _ _))
      · rw [hu]
        exact gc.monotone_l (gc.monotone_u (hm.1 (Set.mem_insert_of_mem _ rfl)))
    · have hzc : z ≤ c := hz (Set.mem_insert _ _)
      have hzd : z ≤ f (g d) := hz (Set.mem_insert_of_mem _ rfl)
      obtain ⟨a, rfl⟩ := h1 hzd
      have hafgd : f a ≤ d := hzd.trans (gc.l_u_le d)
      have hfam : f a ≤ m := hm.2 fun u hu ↦ by
        rcases hu with hu | hu
        · rw [hu]; exact hzc
        · rw [hu]; exact hafgd
      exact gc.monotone_l (gc.le_u hfam)
  tfae_have 3 → 2 := fun h3 c d hcd ↦ h3 ⟨fun u hu ↦ by
    rcases hu with hu | hu
    · rw [hu]
    · rw [hu]; exact hcd, fun _ hz ↦ hz (Set.mem_insert _ _)⟩
  tfae_have 2 → 1 := by
    intro h2 c b hcb
    have hglb := h2 hcb
    have hfgfg : f (g (f b)) = f b := gc.l_u_l_eq_l b
    rw [hfgfg] at hglb
    have hpair : IsGLB {c, f b} c :=
      ⟨fun u hu ↦ by
        rcases hu with hu | hu
        · rw [hu]
        · rw [hu]; exact hcb,
        fun u hu ↦ hu (Set.mem_insert _ _)⟩
    exact ⟨g c, hpair.unique hglb⟩
  tfae_finish

/-- **Section 3 Theorem (part 2)**: for any Galois connection `(f, g)` where `P` has a top
element, `(LM0)`, `(LM1)`, `(LM2)`, and `(LM3)` are all equivalent. -/
theorem satisfiesLM_tfae_of_orderTop [OrderTop P]
    {f : P → Q} {g : Q → P} (gc : GaloisConnection f g) :
    [SatisfiesLM0 f g, SatisfiesLM1 f, SatisfiesLM2 f g, SatisfiesLM3 f g].TFAE := by
  have h123 := satisfiesLM_tfae gc
  tfae_have 2 → 1 := by
    intro h1 y
    refine ⟨fun u hu ↦ ?_, fun z hz ↦ ?_⟩
    · rcases hu with hu | hu
      · rw [hu]; exact gc.l_u_le y
      · rw [hu]; exact gc.monotone_l le_top
    · have hzy : z ≤ y := hz (Set.mem_insert _ _)
      have hztop : z ≤ f ⊤ := hz (Set.mem_insert_of_mem _ rfl)
      obtain ⟨a, rfl⟩ := h1 hztop
      exact gc.monotone_l (gc.le_u hzy)
  tfae_have 1 → 2 := by
    intro h0 c b hcb
    have hcb_top : c ≤ f ⊤ := hcb.trans (gc.monotone_l le_top)
    have hglb := h0 c
    have hc_le : c ≤ f (g c) := hglb.2 fun u hu ↦ by
      rcases hu with hu | hu
      · rw [hu]
      · rw [hu]; exact hcb_top
    exact ⟨g c, le_antisymm hc_le (gc.l_u_le c)⟩
  tfae_have 2 ↔ 3 := h123.out 1 2
  tfae_have 2 ↔ 4 := h123.out 1 3
  tfae_finish

/-- For any adjoint connection `R : AdjointConnection P Q`, `(LM1)`, `(LM2)`, and `(LM3)` are
equivalent. -/
theorem AdjointConnection.satisfiesLM_tfae (R : AdjointConnection P Q) :
    [SatisfiesLM1 R.leftAdj, SatisfiesLM2 R.leftAdj R.rightAdj,
      SatisfiesLM3 R.leftAdj R.rightAdj].TFAE :=
  Papers.arxiv_2502_06010.satisfiesLM_tfae R.galoisConnection

/-- For any adjoint connection `R : AdjointConnection P Q` with `[OrderTop P]`, `(LM0)`,
`(LM1)`, `(LM2)`, and `(LM3)` are equivalent. -/
theorem AdjointConnection.satisfiesLM_tfae_of_orderTop [OrderTop P] (R : AdjointConnection P Q) :
    [SatisfiesLM0 R.leftAdj R.rightAdj, SatisfiesLM1 R.leftAdj,
      SatisfiesLM2 R.leftAdj R.rightAdj, SatisfiesLM3 R.leftAdj R.rightAdj].TFAE :=
  Papers.arxiv_2502_06010.satisfiesLM_tfae_of_orderTop R.galoisConnection

/-- **Section 3 Dual Theorem (part 1)**: for any Galois connection `(f, g)` between posets `P`
and `Q`, conditions `(RM1)`, `(RM2)`, and `(RM3)` are equivalent. -/
theorem satisfiesRM_tfae {f : P → Q} {g : Q → P}
    (gc : GaloisConnection f g) :
    [SatisfiesRM1 g, SatisfiesRM2 f g, SatisfiesRM3 f g].TFAE := by
  have hdual := satisfiesLM_tfae gc.dual
  tfae_have 1 ↔ 2 := by
    rw [satisfiesRM1_iff_dual, satisfiesRM2_iff_dual]
    exact hdual.out 1 2
  tfae_have 1 ↔ 3 := by
    rw [satisfiesRM1_iff_dual, satisfiesRM3_iff_dual]
    exact hdual.out 1 3
  tfae_finish

/-- **Section 3 Dual Theorem (part 2)**: for any Galois connection `(f, g)` where `Q` has a
bottom element, `(RM0)`, `(RM1)`, `(RM2)`, and `(RM3)` are all equivalent. -/
theorem satisfiesRM_tfae_of_orderBot [OrderBot Q]
    {f : P → Q} {g : Q → P} (gc : GaloisConnection f g) :
    [SatisfiesRM0 f g, SatisfiesRM1 g, SatisfiesRM2 f g, SatisfiesRM3 f g].TFAE := by
  have hdual := satisfiesLM_tfae_of_orderTop gc.dual
  tfae_have 1 ↔ 2 := by
    rw [satisfiesRM0_iff_dual, satisfiesRM1_iff_dual]
    exact hdual.out 1 2
  tfae_have 2 ↔ 3 := by
    rw [satisfiesRM1_iff_dual, satisfiesRM2_iff_dual]
    exact hdual.out 2 3
  tfae_have 2 ↔ 4 := by
    rw [satisfiesRM1_iff_dual, satisfiesRM3_iff_dual]
    exact hdual.out 2 4
  tfae_finish

/-- For any adjoint connection `R : AdjointConnection P Q`, `(RM1)`, `(RM2)`, and `(RM3)` are
equivalent. -/
theorem AdjointConnection.satisfiesRM_tfae (R : AdjointConnection P Q) :
    [SatisfiesRM1 R.rightAdj, SatisfiesRM2 R.leftAdj R.rightAdj,
      SatisfiesRM3 R.leftAdj R.rightAdj].TFAE :=
  Papers.arxiv_2502_06010.satisfiesRM_tfae R.galoisConnection

/-- For any adjoint connection `R : AdjointConnection P Q` with `[OrderBot Q]`, `(RM0)`,
`(RM1)`, `(RM2)`, and `(RM3)` are equivalent. -/
theorem AdjointConnection.satisfiesRM_tfae_of_orderBot [OrderBot Q] (R : AdjointConnection P Q) :
    [SatisfiesRM0 R.leftAdj R.rightAdj, SatisfiesRM1 R.rightAdj,
      SatisfiesRM2 R.leftAdj R.rightAdj, SatisfiesRM3 R.leftAdj R.rightAdj].TFAE :=
  Papers.arxiv_2502_06010.satisfiesRM_tfae_of_orderBot R.galoisConnection

end ModularTheorems

section CategoricalRemark

section CartesianCounit

variable {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]

/-- **Section 4 Remark (part 1)**: `(LM2)` for a Galois connection `gc : GaloisConnection f g` is
equivalent to the counit of the induced adjunction `gc.adjunction` being a cartesian natural
transformation. -/
theorem satisfiesLM2_iff_isCartesianNatTrans_counit
    {f : P → Q} {g : Q → P} (gc : GaloisConnection f g) :
    SatisfiesLM2 f g ↔ IsCartesianNatTrans gc.adjunction.counit := by
  rw [satisfiesLM2_iff, isCartesianNatTrans_iff]
  constructor
  · intro h c d φ
    exact (Order.isPullback_iff_isGLB).mpr (h φ.le)
  · intro h c d hcd
    exact (Order.isPullback_iff_isGLB).mp (h (homOfLE hcd))

/-- When `P` has a top element, `(LM0)` is equivalent to the counit of `gc.adjunction` being a
cartesian natural transformation. -/
theorem satisfiesLM0_iff_isCartesianNatTrans_counit [OrderTop P]
    {f : P → Q} {g : Q → P} (gc : GaloisConnection f g) :
    SatisfiesLM0 f g ↔ IsCartesianNatTrans gc.adjunction.counit :=
  ((satisfiesLM_tfae_of_orderTop gc).out 1 3).trans
    (satisfiesLM2_iff_isCartesianNatTrans_counit gc)

end CartesianCounit

section NullaryMonad

variable {P : Type u} {Q : Type v} [SemilatticeSup P] [OrderBot P] [PartialOrder Q] [OrderBot Q]

/-- **Section 4 Remark (part 2)**: when `P` has binary joins and a bottom element and `Q` has a
bottom element, `(RM0)` for `gc : GaloisConnection f g` is equivalent to the induced monad
`gc.adjunction.toMonad` being nullary (`CategoryTheory.Monad.IsNullary`). -/
theorem satisfiesRM0Eq_iff_isNullary_toMonad
    {f : P → Q} {g : Q → P} (gc : GaloisConnection f g) :
    SatisfiesRM0Eq f g ↔ (gc.adjunction.toMonad).IsNullary := by
  have hbotInit : (⊥_ P) = (⊥ : P) :=
    le_antisymm (initial.to (⊥ : P)).le bot_le
  have hlbot : f (⊥ : P) = (⊥ : Q) :=
    le_antisymm (gc.l_le bot_le) bot_le
  have hcoprod : ∀ a b : P, CategoryTheory.Limits.coprod a b = a ⊔ b := fun a b ↦
    le_antisymm
      (coprod.desc (homOfLE le_sup_left) (homOfLE le_sup_right)).le
      (sup_le (coprod.inl : a ⟶ CategoryTheory.Limits.coprod a b).le
        (coprod.inr : b ⟶ CategoryTheory.Limits.coprod a b).le)
  rw [satisfiesRM0Eq_iff, Monad.isNullary_iff]
  constructor
  · intro h x
    refine (PartialOrder.isIso_iff_eq _).mpr ?_
    rw [hcoprod]
    change g (f (⊥_ P)) ⊔ x = g (f x)
    rw [hbotInit, hlbot, sup_comm]
    exact (h x).symm
  · intro h x
    have hiso := (PartialOrder.isIso_iff_eq _).mp (h x)
    change CategoryTheory.Limits.coprod ((gc.adjunction.toMonad).obj (⊥_ P)) x =
      (gc.adjunction.toMonad).obj x at hiso
    rw [hcoprod] at hiso
    change g (f (⊥_ P)) ⊔ x = g (f x) at hiso
    rw [hbotInit, hlbot, sup_comm] at hiso
    exact hiso.symm

end NullaryMonad

end CategoricalRemark

end Papers.arxiv_2502_06010
