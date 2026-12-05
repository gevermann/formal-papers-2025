module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Guilloud, Clément Pit-Claudel,
   "Verified and Optimized Implementation of Orthologic Proof Search", arXiv:2501.09418,
   https://arxiv.org/abs/2501.09418. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.BooleanAlgebra.Defs

/-!
# Ortholattices and Their Algebraic Axiomatization

This module formalizes ortholattices (Section 1 Table 1 and Section 2 `sect:orthologic` of
Guilloud and Pit-Claudel, `arXiv:2501.09418`) both order-theoretically (extending Mathlib's
`Lattice`, `BoundedOrder`, and `Compl`) and equationally as the algebraic variety defined by
laws `V1`–`V9` and `V1'`–`V9'` of Table 1, together with the equivalence between both
presentations.

## Main definitions

- `Papers.arxiv_2501_09418.Ortholattice`: Order-theoretic ortholattice typeclass.
- `Papers.arxiv_2501_09418.OrtholatticeVariety`: Equational variety presentation (Table 1).
- `Papers.arxiv_2501_09418.MO2`: The 6-element non-distributive modular ortholattice `MO₂`.

## Main results

- `Papers.arxiv_2501_09418.Ortholattice.toVariety` and `Ortholattice.ofVariety`:
  Equivalence between order-theoretic and equational ortholattice axioms.
- `Papers.arxiv_2501_09418.Ortholattice.compl_le_iff_compl_le` and
  `Ortholattice.le_compl_iff_le_compl`: Orthocomplementation Galois adjunction laws.
- `Papers.arxiv_2501_09418.MO2.not_distributive`: Witness that `Ortholattice` strictly
  generalizes `BooleanAlgebra` (distributivity fails in `MO₂`).
-/

public section

namespace Papers.arxiv_2501_09418

/-- Order-theoretic definition of an ortholattice (`sect:orthologic`, `lst:ortholattice`):
a bounded lattice equipped with an order-reversing involution `ᶜ` satisfying `x ⊔ xᶜ = ⊤`.
All algebraic laws `V1`–`V9` and `V1'`–`V9'` of Table 1 follow from these axioms. -/
class Ortholattice (α : Type*) extends Lattice α, BoundedOrder α, Compl α where
  /-- Law V6: double negation involution `xᶜᶜ = x`. -/
  compl_compl : ∀ x : α, xᶜᶜ = x
  /-- Order-reversal (antitonicity) of orthocomplementation. -/
  compl_le_compl : ∀ {x y : α}, x ≤ y → yᶜ ≤ xᶜ
  /-- Law V7: excluded middle `x ⊔ xᶜ = ⊤`. -/
  sup_compl_eq_top : ∀ x : α, x ⊔ xᶜ = ⊤

namespace Ortholattice

variable {α : Type*} [Ortholattice α]

/-- Double orthocomplementation is the identity (law V6). -/
@[simp]
theorem compl_compl' (x : α) : xᶜᶜ = x :=
  Ortholattice.compl_compl x

/-- Antitonicity of orthocomplementation: `yᶜ ≤ xᶜ ↔ x ≤ y`. -/
theorem compl_le_compl_iff {x y : α} : yᶜ ≤ xᶜ ↔ x ≤ y :=
  ⟨fun h ↦ by
    have h' := Ortholattice.compl_le_compl h
    rwa [compl_compl, compl_compl] at h',
   Ortholattice.compl_le_compl⟩

/-- Moving orthocomplementation across `≤` (left-to-right). -/
theorem compl_le_iff_compl_le {x y : α} : xᶜ ≤ y ↔ yᶜ ≤ x := by
  rw [← compl_le_compl_iff, compl_compl]

/-- Moving orthocomplementation across `≤` (right-to-left). -/
theorem le_compl_iff_le_compl {x y : α} : x ≤ yᶜ ↔ y ≤ xᶜ := by
  rw [← compl_le_compl_iff, compl_compl]

/-- Orthocomplementation is injective. -/
theorem compl_injective : Function.Injective (compl : α → α) :=
  fun _ _ h ↦ by simpa [compl_compl] using congrArg compl h

/-- Orthocomplementation cancels across equality. -/
@[simp]
theorem compl_inj_iff {x y : α} : xᶜ = yᶜ ↔ x = y :=
  compl_injective.eq_iff

/-- Law V8: De Morgan's law for join, `(x ⊔ y)ᶜ = xᶜ ⊓ yᶜ`. -/
theorem compl_sup (x y : α) : (x ⊔ y)ᶜ = xᶜ ⊓ yᶜ := by
  apply le_antisymm
  · exact le_inf (compl_le_compl le_sup_left) (compl_le_compl le_sup_right)
  · rw [← compl_le_compl_iff, compl_compl]
    exact sup_le (le_compl_iff_le_compl.mpr inf_le_left)
      (le_compl_iff_le_compl.mpr inf_le_right)

/-- Law V8': De Morgan's law for meet, `(x ⊓ y)ᶜ = xᶜ ⊔ yᶜ`. -/
theorem compl_inf (x y : α) : (x ⊓ y)ᶜ = xᶜ ⊔ yᶜ := by
  have h := congrArg compl (compl_sup xᶜ yᶜ)
  rw [compl_compl, compl_compl, compl_compl] at h
  exact h.symm

/-- Orthocomplement of `⊤` is `⊥`. -/
@[simp]
theorem compl_top : (⊤ : α)ᶜ = ⊥ := by
  apply le_antisymm _ bot_le
  rw [← compl_le_compl_iff, compl_compl]
  exact le_top

/-- Orthocomplement of `⊥` is `⊤`. -/
@[simp]
theorem compl_bot : (⊥ : α)ᶜ = ⊤ := by
  have h : (⊤ : α)ᶜᶜ = (⊥ : α)ᶜ := congrArg compl (compl_top (α := α))
  rw [compl_compl] at h
  exact h.symm

/-- Law V7': non-contradiction `x ⊓ xᶜ = ⊥`. -/
@[simp]
theorem inf_compl_eq_bot (x : α) : x ⊓ xᶜ = ⊥ := by
  have h : (xᶜ ⊔ xᶜᶜ)ᶜ = (⊤ : α)ᶜ := congrArg compl (sup_compl_eq_top xᶜ)
  rw [compl_sup, compl_compl, compl_top] at h
  exact h

/-- Commuted law V7: `xᶜ ⊔ x = ⊤`. -/
@[simp]
theorem compl_sup_eq_top (x : α) : xᶜ ⊔ x = ⊤ := by
  rw [sup_comm, sup_compl_eq_top]

/-- Commuted law V7': `xᶜ ⊓ x = ⊥`. -/
@[simp]
theorem compl_inf_eq_bot (x : α) : xᶜ ⊓ x = ⊥ := by
  rw [inf_comm, inf_compl_eq_bot]

/-- Contraction soundness on the left: if `x ≤ xᶜ` then `x = ⊥`. -/
theorem eq_bot_of_le_compl {x : α} (h : x ≤ xᶜ) : x = ⊥ := by
  apply le_antisymm _ bot_le
  calc
    x = x ⊓ x := (inf_idem x).symm
    _ ≤ x ⊓ xᶜ := inf_le_inf_left x h
    _ = ⊥ := inf_compl_eq_bot x

/-- Contraction soundness on the right: if `xᶜ ≤ x` then `x = ⊤`. -/
theorem eq_top_of_compl_le {x : α} (h : xᶜ ≤ x) : x = ⊤ := by
  apply le_antisymm le_top
  calc
    ⊤ = x ⊔ xᶜ := (sup_compl_eq_top x).symm
    _ ≤ x ⊔ x := sup_le_sup_left h x
    _ = x := sup_idem x

/-- Law V1: commutativity of join. -/
theorem law_V1 (x y : α) : x ⊔ y = y ⊔ x := sup_comm x y

/-- Law V1': commutativity of meet. -/
theorem law_V1' (x y : α) : x ⊓ y = y ⊓ x := inf_comm x y

/-- Law V2: associativity of join. -/
theorem law_V2 (x y z : α) : x ⊔ (y ⊔ z) = (x ⊔ y) ⊔ z := (sup_assoc x y z).symm

/-- Law V2': associativity of meet. -/
theorem law_V2' (x y z : α) : x ⊓ (y ⊓ z) = (x ⊓ y) ⊓ z := (inf_assoc x y z).symm

/-- Law V3: idempotence of join. -/
theorem law_V3 (x : α) : x ⊔ x = x := sup_idem x

/-- Law V3': idempotence of meet. -/
theorem law_V3' (x : α) : x ⊓ x = x := inf_idem x

/-- Law V4: top absorption for join. -/
theorem law_V4 (x : α) : x ⊔ ⊤ = ⊤ := sup_top_eq x

/-- Law V4': bottom absorption for meet. -/
theorem law_V4' (x : α) : x ⊓ ⊥ = ⊥ := inf_bot_eq x

/-- Law V5: bottom identity for join. -/
theorem law_V5 (x : α) : x ⊔ ⊥ = x := sup_bot_eq x

/-- Law V5': top identity for meet. -/
theorem law_V5' (x : α) : x ⊓ ⊤ = x := inf_top_eq x

/-- Law V6: involution of negation. -/
theorem law_V6 (x : α) : xᶜᶜ = x := compl_compl x

/-- Law V7: excluded middle. -/
theorem law_V7 (x : α) : x ⊔ xᶜ = ⊤ := sup_compl_eq_top x

/-- Law V7': non-contradiction. -/
theorem law_V7' (x : α) : x ⊓ xᶜ = ⊥ := inf_compl_eq_bot x

/-- Law V8: De Morgan's law for join. -/
theorem law_V8 (x y : α) : (x ⊔ y)ᶜ = xᶜ ⊓ yᶜ := compl_sup x y

/-- Law V8': De Morgan's law for meet. -/
theorem law_V8' (x y : α) : (x ⊓ y)ᶜ = xᶜ ⊔ yᶜ := compl_inf x y

/-- Law V9: join-meet absorption. -/
theorem law_V9 (x y : α) : x ⊔ (x ⊓ y) = x := sup_inf_self

/-- Law V9': meet-join absorption. -/
theorem law_V9' (x y : α) : x ⊓ (x ⊔ y) = x := inf_sup_self

/-- Order characterization via meet (Section 2, `sect:orthologic`). -/
theorem le_iff_inf_eq {x y : α} : x ≤ y ↔ x ⊓ y = x :=
  inf_eq_left.symm

/-- Order characterization via join (Section 2, `sect:orthologic`). -/
theorem le_iff_sup_eq {x y : α} : x ≤ y ↔ x ⊔ y = y :=
  sup_eq_right.symm

/-- Order-equivalence congruence on an ortholattice (`sect:orthologic`):
bidirectional inequality coincides with equality and respects `≤`, `⊓`, `⊔`, and `ᶜ`. -/
theorem order_equiv_congr {x₁ x₂ y₁ y₂ : α}
    (hx : x₁ ≤ x₂ ∧ x₂ ≤ x₁) (hy : y₁ ≤ y₂ ∧ y₂ ≤ y₁) :
    (x₁ ≤ y₁ ↔ x₂ ≤ y₂) ∧ x₁ ⊓ y₁ = x₂ ⊓ y₂ ∧ x₁ ⊔ y₁ = x₂ ⊔ y₂ ∧ x₁ᶜ = x₂ᶜ := by
  have hx' : x₁ = x₂ := le_antisymm hx.1 hx.2
  have hy' : y₁ = y₂ := le_antisymm hy.1 hy.2
  subst hx'
  subst hy'
  exact ⟨Iff.rfl, rfl, rfl, rfl⟩

/-- Every Boolean algebra is canonically an ortholattice. -/
@[expose, implicit_reducible]
def ofBooleanAlgebra {β : Type*} [BooleanAlgebra β] : Ortholattice β where
  compl_compl x := by
    have hsup : ∀ z : β, z ⊔ zᶜ = ⊤ :=
      fun z ↦ le_antisymm le_top (BooleanAlgebra.top_le_sup_compl z)
    have hinf : ∀ z : β, z ⊓ zᶜ = ⊥ :=
      fun z ↦ le_antisymm (BooleanAlgebra.inf_compl_le_bot z) bot_le
    apply le_antisymm
    · calc
        xᶜᶜ = xᶜᶜ ⊓ ⊤ := (inf_top_eq xᶜᶜ).symm
        _ = xᶜᶜ ⊓ (x ⊔ xᶜ) := by rw [hsup x]
        _ = (xᶜᶜ ⊓ x) ⊔ (xᶜᶜ ⊓ xᶜ) := inf_sup_left xᶜᶜ x xᶜ
        _ = (xᶜᶜ ⊓ x) ⊔ ⊥ := by rw [inf_comm xᶜᶜ xᶜ, hinf xᶜ]
        _ = xᶜᶜ ⊓ x := sup_bot_eq _
        _ ≤ x := inf_le_right
    · calc
        x = x ⊓ ⊤ := (inf_top_eq x).symm
        _ = x ⊓ (xᶜ ⊔ xᶜᶜ) := by rw [hsup xᶜ]
        _ = (x ⊓ xᶜ) ⊔ (x ⊓ xᶜᶜ) := inf_sup_left x xᶜ xᶜᶜ
        _ = ⊥ ⊔ (x ⊓ xᶜᶜ) := by rw [hinf x]
        _ = x ⊓ xᶜᶜ := bot_sup_eq _
        _ ≤ xᶜᶜ := inf_le_right
  compl_le_compl {x y} hxy := by
    have hsup : x ⊔ xᶜ = ⊤ := le_antisymm le_top (BooleanAlgebra.top_le_sup_compl x)
    have hinf : y ⊓ yᶜ = ⊥ := le_antisymm (BooleanAlgebra.inf_compl_le_bot y) bot_le
    calc
      yᶜ = yᶜ ⊓ ⊤ := (inf_top_eq yᶜ).symm
      _ = yᶜ ⊓ (x ⊔ xᶜ) := by rw [hsup]
      _ = (yᶜ ⊓ x) ⊔ (yᶜ ⊓ xᶜ) := inf_sup_left yᶜ x xᶜ
      _ ≤ (yᶜ ⊓ y) ⊔ xᶜ := sup_le_sup (inf_le_inf_left yᶜ hxy) inf_le_right
      _ = ⊥ ⊔ xᶜ := by rw [inf_comm yᶜ y, hinf]
      _ = xᶜ := bot_sup_eq xᶜ
  sup_compl_eq_top x := le_antisymm le_top (BooleanAlgebra.top_le_sup_compl x)

end Ortholattice

/-- Equational algebraic-variety axiomatization of ortholattices from Table 1
(`tab:algebraiclaws`, laws `V1`–`V9` and `V1'`–`V9'`). -/
structure OrtholatticeVariety (α : Type*) extends Min α, Max α, Bot α, Top α, Compl α where
  /-- V1: `x ⊔ y = y ⊔ x`. -/
  sup_comm : ∀ x y : α, x ⊔ y = y ⊔ x
  /-- V1': `x ⊓ y = y ⊓ x`. -/
  inf_comm : ∀ x y : α, x ⊓ y = y ⊓ x
  /-- V2: `x ⊔ (y ⊔ z) = (x ⊔ y) ⊔ z`. -/
  sup_assoc : ∀ x y z : α, x ⊔ (y ⊔ z) = (x ⊔ y) ⊔ z
  /-- V2': `x ⊓ (y ⊓ z) = (x ⊓ y) ⊓ z`. -/
  inf_assoc : ∀ x y z : α, x ⊓ (y ⊓ z) = (x ⊓ y) ⊓ z
  /-- V3: `x ⊔ x = x`. -/
  sup_idem : ∀ x : α, x ⊔ x = x
  /-- V3': `x ⊓ x = x`. -/
  inf_idem : ∀ x : α, x ⊓ x = x
  /-- V4: `x ⊔ ⊤ = ⊤`. -/
  sup_top : ∀ x : α, x ⊔ ⊤ = ⊤
  /-- V4': `x ⊓ ⊥ = ⊥`. -/
  inf_bot : ∀ x : α, x ⊓ ⊥ = ⊥
  /-- V5: `x ⊔ ⊥ = x`. -/
  sup_bot : ∀ x : α, x ⊔ ⊥ = x
  /-- V5': `x ⊓ ⊤ = x`. -/
  inf_top : ∀ x : α, x ⊓ ⊤ = x
  /-- V6: `xᶜᶜ = x`. -/
  compl_compl : ∀ x : α, xᶜᶜ = x
  /-- V7: `x ⊔ xᶜ = ⊤`. -/
  sup_compl : ∀ x : α, x ⊔ xᶜ = ⊤
  /-- V7': `x ⊓ xᶜ = ⊥`. -/
  inf_compl : ∀ x : α, x ⊓ xᶜ = ⊥
  /-- V8: `(x ⊔ y)ᶜ = xᶜ ⊓ yᶜ`. -/
  compl_sup : ∀ x y : α, (x ⊔ y)ᶜ = xᶜ ⊓ yᶜ
  /-- V8': `(x ⊓ y)ᶜ = xᶜ ⊔ yᶜ`. -/
  compl_inf : ∀ x y : α, (x ⊓ y)ᶜ = xᶜ ⊔ yᶜ
  /-- V9: `x ⊔ (x ⊓ y) = x`. -/
  sup_inf_self : ∀ x y : α, x ⊔ (x ⊓ y) = x
  /-- V9': `x ⊓ (x ⊔ y) = x`. -/
  inf_sup_self : ∀ x y : α, x ⊓ (x ⊔ y) = x

/-- Every order-theoretic `Ortholattice` satisfies all 17 variety laws of Table 1. -/
def Ortholattice.toVariety {α : Type*} [Ortholattice α] : OrtholatticeVariety α where
  sup_comm := Ortholattice.law_V1
  inf_comm := Ortholattice.law_V1'
  sup_assoc := Ortholattice.law_V2
  inf_assoc := Ortholattice.law_V2'
  sup_idem := Ortholattice.law_V3
  inf_idem := Ortholattice.law_V3'
  sup_top := Ortholattice.law_V4
  inf_bot := Ortholattice.law_V4'
  sup_bot := Ortholattice.law_V5
  inf_top := Ortholattice.law_V5'
  compl_compl := Ortholattice.law_V6
  sup_compl := Ortholattice.law_V7
  inf_compl := Ortholattice.law_V7'
  compl_sup := Ortholattice.law_V8
  compl_inf := Ortholattice.law_V8'
  sup_inf_self := Ortholattice.law_V9
  inf_sup_self := Ortholattice.law_V9'

/-- In any `OrtholatticeVariety`, `x ⊓ y = x` and `x ⊔ y = y` are equivalent. -/
theorem OrtholatticeVariety.inf_eq_iff_sup_eq {α : Type*} (V : OrtholatticeVariety α)
    (x y : α) : V.min x y = x ↔ V.max x y = y := by
  let _ := V.toMin
  let _ := V.toMax
  constructor
  · intro h
    calc
      V.max x y = V.max (V.min x y) y := by rw [h]
      _ = V.max y (V.min y x) := by rw [V.sup_comm, V.inf_comm]
      _ = y := V.sup_inf_self y x
  · intro h
    calc
      V.min x y = V.min x (V.max x y) := by rw [h]
      _ = x := V.inf_sup_self x y

/-- Every equational `OrtholatticeVariety` induces an order-theoretic `Ortholattice`
with `x ≤ y ↔ x ⊓ y = x`. -/
@[implicit_reducible]
def Ortholattice.ofVariety {α : Type*} (V : OrtholatticeVariety α) : Ortholattice α := by
  let _ := V.toMin
  let _ := V.toMax
  let _ := V.toBot
  let _ := V.toTop
  let _ := V.toCompl
  let hlat : Lattice α :=
    Lattice.mk'
      V.sup_comm
      (fun a b c ↦ (V.sup_assoc a b c).symm)
      V.inf_comm
      (fun a b c ↦ (V.inf_assoc a b c).symm)
      V.sup_inf_self
      V.inf_sup_self
  exact
    { toLattice := hlat
      le_top := fun x ↦ by
        change V.max x V.top = V.top
        exact V.sup_top x
      bot_le := fun x ↦ by
        change V.max V.bot x = x
        rw [V.sup_comm]
        exact V.sup_bot x
      compl_compl := V.compl_compl
      compl_le_compl := fun {x y} hxy ↦ by
        change V.max (V.compl y) (V.compl x) = V.compl x
        rw [← V.compl_inf, V.inf_comm]
        have hinf : V.min x y = x := (V.inf_eq_iff_sup_eq x y).mpr hxy
        rw [hinf]
      sup_compl_eq_top := V.sup_compl }

/-- Canonical ortholattice instance on `Bool`. -/
instance instOrtholatticeBool : Ortholattice Bool :=
  Ortholattice.ofBooleanAlgebra

/-- Canonical ortholattice instance on `Prop`. -/
instance instOrtholatticeProp : Ortholattice Prop :=
  Ortholattice.ofBooleanAlgebra

/-- The 6-element modular non-distributive ortholattice `MO₂ = {⊥, a, aᶜ, b, bᶜ, ⊤}`.
Used as a non-Boolean intended-domain witness demonstrating that orthologic strictly
generalizes classical Boolean logic (distributivity fails in `MO₂`). -/
inductive MO2 : Type
  /-- Bottom element `0`. -/
  | bot
  /-- First atom `a`. -/
  | a
  /-- Orthocomplement `aᶜ` of `a`. -/
  | aCompl
  /-- Second atom `b` (orthogonal-incomparable with `a` and `aᶜ`). -/
  | b
  /-- Orthocomplement `bᶜ` of `b`. -/
  | bCompl
  /-- Top element `1`. -/
  | top
  deriving DecidableEq, Repr

namespace MO2

/-- Order relation on `MO₂`: `⊥ ≤ x ≤ ⊤` and elements `{a, aᶜ, b, bᶜ}` are pairwise
incomparable. -/
@[expose]
def le : MO2 → MO2 → Prop
  | .bot, _ => True
  | _, .top => True
  | .a, .a => True
  | .aCompl, .aCompl => True
  | .b, .b => True
  | .bCompl, .bCompl => True
  | _, _ => False

/-- Meet on `MO₂`. -/
@[expose]
def inf : MO2 → MO2 → MO2
  | .top, x => x
  | x, .top => x
  | .a, .a => .a
  | .aCompl, .aCompl => .aCompl
  | .b, .b => .b
  | .bCompl, .bCompl => .bCompl
  | _, _ => .bot

/-- Join on `MO₂`. -/
@[expose]
def sup : MO2 → MO2 → MO2
  | .bot, x => x
  | x, .bot => x
  | .a, .a => .a
  | .aCompl, .aCompl => .aCompl
  | .b, .b => .b
  | .bCompl, .bCompl => .bCompl
  | _, _ => .top

/-- Orthocomplementation on `MO₂`. -/
@[expose]
def compl : MO2 → MO2
  | .bot => .top
  | .top => .bot
  | .a => .aCompl
  | .aCompl => .a
  | .b => .bCompl
  | .bCompl => .b

instance instLE : LE MO2 := ⟨MO2.le⟩

instance instMin : Min MO2 := ⟨MO2.inf⟩

instance instMax : Max MO2 := ⟨MO2.sup⟩

instance instBot : Bot MO2 := ⟨MO2.bot⟩

instance instTop : Top MO2 := ⟨MO2.top⟩

instance instCompl : Compl MO2 := ⟨MO2.compl⟩

instance instDecidableLE (x y : MO2) : Decidable (x ≤ y) := by
  cases x <;> cases y <;> first | exact isTrue trivial | exact isFalse id

instance instLattice : Lattice MO2 where
  sup := MO2.sup
  inf := MO2.inf
  le_refl x := by cases x <;> trivial
  le_trans x y z hxy hyz := by cases x <;> cases y <;> cases z <;> simp_all [LE.le, MO2.le]
  le_antisymm x y hxy hyx := by cases x <;> cases y <;> simp_all [LE.le, MO2.le]
  le_sup_left x y := by cases x <;> cases y <;> trivial
  le_sup_right x y := by cases x <;> cases y <;> trivial
  sup_le x y z hxz hyz := by
    cases x <;> cases y <;> cases z <;> simp_all [LE.le, MO2.le, MO2.sup]
  inf_le_left x y := by cases x <;> cases y <;> trivial
  inf_le_right x y := by cases x <;> cases y <;> trivial
  le_inf x y z hxy hxz := by
    cases x <;> cases y <;> cases z <;> simp_all [LE.le, MO2.le, MO2.inf]

instance instBoundedOrder : BoundedOrder MO2 where
  le_top x := by cases x <;> trivial
  bot_le x := by cases x <;> trivial

instance instOrtholattice : Ortholattice MO2 where
  compl_compl x := by cases x <;> rfl
  compl_le_compl {x y} h := by
    cases x <;> cases y <;> simp_all [LE.le, MO2.le, Compl.compl, MO2.compl]
  sup_compl_eq_top x := by cases x <;> rfl

/-- Distributivity fails in `MO₂`: `a ⊓ (b ⊔ bᶜ) = a ≠ ⊥ = (a ⊓ b) ⊔ (a ⊓ bᶜ)`. -/
theorem not_distributive :
    MO2.a ⊓ (MO2.b ⊔ MO2.bᶜ) ≠ (MO2.a ⊓ MO2.b) ⊔ (MO2.a ⊓ MO2.bᶜ) := by
  decide

end MO2

end Papers.arxiv_2501_09418
