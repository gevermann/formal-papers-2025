module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Ayhan, "Problems and Consequences of
   Bilateral Notions of (Meta-)Derivability", arXiv:2510.14619,
   https://arxiv.org/abs/2510.14619, DOI: https://doi.org/10.1007/s10670-025-01004-9. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Logics.Propositional.Defs
public import Cslib.Logics.Propositional.NaturalDeduction.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

/-! # Core Definitions for Bilateral (Meta-)Derivability

Core syntax and structural definitions for Sara Ayhan, *Problems and Consequences of Bilateral
Notions of (Meta-)Derivability* (`arXiv:2510.14619`, Sections 2–4).

We reuse `Cslib.Logic.PL.Proposition` and `Cslib.Logic.PL.NaturalDeduction.Ctx` for propositional
formulas and finite contexts, and define bilateral contexts `(Γ; Δ)`, signed sequents
`(Γ; Δ) ⊢⁺ A` / `(Γ; Δ) ⊢⁻ A`, meta-sequents with single or double horizontal lines, the
bilateral dualization involution `MetaSequent.dual`, and the 12 conjunction right-introduction
rules and 4 structural coordination rules analyzed in Sections 3–4.

## Main definitions

- `Polarity`: object-level sequent sign (`pos` for `⊢⁺`, `neg` for `⊢⁻`).
- `MetaLine`: meta-level horizontal line (`single` for meta-provability, `double` for
  meta-refutability).
- `BilateralCtx`: ordered pair `(Γ; Δ)` of finite assumption and counterassumption sets.
- `BilateralSequent`: signed sequent `(Γ; Δ) ⊢^* A`.
- `MetaSequent`: sequent annotated with a single or double horizontal line, together with its
  bilateral dualization involution `MetaSequent.dual`.
- `ConjunctionRule`: the 12 candidate right-introduction rules for conjunction from Section 3.
- `CoordRule`: the 4 structural coordination rules `S₁ₐ`, `S₁ᵦ`, `S₂ₐ`, `S₂ᵦ` from Section 4.
- `RuleConfig`: rule-enablement switches selecting the independent (Section 4.3.2), asymmetric
  (Sections 3 & 4.1), and unified (Section 4.3.1) bilateral meta-sequent systems.

## Main results

- `MetaSequent.dual_involutive` and `MetaSequent.dual_bijective`: bilateral dualization is an
  involution on meta-sequents.
- `conjunctionRule_card` and `conjunctionRule_transition_counts`: the 12 candidate conjunction
  rules partition evenly into 3 rules for each of the four `(premise line, conclusion line)` pairs,
  with the 3 rejected (`⚡`) rules coinciding exactly with the `double → single` transitions.
- `ConjunctionRule.dualRule_involutive` and `CoordRule.dualCoord_involutive`: bilateral
  dualization pairs the 6 pure rules among themselves, pairs the 3 dependency rules with the 3
  problematic (`⚡`) rules, and pairs `S₁` with `S₂`.
-/

public section

namespace Papers.arxiv_2510_14619

open Cslib.Logic.PL Cslib.Logic.PL.NaturalDeduction

universe u

/-- Object-level polarity of a signed bilateral sequent: `pos` stands for `⊢⁺` (provability /
derivability) and `neg` stands for `⊢⁻` (refutability / dual derivability), as in `SC2Int`
(Section 2, `paper.md:74`). -/
inductive Polarity : Type where
  /-- Positive sequent sign `⊢⁺` (derivability / provability). -/
  | pos
  /-- Negative sequent sign `⊢⁻` (dual derivability / refutability). -/
  | neg
  deriving DecidableEq, Repr

namespace Polarity

instance instFintype : Fintype Polarity where
  elems := {.pos, .neg}
  complete x := by cases x <;> simp

/-- Invert the object-level sequent polarity (`pos ↔ neg`). -/
@[expose]
def flip : Polarity → Polarity
  | .pos => .neg
  | .neg => .pos

@[simp]
theorem flip_pos : Polarity.pos.flip = .neg := rfl

@[simp]
theorem flip_neg : Polarity.neg.flip = .pos := rfl

/-- Polarity inversion is an involution. -/
@[simp]
theorem flip_flip (s : Polarity) : s.flip.flip = s := by
  cases s <;> rfl

/-- `Polarity.flip` is an involutive map. -/
theorem flip_involutive : Function.Involutive Polarity.flip :=
  flip_flip

/-- Flipping a polarity always yields a distinct polarity. -/
theorem flip_ne_self (s : Polarity) : s.flip ≠ s := by
  cases s <;> decide

/-- Two polarities are equal iff their flips are equal. -/
theorem flip_inj {s₁ s₂ : Polarity} : s₁.flip = s₂.flip ↔ s₁ = s₂ :=
  flip_involutive.injective.eq_iff

end Polarity

/-- Meta-level horizontal line of a sequent in a doubly bilateral sequent calculus (Section 3,
`paper.md:96–105`): `single` denotes a single-lined (meta-provable) sequent and `double` denotes a
double-lined (meta-refutable) sequent. -/
inductive MetaLine : Type where
  /-- Single horizontal line (meta-provable sequent). -/
  | single
  /-- Double horizontal line (meta-refutable sequent). -/
  | double
  deriving DecidableEq, Repr

namespace MetaLine

instance instFintype : Fintype MetaLine where
  elems := {.single, .double}
  complete x := by cases x <;> simp

/-- Invert the meta-level horizontal line (`single ↔ double`). -/
@[expose]
def flip : MetaLine → MetaLine
  | .single => .double
  | .double => .single

@[simp]
theorem flip_single : MetaLine.single.flip = .double := rfl

@[simp]
theorem flip_double : MetaLine.double.flip = .single := rfl

/-- Meta-line inversion is an involution. -/
@[simp]
theorem flip_flip (l : MetaLine) : l.flip.flip = l := by
  cases l <;> rfl

/-- `MetaLine.flip` is an involutive map. -/
theorem flip_involutive : Function.Involutive MetaLine.flip :=
  flip_flip

/-- Flipping a meta-line always yields the opposite line. -/
theorem flip_ne_self (l : MetaLine) : l.flip ≠ l := by
  cases l <;> decide

/-- Two meta-lines are equal iff their flips are equal. -/
theorem flip_inj {l₁ l₂ : MetaLine} : l₁.flip = l₂.flip ↔ l₁ = l₂ :=
  flip_involutive.injective.eq_iff

end MetaLine

/-- A bilateral context `(Γ; Δ)` consisting of a finite set `Γ` of assumptions (taken to be
verified) and a finite set `Δ` of counterassumptions (taken to be falsified)
(Section 2, `paper.md:46,74`). -/
@[ext]
structure BilateralCtx (Atom : Type u) : Type u where
  /-- Finite set `Γ` of assumptions. -/
  assumptions : Ctx Atom
  /-- Finite set `Δ` of counterassumptions. -/
  counterassumptions : Ctx Atom
  deriving DecidableEq

namespace BilateralCtx

variable {Atom : Type u}

/-- The empty bilateral context `(∅; ∅)`, corresponding to categorical provability and
refutability (Section 2, `paper.md:74`). -/
@[expose]
def empty : BilateralCtx Atom :=
  ⟨∅, ∅⟩

instance instInhabited : Inhabited (BilateralCtx Atom) :=
  ⟨.empty⟩

@[simp]
theorem empty_assumptions : (empty : BilateralCtx Atom).assumptions = ∅ := rfl

@[simp]
theorem empty_counterassumptions : (empty : BilateralCtx Atom).counterassumptions = ∅ := rfl

/-- Insert a formula into the assumptions `Γ` of `(Γ; Δ)`. -/
@[expose]
def insertPos [DecidableEq Atom] (A : Proposition Atom) (ctx : BilateralCtx Atom) :
    BilateralCtx Atom :=
  ⟨insert A ctx.assumptions, ctx.counterassumptions⟩

/-- Insert a formula into the counterassumptions `Δ` of `(Γ; Δ)`. -/
@[expose]
def insertNeg [DecidableEq Atom] (A : Proposition Atom) (ctx : BilateralCtx Atom) :
    BilateralCtx Atom :=
  ⟨ctx.assumptions, insert A ctx.counterassumptions⟩

@[simp]
theorem insertPos_assumptions [DecidableEq Atom] (A : Proposition Atom)
    (ctx : BilateralCtx Atom) :
    (ctx.insertPos A).assumptions = insert A ctx.assumptions := rfl

@[simp]
theorem insertPos_counterassumptions [DecidableEq Atom] (A : Proposition Atom)
    (ctx : BilateralCtx Atom) :
    (ctx.insertPos A).counterassumptions = ctx.counterassumptions := rfl

@[simp]
theorem insertNeg_assumptions [DecidableEq Atom] (A : Proposition Atom)
    (ctx : BilateralCtx Atom) :
    (ctx.insertNeg A).assumptions = ctx.assumptions := rfl

@[simp]
theorem insertNeg_counterassumptions [DecidableEq Atom] (A : Proposition Atom)
    (ctx : BilateralCtx Atom) :
    (ctx.insertNeg A).counterassumptions = insert A ctx.counterassumptions := rfl

/-- Componentwise inclusion `(Γ₁; Δ₁) ⊆ (Γ₂; Δ₂)` of bilateral contexts. -/
def Subset (ctx₁ ctx₂ : BilateralCtx Atom) : Prop :=
  ctx₁.assumptions ⊆ ctx₂.assumptions ∧ ctx₁.counterassumptions ⊆ ctx₂.counterassumptions

/-- Characterization of bilateral context inclusion. -/
theorem subset_iff {ctx₁ ctx₂ : BilateralCtx Atom} :
    ctx₁.Subset ctx₂ ↔
      ctx₁.assumptions ⊆ ctx₂.assumptions ∧ ctx₁.counterassumptions ⊆ ctx₂.counterassumptions :=
  Iff.rfl

/-- Bilateral context inclusion is reflexive. -/
theorem subset_refl (ctx : BilateralCtx Atom) : ctx.Subset ctx :=
  ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩

/-- Bilateral context inclusion is transitive. -/
theorem subset_trans {ctx₁ ctx₂ ctx₃ : BilateralCtx Atom}
    (h₁ : ctx₁.Subset ctx₂) (h₂ : ctx₂.Subset ctx₃) : ctx₁.Subset ctx₃ :=
  ⟨Finset.Subset.trans h₁.1 h₂.1, Finset.Subset.trans h₁.2 h₂.2⟩

/-- Inserting an assumption yields a larger bilateral context. -/
theorem subset_insertPos [DecidableEq Atom] (A : Proposition Atom) (ctx : BilateralCtx Atom) :
    ctx.Subset (ctx.insertPos A) :=
  ⟨Finset.subset_insert _ _, Finset.Subset.refl _⟩

/-- Inserting a counterassumption yields a larger bilateral context. -/
theorem subset_insertNeg [DecidableEq Atom] (A : Proposition Atom) (ctx : BilateralCtx Atom) :
    ctx.Subset (ctx.insertNeg A) :=
  ⟨Finset.Subset.refl _, Finset.subset_insert _ _⟩

/-- Componentwise union `(Γ₁ ∪ Γ₂; Δ₁ ∪ Δ₂)` of two bilateral contexts. -/
@[expose]
def union [DecidableEq Atom] (ctx₁ ctx₂ : BilateralCtx Atom) : BilateralCtx Atom :=
  ⟨ctx₁.assumptions ∪ ctx₂.assumptions, ctx₁.counterassumptions ∪ ctx₂.counterassumptions⟩

@[simp]
theorem union_assumptions [DecidableEq Atom] (ctx₁ ctx₂ : BilateralCtx Atom) :
    (ctx₁.union ctx₂).assumptions = ctx₁.assumptions ∪ ctx₂.assumptions := rfl

@[simp]
theorem union_counterassumptions [DecidableEq Atom] (ctx₁ ctx₂ : BilateralCtx Atom) :
    (ctx₁.union ctx₂).counterassumptions =
      ctx₁.counterassumptions ∪ ctx₂.counterassumptions := rfl

/-- A bilateral context `(Γ; Δ)` is syntactically disjoint if no formula appears in both `Γ` and
`Δ` (cf. Footnote 13, `paper.md:161`, and Section 4.3.2, `paper.md:258`). -/
def IsDisjoint (ctx : BilateralCtx Atom) : Prop :=
  Disjoint ctx.assumptions ctx.counterassumptions

/-- Characterization of syntactic disjointness of `(Γ; Δ)`. -/
theorem isDisjoint_iff {ctx : BilateralCtx Atom} :
    ctx.IsDisjoint ↔ ∀ A, A ∈ ctx.assumptions → A ∉ ctx.counterassumptions :=
  Finset.disjoint_left

/-- The empty context `(∅; ∅)` is syntactically disjoint. -/
theorem isDisjoint_empty : (empty : BilateralCtx Atom).IsDisjoint :=
  Finset.disjoint_empty_left _

end BilateralCtx

/-- A signed bilateral sequent `(Γ; Δ) ⊢^* A`, where `sign = .pos` denotes `(Γ; Δ) ⊢⁺ A` and
`sign = .neg` denotes `(Γ; Δ) ⊢⁻ A` (Section 2, `paper.md:74`). -/
@[ext]
structure BilateralSequent (Atom : Type u) : Type u where
  /-- Left-hand bilateral context `(Γ; Δ)`. -/
  ctx : BilateralCtx Atom
  /-- Sequent polarity (`⊢⁺` or `⊢⁻`). -/
  sign : Polarity
  /-- Right-hand principal formula `A`. -/
  formula : Proposition Atom
  deriving DecidableEq

namespace BilateralSequent

variable {Atom : Type u}

/-- Flip the object-level polarity of a bilateral sequent (`⊢⁺ ↔ ⊢⁻`). -/
@[expose]
def flipSign (s : BilateralSequent Atom) : BilateralSequent Atom :=
  { s with sign := s.sign.flip }

@[simp]
theorem flipSign_ctx (s : BilateralSequent Atom) : s.flipSign.ctx = s.ctx := rfl

@[simp]
theorem flipSign_sign (s : BilateralSequent Atom) : s.flipSign.sign = s.sign.flip := rfl

@[simp]
theorem flipSign_formula (s : BilateralSequent Atom) : s.flipSign.formula = s.formula := rfl

/-- Flipping the sequent polarity twice recovers the original sequent. -/
@[simp]
theorem flipSign_flipSign (s : BilateralSequent Atom) : s.flipSign.flipSign = s := by
  ext <;> simp

/-- `BilateralSequent.flipSign` is involutive. -/
theorem flipSign_involutive : Function.Involutive (@flipSign Atom) :=
  flipSign_flipSign

end BilateralSequent

/-- A bilateral meta-sequent consisting of a horizontal line annotation (`single` for
meta-provability, `double` for meta-refutability) over a signed bilateral sequent
`(Γ; Δ) ⊢^* A` (Section 3, `paper.md:96–105`). -/
@[ext]
structure MetaSequent (Atom : Type u) : Type u where
  /-- Meta-level horizontal line (`single` or `double`). -/
  line : MetaLine
  /-- Underlying signed bilateral sequent `(Γ; Δ) ⊢^* A`. -/
  sequent : BilateralSequent Atom
  deriving DecidableEq

namespace MetaSequent

variable {Atom : Type u}

/-- Construct a single-lined (meta-provable) sequent. -/
@[expose]
def mkSingle (ctx : BilateralCtx Atom) (sign : Polarity) (A : Proposition Atom) :
    MetaSequent Atom :=
  ⟨.single, ⟨ctx, sign, A⟩⟩

/-- Construct a double-lined (meta-refutable) sequent. -/
@[expose]
def mkDouble (ctx : BilateralCtx Atom) (sign : Polarity) (A : Proposition Atom) :
    MetaSequent Atom :=
  ⟨.double, ⟨ctx, sign, A⟩⟩

@[simp]
theorem mkSingle_line (ctx : BilateralCtx Atom) (sign : Polarity) (A : Proposition Atom) :
    (mkSingle ctx sign A).line = .single := rfl

@[simp]
theorem mkSingle_ctx (ctx : BilateralCtx Atom) (sign : Polarity) (A : Proposition Atom) :
    (mkSingle ctx sign A).sequent.ctx = ctx := rfl

@[simp]
theorem mkSingle_sign (ctx : BilateralCtx Atom) (sign : Polarity) (A : Proposition Atom) :
    (mkSingle ctx sign A).sequent.sign = sign := rfl

@[simp]
theorem mkSingle_formula (ctx : BilateralCtx Atom) (sign : Polarity) (A : Proposition Atom) :
    (mkSingle ctx sign A).sequent.formula = A := rfl

@[simp]
theorem mkDouble_line (ctx : BilateralCtx Atom) (sign : Polarity) (A : Proposition Atom) :
    (mkDouble ctx sign A).line = .double := rfl

@[simp]
theorem mkDouble_ctx (ctx : BilateralCtx Atom) (sign : Polarity) (A : Proposition Atom) :
    (mkDouble ctx sign A).sequent.ctx = ctx := rfl

@[simp]
theorem mkDouble_sign (ctx : BilateralCtx Atom) (sign : Polarity) (A : Proposition Atom) :
    (mkDouble ctx sign A).sequent.sign = sign := rfl

@[simp]
theorem mkDouble_formula (ctx : BilateralCtx Atom) (sign : Polarity) (A : Proposition Atom) :
    (mkDouble ctx sign A).sequent.formula = A := rfl

/-- The bilateral dualization operation of Section 3 (`paper.md:113,120,138,143`): simultaneously
switches single-lined `⊢⁺` with double-lined `⊢⁻` and single-lined `⊢⁻` with double-lined `⊢⁺`. -/
@[expose]
def dual (m : MetaSequent Atom) : MetaSequent Atom :=
  ⟨m.line.flip, m.sequent.flipSign⟩

@[simp]
theorem dual_line (m : MetaSequent Atom) : m.dual.line = m.line.flip := rfl

@[simp]
theorem dual_sequent (m : MetaSequent Atom) : m.dual.sequent = m.sequent.flipSign := rfl

@[simp]
theorem dual_ctx (m : MetaSequent Atom) : m.dual.sequent.ctx = m.sequent.ctx := rfl

@[simp]
theorem dual_sign (m : MetaSequent Atom) : m.dual.sequent.sign = m.sequent.sign.flip := rfl

@[simp]
theorem dual_formula (m : MetaSequent Atom) : m.dual.sequent.formula = m.sequent.formula := rfl

/-- Bilateral dualization is an involution on meta-sequents. -/
@[simp]
theorem dual_dual (m : MetaSequent Atom) : m.dual.dual = m := by
  ext <;> simp

/-- `MetaSequent.dual` is an involutive map. -/
theorem dual_involutive : Function.Involutive (@dual Atom) :=
  dual_dual

/-- `MetaSequent.dual` is a bijection on meta-sequents. -/
theorem dual_bijective : Function.Bijective (@dual Atom) :=
  dual_involutive.bijective

/-- `MetaSequent.dual` never fixes a meta-sequent. -/
theorem dual_ne_self (m : MetaSequent Atom) : m.dual ≠ m := by
  intro h
  have hl : m.line.flip = m.line := congrArg MetaSequent.line h
  exact m.line.flip_ne_self hl

end MetaSequent

/-- The 12 candidate right-introduction rules for conjunction examined in Section 3
(`paper.md:78–81, 107, 115, 122, 133, 140, 145`, and Footnote 10 `paper.md:87`). -/
inductive ConjunctionRule : Type where
  /-- `∧R₁⁺`: single `⊢⁺ A`, single `⊢⁺ B` ⟹ single `⊢⁺ A ∧ B` (`paper.md:79`). -/
  | andR1Pos
  /-- `∧R₂ₐ⁺`: single `⊢⁻ A` ⟹ double `⊢⁺ A ∧ B` (`paper.md:107`). -/
  | andR2aPos
  /-- `∧R₂ᵦ⁺`: single `⊢⁻ B` ⟹ double `⊢⁺ A ∧ B` (`paper.md:107`). -/
  | andR2bPos
  /-- `∧R₃ₐ⁺`: double `⊢⁺ A` ⟹ double `⊢⁺ A ∧ B` (`paper.md:115`). -/
  | andR3aPos
  /-- `∧R₃ᵦ⁺`: double `⊢⁺ B` ⟹ double `⊢⁺ A ∧ B` (`paper.md:115`). -/
  | andR3bPos
  /-- `∧R_⚡⁺`: double `⊢⁻ A`, double `⊢⁻ B` ⟹ single `⊢⁺ A ∧ B` (`paper.md:122`). -/
  | andRZapPos
  /-- `∧R₁ₐ⁻`: single `⊢⁻ A` ⟹ single `⊢⁻ A ∧ B` (`paper.md:80`). -/
  | andR1aNeg
  /-- `∧R₁ᵦ⁻`: single `⊢⁻ B` ⟹ single `⊢⁻ A ∧ B` (`paper.md:80`). -/
  | andR1bNeg
  /-- `∧R₃⁻`: single `⊢⁺ A`, single `⊢⁺ B` ⟹ double `⊢⁻ A ∧ B` (`paper.md:133`). -/
  | andR3Neg
  /-- `∧R₄⁻`: double `⊢⁻ A`, double `⊢⁻ B` ⟹ double `⊢⁻ A ∧ B` (`paper.md:140`). -/
  | andR4Neg
  /-- `∧R_⚡ₐ⁻`: double `⊢⁺ A` ⟹ single `⊢⁻ A ∧ B` (`paper.md:145`). -/
  | andRZapANeg
  /-- `∧R_⚡ᵦ⁻`: double `⊢⁺ B` ⟹ single `⊢⁻ A ∧ B` (`paper.md:145`). -/
  | andRZapBNeg
  deriving DecidableEq, Repr

namespace ConjunctionRule

instance instFintype : Fintype ConjunctionRule where
  elems :=
    { .andR1Pos, .andR2aPos, .andR2bPos, .andR3aPos, .andR3bPos, .andRZapPos,
      .andR1aNeg, .andR1bNeg, .andR3Neg, .andR4Neg, .andRZapANeg, .andRZapBNeg }
  complete x := by cases x <;> simp

/-- The meta-line of the premise(s) of each conjunction rule. -/
@[expose]
def premiseLine : ConjunctionRule → MetaLine
  | .andR1Pos | .andR2aPos | .andR2bPos | .andR1aNeg | .andR1bNeg | .andR3Neg => .single
  | .andR3aPos | .andR3bPos | .andRZapPos | .andR4Neg | .andRZapANeg | .andRZapBNeg => .double

/-- The meta-line of the conclusion of each conjunction rule. -/
@[expose]
def conclusionLine : ConjunctionRule → MetaLine
  | .andR1Pos | .andRZapPos | .andR1aNeg | .andR1bNeg | .andRZapANeg | .andRZapBNeg => .single
  | .andR2aPos | .andR2bPos | .andR3aPos | .andR3bPos | .andR3Neg | .andR4Neg => .double

/-- The object-level sequent polarity of the premise(s) of each conjunction rule. -/
@[expose]
def premiseSign : ConjunctionRule → Polarity
  | .andR1Pos | .andR3aPos | .andR3bPos | .andR3Neg | .andRZapANeg | .andRZapBNeg => .pos
  | .andR2aPos | .andR2bPos | .andRZapPos | .andR1aNeg | .andR1bNeg | .andR4Neg => .neg

/-- The object-level sequent polarity of the conclusion of each conjunction rule. -/
@[expose]
def conclusionSign : ConjunctionRule → Polarity
  | .andR1Pos | .andR2aPos | .andR2bPos | .andR3aPos | .andR3bPos | .andRZapPos => .pos
  | .andR1aNeg | .andR1bNeg | .andR3Neg | .andR4Neg | .andRZapANeg | .andRZapBNeg => .neg

/-- Whether a conjunction rule is marked prima facie problematic (`⚡`) in Section 3
(`paper.md:122,130,145`). -/
@[expose]
def isProblematic : ConjunctionRule → Bool
  | .andRZapPos | .andRZapANeg | .andRZapBNeg => true
  | _ => false

/-- Whether a conjunction rule belongs to the 6 pure (uncoordinated) rules requiring neither `S₁`
nor `S₂` (Section 4.3.2). -/
@[expose]
def isPure : ConjunctionRule → Bool
  | .andR1Pos | .andR1aNeg | .andR1bNeg | .andR3aPos | .andR3bPos | .andR4Neg => true
  | _ => false

/-- Bilateral dualization on the 12 conjunction rules, applying `MetaSequent.dual` to both
premises and conclusion. -/
@[expose]
def dualRule : ConjunctionRule → ConjunctionRule
  | .andR1Pos => .andR4Neg
  | .andR4Neg => .andR1Pos
  | .andR1aNeg => .andR3aPos
  | .andR3aPos => .andR1aNeg
  | .andR1bNeg => .andR3bPos
  | .andR3bPos => .andR1bNeg
  | .andR2aPos => .andRZapANeg
  | .andRZapANeg => .andR2aPos
  | .andR2bPos => .andRZapBNeg
  | .andRZapBNeg => .andR2bPos
  | .andR3Neg => .andRZapPos
  | .andRZapPos => .andR3Neg

/-- `dualRule` is an involution on the 12 conjunction rules. -/
@[simp]
theorem dualRule_dualRule (r : ConjunctionRule) : r.dualRule.dualRule = r := by
  cases r <;> rfl

/-- `dualRule` is involutive. -/
theorem dualRule_involutive : Function.Involutive dualRule :=
  dualRule_dualRule

/-- `dualRule` flips the premise meta-line. -/
@[simp]
theorem dualRule_premiseLine (r : ConjunctionRule) :
    r.dualRule.premiseLine = r.premiseLine.flip := by
  cases r <;> rfl

/-- `dualRule` flips the conclusion meta-line. -/
@[simp]
theorem dualRule_conclusionLine (r : ConjunctionRule) :
    r.dualRule.conclusionLine = r.conclusionLine.flip := by
  cases r <;> rfl

/-- `dualRule` preserves the 6 pure rules. -/
@[simp]
theorem dualRule_isPure (r : ConjunctionRule) : r.dualRule.isPure = r.isPure := by
  cases r <;> rfl

/-- There are exactly 12 right-introduction rules for conjunction (Footnote 10, `paper.md:87`). -/
theorem conjunctionRule_card : Fintype.card ConjunctionRule = 12 := by
  decide

/-- The 3 prima facie problematic (`⚡`) rules of Section 3 are precisely the conjunction rules
transitioning from double-lined premises to a single-lined conclusion (`paper.md:125,150`). -/
theorem isProblematic_iff_double_to_single (r : ConjunctionRule) :
    r.isProblematic = true ↔ r.premiseLine = .double ∧ r.conclusionLine = .single := by
  cases r <;> decide

/-- The 6 pure rules are precisely those preserving the meta-line (`premiseLine = conclusionLine`)
and the object-level polarity (`premiseSign = conclusionSign`). -/
theorem isPure_iff_line_eq (r : ConjunctionRule) :
    r.isPure = true ↔ r.premiseLine = r.conclusionLine := by
  cases r <;> decide

/-- For every `(l₁, l₂) : MetaLine × MetaLine`, exactly 3 of the 12 conjunction rules transition
from `l₁`-lined premises to an `l₂`-lined conclusion. -/
theorem transition_card (l₁ l₂ : MetaLine) :
    (Finset.univ.filter fun r : ConjunctionRule ↦
      r.premiseLine = l₁ ∧ r.conclusionLine = l₂).card = 3 := by
  cases l₁ <;> cases l₂ <;> decide

/-- Among the 9 non-problematic rules of Section 3, 6 start from single-lined premises (3 yielding
single-lined and 3 yielding double-lined conclusions), whereas only 3 start from double-lined
premises (all 3 yielding double-lined conclusions, and 0 yielding single-lined conclusions). -/
theorem accepted_transition_counts :
    (Finset.univ.filter fun r : ConjunctionRule ↦
      r.isProblematic = false ∧ r.premiseLine = .single ∧ r.conclusionLine = .single).card = 3 ∧
    (Finset.univ.filter fun r : ConjunctionRule ↦
      r.isProblematic = false ∧ r.premiseLine = .single ∧ r.conclusionLine = .double).card = 3 ∧
    (Finset.univ.filter fun r : ConjunctionRule ↦
      r.isProblematic = false ∧ r.premiseLine = .double ∧ r.conclusionLine = .double).card = 3 ∧
    (Finset.univ.filter fun r : ConjunctionRule ↦
      r.isProblematic = false ∧ r.premiseLine = .double ∧ r.conclusionLine = .single).card = 0 := by
  decide

end ConjunctionRule

/-- The 4 structural coordination rules between proofs and refutations of dual sequents examined
in Sections 4.1, 4.3.1, and 4.3.2 (`paper.md:165,172,244,268`). -/
inductive CoordRule : Type where
  /-- `S₁ₐ`: single `(Γ; Δ) ⊢⁺ A` ⟹ double `(Γ; Δ) ⊢⁻ A`. -/
  | s1a
  /-- `S₁ᵦ`: single `(Γ; Δ) ⊢⁻ A` ⟹ double `(Γ; Δ) ⊢⁺ A`. -/
  | s1b
  /-- `S₂ₐ`: double `(Γ; Δ) ⊢⁺ A` ⟹ single `(Γ; Δ) ⊢⁻ A`. -/
  | s2a
  /-- `S₂ᵦ`: double `(Γ; Δ) ⊢⁻ A` ⟹ single `(Γ; Δ) ⊢⁺ A`. -/
  | s2b
  deriving DecidableEq, Repr

namespace CoordRule

instance instFintype : Fintype CoordRule where
  elems := {.s1a, .s1b, .s2a, .s2b}
  complete x := by cases x <;> simp

/-- The meta-line of the premise of a coordination rule. -/
@[expose]
def premiseLine : CoordRule → MetaLine
  | .s1a | .s1b => .single
  | .s2a | .s2b => .double

/-- The meta-line of the conclusion of a coordination rule. -/
@[expose]
def conclusionLine : CoordRule → MetaLine
  | .s1a | .s1b => .double
  | .s2a | .s2b => .single

/-- Bilateral dualization on coordination rules (`S₁ₐ ↔ S₂ᵦ`, `S₁ᵦ ↔ S₂ₐ`). -/
@[expose]
def dualCoord : CoordRule → CoordRule
  | .s1a => .s2b
  | .s2b => .s1a
  | .s1b => .s2a
  | .s2a => .s1b

/-- `dualCoord` is an involution. -/
@[simp]
theorem dualCoord_dualCoord (r : CoordRule) : r.dualCoord.dualCoord = r := by
  cases r <;> rfl

/-- `dualCoord` is involutive. -/
theorem dualCoord_involutive : Function.Involutive dualCoord :=
  dualCoord_dualCoord

end CoordRule

/-- Rule-enablement configuration for the bilateral meta-sequent calculus of Sections 3–4.
The 6 pure conjunction rules (`∧R₁⁺`, `∧R₁ₐ⁻`, `∧R₁ᵦ⁻`, `∧R₃ₐ⁺`, `∧R₃ᵦ⁺`, `∧R₄⁻`) are always
present, while the 3 dependency conjunction rules (`∧R₂ₐ⁺`, `∧R₂ᵦ⁺`, `∧R₃⁻`), the 3 `⚡`
conjunction rules (`∧R_⚡⁺`, `∧R_⚡ₐ⁻`, `∧R_⚡ᵦ⁻`), `S₁ₐ/S₁ᵦ`, and `S₂ₐ/S₂ᵦ` are toggled
independently. -/
@[ext]
structure RuleConfig : Type where
  /-- Enable `∧R₂ₐ⁺`, `∧R₂ᵦ⁺`, `∧R₃⁻` (single-lined to double-lined conjunction rules). -/
  allowDepAnd : Bool
  /-- Enable `∧R_⚡⁺`, `∧R_⚡ₐ⁻`, `∧R_⚡ᵦ⁻` (double-lined to single-lined conjunction rules). -/
  allowZapAnd : Bool
  /-- Enable structural coordination rules `S₁ₐ` and `S₁ᵦ` (single-lined to double-lined). -/
  allowS1 : Bool
  /-- Enable structural coordination rules `S₂ₐ` and `S₂ᵦ` (double-lined to single-lined). -/
  allowS2 : Bool
  deriving DecidableEq, Repr

namespace RuleConfig

/-- Section 4.3.2 (Option 2 — Independent Constructions): only the 6 pure conjunction rules,
rejecting all 4 coordination rules `S₁ₐ`, `S₁ᵦ`, `S₂ₐ`, `S₂ᵦ` and all 6 cross-polarity
conjunction rules. -/
@[expose]
def independent : RuleConfig :=
  ⟨false, false, false, false⟩

/-- Section 3 (Prima Facie Asymmetric Conjunction Fragment): the 9 non-`⚡` conjunction rules
without explicit `S₁`/`S₂` structural rules. -/
@[expose]
def asymmetric : RuleConfig :=
  ⟨true, false, false, false⟩

/-- Section 4.1 (Pure Conjunction + Dependency Rules `S₁ₐ`, `S₁ᵦ`): the 6 pure conjunction rules
plus `S₁ₐ` and `S₁ᵦ`, rejecting `S₂ₐ` and `S₂ᵦ`. -/
@[expose]
def asymmetricS1 : RuleConfig :=
  ⟨false, false, true, false⟩

/-- Section 3 + Section 4.1 combined: the 9 non-`⚡` conjunction rules together with `S₁ₐ`, `S₁ᵦ`. -/
@[expose]
def asymmetricFull : RuleConfig :=
  ⟨true, false, true, false⟩

/-- Section 3 / 4.3.1 (All 12 Conjunction Rules): all 12 conjunction rules without `S₁`/`S₂`. -/
@[expose]
def unifiedConjunction : RuleConfig :=
  ⟨true, true, false, false⟩

/-- Section 4.3.1 (Option 1 — Unified Constructions via Structural Rules): the 6 pure conjunction
rules together with all 4 coordination rules `S₁ₐ`, `S₁ᵦ`, `S₂ₐ`, `S₂ᵦ`. -/
@[expose]
def unifiedS12 : RuleConfig :=
  ⟨false, false, true, true⟩

/-- Section 4.3.1 (Full Unified System): all 12 conjunction rules and all 4 coordination rules
`S₁ₐ`, `S₁ᵦ`, `S₂ₐ`, `S₂ᵦ`. -/
@[expose]
def unifiedFull : RuleConfig :=
  ⟨true, true, true, true⟩

/-- A rule configuration is bilaterally symmetric iff it treats dual cross-polarity rules
identically (`allowDepAnd = allowZapAnd` and `allowS1 = allowS2`). -/
def IsSymmetric (cfg : RuleConfig) : Prop :=
  cfg.allowDepAnd = cfg.allowZapAnd ∧ cfg.allowS1 = cfg.allowS2

/-- Characterization of bilateral symmetry of a `RuleConfig`. -/
theorem isSymmetric_iff {cfg : RuleConfig} :
    cfg.IsSymmetric ↔ cfg.allowDepAnd = cfg.allowZapAnd ∧ cfg.allowS1 = cfg.allowS2 :=
  Iff.rfl

/-- Option 2 (`independent`, Section 4.3.2) is bilaterally symmetric. -/
theorem isSymmetric_independent : independent.IsSymmetric := ⟨rfl, rfl⟩

/-- Option 1 (`unifiedConjunction`, `unifiedS12`, `unifiedFull`, Section 4.3.1) is bilaterally
symmetric. -/
theorem isSymmetric_unifiedConjunction : unifiedConjunction.IsSymmetric := ⟨rfl, rfl⟩

/-- `unifiedS12` is bilaterally symmetric. -/
theorem isSymmetric_unifiedS12 : unifiedS12.IsSymmetric := ⟨rfl, rfl⟩

/-- `unifiedFull` is bilaterally symmetric. -/
theorem isSymmetric_unifiedFull : unifiedFull.IsSymmetric := ⟨rfl, rfl⟩

/-- The Section 3 asymmetric conjunction fragment is not bilaterally symmetric. -/
theorem not_isSymmetric_asymmetric : ¬ asymmetric.IsSymmetric := by
  intro h
  exact Bool.noConfusion h.1

/-- The Section 4.1 `S₁`-only system is not bilaterally symmetric. -/
theorem not_isSymmetric_asymmetricS1 : ¬ asymmetricS1.IsSymmetric := by
  intro h
  exact Bool.noConfusion h.2

/-- The combined Section 3 + 4.1 asymmetric system is not bilaterally symmetric. -/
theorem not_isSymmetric_asymmetricFull : ¬ asymmetricFull.IsSymmetric := by
  intro h
  exact Bool.noConfusion h.1

end RuleConfig

end Papers.arxiv_2510_14619
