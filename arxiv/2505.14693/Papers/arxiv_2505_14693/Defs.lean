module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Aragão, "Propositional Measure
   Logic", arXiv:2505.14693, https://arxiv.org/abs/2505.14693. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Logics.Propositional.Defs
public import CslibFrontier.Logics.Propositional.Semantics
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Set.Countable

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Tauto

/-!
# Propositional Measure Logic: Syntax, Well-Formed Sequences, Association, and Justification

This module formalizes the foundational syntactic and semantic structures of Propositional Measure
Logic (PML) from Francisco Aragão, *Propositional Measure Logic* (`arXiv:2505.14693`, `main.tex`,
Section 2, Definitions 1–5):

- Well-formed formulas (`Formula`, Definition 1, `def:Formula`, `main.tex:83-95`), connected to
  `Cslib.Logic.PL.Proposition` and its Boolean semantics in
  `CslibFrontier.Logics.Propositional.Semantics`.
- Well-formed sequences of truth valuations (`WFS`, Definition 2, `def:SequenceBemFormada`,
  `main.tex:111-124`) and the set `WFS(C)` generated from a collection `C` of valuations.
- The syntactic association relation (`Associated`, `associatedFinset`, Definition 3,
  `def:associacao`, `main.tex:130-152`), together with the cardinality and countability properties
  stated in `main.tex:163-164, 172-173`.
- The semantic justification relation (`Justifies`, `justifyingFinset`, Definition 4,
  `def:justificacaoBis`, `main.tex:178-209`) and the PML system pair (`pml`, Definition 5,
  `def:PML`, `main.tex:255-261`).
- The constant-valuation sequence embedding `constWFS` and its fundamental equivalence with
  classical truth (`justifies_constWFS_iff`).
-/

public section

namespace Papers.arxiv_2505_14693

universe u

/-! ### Definition 1: Propositional Formulas and Classical Semantics -/

/-- Well-formed formulas (`WFF`) of Propositional Measure Logic over a type `Atom` of
propositional letters (Definition 1, `def:Formula`, `main.tex:83-95`). -/
inductive Formula (Atom : Type u) : Type u
  /-- Atomic propositional letter. -/
  | atom (a : Atom) : Formula Atom
  /-- Unary negation `¬ α`. -/
  | neg (α : Formula Atom) : Formula Atom
  /-- Binary disjunction `α ∨ β`. -/
  | or (α β : Formula Atom) : Formula Atom
  /-- Binary implication `α → β`. -/
  | imp (α β : Formula Atom) : Formula Atom
  deriving DecidableEq

/-- A classical truth valuation assigns a Boolean truth value to each propositional letter. -/
abbrev Valuation (Atom : Type u) : Type u := Atom → Bool

namespace Formula

variable {Atom : Type u}

/-- Derived conjunction `α ∧ β := ¬(¬α ∨ ¬β)`, preserving binary association tree shape and
conjunctive justification semantics (used in Example 5 and the soundness proof). -/
def and (α β : Formula Atom) : Formula Atom :=
  neg (or (neg α) (neg β))

/-- De Morgan expansion of derived conjunction `α ∧ β`. -/
theorem and_eq_neg_or_neg (α β : Formula Atom) :
    and α β = neg (or (neg α) (neg β)) := by rfl

/-- Number of atomic occurrences (leaves) in a formula. -/
def leafCount : Formula Atom → ℕ
  | .atom _ => 1
  | .neg α => α.leafCount
  | .or α β => α.leafCount + β.leafCount
  | .imp α β => α.leafCount + β.leafCount

@[simp]
theorem leafCount_atom (a : Atom) : (atom a).leafCount = 1 := by rfl

@[simp]
theorem leafCount_neg (α : Formula Atom) : (neg α).leafCount = α.leafCount := by rfl

@[simp]
theorem leafCount_or (α β : Formula Atom) :
    (or α β).leafCount = α.leafCount + β.leafCount := by rfl

@[simp]
theorem leafCount_imp (α β : Formula Atom) :
    (imp α β).leafCount = α.leafCount + β.leafCount := by rfl

@[simp]
theorem leafCount_and (α β : Formula Atom) :
    (and α β).leafCount = α.leafCount + β.leafCount := by rfl

/-- Every formula contains at least one atomic leaf. -/
theorem leafCount_pos (φ : Formula Atom) : 0 < φ.leafCount := by
  induction φ with
  | atom _ => exact Nat.one_pos
  | neg _ ih => exact ih
  | or _ _ ih₁ _ => exact Nat.add_pos_left ih₁ _
  | imp _ _ ih₁ _ => exact Nat.add_pos_left ih₁ _

/-- Canonical translation from a PML `Formula` to an upstream `Cslib.Logic.PL.Proposition`. -/
def toProposition : Formula Atom → Cslib.Logic.PL.Proposition Atom
  | .atom a => .atom a
  | .neg α => .neg α.toProposition
  | .or α β => .or α.toProposition β.toProposition
  | .imp α β => .imp α.toProposition β.toProposition

@[simp]
theorem toProposition_atom (a : Atom) :
    (atom a).toProposition = Cslib.Logic.PL.Proposition.atom a := by rfl

@[simp]
theorem toProposition_neg (α : Formula Atom) :
    (neg α).toProposition = Cslib.Logic.PL.Proposition.neg α.toProposition := by rfl

@[simp]
theorem toProposition_or (α β : Formula Atom) :
    (or α β).toProposition = Cslib.Logic.PL.Proposition.or α.toProposition β.toProposition := by
  rfl

@[simp]
theorem toProposition_imp (α β : Formula Atom) :
    (imp α β).toProposition = Cslib.Logic.PL.Proposition.imp α.toProposition β.toProposition := by
  rfl

/-- Classical Boolean evaluation of a formula under a truth valuation `v`, defined via the
canonical upstream semantics `Cslib.Logic.PL.Proposition.eval`. -/
def evalCL (v : Valuation Atom) (φ : Formula Atom) : Bool :=
  φ.toProposition.eval v

@[simp]
theorem evalCL_atom (v : Valuation Atom) (a : Atom) : (atom a).evalCL v = v a := by
  simp [evalCL]

@[simp]
theorem evalCL_neg (v : Valuation Atom) (α : Formula Atom) :
    (neg α).evalCL v = !α.evalCL v := by
  rw [evalCL, toProposition_neg]
  have hnot : α.toProposition.neg = Cslib.Logic.PL.Proposition.imp α.toProposition ⊥ :=
    (Cslib.Logic.PL.Proposition.not_eq α.toProposition).symm
  rw [hnot, Cslib.Logic.PL.Proposition.eval_imp_bool, Cslib.Logic.PL.Proposition.eval_bot_bool]
  simp [evalCL]

@[simp]
theorem evalCL_or (v : Valuation Atom) (α β : Formula Atom) :
    (or α β).evalCL v = (α.evalCL v || β.evalCL v) := by
  simp [evalCL]

@[simp]
theorem evalCL_imp (v : Valuation Atom) (α β : Formula Atom) :
    (imp α β).evalCL v = (!α.evalCL v || β.evalCL v) := by
  simp [evalCL]

@[simp]
theorem evalCL_and (v : Valuation Atom) (α β : Formula Atom) :
    (and α β).evalCL v = (α.evalCL v && β.evalCL v) := by
  simp [and]

/-- `φ.evalCL v` agrees with the upstream `Cslib` proposition evaluation. -/
theorem evalCL_eq_toProposition_eval (v : Valuation Atom) (φ : Formula Atom) :
    φ.evalCL v = φ.toProposition.eval v := by rfl

end Formula

/-- A formula `φ` is a classical tautology (`⊨_CL φ`) if every truth valuation evaluates it to
`true`. -/
def IsClassicalTautology {Atom : Type u} (φ : Formula Atom) : Prop :=
  ∀ v : Valuation Atom, φ.evalCL v = true

/-- Classical semantic entailment `Γ ⊨_CL φ`: every valuation satisfying all formulas in `Γ`
also satisfies `φ`. -/
def ClassicalEntails {Atom : Type u} (Γ : Set (Formula Atom)) (φ : Formula Atom) : Prop :=
  ∀ v : Valuation Atom, (∀ γ ∈ Γ, γ.evalCL v = true) → φ.evalCL v = true

/-- Unfolding characterization of `IsClassicalTautology`. -/
theorem isClassicalTautology_iff {Atom : Type u} {φ : Formula Atom} :
    IsClassicalTautology φ ↔ ∀ v : Valuation Atom, φ.evalCL v = true := by rfl

/-- Unfolding characterization of `ClassicalEntails`. -/
theorem classicalEntails_iff {Atom : Type u} {Γ : Set (Formula Atom)} {φ : Formula Atom} :
    ClassicalEntails Γ φ ↔
      ∀ v : Valuation Atom, (∀ γ ∈ Γ, γ.evalCL v = true) → φ.evalCL v = true := by rfl

/-- Classical validity of `φ` is equivalent to classical entailment from the empty premise set. -/
theorem isClassicalTautology_iff_classicalEntails_empty {Atom : Type u} {φ : Formula Atom} :
    IsClassicalTautology φ ↔ ClassicalEntails ∅ φ := by
  constructor
  · intro h v _
    exact h v
  · intro h v
    exact h v (fun _ hmem ↦ False.elim hmem)

/-! ### Definition 2: Well-Formed Sequences of Truth Valuations -/

/-- Well-formed sequences (`WFS`) over a type `V` of truth valuations (Definition 2,
`def:SequenceBemFormada`, `main.tex:111-124`): full binary trees whose leaves are valuations. -/
inductive WFS (V : Type u) : Type u
  /-- Atomic sequence `⟨v⟩` consisting of a single valuation. -/
  | leaf (v : V) : WFS V
  /-- Binary sequence `⟨s₁, s₂⟩` formed from two well-formed sequences. -/
  | pair (left right : WFS V) : WFS V
  deriving DecidableEq

namespace WFS

variable {V : Type u}

/-- The `leaf` constructor of `WFS` is injective. -/
theorem leaf_injective : Function.Injective (@WFS.leaf V) := fun _ _ h ↦ by
  cases h
  rfl

/-- The `pair` constructor of `WFS` is injective on pairs. -/
theorem pair_injective : Function.Injective (fun p : WFS V × WFS V ↦ WFS.pair p.1 p.2) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  cases h
  rfl

/-- Number of valuation leaves in a well-formed sequence. -/
def leafCount : WFS V → ℕ
  | .leaf _ => 1
  | .pair s₁ s₂ => s₁.leafCount + s₂.leafCount

@[simp]
theorem leafCount_leaf (v : V) : (leaf v).leafCount = 1 := by rfl

@[simp]
theorem leafCount_pair (s₁ s₂ : WFS V) :
    (pair s₁ s₂).leafCount = s₁.leafCount + s₂.leafCount := by rfl

/-- Depth (height) of a well-formed sequence tree. -/
def depth : WFS V → ℕ
  | .leaf _ => 0
  | .pair s₁ s₂ => max s₁.depth s₂.depth + 1

@[simp]
theorem depth_leaf (v : V) : (leaf v).depth = 0 := by rfl

@[simp]
theorem depth_pair (s₁ s₂ : WFS V) :
    (pair s₁ s₂).depth = max s₁.depth s₂.depth + 1 := by rfl

/-- Predicate `s ∈ WFS(C)` asserting that every valuation leaf of `s` belongs to `C`
(Definition 2, `def:SequenceBemFormada`, `main.tex:111-127`). -/
def GeneratedFrom (C : Set V) : WFS V → Prop
  | .leaf v => v ∈ C
  | .pair s₁ s₂ => s₁.GeneratedFrom C ∧ s₂.GeneratedFrom C

@[simp]
theorem generatedFrom_leaf_iff {C : Set V} {v : V} :
    (leaf v).GeneratedFrom C ↔ v ∈ C := by rfl

/-- Characterization of `GeneratedFrom` on a binary pair. -/
theorem generatedFrom_pair_iff {C : Set V} {s₁ s₂ : WFS V} :
    (pair s₁ s₂).GeneratedFrom C ↔ s₁.GeneratedFrom C ∧ s₂.GeneratedFrom C := by rfl

/-- Right-nested sequence of `n + 1` copies of `v`, used to witness infinitude of `WFS(C)`. -/
def rightSpine (v : V) : ℕ → WFS V
  | 0 => .leaf v
  | n + 1 => .pair (.leaf v) (rightSpine v n)

@[simp]
theorem rightSpine_leafCount (v : V) (n : ℕ) : (rightSpine v n).leafCount = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [rightSpine, ih, Nat.add_comm]

/-- `rightSpine v` is generated from `C` whenever `v ∈ C`. -/
theorem rightSpine_generatedFrom {C : Set V} {v : V} (hv : v ∈ C) (n : ℕ) :
    (rightSpine v n).GeneratedFrom C := by
  induction n with
  | zero => exact hv
  | succ n ih => exact ⟨hv, ih⟩

/-- `rightSpine v` is injective in its length parameter. -/
theorem rightSpine_injective (v : V) : Function.Injective (rightSpine v) := by
  intro m n h
  have hc := congrArg WFS.leafCount h
  simp only [rightSpine_leafCount] at hc
  exact Nat.succ.inj hc

end WFS

/-- The constant-valuation sequence `constWFS v φ` has the exact tree shape of `φ` with `v`
at every leaf. -/
def constWFS {Atom V : Type u} (v : V) : Formula Atom → WFS V
  | .atom _ => .leaf v
  | .neg α => constWFS v α
  | .or α β => .pair (constWFS v α) (constWFS v β)
  | .imp α β => .pair (constWFS v α) (constWFS v β)

@[simp]
theorem constWFS_atom {Atom V : Type u} (v : V) (a : Atom) :
    constWFS v (.atom a) = .leaf v := by rfl

@[simp]
theorem constWFS_neg {Atom V : Type u} (v : V) (α : Formula Atom) :
    constWFS v (.neg α) = constWFS v α := by rfl

@[simp]
theorem constWFS_or {Atom V : Type u} (v : V) (α β : Formula Atom) :
    constWFS v (.or α β) = .pair (constWFS v α) (constWFS v β) := by rfl

@[simp]
theorem constWFS_imp {Atom V : Type u} (v : V) (α β : Formula Atom) :
    constWFS v (.imp α β) = .pair (constWFS v α) (constWFS v β) := by rfl

@[simp]
theorem constWFS_and {Atom V : Type u} (v : V) (α β : Formula Atom) :
    constWFS v (α.and β) = .pair (constWFS v α) (constWFS v β) := by rfl

/-- `constWFS v φ` is generated from any set `C` containing `v`. -/
theorem constWFS_generatedFrom {Atom V : Type u} {C : Set V} {v : V} (hv : v ∈ C)
    (φ : Formula Atom) : (constWFS v φ).GeneratedFrom C := by
  induction φ with
  | atom _ => exact hv
  | neg _ ih => exact ih
  | or _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | imp _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩

/-! ### Definition 3: Syntactic Association and Structural Cardinality -/

/-- Syntactic association relation `φ_s` between a formula `φ` and a well-formed sequence `s`
(Definition 3, `def:associacao`, `main.tex:130-152`). -/
def Associated {Atom V : Type u} : Formula Atom → WFS V → Prop
  | .atom _, .leaf _ => True
  | .atom _, .pair _ _ => False
  | .neg α, s => Associated α s
  | .or _ _, .leaf _ => False
  | .or α β, .pair s₁ s₂ => Associated α s₁ ∧ Associated β s₂
  | .imp _ _, .leaf _ => False
  | .imp α β, .pair s₁ s₂ => Associated α s₁ ∧ Associated β s₂

@[simp]
theorem associated_atom_leaf {Atom V : Type u} (a : Atom) (v : V) :
    Associated (Formula.atom a) (WFS.leaf v) := by trivial

@[simp]
theorem not_associated_atom_pair {Atom V : Type u} (a : Atom) (s₁ s₂ : WFS V) :
    ¬ Associated (Formula.atom a) (WFS.pair s₁ s₂) := by intro h; exact h

@[simp]
theorem associated_neg_iff {Atom V : Type u} (α : Formula Atom) (s : WFS V) :
    Associated (.neg α) s ↔ Associated α s := by rfl

@[simp]
theorem not_associated_or_leaf {Atom V : Type u} (α β : Formula Atom) (v : V) :
    ¬ Associated (.or α β) (.leaf v) := by intro h; exact h

/-- Characterization of `Associated` for a disjunction and a binary pair. -/
theorem associated_or_pair_iff {Atom V : Type u} (α β : Formula Atom) (s₁ s₂ : WFS V) :
    Associated (.or α β) (.pair s₁ s₂) ↔ Associated α s₁ ∧ Associated β s₂ := by rfl

@[simp]
theorem not_associated_imp_leaf {Atom V : Type u} (α β : Formula Atom) (v : V) :
    ¬ Associated (.imp α β) (.leaf v) := by intro h; exact h

/-- Characterization of `Associated` for an implication and a binary pair. -/
theorem associated_imp_pair_iff {Atom V : Type u} (α β : Formula Atom) (s₁ s₂ : WFS V) :
    Associated (.imp α β) (.pair s₁ s₂) ↔ Associated α s₁ ∧ Associated β s₂ := by rfl

@[simp]
theorem not_associated_and_leaf {Atom V : Type u} (α β : Formula Atom) (v : V) :
    ¬ Associated (α.and β) (.leaf v) := by intro h; exact h

/-- Characterization of `Associated` for derived conjunction `α ∧ β` and a binary pair. -/
theorem associated_and_pair_iff {Atom V : Type u} (α β : Formula Atom) (s₁ s₂ : WFS V) :
    Associated (α.and β) (.pair s₁ s₂) ↔ Associated α s₁ ∧ Associated β s₂ := by rfl

/-- Computable decidability of the syntactic association relation `Associated`. -/
instance instDecidableAssociated {Atom V : Type u} :
    (φ : Formula Atom) → (s : WFS V) → Decidable (Associated φ s)
  | .atom a, .leaf v => isTrue (associated_atom_leaf a v)
  | .atom a, .pair s₁ s₂ => isFalse (not_associated_atom_pair a s₁ s₂)
  | .neg α, s =>
      let _ := instDecidableAssociated α s
      decidable_of_iff (Associated α s) (associated_neg_iff α s).symm
  | .or α β, .leaf v => isFalse (not_associated_or_leaf α β v)
  | .or α β, .pair s₁ s₂ =>
      let _ := instDecidableAssociated α s₁
      let _ := instDecidableAssociated β s₂
      decidable_of_iff (Associated α s₁ ∧ Associated β s₂)
        (associated_or_pair_iff α β s₁ s₂).symm
  | .imp α β, .leaf v => isFalse (not_associated_imp_leaf α β v)
  | .imp α β, .pair s₁ s₂ =>
      let _ := instDecidableAssociated α s₁
      let _ := instDecidableAssociated β s₂
      decidable_of_iff (Associated α s₁ ∧ Associated β s₂)
        (associated_imp_pair_iff α β s₁ s₂).symm

/-- Every constant-valuation sequence `constWFS v φ` is associated with `φ`. -/
theorem associated_constWFS {Atom V : Type u} (v : V) (φ : Formula Atom) :
    Associated φ (constWFS v φ) := by
  induction φ with
  | atom _ => trivial
  | neg _ ih => exact ih
  | or _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | imp _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩

/-- Every sequence associated with `φ` has the exact same leaf count as `φ`. -/
theorem Associated.leafCount_eq {Atom V : Type u} {φ : Formula Atom} {s : WFS V}
    (h : Associated φ s) : s.leafCount = φ.leafCount := by
  induction φ generalizing s with
  | atom _ =>
    cases s with
    | leaf _ => rfl
    | pair _ _ => exact False.elim h
  | neg _ ih => exact ih h
  | or _ _ ih₁ ih₂ =>
    cases s with
    | leaf _ => exact False.elim h
    | pair s₁ s₂ =>
      simp only [WFS.leafCount_pair, Formula.leafCount_or]
      rw [ih₁ h.1, ih₂ h.2]
  | imp _ _ ih₁ ih₂ =>
    cases s with
    | leaf _ => exact False.elim h
    | pair s₁ s₂ =>
      simp only [WFS.leafCount_pair, Formula.leafCount_imp]
      rw [ih₁ h.1, ih₂ h.2]

/-- The set `A_φ` of all well-formed sequences generated from `C` and associated with `φ`
(Definition 3, `def:associacao`, `main.tex:151`). -/
def associatedSet {Atom V : Type u} (C : Set V) (φ : Formula Atom) : Set (WFS V) :=
  {s | s.GeneratedFrom C ∧ Associated φ s}

/-- Unfolding characterization of membership in `associatedSet`. -/
theorem mem_associatedSet_iff {Atom V : Type u} {C : Set V} {φ : Formula Atom} {s : WFS V} :
    s ∈ associatedSet C φ ↔ s.GeneratedFrom C ∧ Associated φ s := by rfl

/-- The finite set `A_φ` of all well-formed sequences generated from a finite collection `C`
and associated with `φ` (Definition 3, `def:associacao`, `main.tex:151`). -/
def associatedFinset {Atom V : Type u} (C : Finset V) : Formula Atom → Finset (WFS V)
  | .atom _ => C.map ⟨WFS.leaf, WFS.leaf_injective⟩
  | .neg α => associatedFinset C α
  | .or α β =>
      (associatedFinset C α ×ˢ associatedFinset C β).map
        ⟨fun p ↦ WFS.pair p.1 p.2, WFS.pair_injective⟩
  | .imp α β =>
      (associatedFinset C α ×ˢ associatedFinset C β).map
        ⟨fun p ↦ WFS.pair p.1 p.2, WFS.pair_injective⟩

@[simp]
theorem associatedFinset_atom {Atom V : Type u} (C : Finset V) (a : Atom) :
    associatedFinset C (.atom a) = C.map ⟨WFS.leaf, WFS.leaf_injective⟩ := by rfl

@[simp]
theorem associatedFinset_neg {Atom V : Type u} (C : Finset V) (α : Formula Atom) :
    associatedFinset C (.neg α) = associatedFinset C α := by rfl

@[simp]
theorem associatedFinset_or {Atom V : Type u} (C : Finset V) (α β : Formula Atom) :
    associatedFinset C (.or α β) =
      (associatedFinset C α ×ˢ associatedFinset C β).map
        ⟨fun p ↦ WFS.pair p.1 p.2, WFS.pair_injective⟩ := by rfl

@[simp]
theorem associatedFinset_imp {Atom V : Type u} (C : Finset V) (α β : Formula Atom) :
    associatedFinset C (.imp α β) =
      (associatedFinset C α ×ˢ associatedFinset C β).map
        ⟨fun p ↦ WFS.pair p.1 p.2, WFS.pair_injective⟩ := by rfl

@[simp]
theorem associatedFinset_and {Atom V : Type u} (C : Finset V) (α β : Formula Atom) :
    associatedFinset C (α.and β) =
      (associatedFinset C α ×ˢ associatedFinset C β).map
        ⟨fun p ↦ WFS.pair p.1 p.2, WFS.pair_injective⟩ := by rfl

/-- Membership in `associatedFinset C φ` is equivalent to being generated from `C` and
associated with `φ`. -/
theorem mem_associatedFinset_iff {Atom V : Type u} {C : Finset V} {φ : Formula Atom}
    {s : WFS V} :
    s ∈ associatedFinset C φ ↔ s.GeneratedFrom (C : Set V) ∧ Associated φ s := by
  induction φ generalizing s with
  | atom _ =>
    cases s with
    | leaf v =>
      simp [associatedFinset]
    | pair s₁ s₂ =>
      simp [associatedFinset]
  | neg α ih =>
    simpa [associatedFinset] using ih (s := s)
  | or α β ih₁ ih₂ =>
    cases s with
    | leaf v =>
      simp [associatedFinset]
    | pair s₁ s₂ =>
      simp only [associatedFinset_or, Finset.mem_map, Finset.mem_product,
        Function.Embedding.coeFn_mk, WFS.pair.injEq, Prod.exists, exists_eq_right_right,
        exists_eq_right, WFS.generatedFrom_pair_iff, associated_or_pair_iff]
      rw [ih₁, ih₂]
      tauto
  | imp α β ih₁ ih₂ =>
    cases s with
    | leaf v =>
      simp [associatedFinset]
    | pair s₁ s₂ =>
      simp only [associatedFinset_imp, Finset.mem_map, Finset.mem_product,
        Function.Embedding.coeFn_mk, WFS.pair.injEq, Prod.exists, exists_eq_right_right,
        exists_eq_right, WFS.generatedFrom_pair_iff, associated_imp_pair_iff]
      rw [ih₁, ih₂]
      tauto

/-- Coercion of `associatedFinset C φ` to `Set (WFS V)` coincides with `associatedSet C φ`. -/
theorem coe_associatedFinset {Atom V : Type u} (C : Finset V) (φ : Formula Atom) :
    (associatedFinset C φ : Set (WFS V)) = associatedSet (C : Set V) φ := by
  ext s
  exact mem_associatedFinset_iff

/-- Exact cardinality of the associated-sequence sample space: `|A_φ| = |C|^{leafCount(φ)}`. -/
theorem card_associatedFinset {Atom V : Type u} (C : Finset V) (φ : Formula Atom) :
    (associatedFinset C φ).card = C.card ^ φ.leafCount := by
  induction φ with
  | atom _ =>
    simp [associatedFinset]
  | neg _ ih =>
    simpa [associatedFinset] using ih
  | or α β ih₁ ih₂ =>
    simp [associatedFinset_or, Finset.card_product, ih₁, ih₂, pow_add]
  | imp α β ih₁ ih₂ =>
    simp [associatedFinset_imp, Finset.card_product, ih₁, ih₂, pow_add]

/-- Every constant-valuation sequence `constWFS v φ` with `v ∈ C` belongs to
`associatedFinset C φ`. -/
theorem constWFS_mem_associatedFinset {Atom V : Type u} {C : Finset V} {v : V} (hv : v ∈ C)
    (φ : Formula Atom) : constWFS v φ ∈ associatedFinset C φ :=
  mem_associatedFinset_iff.mpr ⟨constWFS_generatedFrom hv φ, associated_constWFS v φ⟩

/-! ### Countability and Infinitude of `WFS(C)` and `A_φ` (`main.tex:163-164, 172-173`) -/

private def wfsBounded {V : Type u} (C : Set V) : ℕ → Set (WFS V)
  | 0 => WFS.leaf '' C
  | n + 1 =>
      wfsBounded C n ∪
        (fun p : WFS V × WFS V ↦ WFS.pair p.1 p.2) '' (wfsBounded C n ×ˢ wfsBounded C n)

private theorem wfsBounded_mono {V : Type u} {C : Set V} {m n : ℕ} (h : m ≤ n) :
    wfsBounded C m ⊆ wfsBounded C n := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans Set.subset_union_left

private theorem mem_wfsBounded_depth {V : Type u} {C : Set V} {s : WFS V}
    (hs : s.GeneratedFrom C) : s ∈ wfsBounded C s.depth := by
  induction s with
  | leaf v =>
    exact ⟨v, hs, rfl⟩
  | pair s₁ s₂ ih₁ ih₂ =>
    have h₁ : s₁ ∈ wfsBounded C (max s₁.depth s₂.depth) :=
      wfsBounded_mono (le_max_left _ _) (ih₁ hs.1)
    have h₂ : s₂ ∈ wfsBounded C (max s₁.depth s₂.depth) :=
      wfsBounded_mono (le_max_right _ _) (ih₂ hs.2)
    exact Or.inr ⟨(s₁, s₂), ⟨h₁, h₂⟩, rfl⟩

private theorem countable_wfsBounded {V : Type u} {C : Set V} (hC : C.Countable) (n : ℕ) :
    (wfsBounded C n).Countable := by
  induction n with
  | zero => exact hC.image WFS.leaf
  | succ n ih => exact ih.union ((ih.prod ih).image _)

/-- The universe `S* = WFS(C)` generated from any non-empty collection `C` is infinite
(`main.tex:163, 172`). -/
theorem infinite_wfs_generatedFrom {V : Type u} {C : Set V} (hC : C.Nonempty) :
    {s : WFS V | s.GeneratedFrom C}.Infinite := by
  obtain ⟨v, hv⟩ := hC
  exact Set.infinite_of_injective_forall_mem (WFS.rightSpine_injective v)
    (fun n ↦ WFS.rightSpine_generatedFrom hv n)

/-- The universe `S* = WFS(C)` generated from any countable (in particular finite) collection `C`
is countable (`main.tex:163, 172`). -/
theorem countable_wfs_generatedFrom {V : Type u} {C : Set V} (hC : C.Countable) :
    {s : WFS V | s.GeneratedFrom C}.Countable := by
  refine (Set.countable_iUnion (fun n ↦ countable_wfsBounded hC n)).mono ?_
  intro s hs
  exact Set.mem_iUnion.mpr ⟨s.depth, mem_wfsBounded_depth hs⟩

/-- For any finite collection `C`, the set `A_φ` of `φ`-associated sequences is finite
(`main.tex:164, 173`). -/
theorem finite_associatedSet {Atom V : Type u} {C : Set V} (hC : C.Finite) (φ : Formula Atom) :
    (associatedSet C φ).Finite := by
  classical
  have hEq : associatedSet C φ = (associatedFinset hC.toFinset φ : Set (WFS V)) := by
    rw [coe_associatedFinset]
    simp only [Set.Finite.coe_toFinset]
  rw [hEq]
  exact Finset.finite_toSet _

/-- For any non-empty collection `C` and formula `φ`, the set of non-associated well-formed
sequences in `WFS(C)` is infinite (`main.tex:164, 173`). -/
theorem infinite_nonAssociatedSet {Atom V : Type u} {C : Set V} (hC : C.Nonempty)
    (φ : Formula Atom) :
    {s : WFS V | s.GeneratedFrom C ∧ ¬ Associated φ s}.Infinite := by
  obtain ⟨v, hv⟩ := hC
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ WFS.rightSpine v (n + φ.leafCount)) ?_ ?_
  · intro m n h
    have h' := WFS.rightSpine_injective v h
    omega
  · intro n
    refine ⟨WFS.rightSpine_generatedFrom hv _, ?_⟩
    intro hassoc
    have hcnt := hassoc.leafCount_eq
    rw [WFS.rightSpine_leafCount] at hcnt
    omega

/-- For any countable collection `C` and formula `φ`, the set of non-associated well-formed
sequences in `WFS(C)` is countable (`main.tex:164, 173`). -/
theorem countable_nonAssociatedSet {Atom V : Type u} {C : Set V} (hC : C.Countable)
    (φ : Formula Atom) :
    {s : WFS V | s.GeneratedFrom C ∧ ¬ Associated φ s}.Countable :=
  (countable_wfs_generatedFrom hC).mono (fun _ h ↦ h.1)

/-! ### Definitions 4 & 5: Semantic Justification Relation and PML System -/

/-- Semantic justification relation `|≈(s, φ)` between a well-formed sequence `s` and a formula
`φ` (Definition 4, `def:justificacaoBis`, `main.tex:178-209`). Note that `Justifies s φ` requires
`s` to be syntactically associated with `φ`, and in the disjunction clause uses `(s₁, α)` and
`(s₂, β)` (correcting the typographical `s_i` for `s_j` at `main.tex:202`). -/
def Justifies {Atom : Type u} : WFS (Valuation Atom) → Formula Atom → Prop
  | .leaf v, .atom a => v a = true
  | .pair _ _, .atom _ => False
  | s, .neg α => Associated α s ∧ ¬ Justifies s α
  | .leaf _, .or _ _ => False
  | .pair s₁ s₂, .or α β =>
      Associated α s₁ ∧ Associated β s₂ ∧ (Justifies s₁ α ∨ Justifies s₂ β)
  | .leaf _, .imp _ _ => False
  | .pair s₁ s₂, .imp α β =>
      Associated α s₁ ∧ Associated β s₂ ∧ (¬ Justifies s₁ α ∨ Justifies s₂ β)

@[simp]
theorem justifies_atom_leaf_iff {Atom : Type u} (v : Valuation Atom) (a : Atom) :
    Justifies (.leaf v) (.atom a) ↔ v a = true := by rfl

@[simp]
theorem not_justifies_atom_pair {Atom : Type u} (s₁ s₂ : WFS (Valuation Atom)) (a : Atom) :
    ¬ Justifies (.pair s₁ s₂) (.atom a) := by intro h; exact h

@[simp]
theorem not_justifies_or_leaf {Atom : Type u} (v : Valuation Atom) (α β : Formula Atom) :
    ¬ Justifies (.leaf v) (.or α β) := by intro h; exact h

@[simp]
theorem not_justifies_imp_leaf {Atom : Type u} (v : Valuation Atom) (α β : Formula Atom) :
    ¬ Justifies (.leaf v) (.imp α β) := by intro h; exact h

/-- Unconditional characterization of `Justifies` on a negated formula. -/
theorem justifies_neg_full_iff {Atom : Type u} (s : WFS (Valuation Atom)) (α : Formula Atom) :
    Justifies s (.neg α) ↔ Associated α s ∧ ¬ Justifies s α := by
  cases s <;> rfl

/-- Unconditional characterization of `Justifies` on a disjunction and a binary pair. -/
theorem justifies_or_pair_full_iff {Atom : Type u} (s₁ s₂ : WFS (Valuation Atom))
    (α β : Formula Atom) :
    Justifies (.pair s₁ s₂) (.or α β) ↔
      Associated α s₁ ∧ Associated β s₂ ∧ (Justifies s₁ α ∨ Justifies s₂ β) := by rfl

/-- Unconditional characterization of `Justifies` on an implication and a binary pair. -/
theorem justifies_imp_pair_full_iff {Atom : Type u} (s₁ s₂ : WFS (Valuation Atom))
    (α β : Formula Atom) :
    Justifies (.pair s₁ s₂) (.imp α β) ↔
      Associated α s₁ ∧ Associated β s₂ ∧ (¬ Justifies s₁ α ∨ Justifies s₂ β) := by rfl

/-- Computable decidability of the semantic justification relation `Justifies`. -/
instance instDecidableJustifies {Atom : Type u} :
    (s : WFS (Valuation Atom)) → (φ : Formula Atom) → Decidable (Justifies s φ)
  | .leaf v, .atom a =>
      decidable_of_iff (v a = true) (justifies_atom_leaf_iff v a).symm
  | .pair s₁ s₂, .atom a =>
      isFalse (not_justifies_atom_pair s₁ s₂ a)
  | s, .neg α =>
      let _ := instDecidableJustifies s α
      decidable_of_iff (Associated α s ∧ ¬ Justifies s α)
        (justifies_neg_full_iff s α).symm
  | .leaf v, .or α β =>
      isFalse (not_justifies_or_leaf v α β)
  | .pair s₁ s₂, .or α β =>
      let _ := instDecidableJustifies s₁ α
      let _ := instDecidableJustifies s₂ β
      decidable_of_iff
        (Associated α s₁ ∧ Associated β s₂ ∧ (Justifies s₁ α ∨ Justifies s₂ β))
        (justifies_or_pair_full_iff s₁ s₂ α β).symm
  | .leaf v, .imp α β =>
      isFalse (not_justifies_imp_leaf v α β)
  | .pair s₁ s₂, .imp α β =>
      let _ := instDecidableJustifies s₁ α
      let _ := instDecidableJustifies s₂ β
      decidable_of_iff
        (Associated α s₁ ∧ Associated β s₂ ∧ (¬ Justifies s₁ α ∨ Justifies s₂ β))
        (justifies_imp_pair_full_iff s₁ s₂ α β).symm

/-- Every sequence justifying a formula `φ` is syntactically associated with `φ`. -/
theorem Justifies.associated {Atom : Type u} {s : WFS (Valuation Atom)} {φ : Formula Atom}
    (h : Justifies s φ) : Associated φ s := by
  induction φ generalizing s with
  | atom _ =>
    cases s with
    | leaf _ => trivial
    | pair _ _ => exact False.elim h
  | neg _ _ => exact (justifies_neg_full_iff _ _).mp h |>.1
  | or _ _ _ _ =>
    cases s with
    | leaf _ => exact False.elim h
    | pair _ _ =>
      have h' := (justifies_or_pair_full_iff _ _ _ _).mp h
      exact ⟨h'.1, h'.2.1⟩
  | imp _ _ _ _ =>
    cases s with
    | leaf _ => exact False.elim h
    | pair _ _ =>
      have h' := (justifies_imp_pair_full_iff _ _ _ _).mp h
      exact ⟨h'.1, h'.2.1⟩

/-- Characterization of justification for a negated formula on an associated sequence. -/
theorem justifies_neg_iff {Atom : Type u} {s : WFS (Valuation Atom)} {α : Formula Atom}
    (hs : Associated α s) :
    Justifies s (.neg α) ↔ ¬ Justifies s α := by
  rw [justifies_neg_full_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hs, h⟩⟩

/-- Characterization of justification for a disjunction on associated sequences. -/
theorem justifies_or_pair_iff {Atom : Type u} {s₁ s₂ : WFS (Valuation Atom)} {α β : Formula Atom}
    (h₁ : Associated α s₁) (h₂ : Associated β s₂) :
    Justifies (.pair s₁ s₂) (.or α β) ↔ Justifies s₁ α ∨ Justifies s₂ β := by
  rw [justifies_or_pair_full_iff]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨h₁, h₂, h⟩⟩

/-- Characterization of justification for an implication on associated sequences. -/
theorem justifies_imp_pair_iff {Atom : Type u} {s₁ s₂ : WFS (Valuation Atom)} {α β : Formula Atom}
    (h₁ : Associated α s₁) (h₂ : Associated β s₂) :
    Justifies (.pair s₁ s₂) (.imp α β) ↔ ¬ Justifies s₁ α ∨ Justifies s₂ β := by
  rw [justifies_imp_pair_full_iff]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨h₁, h₂, h⟩⟩

/-- Characterization of justification for derived conjunction `α ∧ β` on a binary pair:
`⟨s₁, s₂⟩` justifies `α ∧ β` iff `s₁` justifies `α` and `s₂` justifies `β`. -/
theorem justifies_and_pair_iff {Atom : Type u} {s₁ s₂ : WFS (Valuation Atom)} {α β : Formula Atom} :
    Justifies (.pair s₁ s₂) (α.and β) ↔ Justifies s₁ α ∧ Justifies s₂ β := by
  unfold Formula.and
  rw [justifies_neg_full_iff, associated_or_pair_iff, associated_neg_iff, associated_neg_iff,
    justifies_or_pair_full_iff, associated_neg_iff, associated_neg_iff]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, hnot⟩
    have hnot' : ¬ (Justifies s₁ (.neg α) ∨ Justifies s₂ (.neg β)) :=
      fun hor ↦ hnot ⟨h₁, h₂, hor⟩
    push Not at hnot'
    rw [justifies_neg_iff h₁, justifies_neg_iff h₂] at hnot'
    push Not at hnot'
    exact hnot'
  · rintro ⟨h₁, h₂⟩
    refine ⟨⟨h₁.associated, h₂.associated⟩, ?_⟩
    rintro ⟨ha₁, ha₂, hor⟩
    rw [justifies_neg_iff ha₁, justifies_neg_iff ha₂] at hor
    rcases hor with hna | hnb
    · exact hna h₁
    · exact hnb h₂

@[simp]
theorem not_justifies_and_leaf {Atom : Type u} (v : Valuation Atom) (α β : Formula Atom) :
    ¬ Justifies (.leaf v) (α.and β) := by
  intro h
  exact not_associated_and_leaf α β v h.associated

/-- Fundamental bridge between PML justification and classical truth (`main.tex:528` "lemma 01"):
the constant-valuation sequence `constWFS v φ` justifies `φ` if and only if `v` classically
satisfies `φ`. -/
theorem justifies_constWFS_iff {Atom : Type u} (v : Valuation Atom) (φ : Formula Atom) :
    Justifies (constWFS v φ) φ ↔ φ.evalCL v = true := by
  induction φ with
  | atom a =>
    simp
  | neg α ih =>
    rw [constWFS_neg, justifies_neg_iff (associated_constWFS v α), ih, Formula.evalCL_neg]
    cases α.evalCL v <;> simp
  | or α β ih₁ ih₂ =>
    rw [constWFS_or,
      justifies_or_pair_iff (associated_constWFS v α) (associated_constWFS v β),
      ih₁, ih₂, Formula.evalCL_or]
    cases α.evalCL v <;> cases β.evalCL v <;> simp
  | imp α β ih₁ ih₂ =>
    rw [constWFS_imp,
      justifies_imp_pair_iff (associated_constWFS v α) (associated_constWFS v β),
      ih₁, ih₂, Formula.evalCL_imp]
    cases α.evalCL v <;> cases β.evalCL v <;> simp

/-- The finite set `J_φ` of well-formed sequences generated from `C` that justify `φ`
(Definition 4, `def:justificacaoBis`, `main.tex:216`). -/
def justifyingFinset {Atom : Type u} (C : Finset (Valuation Atom)) (φ : Formula Atom) :
    Finset (WFS (Valuation Atom)) :=
  (associatedFinset C φ).filter (fun s ↦ Justifies s φ)

/-- `J_φ` is the subset of `A_φ` filtered by the justification predicate `Justifies · φ`. -/
theorem justifyingFinset_eq_filter {Atom : Type u} (C : Finset (Valuation Atom))
    (φ : Formula Atom) :
    justifyingFinset C φ = (associatedFinset C φ).filter (fun s ↦ Justifies s φ) := by rfl

/-- Every justifying sequence of `φ` is associated with `φ`: `J_φ ⊆ A_φ` (`main.tex:386`). -/
theorem justifyingFinset_subset_associatedFinset {Atom : Type u} (C : Finset (Valuation Atom))
    (φ : Formula Atom) : justifyingFinset C φ ⊆ associatedFinset C φ :=
  Finset.filter_subset _ _

/-- Membership characterization for `justifyingFinset C φ`. -/
theorem mem_justifyingFinset_iff {Atom : Type u} {C : Finset (Valuation Atom)}
    {φ : Formula Atom} {s : WFS (Valuation Atom)} :
    s ∈ justifyingFinset C φ ↔ s.GeneratedFrom (C : Set (Valuation Atom)) ∧ Justifies s φ := by
  simp only [justifyingFinset, Finset.mem_filter, mem_associatedFinset_iff]
  exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.associated⟩, h.2⟩⟩

/-- If `v ∈ C` classically satisfies `φ`, then `constWFS v φ ∈ J_φ`. -/
theorem constWFS_mem_justifyingFinset {Atom : Type u} {C : Finset (Valuation Atom)}
    {v : Valuation Atom} {φ : Formula Atom} (hv : v ∈ C) (hφ : φ.evalCL v = true) :
    constWFS v φ ∈ justifyingFinset C φ :=
  mem_justifyingFinset_iff.mpr
    ⟨constWFS_generatedFrom hv φ, (justifies_constWFS_iff v φ).mpr hφ⟩

/-- The Propositional Measure Logic system `PML = (L, |≈)` (Definition 5, `def:PML`,
`main.tex:255-261`), pairing the full language `L` of well-formed formulas (Definition 1) with
the semantic justification relation `|≈` (Definition 4). -/
def pml (Atom : Type u) :
    Set (Formula Atom) × (WFS (Valuation Atom) → Formula Atom → Prop) :=
  (Set.univ, Justifies)

/-- The first component of `pml Atom` is the full language of well-formed formulas. -/
theorem pml_fst (Atom : Type u) : (pml Atom).1 = Set.univ := by rfl

/-- The second component of `pml Atom` is the justification relation `Justifies`. -/
theorem pml_snd (Atom : Type u) : (pml Atom).2 = Justifies := by rfl

end Papers.arxiv_2505_14693
