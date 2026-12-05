/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonella Bilotta, "Growing a Modular
   Framework for Modal Systems- HOLMS: a HOL Light Library", arXiv:2506.10048 (v1),
   https://arxiv.org/abs/2506.10048v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Modal.Defs
public import PaperLib.Logic.NonClassical.KripkeSemantics
public import PaperLib.Logic.Temporal.Syntax
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto

/-!
# HOLMS Core Definitions: Relations, Modal Syntax, Kripke Semantics, Calculus, and Completeness

This module gathers the core data types, predicates, and unfolding lemmas for **HOLMS** (*HOL
Light Modal Systems*) from Antonella Bilotta, *"Growing a Modular Framework for Modal Systems-
HOLMS: a HOL Light Library"* (`arXiv:2506.10048v1`):

* **Appendix A**: Binary relations on a domain subset `W : Set α` (`IsBinaryRelOn`, `IsReflOn`,
  `IsIrreflOn`, `IsSymmOn`, `IsAntisymmOn`, `IsTransOn`, `IsSerialOn`, `IsEuclOn`, `IsInvSerOn`,
  `IsEquivOn`, `IsWellFoundedOn`, `IsConverseWellFoundedOn`, `HasNoInfiniteChainOn`).
* **Sections 1.1 & 4.1**: Chapter 1's minimal modal syntax `FormBox` (`UnimodalFormula String`),
  HOLMS's deeply embedded modal formula syntax `Form`, derived connectives `Form.diam` and
  `Form.dotbox`, subformulas, subsentences, substitutions `Form.psubst` / `Form.substAtom`, and
  iterated list conjunction `conjList`, together with translations to `ModalFormula String`.
* **Sections 1.2, 1.5, 4.2 & 4.4.1**: Kripke forcing `holds`, frame validity `holdsIn`, class
  validity `valid`, logical consequence `Entails`, and the 16 frame classes (`FRAME` through `ITF`),
  plus subtype `SetRel` bridges.
* **Sections 1.3–1.5 & 4.3–4.4.1**: `KAxiom`, `ModProves`, `Proves`, normal axiom sets
  (`KAx`..`GLAx`), `Extends`, `ProperlyExtends`, `CHAR`, `APPR`, `evalProp`, `IsPropTautology`,
  and `IsSubstClosed`.
* **Sections 1.7 & 4.4.3.3**: `ModalEquiv`, `IsBisimulation`, `BISIMILAR`, `BISIMIMULATION`, and
  `BisimilarFun`.
* **Section 3.1.1**: Harrison's shallow embedding of linear temporal logic (`LTLProp`, `LTLFrame`).
* **Sections 1.6 & 4.4.2**: `CONSISTENT`, `MAXIMAL_CONSISTENT`, `GEN_STANDARD_FRAME`,
  `GEN_STANDARD_MODEL`, `GEN_STANDARD_REL`, and the system-specific standard relations
  `*_STANDARD_REL` for `K`, `D`, `T`, `K4`, `S4`, `B`, `S5`, and `GL`.
-/

@[expose] public section

namespace Papers.arxiv_2506_10048

universe u v

/-! ## Appendix A: Binary Relations on a Domain Subset -/

/-- A relation `R : α → α → Prop` is a binary relation on `W : Set α` if every related pair lies
in `W × W` (Appendix A). -/
def IsBinaryRelOn {α : Type u} (R : α → α → Prop) (W : Set α) : Prop :=
  ∀ x y, R x y → x ∈ W ∧ y ∈ W

/-- Unfolding equivalence for `IsBinaryRelOn`. -/
@[simp]
theorem isBinaryRelOn_iff {α : Type u} (R : α → α → Prop) (W : Set α) :
    IsBinaryRelOn R W ↔ ∀ x y, R x y → x ∈ W ∧ y ∈ W := by
  rfl

/-- Reflexivity of a binary relation `R` on `W : Set α` (Appendix A, Listing 4.3). -/
def IsReflOn {α : Type u} (R : α → α → Prop) (W : Set α) : Prop :=
  IsBinaryRelOn R W ∧ ∀ x ∈ W, R x x

/-- Unfolding equivalence for `IsReflOn`. -/
@[simp]
theorem isReflOn_iff {α : Type u} (R : α → α → Prop) (W : Set α) :
    IsReflOn R W ↔ IsBinaryRelOn R W ∧ ∀ x ∈ W, R x x := by
  rfl

/-- Irreflexivity of a binary relation `R` on `W : Set α` (Appendix A, Listing 4.11). -/
def IsIrreflOn {α : Type u} (R : α → α → Prop) (W : Set α) : Prop :=
  IsBinaryRelOn R W ∧ ∀ x ∈ W, ¬ R x x

/-- Unfolding equivalence for `IsIrreflOn`. -/
@[simp]
theorem isIrreflOn_iff {α : Type u} (R : α → α → Prop) (W : Set α) :
    IsIrreflOn R W ↔ IsBinaryRelOn R W ∧ ∀ x ∈ W, ¬ R x x := by
  rfl

/-- Symmetry of a binary relation `R` on `W : Set α` (Appendix A). -/
def IsSymmOn {α : Type u} (R : α → α → Prop) (W : Set α) : Prop :=
  IsBinaryRelOn R W ∧ ∀ x ∈ W, ∀ y ∈ W, R x y → R y x

/-- Unfolding equivalence for `IsSymmOn`. -/
@[simp]
theorem isSymmOn_iff {α : Type u} (R : α → α → Prop) (W : Set α) :
    IsSymmOn R W ↔ IsBinaryRelOn R W ∧ ∀ x ∈ W, ∀ y ∈ W, R x y → R y x := by
  rfl

/-- Antisymmetry of a binary relation `R` on `W : Set α` (Appendix A). -/
def IsAntisymmOn {α : Type u} (R : α → α → Prop) (W : Set α) : Prop :=
  IsBinaryRelOn R W ∧ ∀ x ∈ W, ∀ y ∈ W, R x y → R y x → x = y

/-- Unfolding equivalence for `IsAntisymmOn`. -/
@[simp]
theorem isAntisymmOn_iff {α : Type u} (R : α → α → Prop) (W : Set α) :
    IsAntisymmOn R W ↔ IsBinaryRelOn R W ∧ ∀ x ∈ W, ∀ y ∈ W, R x y → R y x → x = y := by
  rfl

/-- Transitivity of a binary relation `R` on `W : Set α` (Appendix A, Listing 4.3). -/
def IsTransOn {α : Type u} (R : α → α → Prop) (W : Set α) : Prop :=
  IsBinaryRelOn R W ∧ ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, R x y → R y z → R x z

/-- Unfolding equivalence for `IsTransOn`. -/
@[simp]
theorem isTransOn_iff {α : Type u} (R : α → α → Prop) (W : Set α) :
    IsTransOn R W ↔ IsBinaryRelOn R W ∧ ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, R x y → R y z → R x z := by
  rfl

/-- Seriality of a binary relation `R` on `W : Set α` (Appendix A, Definition 1.2.3). -/
def IsSerialOn {α : Type u} (R : α → α → Prop) (W : Set α) : Prop :=
  IsBinaryRelOn R W ∧ ∀ x ∈ W, ∃ y ∈ W, R x y

/-- Unfolding equivalence for `IsSerialOn`. -/
@[simp]
theorem isSerialOn_iff {α : Type u} (R : α → α → Prop) (W : Set α) :
    IsSerialOn R W ↔ IsBinaryRelOn R W ∧ ∀ x ∈ W, ∃ y ∈ W, R x y := by
  rfl

/-- Euclideanity of a binary relation `R` on `W : Set α` (Appendix A, Definition 1.2.3). -/
def IsEuclOn {α : Type u} (R : α → α → Prop) (W : Set α) : Prop :=
  IsBinaryRelOn R W ∧ ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, R x y → R x z → R y z

/-- Unfolding equivalence for `IsEuclOn`. -/
@[simp]
theorem isEuclOn_iff {α : Type u} (R : α → α → Prop) (W : Set α) :
    IsEuclOn R W ↔ IsBinaryRelOn R W ∧ ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, R x y → R x z → R y z := by
  rfl

/-- Inverse seriality of a binary relation `R` on `W : Set α` (Appendix A). -/
def IsInvSerOn {α : Type u} (R : α → α → Prop) (W : Set α) : Prop :=
  IsBinaryRelOn R W ∧ ∀ x ∈ W, ∃ y ∈ W, R y x

/-- Unfolding equivalence for `IsInvSerOn`. -/
@[simp]
theorem isInvSerOn_iff {α : Type u} (R : α → α → Prop) (W : Set α) :
    IsInvSerOn R W ↔ IsBinaryRelOn R W ∧ ∀ x ∈ W, ∃ y ∈ W, R y x := by
  rfl

/-- Equivalence relation property of `R` on `W : Set α`: reflexive, symmetric, and transitive
(Appendix A, Definition A.2(10)). -/
def IsEquivOn {α : Type u} (R : α → α → Prop) (W : Set α) : Prop :=
  IsReflOn R W ∧ IsSymmOn R W ∧ IsTransOn R W

/-- Unfolding equivalence for `IsEquivOn`. -/
@[simp]
theorem isEquivOn_iff {α : Type u} (R : α → α → Prop) (W : Set α) :
    IsEquivOn R W ↔ IsReflOn R W ∧ IsSymmOn R W ∧ IsTransOn R W := by
  rfl

/-- Well-foundedness of `R` on `W : Set α` (Appendix A). -/
def IsWellFoundedOn {α : Type u} (R : α → α → Prop) (W : Set α) : Prop :=
  ∀ S : Set α, S ⊆ W → S.Nonempty → ∃ x ∈ S, ∀ y ∈ S, ¬ R y x

/-- Unfolding equivalence for `IsWellFoundedOn`. -/
@[simp]
theorem isWellFoundedOn_iff {α : Type u} (R : α → α → Prop) (W : Set α) :
    IsWellFoundedOn R W ↔ ∀ S : Set α, S ⊆ W → S.Nonempty → ∃ x ∈ S, ∀ y ∈ S, ¬ R y x :=
  Iff.rfl

/-- Converse well-foundedness of `R` on `W : Set α` (Appendix A). -/
def IsConverseWellFoundedOn {α : Type u} (R : α → α → Prop) (W : Set α) : Prop :=
  ∀ S : Set α, S ⊆ W → S.Nonempty → ∃ x ∈ S, ∀ y ∈ S, ¬ R x y

/-- Unfolding equivalence for `IsConverseWellFoundedOn`. -/
@[simp]
theorem isConverseWellFoundedOn_iff {α : Type u} (R : α → α → Prop) (W : Set α) :
    IsConverseWellFoundedOn R W ↔
      ∀ S : Set α, S ⊆ W → S.Nonempty → ∃ x ∈ S, ∀ y ∈ S, ¬ R x y :=
  Iff.rfl

/-- No infinite `R`-ascending chain condition on `W`, matching HOLMS `TRANSNT` (Listing 4.11). -/
def HasNoInfiniteChainOn {α : Type u} (R : α → α → Prop) (W : Set α) : Prop :=
  ¬ ∃ f : ℕ → α, ∀ n : ℕ, f n ∈ W ∧ R (f n) (f (n + 1))

/-- Unfolding equivalence for `HasNoInfiniteChainOn`. -/
@[simp]
theorem hasNoInfiniteChainOn_iff {α : Type u} (R : α → α → Prop) (W : Set α) :
    HasNoInfiniteChainOn R W ↔ ¬ ∃ f : ℕ → α, ∀ n : ℕ, f n ∈ W ∧ R (f n) (f (n + 1)) := by
  rfl

/-! ## Sections 1.1 & 4.1: Modal Formula Syntax, Subformulas, and Substitution -/

/-- Minimal modal formula syntax `FormBox` ($\mathbf{Form}_{\Box}$ of Chapter 1, Section 1.1),
directly reusing `UnimodalFormula String` from `PaperLib.Logic.NonClassical.KripkeSemantics`. -/
abbrev FormBox : Type := UnimodalFormula String

namespace FormBox

/-- Finite set of subformulas of a minimal modal formula `q : FormBox` (Definition 1.1.1). -/
def subformulas : FormBox → Finset FormBox
  | .var a => {.var a}
  | .bot => {.bot}
  | .imp p q => insert (.imp p q) (subformulas p ∪ subformulas q)
  | .box p => insert (.box p) (subformulas p)

@[simp] theorem subformulas_var (a : String) : subformulas (.var a) = {.var a} := rfl
@[simp] theorem subformulas_bot : subformulas .bot = {.bot} := rfl
@[simp] theorem subformulas_imp (p q : FormBox) :
    subformulas (.imp p q) = insert (.imp p q) (subformulas p ∪ subformulas q) := rfl
@[simp] theorem subformulas_box (p : FormBox) :
    subformulas (.box p) = insert (.box p) (subformulas p) := rfl

/-- Subformula relation on `FormBox` (Definition 1.1.1). -/
def Subformula (p q : FormBox) : Prop :=
  p ∈ subformulas q

/-- Unfolding equivalence for `FormBox.Subformula`. -/
@[simp]
theorem subformula_iff (p q : FormBox) : Subformula p q ↔ p ∈ subformulas q := Iff.rfl

/-- Occurrence of a propositional atom `a` in `q : FormBox` (Definition 1.1.2). -/
def occurs (a : String) (q : FormBox) : Prop :=
  Subformula (.var a) q

/-- Unfolding equivalence for `FormBox.occurs`. -/
@[simp]
theorem occurs_iff (a : String) (q : FormBox) : occurs a q ↔ Subformula (.var a) q := Iff.rfl

/-- Subsentence relation on `FormBox` (`B subs A`, Definition 1.1.3). -/
def Subsentence (p q : FormBox) : Prop :=
  Subformula p q ∨ ∃ p', p = p'.neg ∧ Subformula p' q

/-- Unfolding equivalence for `FormBox.Subsentence`. -/
@[simp]
theorem subsentence_iff (p q : FormBox) :
    Subsentence p q ↔ Subformula p q ∨ ∃ p', p = p'.neg ∧ Subformula p' q := Iff.rfl

/-- Single-atom substitution `F_p(A)` on `FormBox` (Definition 1.3.2). -/
def substAtom (x : String) (a : FormBox) : FormBox → FormBox
  | .var y => if y = x then a else .var y
  | .bot => .bot
  | .imp p q => .imp (substAtom x a p) (substAtom x a q)
  | .box p => .box (substAtom x a p)

@[simp] theorem substAtom_var (x : String) (a : FormBox) (y : String) :
    substAtom x a (.var y) = if y = x then a else .var y := rfl
@[simp] theorem substAtom_bot (x : String) (a : FormBox) :
    substAtom x a .bot = .bot := rfl
@[simp] theorem substAtom_imp (x : String) (a p q : FormBox) :
    substAtom x a (.imp p q) = .imp (substAtom x a p) (substAtom x a q) := rfl
@[simp] theorem substAtom_box (x : String) (a p : FormBox) :
    substAtom x a (.box p) = .box (substAtom x a p) := rfl

end FormBox

/-- Deeply embedded syntax of propositional modal formulas (Section 4.1, Listing 4.1 `form`). -/
inductive Form : Type where
  /-- Falsity (`False` / `⊥`). -/
  | bot : Form
  /-- Truth (`True` / `⊤`). -/
  | top : Form
  /-- Propositional variable (`Atom a`). -/
  | atom : String → Form
  /-- Negation (`Not p` / `¬p`). -/
  | neg : Form → Form
  /-- Conjunction (`p && q` / `p ∧ q`). -/
  | and : Form → Form → Form
  /-- Disjunction (`p || q` / `p ∨ q`). -/
  | or : Form → Form → Form
  /-- Material implication (`p --> q` / `p → q`). -/
  | imp : Form → Form → Form
  /-- Equivalence / bi-implication (`p <-> q` / `p ↔ q`). -/
  | iff : Form → Form → Form
  /-- Modal necessity (`Box p` / `□p`). -/
  | box : Form → Form
  deriving DecidableEq, Repr

namespace Form

/-- Modal possibility `◇p := ¬□¬p` (Section 1.1). -/
def diam (p : Form) : Form :=
  .neg (.box (.neg p))

/-- Reflexive modal box `⊡p := p ∧ □p` (HOLMS `dotbox_DEF`). -/
def dotbox (p : Form) : Form :=
  .and p (.box p)

/-- Unfolding lemma for `Form.diam`. -/
theorem diam_def (p : Form) : diam p = .neg (.box (.neg p)) := rfl

/-- Unfolding lemma for `Form.dotbox`. -/
theorem dotbox_def (p : Form) : dotbox p = .and p (.box p) := rfl

/-- Embedding of Chapter 1's minimal syntax `FormBox` into HOLMS `Form`. -/
def ofFormBox : FormBox → Form
  | .var a => .atom a
  | .bot => .bot
  | .imp p q => .imp (ofFormBox p) (ofFormBox q)
  | .box p => .box (ofFormBox p)

@[simp] theorem ofFormBox_var (a : String) : ofFormBox (.var a) = .atom a := rfl
@[simp] theorem ofFormBox_bot : ofFormBox .bot = .bot := rfl
@[simp] theorem ofFormBox_imp (p q : FormBox) :
    ofFormBox (.imp p q) = .imp (ofFormBox p) (ofFormBox q) := rfl
@[simp] theorem ofFormBox_box (p : FormBox) : ofFormBox (.box p) = .box (ofFormBox p) := rfl

/-- Translation of HOLMS `Form` into Chapter 1's minimal syntax `FormBox` via metatheoretic
abbreviations (Convention 1.1.2). -/
def toFormBox : Form → FormBox
  | .bot => .bot
  | .top => UnimodalFormula.top
  | .atom a => .var a
  | .neg p => (toFormBox p).neg
  | .and p q => (toFormBox p).and (toFormBox q)
  | .or p q => (toFormBox p).or (toFormBox q)
  | .imp p q => .imp (toFormBox p) (toFormBox q)
  | .iff p q => ((toFormBox p).imp (toFormBox q)).and ((toFormBox q).imp (toFormBox p))
  | .box p => .box (toFormBox p)

@[simp] theorem toFormBox_bot : toFormBox .bot = .bot := rfl
@[simp] theorem toFormBox_top : toFormBox .top = UnimodalFormula.top := rfl
@[simp] theorem toFormBox_atom (a : String) : toFormBox (.atom a) = .var a := rfl
@[simp] theorem toFormBox_neg (p : Form) : toFormBox (.neg p) = (toFormBox p).neg := rfl
@[simp] theorem toFormBox_and (p q : Form) :
    toFormBox (.and p q) = (toFormBox p).and (toFormBox q) := rfl
@[simp] theorem toFormBox_or (p q : Form) :
    toFormBox (.or p q) = (toFormBox p).or (toFormBox q) := rfl
@[simp] theorem toFormBox_imp (p q : Form) :
    toFormBox (.imp p q) = .imp (toFormBox p) (toFormBox q) := rfl
@[simp] theorem toFormBox_iff (p q : Form) :
    toFormBox (.iff p q) =
      ((toFormBox p).imp (toFormBox q)).and ((toFormBox q).imp (toFormBox p)) := rfl
@[simp] theorem toFormBox_box (p : Form) : toFormBox (.box p) = .box (toFormBox p) := rfl

/-- Translation from HOLMS `Form` to `PaperLib`'s canonical `ModalFormula String`. -/
def toModalFormula : Form → ModalFormula String
  | .bot => .bot
  | .top => .top
  | .atom a => .var a
  | .neg p => .neg (toModalFormula p)
  | .and p q => .and (toModalFormula p) (toModalFormula q)
  | .or p q => .or (toModalFormula p) (toModalFormula q)
  | .imp p q => .or (.neg (toModalFormula p)) (toModalFormula q)
  | .iff p q =>
    .and (.or (.neg (toModalFormula p)) (toModalFormula q))
      (.or (.neg (toModalFormula q)) (toModalFormula p))
  | .box p => .box (toModalFormula p)

/-- Translation from `PaperLib`'s canonical `ModalFormula String` into HOLMS `Form`. -/
def ofModalFormula : ModalFormula String → Form
  | .var a => .atom a
  | .top => .top
  | .bot => .bot
  | .and p q => .and (ofModalFormula p) (ofModalFormula q)
  | .or p q => .or (ofModalFormula p) (ofModalFormula q)
  | .neg p => .neg (ofModalFormula p)
  | .box p => .box (ofModalFormula p)
  | .dia p => diam (ofModalFormula p)

@[simp] theorem toModalFormula_bot : toModalFormula .bot = .bot := rfl
@[simp] theorem toModalFormula_top : toModalFormula .top = .top := rfl
@[simp] theorem toModalFormula_atom (a : String) : toModalFormula (.atom a) = .var a := rfl
@[simp] theorem toModalFormula_neg (p : Form) :
    toModalFormula (.neg p) = .neg (toModalFormula p) := rfl
@[simp] theorem toModalFormula_and (p q : Form) :
    toModalFormula (.and p q) = .and (toModalFormula p) (toModalFormula q) := rfl
@[simp] theorem toModalFormula_or (p q : Form) :
    toModalFormula (.or p q) = .or (toModalFormula p) (toModalFormula q) := rfl
@[simp] theorem toModalFormula_imp (p q : Form) :
    toModalFormula (.imp p q) = .or (.neg (toModalFormula p)) (toModalFormula q) := rfl
@[simp] theorem toModalFormula_iff (p q : Form) :
    toModalFormula (.iff p q) =
      .and (.or (.neg (toModalFormula p)) (toModalFormula q))
        (.or (.neg (toModalFormula q)) (toModalFormula p)) := rfl
@[simp] theorem toModalFormula_box (p : Form) :
    toModalFormula (.box p) = .box (toModalFormula p) := rfl

@[simp] theorem ofModalFormula_var (a : String) : ofModalFormula (.var a) = .atom a := rfl
@[simp] theorem ofModalFormula_top : ofModalFormula .top = .top := rfl
@[simp] theorem ofModalFormula_bot : ofModalFormula .bot = .bot := rfl
@[simp] theorem ofModalFormula_and (p q : ModalFormula String) :
    ofModalFormula (.and p q) = .and (ofModalFormula p) (ofModalFormula q) := rfl
@[simp] theorem ofModalFormula_or (p q : ModalFormula String) :
    ofModalFormula (.or p q) = .or (ofModalFormula p) (ofModalFormula q) := rfl
@[simp] theorem ofModalFormula_neg (p : ModalFormula String) :
    ofModalFormula (.neg p) = .neg (ofModalFormula p) := rfl
@[simp] theorem ofModalFormula_box (p : ModalFormula String) :
    ofModalFormula (.box p) = .box (ofModalFormula p) := rfl
@[simp] theorem ofModalFormula_dia (p : ModalFormula String) :
    ofModalFormula (.dia p) = diam (ofModalFormula p) := rfl

/-- Finite set of subformulas of a modal formula `q` (Definition 1.1.1). -/
def subformulas : Form → Finset Form
  | .bot => {.bot}
  | .top => {.top}
  | .atom a => {.atom a}
  | .neg p => insert (.neg p) (subformulas p)
  | .and p q => insert (.and p q) (subformulas p ∪ subformulas q)
  | .or p q => insert (.or p q) (subformulas p ∪ subformulas q)
  | .imp p q => insert (.imp p q) (subformulas p ∪ subformulas q)
  | .iff p q => insert (.iff p q) (subformulas p ∪ subformulas q)
  | .box p => insert (.box p) (subformulas p)

@[simp] theorem subformulas_bot : subformulas .bot = {.bot} := rfl
@[simp] theorem subformulas_top : subformulas .top = {.top} := rfl
@[simp] theorem subformulas_atom (a : String) : subformulas (.atom a) = {.atom a} := rfl
@[simp] theorem subformulas_neg (p : Form) :
    subformulas (.neg p) = insert (.neg p) (subformulas p) := rfl
@[simp] theorem subformulas_and (p q : Form) :
    subformulas (.and p q) = insert (.and p q) (subformulas p ∪ subformulas q) := rfl
@[simp] theorem subformulas_or (p q : Form) :
    subformulas (.or p q) = insert (.or p q) (subformulas p ∪ subformulas q) := rfl
@[simp] theorem subformulas_imp (p q : Form) :
    subformulas (.imp p q) = insert (.imp p q) (subformulas p ∪ subformulas q) := rfl
@[simp] theorem subformulas_iff (p q : Form) :
    subformulas (.iff p q) = insert (.iff p q) (subformulas p ∪ subformulas q) := rfl
@[simp] theorem subformulas_box (p : Form) :
    subformulas (.box p) = insert (.box p) (subformulas p) := rfl

/-- Structural subformula relation `p SUBFORMULA q` (Definition 1.1.1, Listing 4.19). -/
def Subformula (p q : Form) : Prop :=
  p ∈ subformulas q

/-- `Subformula p q` holds iff `p ∈ subformulas q`. -/
@[simp]
theorem subformula_iff_mem_subformulas (p q : Form) :
    Subformula p q ↔ p ∈ subformulas q := by
  rfl

/-- A subsentence of `q` is either a subformula of `q` or the negation of a subformula of `q`
(Definition 1.1.2, Listing 4.19 `SUBSENTENCE`). -/
def Subsentence (p q : Form) : Prop :=
  Subformula p q ∨ ∃ p', p = .neg p' ∧ Subformula p' q

/-- Unfolding equivalence for `Subsentence`. -/
@[simp]
theorem subsentence_iff (p q : Form) :
    Subsentence p q ↔ Subformula p q ∨ ∃ p', p = .neg p' ∧ Subformula p' q := by
  rfl

/-- Finite set of subsentences of `q` (Definition 1.1.2, Listing 4.19). -/
def subsentences (q : Form) : Finset Form :=
  subformulas q ∪ (subformulas q).image Form.neg

/-- Membership in `subsentences q` characterizes `Subsentence p q`. -/
@[simp]
theorem mem_subsentences_iff (p q : Form) :
    p ∈ subsentences q ↔ Subsentence p q := by
  simp only [subsentences, Finset.mem_union, Finset.mem_image, Subsentence,
    subformula_iff_mem_subformulas]
  tauto

/-- Simultaneous uniform substitution of formulas for propositional variables
(Section 1.3, Listing 4.10 `psubst`). -/
def psubst (f : String → Form) : Form → Form
  | .bot => .bot
  | .top => .top
  | .atom a => f a
  | .neg p => .neg (psubst f p)
  | .and p q => .and (psubst f p) (psubst f q)
  | .or p q => .or (psubst f p) (psubst f q)
  | .imp p q => .imp (psubst f p) (psubst f q)
  | .iff p q => .iff (psubst f p) (psubst f q)
  | .box p => .box (psubst f p)

@[simp] theorem psubst_bot (f : String → Form) : psubst f .bot = .bot := rfl
@[simp] theorem psubst_top (f : String → Form) : psubst f .top = .top := rfl
@[simp] theorem psubst_atom (f : String → Form) (a : String) : psubst f (.atom a) = f a := rfl
@[simp] theorem psubst_neg (f : String → Form) (p : Form) :
    psubst f (.neg p) = .neg (psubst f p) := rfl
@[simp] theorem psubst_and (f : String → Form) (p q : Form) :
    psubst f (.and p q) = .and (psubst f p) (psubst f q) := rfl
@[simp] theorem psubst_or (f : String → Form) (p q : Form) :
    psubst f (.or p q) = .or (psubst f p) (psubst f q) := rfl
@[simp] theorem psubst_imp (f : String → Form) (p q : Form) :
    psubst f (.imp p q) = .imp (psubst f p) (psubst f q) := rfl
@[simp] theorem psubst_iff (f : String → Form) (p q : Form) :
    psubst f (.iff p q) = .iff (psubst f p) (psubst f q) := rfl
@[simp] theorem psubst_box (f : String → Form) (p : Form) :
    psubst f (.box p) = .box (psubst f p) := rfl
@[simp] theorem psubst_diam (f : String → Form) (p : Form) :
    psubst f (diam p) = diam (psubst f p) := rfl
@[simp] theorem psubst_dotbox (f : String → Form) (p : Form) :
    psubst f (dotbox p) = dotbox (psubst f p) := rfl

/-- Single-atom substitution `F_x(a)` on `Form` (Definition 1.3.2). -/
def substAtom (x : String) (a : Form) : Form → Form :=
  psubst (fun y => if y = x then a else .atom y)

/-- Unfolding lemma for `Form.substAtom`. -/
theorem substAtom_eq (x : String) (a p : Form) :
    substAtom x a p = psubst (fun y => if y = x then a else .atom y) p := rfl

@[simp] theorem substAtom_bot (x : String) (a : Form) : substAtom x a .bot = .bot := rfl
@[simp] theorem substAtom_top (x : String) (a : Form) : substAtom x a .top = .top := rfl
@[simp] theorem substAtom_atom (x : String) (a : Form) (y : String) :
    substAtom x a (.atom y) = if y = x then a else .atom y := rfl
@[simp] theorem substAtom_neg (x : String) (a p : Form) :
    substAtom x a (.neg p) = .neg (substAtom x a p) := rfl
@[simp] theorem substAtom_and (x : String) (a p q : Form) :
    substAtom x a (.and p q) = .and (substAtom x a p) (substAtom x a q) := rfl
@[simp] theorem substAtom_or (x : String) (a p q : Form) :
    substAtom x a (.or p q) = .or (substAtom x a p) (substAtom x a q) := rfl
@[simp] theorem substAtom_imp (x : String) (a p q : Form) :
    substAtom x a (.imp p q) = .imp (substAtom x a p) (substAtom x a q) := rfl
@[simp] theorem substAtom_iff (x : String) (a p q : Form) :
    substAtom x a (.iff p q) = .iff (substAtom x a p) (substAtom x a q) := rfl
@[simp] theorem substAtom_box (x : String) (a p : Form) :
    substAtom x a (.box p) = .box (substAtom x a p) := rfl

end Form

/-- Iterated conjunction of a finite list of modal formulas, matching HOLMS `CONJLIST`
(Listing 4.21). -/
def conjList : List Form → Form
  | [] => .top
  | [p] => p
  | p :: q :: ps => .and p (conjList (q :: ps))

@[simp] theorem conjList_nil : conjList [] = .top := rfl
@[simp] theorem conjList_singleton (p : Form) : conjList [p] = p := rfl
@[simp] theorem conjList_cons_cons (p q : Form) (ps : List Form) :
    conjList (p :: q :: ps) = .and p (conjList (q :: ps)) := rfl

/-! ## Sections 1.2 & 4.2: Kripke Semantics and Frame Classes -/

/-- Relational Kripke forcing relation `holds W R V p w` (`M, w ⊨ p`, Definition 1.2.4,
Listing 4.2). -/
def holds {α : Type u} (W : Set α) (R : α → α → Prop) (V : String → α → Prop) :
    Form → α → Prop
  | .bot, _ => False
  | .top, _ => True
  | .atom a, w => V a w
  | .neg p, w => ¬ holds W R V p w
  | .and p q, w => holds W R V p w ∧ holds W R V q w
  | .or p q, w => holds W R V p w ∨ holds W R V q w
  | .imp p q, w => holds W R V p w → holds W R V q w
  | .iff p q, w => holds W R V p w ↔ holds W R V q w
  | .box p, w => ∀ w' ∈ W, R w w' → holds W R V p w'

@[simp] theorem holds_bot {α : Type u} (W : Set α) (R : α → α → Prop)
    (V : String → α → Prop) (w : α) : holds W R V .bot w ↔ False := Iff.rfl
@[simp] theorem holds_top {α : Type u} (W : Set α) (R : α → α → Prop)
    (V : String → α → Prop) (w : α) : holds W R V .top w ↔ True := Iff.rfl
@[simp] theorem holds_atom {α : Type u} (W : Set α) (R : α → α → Prop)
    (V : String → α → Prop) (a : String) (w : α) : holds W R V (.atom a) w ↔ V a w := Iff.rfl
@[simp] theorem holds_neg {α : Type u} (W : Set α) (R : α → α → Prop)
    (V : String → α → Prop) (p : Form) (w : α) :
    holds W R V (.neg p) w ↔ ¬ holds W R V p w := Iff.rfl
@[simp] theorem holds_and {α : Type u} (W : Set α) (R : α → α → Prop)
    (V : String → α → Prop) (p q : Form) (w : α) :
    holds W R V (.and p q) w ↔ holds W R V p w ∧ holds W R V q w := Iff.rfl
@[simp] theorem holds_or {α : Type u} (W : Set α) (R : α → α → Prop)
    (V : String → α → Prop) (p q : Form) (w : α) :
    holds W R V (.or p q) w ↔ holds W R V p w ∨ holds W R V q w := Iff.rfl
@[simp] theorem holds_imp {α : Type u} (W : Set α) (R : α → α → Prop)
    (V : String → α → Prop) (p q : Form) (w : α) :
    holds W R V (.imp p q) w ↔ (holds W R V p w → holds W R V q w) := Iff.rfl
@[simp] theorem holds_iff {α : Type u} (W : Set α) (R : α → α → Prop)
    (V : String → α → Prop) (p q : Form) (w : α) :
    holds W R V (.iff p q) w ↔ (holds W R V p w ↔ holds W R V q w) := Iff.rfl
@[simp] theorem holds_box {α : Type u} (W : Set α) (R : α → α → Prop)
    (V : String → α → Prop) (p : Form) (w : α) :
    holds W R V (.box p) w ↔ ∀ w' ∈ W, R w w' → holds W R V p w' := Iff.rfl
@[simp] theorem holds_diam {α : Type u} (W : Set α) (R : α → α → Prop)
    (V : String → α → Prop) (p : Form) (w : α) :
    holds W R V (Form.diam p) w ↔ ∃ w' ∈ W, R w w' ∧ holds W R V p w' := by
  simp [Form.diam]
@[simp] theorem holds_dotbox {α : Type u} (W : Set α) (R : α → α → Prop)
    (V : String → α → Prop) (p : Form) (w : α) :
    holds W R V (Form.dotbox p) w ↔
      holds W R V p w ∧ ∀ w' ∈ W, R w w' → holds W R V p w' := by
  simp [Form.dotbox]

/-- Induced `SetRel` on the world subtype `{x : α // x ∈ W}` for canonical `PaperLib`
interoperability. -/
def subSetRel {α : Type u} (W : Set α) (R : α → α → Prop) :
    SetRel {x : α // x ∈ W} {x : α // x ∈ W} :=
  {p | R p.1.1 p.2.1}

/-- Unfolding characterization of `subSetRel`. -/
@[simp]
theorem mem_subSetRel_iff {α : Type u} (W : Set α) (R : α → α → Prop)
    (x y : {x : α // x ∈ W}) : (x, y) ∈ subSetRel W R ↔ R x.1 y.1 := Iff.rfl

/-- Induced set-valued valuation on `{x : α // x ∈ W}`. -/
def subVal {α : Type u} (W : Set α) (V : String → α → Prop) : String → Set {x : α // x ∈ W} :=
  fun a => {x | V a x.1}

/-- Unfolding characterization of `subVal`. -/
@[simp]
theorem mem_subVal_iff {α : Type u} (W : Set α) (V : String → α → Prop) (a : String)
    (x : {x : α // x ∈ W}) : x ∈ subVal W V a ↔ V a x.1 := Iff.rfl

/-- Validity of a modal formula `p` in a Kripke frame `(W, R)` (Definition 1.2.5, Listing 4.2). -/
def holdsIn {α : Type u} (W : Set α) (R : α → α → Prop) (p : Form) : Prop :=
  ∀ (V : String → α → Prop), ∀ w ∈ W, holds W R V p w

/-- Unfolding equivalence for `holdsIn`. -/
@[simp]
theorem holdsIn_iff {α : Type u} (W : Set α) (R : α → α → Prop) (p : Form) :
    holdsIn W R p ↔ ∀ (V : String → α → Prop), ∀ w ∈ W, holds W R V p w := Iff.rfl

/-- Validity of a modal formula `p` across a class of Kripke frames `L` (Definition 1.2.5). -/
def valid {α : Type u} (L : Set (Set α × (α → α → Prop))) (p : Form) : Prop :=
  ∀ f ∈ L, holdsIn f.1 f.2 p

/-- Unfolding equivalence for `valid`. -/
@[simp]
theorem valid_iff {α : Type u} (L : Set (Set α × (α → α → Prop))) (p : Form) :
    valid L p ↔ ∀ f ∈ L, holdsIn f.1 f.2 p := Iff.rfl

/-- Semantic logical consequence `H ⊨_L p` w.r.t. a frame class `L` (Definition 1.2.9). -/
def Entails {α : Type u} (L : Set (Set α × (α → α → Prop)))
    (H : Set Form) (p : Form) : Prop :=
  ∀ f ∈ L, ∀ (V : String → α → Prop), ∀ w ∈ f.1,
    (∀ q ∈ H, holds f.1 f.2 V q w) → holds f.1 f.2 V p w

/-- Unfolding equivalence for `Entails`. -/
@[simp]
theorem entails_iff {α : Type u} (L : Set (Set α × (α → α → Prop)))
    (H : Set Form) (p : Form) :
    Entails L H p ↔ ∀ f ∈ L, ∀ (V : String → α → Prop), ∀ w ∈ f.1,
      (∀ q ∈ H, holds f.1 f.2 V q w) → holds f.1 f.2 V p w := Iff.rfl

/-- The class `FRAME` of all Kripke frames `(W, R)` (Definition 1.2.1, Listing 4.3). -/
def FRAME {α : Type u} : Set (Set α × (α → α → Prop)) :=
  {f | f.1.Nonempty ∧ IsBinaryRelOn f.2 f.1}

@[simp] theorem mem_FRAME_iff {α : Type u} (f : Set α × (α → α → Prop)) :
    f ∈ FRAME ↔ f.1.Nonempty ∧ IsBinaryRelOn f.2 f.1 := Iff.rfl

/-- The class `FiniteFrame` (`FINITE_FRAME`) of all finite Kripke frames (Listing 4.12). -/
def FiniteFrame {α : Type u} : Set (Set α × (α → α → Prop)) :=
  {f | f ∈ FRAME ∧ f.1.Finite}

@[simp] theorem mem_FiniteFrame_iff {α : Type u} (f : Set α × (α → α → Prop)) :
    f ∈ FiniteFrame ↔ f ∈ FRAME ∧ f.1.Finite := Iff.rfl

/-- Modal tautology (validity in `FRAME`, Definition 1.2.8). -/
def validAll {α : Type u} (p : Form) : Prop :=
  valid (FRAME : Set (Set α × (α → α → Prop))) p

@[simp] theorem validAll_iff {α : Type u} (p : Form) :
    validAll (α := α) p ↔ valid (FRAME : Set (Set α × (α → α → Prop))) p := Iff.rfl

/-- The class `SER` of serial frames (Section 1.5). -/
def SER {α : Type u} : Set (Set α × (α → α → Prop)) :=
  {f | f ∈ FRAME ∧ IsSerialOn f.2 f.1}

@[simp] theorem mem_SER_iff {α : Type u} (f : Set α × (α → α → Prop)) :
    f ∈ SER ↔ f ∈ FRAME ∧ IsSerialOn f.2 f.1 := Iff.rfl

/-- The class `SERF` of finite serial frames (Section 1.5). -/
def SERF {α : Type u} : Set (Set α × (α → α → Prop)) :=
  {f | f ∈ FiniteFrame ∧ IsSerialOn f.2 f.1}

@[simp] theorem mem_SERF_iff {α : Type u} (f : Set α × (α → α → Prop)) :
    f ∈ SERF ↔ f ∈ FiniteFrame ∧ IsSerialOn f.2 f.1 := Iff.rfl

/-- The class `REFL` of reflexive frames (Listing 4.3). -/
def REFL {α : Type u} : Set (Set α × (α → α → Prop)) :=
  {f | f ∈ FRAME ∧ IsReflOn f.2 f.1}

@[simp] theorem mem_REFL_iff {α : Type u} (f : Set α × (α → α → Prop)) :
    f ∈ REFL ↔ f ∈ FRAME ∧ IsReflOn f.2 f.1 := Iff.rfl

/-- The class `RF` of finite reflexive frames (Listing 4.3). -/
def RF {α : Type u} : Set (Set α × (α → α → Prop)) :=
  {f | f ∈ REFL ∧ f.1.Finite}

@[simp] theorem mem_RF_iff {α : Type u} (f : Set α × (α → α → Prop)) :
    f ∈ RF ↔ f ∈ REFL ∧ f.1.Finite := Iff.rfl

/-- The class `TRANS` of transitive frames (Listing 4.3). -/
def TRANS {α : Type u} : Set (Set α × (α → α → Prop)) :=
  {f | f ∈ FRAME ∧ IsTransOn f.2 f.1}

@[simp] theorem mem_TRANS_iff {α : Type u} (f : Set α × (α → α → Prop)) :
    f ∈ TRANS ↔ f ∈ FRAME ∧ IsTransOn f.2 f.1 := Iff.rfl

/-- The class `TF` of finite transitive frames (Listing 4.3). -/
def TF {α : Type u} : Set (Set α × (α → α → Prop)) :=
  {f | f ∈ TRANS ∧ f.1.Finite}

@[simp] theorem mem_TF_iff {α : Type u} (f : Set α × (α → α → Prop)) :
    f ∈ TF ↔ f ∈ TRANS ∧ f.1.Finite := Iff.rfl

/-- The class `SYM` of symmetric frames (Section 1.5). -/
def SYM {α : Type u} : Set (Set α × (α → α → Prop)) :=
  {f | f ∈ FRAME ∧ IsSymmOn f.2 f.1}

@[simp] theorem mem_SYM_iff {α : Type u} (f : Set α × (α → α → Prop)) :
    f ∈ SYM ↔ f ∈ FRAME ∧ IsSymmOn f.2 f.1 := Iff.rfl

/-- The class `SYMF` of finite symmetric frames (Section 1.5). -/
def SYMF {α : Type u} : Set (Set α × (α → α → Prop)) :=
  {f | f ∈ SYM ∧ f.1.Finite}

@[simp] theorem mem_SYMF_iff {α : Type u} (f : Set α × (α → α → Prop)) :
    f ∈ SYMF ↔ f ∈ SYM ∧ f.1.Finite := Iff.rfl

/-- The class `EUCL` of Euclidean frames (Section 1.5). -/
def EUCL {α : Type u} : Set (Set α × (α → α → Prop)) :=
  {f | f ∈ FRAME ∧ IsEuclOn f.2 f.1}

@[simp] theorem mem_EUCL_iff {α : Type u} (f : Set α × (α → α → Prop)) :
    f ∈ EUCL ↔ f ∈ FRAME ∧ IsEuclOn f.2 f.1 := Iff.rfl

/-- The class `EF` of finite Euclidean frames (Section 1.5). -/
def EF {α : Type u} : Set (Set α × (α → α → Prop)) :=
  {f | f ∈ EUCL ∧ f.1.Finite}

@[simp] theorem mem_EF_iff {α : Type u} (f : Set α × (α → α → Prop)) :
    f ∈ EF ↔ f ∈ EUCL ∧ f.1.Finite := Iff.rfl

/-- The class `S4Frame` (`REFL ∩ TRANS`) of reflexive and transitive frames (Section 1.5). -/
def S4Frame {α : Type u} : Set (Set α × (α → α → Prop)) :=
  {f | f ∈ FRAME ∧ IsReflOn f.2 f.1 ∧ IsTransOn f.2 f.1}

@[simp] theorem mem_S4Frame_iff {α : Type u} (f : Set α × (α → α → Prop)) :
    f ∈ S4Frame ↔ f ∈ FRAME ∧ IsReflOn f.2 f.1 ∧ IsTransOn f.2 f.1 := Iff.rfl

/-- The class `S4F` (`RF ∩ TF`) of finite reflexive and transitive frames (Section 1.5). -/
def S4F {α : Type u} : Set (Set α × (α → α → Prop)) :=
  {f | f ∈ S4Frame ∧ f.1.Finite}

@[simp] theorem mem_S4F_iff {α : Type u} (f : Set α × (α → α → Prop)) :
    f ∈ S4F ↔ f ∈ S4Frame ∧ f.1.Finite := Iff.rfl

/-- The class `BFrame` (`REFL ∩ SYM`) of reflexive and symmetric frames (Section 1.5). -/
def BFrame {α : Type u} : Set (Set α × (α → α → Prop)) :=
  {f | f ∈ FRAME ∧ IsReflOn f.2 f.1 ∧ IsSymmOn f.2 f.1}

@[simp] theorem mem_BFrame_iff {α : Type u} (f : Set α × (α → α → Prop)) :
    f ∈ BFrame ↔ f ∈ FRAME ∧ IsReflOn f.2 f.1 ∧ IsSymmOn f.2 f.1 := Iff.rfl

/-- The class `BF` (`RF ∩ SYMF`) of finite reflexive and symmetric frames (Section 1.5). -/
def BF {α : Type u} : Set (Set α × (α → α → Prop)) :=
  {f | f ∈ BFrame ∧ f.1.Finite}

@[simp] theorem mem_BF_iff {α : Type u} (f : Set α × (α → α → Prop)) :
    f ∈ BF ↔ f ∈ BFrame ∧ f.1.Finite := Iff.rfl

/-- The class `S5Frame` of reflexive and Euclidean frames (Section 1.5). -/
def S5Frame {α : Type u} : Set (Set α × (α → α → Prop)) :=
  {f | f ∈ FRAME ∧ IsReflOn f.2 f.1 ∧ IsEuclOn f.2 f.1}

@[simp] theorem mem_S5Frame_iff {α : Type u} (f : Set α × (α → α → Prop)) :
    f ∈ S5Frame ↔ f ∈ FRAME ∧ IsReflOn f.2 f.1 ∧ IsEuclOn f.2 f.1 := Iff.rfl

/-- The class `S5F` (`RF ∩ EF`) of finite reflexive and Euclidean frames (Section 1.5). -/
def S5F {α : Type u} : Set (Set α × (α → α → Prop)) :=
  {f | f ∈ S5Frame ∧ f.1.Finite}

@[simp] theorem mem_S5F_iff {α : Type u} (f : Set α × (α → α → Prop)) :
    f ∈ S5F ↔ f ∈ S5Frame ∧ f.1.Finite := Iff.rfl

/-- The class `TRANSNT` of transitive and converse well-founded frames (Listing 4.11). -/
def TRANSNT {α : Type u} : Set (Set α × (α → α → Prop)) :=
  {f | f ∈ FRAME ∧ IsTransOn f.2 f.1 ∧ HasNoInfiniteChainOn f.2 f.1}

@[simp] theorem mem_TRANSNT_iff {α : Type u} (f : Set α × (α → α → Prop)) :
    f ∈ TRANSNT ↔ f ∈ FRAME ∧ IsTransOn f.2 f.1 ∧ HasNoInfiniteChainOn f.2 f.1 := Iff.rfl

/-- The class `ITF` of finite irreflexive and transitive frames (Listing 4.11). -/
def ITF {α : Type u} : Set (Set α × (α → α → Prop)) :=
  {f | f ∈ FiniteFrame ∧ IsIrreflOn f.2 f.1 ∧ IsTransOn f.2 f.1}

@[simp] theorem mem_ITF_iff {α : Type u} (f : Set α × (α → α → Prop)) :
    f ∈ ITF ↔ f ∈ FiniteFrame ∧ IsIrreflOn f.2 f.1 ∧ IsTransOn f.2 f.1 := Iff.rfl

/-- The class `K5Frame` of Euclidean frames (`EUCL`, Modal Cube). -/
abbrev K5Frame {α : Type u} : Set (Set α × (α → α → Prop)) := EUCL
/-- The class `D4Frame` of serial and transitive frames (Modal Cube). -/
def D4Frame {α : Type u} : Set (Set α × (α → α → Prop)) :=
  {f | f ∈ FRAME ∧ IsSerialOn f.2 f.1 ∧ IsTransOn f.2 f.1}
/-- The class `D5Frame` of serial and Euclidean frames (Modal Cube). -/
def D5Frame {α : Type u} : Set (Set α × (α → α → Prop)) :=
  {f | f ∈ FRAME ∧ IsSerialOn f.2 f.1 ∧ IsEuclOn f.2 f.1}
/-- The class `K45Frame` of transitive and Euclidean frames (Modal Cube). -/
def K45Frame {α : Type u} : Set (Set α × (α → α → Prop)) :=
  {f | f ∈ FRAME ∧ IsTransOn f.2 f.1 ∧ IsEuclOn f.2 f.1}
/-- The class `D45Frame` of serial, transitive, and Euclidean frames (Modal Cube). -/
def D45Frame {α : Type u} : Set (Set α × (α → α → Prop)) :=
  {f | f ∈ FRAME ∧ IsSerialOn f.2 f.1 ∧ IsTransOn f.2 f.1 ∧ IsEuclOn f.2 f.1}
/-- The class `KBFrame` of symmetric frames (`SYM`, Modal Cube). -/
abbrev KBFrame {α : Type u} : Set (Set α × (α → α → Prop)) := SYM
/-- The class `DBFrame` of serial and symmetric frames (Modal Cube). -/
def DBFrame {α : Type u} : Set (Set α × (α → α → Prop)) :=
  {f | f ∈ FRAME ∧ IsSerialOn f.2 f.1 ∧ IsSymmOn f.2 f.1}
/-- The class `K4BFrame` of transitive and symmetric frames (Modal Cube). -/
def K4BFrame {α : Type u} : Set (Set α × (α → α → Prop)) :=
  {f | f ∈ FRAME ∧ IsTransOn f.2 f.1 ∧ IsSymmOn f.2 f.1}
/-- Finite `D4` frames. -/
def D4F {α : Type u} : Set (Set α × (α → α → Prop)) := {f | f ∈ D4Frame ∧ f.1.Finite}
/-- Finite `D5` frames. -/
def D5F {α : Type u} : Set (Set α × (α → α → Prop)) := {f | f ∈ D5Frame ∧ f.1.Finite}
/-- Finite `K45` frames. -/
def K45F {α : Type u} : Set (Set α × (α → α → Prop)) := {f | f ∈ K45Frame ∧ f.1.Finite}
/-- Finite `D45` frames. -/
def D45F {α : Type u} : Set (Set α × (α → α → Prop)) := {f | f ∈ D45Frame ∧ f.1.Finite}
/-- Finite `DB` frames. -/
def DBF {α : Type u} : Set (Set α × (α → α → Prop)) := {f | f ∈ DBFrame ∧ f.1.Finite}
/-- Finite `K4B` frames. -/
def K4BF {α : Type u} : Set (Set α × (α → α → Prop)) := {f | f ∈ K4BFrame ∧ f.1.Finite}

@[simp] theorem mem_D4Frame_iff {α : Type u} (f : Set α × (α → α → Prop)) :
    f ∈ D4Frame ↔ f ∈ FRAME ∧ IsSerialOn f.2 f.1 ∧ IsTransOn f.2 f.1 := Iff.rfl
@[simp] theorem mem_D5Frame_iff {α : Type u} (f : Set α × (α → α → Prop)) :
    f ∈ D5Frame ↔ f ∈ FRAME ∧ IsSerialOn f.2 f.1 ∧ IsEuclOn f.2 f.1 := Iff.rfl
@[simp] theorem mem_K45Frame_iff {α : Type u} (f : Set α × (α → α → Prop)) :
    f ∈ K45Frame ↔ f ∈ FRAME ∧ IsTransOn f.2 f.1 ∧ IsEuclOn f.2 f.1 := Iff.rfl
@[simp] theorem mem_D45Frame_iff {α : Type u} (f : Set α × (α → α → Prop)) :
    f ∈ D45Frame ↔
      f ∈ FRAME ∧ IsSerialOn f.2 f.1 ∧ IsTransOn f.2 f.1 ∧ IsEuclOn f.2 f.1 := Iff.rfl
@[simp] theorem mem_DBFrame_iff {α : Type u} (f : Set α × (α → α → Prop)) :
    f ∈ DBFrame ↔ f ∈ FRAME ∧ IsSerialOn f.2 f.1 ∧ IsSymmOn f.2 f.1 := Iff.rfl
@[simp] theorem mem_K4BFrame_iff {α : Type u} (f : Set α × (α → α → Prop)) :
    f ∈ K4BFrame ↔ f ∈ FRAME ∧ IsTransOn f.2 f.1 ∧ IsSymmOn f.2 f.1 := Iff.rfl
@[simp] theorem mem_D4F_iff {α : Type u} (f : Set α × (α → α → Prop)) :
    f ∈ D4F ↔ f ∈ D4Frame ∧ f.1.Finite := Iff.rfl
@[simp] theorem mem_D5F_iff {α : Type u} (f : Set α × (α → α → Prop)) :
    f ∈ D5F ↔ f ∈ D5Frame ∧ f.1.Finite := Iff.rfl
@[simp] theorem mem_K45F_iff {α : Type u} (f : Set α × (α → α → Prop)) :
    f ∈ K45F ↔ f ∈ K45Frame ∧ f.1.Finite := Iff.rfl
@[simp] theorem mem_D45F_iff {α : Type u} (f : Set α × (α → α → Prop)) :
    f ∈ D45F ↔ f ∈ D45Frame ∧ f.1.Finite := Iff.rfl
@[simp] theorem mem_DBF_iff {α : Type u} (f : Set α × (α → α → Prop)) :
    f ∈ DBF ↔ f ∈ DBFrame ∧ f.1.Finite := Iff.rfl
@[simp] theorem mem_K4BF_iff {α : Type u} (f : Set α × (α → α → Prop)) :
    f ∈ K4BF ↔ f ∈ K4BFrame ∧ f.1.Finite := Iff.rfl

/-! ## Sections 1.3–1.5 & 4.3–4.4.1: Parametric Calculus, Axioms, and Correspondence -/

/-- Axiom schemas of minimal normal modal logic `K` (`KAXIOM`, Listing 4.4). -/
inductive KAxiom : Form → Prop where
  | ax_k (p q : Form) : KAxiom (.imp p (.imp q p))
  | ax_s (p q r : Form) : KAxiom (.imp (.imp p (.imp q r)) (.imp (.imp p q) (.imp p r)))
  | ax_dne (p : Form) : KAxiom (.imp (.imp (.imp p .bot) .bot) p)
  | iff_imp1 (p q : Form) : KAxiom (.imp (.iff p q) (.imp p q))
  | iff_imp2 (p q : Form) : KAxiom (.imp (.iff p q) (.imp q p))
  | imp_iff (p q : Form) : KAxiom (.imp (.imp p q) (.imp (.imp q p) (.iff p q)))
  | top_def : KAxiom (.iff .top (.imp .bot .bot))
  | neg_def (p : Form) : KAxiom (.iff (.neg p) (.imp p .bot))
  | and_def (p q : Form) : KAxiom (.iff (.and p q) (.imp (.imp p (.imp q .bot)) .bot))
  | or_def (p q : Form) : KAxiom (.iff (.or p q) (.neg (.and (.neg p) (.neg q))))
  | box_imp (p q : Form) : KAxiom (.imp (.box (.imp p q)) (.imp (.box p) (.box q)))

/-- The parameterized Hilbert deducibility relation `ModProves S H p` (`[S . H |~ p]`,
Definition 1.3.3, Listing 4.5). -/
inductive ModProves (S : Form → Prop) : Set Form → Form → Prop where
  | kAxiom {H : Set Form} {p : Form} : KAxiom p → ModProves S H p
  | sysAxiom {H : Set Form} {p : Form} : S p → ModProves S H p
  | hyp {H : Set Form} {p : Form} : p ∈ H → ModProves S H p
  | mp {H : Set Form} {p q : Form} :
      ModProves S H (.imp p q) → ModProves S H p → ModProves S H q
  | nec {H : Set Form} {p : Form} : ModProves S ∅ p → ModProves S H (.box p)

/-- Theoremhood `[S . ∅ |~ p]` in the normal modal system with axioms `S` (Listing 4.5). -/
def Proves (S : Form → Prop) (p : Form) : Prop :=
  ModProves S ∅ p

@[simp] theorem proves_iff (S : Form → Prop) (p : Form) :
    Proves S p ↔ ModProves S ∅ p := Iff.rfl

/-- Characteristic axiom set `KAx` (`∅`) for minimal normal modal logic `K` (Listing 4.8). -/
def KAx : Form → Prop := fun q => q ∈ (∅ : Set Form)
/-- Characteristic axiom schema `DAx` (`□p → ◇p`) for deontic logic `D` (Table 1.1). -/
def DAx : Form → Prop := fun q => ∃ p, q = .imp (.box p) (Form.diam p)
/-- Characteristic axiom schema `TAx` (`□p → p`) for logic `T` (Table 1.1, Listing 4.8). -/
def TAx : Form → Prop := fun q => ∃ p, q = .imp (.box p) p
/-- Alias `MAx` (`M = T`) from `modal-Cube.PNG`. -/
abbrev MAx : Form → Prop := TAx
/-- Characteristic axiom schema `K4Ax` (`□p → □□p`) for logic `K4` (Table 1.1, Listing 4.8). -/
def K4Ax : Form → Prop := fun q => ∃ p, q = .imp (.box p) (.box (.box p))
/-- Characteristic axiom schema `FiveAx` (`◇p → □◇p`) (Table 1.1). -/
def FiveAx : Form → Prop := fun q => ∃ p, q = .imp (Form.diam p) (.box (Form.diam p))
/-- Characteristic axiom schema `BSchema` (`p → □◇p`) (Table 1.1). -/
def BSchema : Form → Prop := fun q => ∃ p, q = .imp p (.box (Form.diam p))
/-- Characteristic axiom schemas `S4Ax` (`TAx ∪ K4Ax`) for logic `S4` (Table 1.2). -/
def S4Ax : Form → Prop := fun q => TAx q ∨ K4Ax q
/-- Characteristic axiom schemas `BAx` (`TAx ∪ BSchema`) for logic `B` (Table 1.2). -/
def BAx : Form → Prop := fun q => TAx q ∨ BSchema q
/-- Characteristic axiom schemas `S5Ax` (`TAx ∪ FiveAx`) for logic `S5` (Table 1.2). -/
def S5Ax : Form → Prop := fun q => TAx q ∨ FiveAx q
/-- Characteristic Löb axiom schema `GLAx` (`□(□p → p) → □p`) for `GL` (Listing 4.8). -/
def GLAx : Form → Prop := fun q => ∃ p, q = .imp (.box (.imp (.box p) p)) (.box p)
/-- Characteristic axiom schema `K5Ax` (`FiveAx`, `modal-Cube.PNG`). -/
abbrev K5Ax : Form → Prop := FiveAx
/-- Characteristic axiom schemas `D4Ax` (`D ∪ K4`, `modal-Cube.PNG`). -/
def D4Ax : Form → Prop := fun q => DAx q ∨ K4Ax q
/-- Characteristic axiom schemas `D5Ax` (`D ∪ 5`, `modal-Cube.PNG`). -/
def D5Ax : Form → Prop := fun q => DAx q ∨ FiveAx q
/-- Characteristic axiom schemas `K45Ax` (`K4 ∪ 5`, `modal-Cube.PNG`). -/
def K45Ax : Form → Prop := fun q => K4Ax q ∨ FiveAx q
/-- Characteristic axiom schemas `D45Ax` (`D ∪ K4 ∪ 5`, `modal-Cube.PNG`). -/
def D45Ax : Form → Prop := fun q => DAx q ∨ K4Ax q ∨ FiveAx q
/-- Characteristic axiom schema `KBAx` (`BSchema`, `modal-Cube.PNG`). -/
abbrev KBAx : Form → Prop := BSchema
/-- Characteristic axiom schemas `DBAx` (`D ∪ B`, `modal-Cube.PNG`). -/
def DBAx : Form → Prop := fun q => DAx q ∨ BSchema q
/-- Characteristic axiom schemas `KB5Ax` (`B ∪ 5`, `modal-Cube.PNG`). -/
def KB5Ax : Form → Prop := fun q => BSchema q ∨ FiveAx q
/-- Characteristic axiom schemas `K4BAx` (`K4 ∪ B`, `modal-Cube.PNG`). -/
def K4BAx : Form → Prop := fun q => K4Ax q ∨ BSchema q
/-- Characteristic axiom schemas `K4B5Ax` (`K4 ∪ B ∪ 5`, `modal-Cube.PNG`). -/
def K4B5Ax : Form → Prop := fun q => K4Ax q ∨ BSchema q ∨ FiveAx q
/-- Characteristic axiom schemas `M5Ax` (`S5Ax`, `modal-Cube.PNG`). -/
abbrev M5Ax : Form → Prop := S5Ax
/-- Characteristic axiom schemas `M45Ax` (`T ∪ K4 ∪ 5`, `modal-Cube.PNG`). -/
def M45Ax : Form → Prop := fun q => TAx q ∨ K4Ax q ∨ FiveAx q
/-- Characteristic axiom schemas `MB5Ax` (`T ∪ B ∪ 5`, `modal-Cube.PNG`). -/
def MB5Ax : Form → Prop := fun q => TAx q ∨ BSchema q ∨ FiveAx q
/-- Characteristic axiom schemas `M4B5Ax` (`T ∪ K4 ∪ B ∪ 5`, `modal-Cube.PNG`). -/
def M4B5Ax : Form → Prop := fun q => TAx q ∨ K4Ax q ∨ BSchema q ∨ FiveAx q
/-- Characteristic axiom schemas `DB5Ax` (`D ∪ B ∪ 5`, `modal-Cube.PNG`). -/
def DB5Ax : Form → Prop := fun q => DAx q ∨ BSchema q ∨ FiveAx q
/-- Characteristic axiom schemas `D4BAx` (`D ∪ K4 ∪ B`, `modal-Cube.PNG`). -/
def D4BAx : Form → Prop := fun q => DAx q ∨ K4Ax q ∨ BSchema q
/-- Characteristic axiom schemas `D4B5Ax` (`D ∪ K4 ∪ B ∪ 5`, `modal-Cube.PNG`). -/
def D4B5Ax : Form → Prop := fun q => DAx q ∨ K4Ax q ∨ BSchema q ∨ FiveAx q

@[simp] theorem KAx_iff (q : Form) : KAx q ↔ False := Set.mem_empty_iff_false q
@[simp] theorem DAx_iff (q : Form) :
    DAx q ↔ ∃ p, q = .imp (.box p) (Form.diam p) := Iff.rfl
@[simp] theorem TAx_iff (q : Form) : TAx q ↔ ∃ p, q = .imp (.box p) p := Iff.rfl
@[simp] theorem K4Ax_iff (q : Form) :
    K4Ax q ↔ ∃ p, q = .imp (.box p) (.box (.box p)) := Iff.rfl
@[simp] theorem FiveAx_iff (q : Form) :
    FiveAx q ↔ ∃ p, q = .imp (Form.diam p) (.box (Form.diam p)) := Iff.rfl
@[simp] theorem BSchema_iff (q : Form) :
    BSchema q ↔ ∃ p, q = .imp p (.box (Form.diam p)) := Iff.rfl
@[simp] theorem S4Ax_iff (q : Form) : S4Ax q ↔ TAx q ∨ K4Ax q := Iff.rfl
@[simp] theorem BAx_iff (q : Form) : BAx q ↔ TAx q ∨ BSchema q := Iff.rfl
@[simp] theorem S5Ax_iff (q : Form) : S5Ax q ↔ TAx q ∨ FiveAx q := Iff.rfl
@[simp] theorem GLAx_iff (q : Form) :
    GLAx q ↔ ∃ p, q = .imp (.box (.imp (.box p) p)) (.box p) := Iff.rfl
@[simp] theorem D4Ax_iff (q : Form) : D4Ax q ↔ DAx q ∨ K4Ax q := Iff.rfl
@[simp] theorem D5Ax_iff (q : Form) : D5Ax q ↔ DAx q ∨ FiveAx q := Iff.rfl
@[simp] theorem K45Ax_iff (q : Form) : K45Ax q ↔ K4Ax q ∨ FiveAx q := Iff.rfl
@[simp] theorem D45Ax_iff (q : Form) : D45Ax q ↔ DAx q ∨ K4Ax q ∨ FiveAx q := Iff.rfl
@[simp] theorem DBAx_iff (q : Form) : DBAx q ↔ DAx q ∨ BSchema q := Iff.rfl
@[simp] theorem KB5Ax_iff (q : Form) : KB5Ax q ↔ BSchema q ∨ FiveAx q := Iff.rfl
@[simp] theorem K4BAx_iff (q : Form) : K4BAx q ↔ K4Ax q ∨ BSchema q := Iff.rfl
@[simp] theorem K4B5Ax_iff (q : Form) : K4B5Ax q ↔ K4Ax q ∨ BSchema q ∨ FiveAx q := Iff.rfl
@[simp] theorem M45Ax_iff (q : Form) : M45Ax q ↔ TAx q ∨ K4Ax q ∨ FiveAx q := Iff.rfl
@[simp] theorem MB5Ax_iff (q : Form) : MB5Ax q ↔ TAx q ∨ BSchema q ∨ FiveAx q := Iff.rfl
@[simp] theorem M4B5Ax_iff (q : Form) :
    M4B5Ax q ↔ TAx q ∨ K4Ax q ∨ BSchema q ∨ FiveAx q := Iff.rfl
@[simp] theorem DB5Ax_iff (q : Form) : DB5Ax q ↔ DAx q ∨ BSchema q ∨ FiveAx q := Iff.rfl
@[simp] theorem D4BAx_iff (q : Form) : D4BAx q ↔ DAx q ∨ K4Ax q ∨ BSchema q := Iff.rfl
@[simp] theorem D4B5Ax_iff (q : Form) :
    D4B5Ax q ↔ DAx q ∨ K4Ax q ∨ BSchema q ∨ FiveAx q := Iff.rfl

/-- Inclusion between normal modal systems (`S₁ ⊆ S₂`, Definition 1.4.1). -/
def Extends (S₁ S₂ : Form → Prop) : Prop :=
  ∀ p : Form, Proves S₁ p → Proves S₂ p

/-- Unfolding equivalence for `Extends`. -/
@[simp]
theorem extends_iff (S₁ S₂ : Form → Prop) :
    Extends S₁ S₂ ↔ ∀ p : Form, Proves S₁ p → Proves S₂ p := Iff.rfl

/-- Proper extension between normal modal systems (`S₁ ⟶ S₂`, Definition 1.4.1). -/
def ProperlyExtends (S₁ S₂ : Form → Prop) : Prop :=
  Extends S₁ S₂ ∧ ∃ p : Form, Proves S₂ p ∧ ¬ Proves S₁ p

/-- Unfolding equivalence for `ProperlyExtends`. -/
@[simp]
theorem properlyExtends_iff (S₁ S₂ : Form → Prop) :
    ProperlyExtends S₁ S₂ ↔ Extends S₁ S₂ ∧ ∃ p : Form, Proves S₂ p ∧ ¬ Proves S₁ p := Iff.rfl

/-- Characteristic frame class `CHAR S` for axiom schema `S` (Definition 1.5.2, Listing 4.12). -/
def CHAR {α : Type u} (S : Form → Prop) : Set (Set α × (α → α → Prop)) :=
  {f | f ∈ FRAME ∧ ∀ p : Form, S p → holdsIn f.1 f.2 p}

@[simp] theorem mem_CHAR_iff {α : Type u} (S : Form → Prop)
    (f : Set α × (α → α → Prop)) :
    f ∈ CHAR S ↔ f ∈ FRAME ∧ ∀ p : Form, S p → holdsIn f.1 f.2 p := Iff.rfl

/-- Appropriate finite frame class `APPR S` for axiom schema `S`
(Definition 1.5.4, Listing 4.12). -/
def APPR {α : Type u} (S : Form → Prop) : Set (Set α × (α → α → Prop)) :=
  {f | f ∈ FiniteFrame ∧ ∀ p : Form, Proves S p → holdsIn f.1 f.2 p}

@[simp] theorem mem_APPR_iff {α : Type u} (S : Form → Prop)
    (f : Set α × (α → α → Prop)) :
    f ∈ APPR S ↔ f ∈ FiniteFrame ∧ ∀ p : Form, Proves S p → holdsIn f.1 f.2 p := Iff.rfl

/-- Truth-table evaluation of a modal formula `p : Form` under a boolean valuation
`v : Form → Bool` on atomic and boxed subformulas (Section 4.3.2, Listing 4.6). -/
def evalProp (v : Form → Bool) : Form → Bool
  | .bot => false
  | .top => true
  | .atom a => v (.atom a)
  | .neg p => !(evalProp v p)
  | .and p q => evalProp v p && evalProp v q
  | .or p q => evalProp v p || evalProp v q
  | .imp p q => !(evalProp v p) || evalProp v q
  | .iff p q => evalProp v p == evalProp v q
  | .box p => v (.box p)

@[simp] theorem evalProp_bot (v : Form → Bool) : evalProp v .bot = false := rfl
@[simp] theorem evalProp_top (v : Form → Bool) : evalProp v .top = true := rfl
@[simp] theorem evalProp_atom (v : Form → Bool) (a : String) :
    evalProp v (.atom a) = v (.atom a) := rfl
@[simp] theorem evalProp_neg (v : Form → Bool) (p : Form) :
    evalProp v (.neg p) = !(evalProp v p) := rfl
@[simp] theorem evalProp_and (v : Form → Bool) (p q : Form) :
    evalProp v (.and p q) = (evalProp v p && evalProp v q) := rfl
@[simp] theorem evalProp_or (v : Form → Bool) (p q : Form) :
    evalProp v (.or p q) = (evalProp v p || evalProp v q) := rfl
@[simp] theorem evalProp_imp (v : Form → Bool) (p q : Form) :
    evalProp v (.imp p q) = (!(evalProp v p) || evalProp v q) := rfl
@[simp] theorem evalProp_iff (v : Form → Bool) (p q : Form) :
    evalProp v (.iff p q) = (evalProp v p == evalProp v q) := rfl
@[simp] theorem evalProp_box (v : Form → Bool) (p : Form) :
    evalProp v (.box p) = v (.box p) := rfl

/-- Classical propositional tautology predicate `IsPropTautology p` (Section 4.3.2). -/
def IsPropTautology (p : Form) : Prop :=
  ∀ v : Form → Bool, evalProp v p = true

@[simp] theorem isPropTautology_iff (p : Form) :
    IsPropTautology p ↔ ∀ v : Form → Bool, evalProp v p = true := Iff.rfl

/-- Signed formula `litForm b p` (`p` for `true`, `p → ⊥` for `false`). -/
def litForm (b : Bool) (p : Form) : Form :=
  if b then p else .imp p .bot

/-- Unfolding lemma for `litForm`. -/
theorem litForm_eq (b : Bool) (p : Form) : litForm b p = if b then p else .imp p .bot := rfl

@[simp] theorem litForm_true (p : Form) : litForm true p = p := rfl
@[simp] theorem litForm_false (p : Form) : litForm false p = .imp p .bot := rfl

/-- Finite set of propositional atoms and boxed formulas occurring at top propositional depth. -/
def propAtoms : Form → Finset Form
  | .bot => ∅
  | .top => ∅
  | .atom a => {.atom a}
  | .neg p => propAtoms p
  | .and p q => propAtoms p ∪ propAtoms q
  | .or p q => propAtoms p ∪ propAtoms q
  | .imp p q => propAtoms p ∪ propAtoms q
  | .iff p q => propAtoms p ∪ propAtoms q
  | .box p => {.box p}

@[simp] theorem propAtoms_bot : propAtoms .bot = ∅ := rfl
@[simp] theorem propAtoms_top : propAtoms .top = ∅ := rfl
@[simp] theorem propAtoms_atom (a : String) : propAtoms (.atom a) = {.atom a} := rfl
@[simp] theorem propAtoms_neg (p : Form) : propAtoms (.neg p) = propAtoms p := rfl
@[simp] theorem propAtoms_and (p q : Form) :
    propAtoms (.and p q) = propAtoms p ∪ propAtoms q := rfl
@[simp] theorem propAtoms_or (p q : Form) :
    propAtoms (.or p q) = propAtoms p ∪ propAtoms q := rfl
@[simp] theorem propAtoms_imp (p q : Form) :
    propAtoms (.imp p q) = propAtoms p ∪ propAtoms q := rfl
@[simp] theorem propAtoms_iff (p q : Form) :
    propAtoms (.iff p q) = propAtoms p ∪ propAtoms q := rfl
@[simp] theorem propAtoms_box (p : Form) : propAtoms (.box p) = {.box p} := rfl

/-- Closure of an axiom set `S` under uniform substitution (Section 1.3, Listing 4.10). -/
def IsSubstClosed (S : Form → Prop) : Prop :=
  ∀ (f : String → Form) (p : Form), S p → S (Form.psubst f p)

@[simp] theorem isSubstClosed_iff (S : Form → Prop) :
    IsSubstClosed S ↔ ∀ (f : String → Form) (p : Form), S p → S (Form.psubst f p) := Iff.rfl

/-! ## Sections 1.7 & 4.4.3.3: Bisimulations and Modal Equivalence -/

/-- Modal equivalence of two pointed Kripke models (Section 1.7). -/
def ModalEquiv {α : Type u} {β : Type v}
    (W₁ : Set α) (R₁ : α → α → Prop) (V₁ : String → α → Prop)
    (W₂ : Set β) (R₂ : β → β → Prop) (V₂ : String → β → Prop)
    (w₁ : α) (w₂ : β) : Prop :=
  ∀ p : Form, holds W₁ R₁ V₁ p w₁ ↔ holds W₂ R₂ V₂ p w₂

@[simp] theorem modalEquiv_iff {α : Type u} {β : Type v}
    (W₁ : Set α) (R₁ : α → α → Prop) (V₁ : String → α → Prop)
    (W₂ : Set β) (R₂ : β → β → Prop) (V₂ : String → β → Prop) (w₁ : α) (w₂ : β) :
    ModalEquiv W₁ R₁ V₁ W₂ R₂ V₂ w₁ w₂ ↔
      ∀ p : Form, holds W₁ R₁ V₁ p w₁ ↔ holds W₂ R₂ V₂ p w₂ := Iff.rfl

/-- Relational bisimulation between two Kripke models (Listing 4.24 `BISIMIMULATION`). -/
def IsBisimulation {α : Type u} {β : Type v}
    (W₁ : Set α) (R₁ : α → α → Prop) (V₁ : String → α → Prop)
    (W₂ : Set β) (R₂ : β → β → Prop) (V₂ : String → β → Prop)
    (Z : α → β → Prop) : Prop :=
  (∀ w₁ ∈ W₁, ∀ w₂ ∈ W₂, Z w₁ w₂ → ∀ a : String, V₁ a w₁ ↔ V₂ a w₂) ∧
  (∀ w₁ ∈ W₁, ∀ w₂ ∈ W₂, ∀ w₁' ∈ W₁, Z w₁ w₂ → R₁ w₁ w₁' →
    ∃ w₂' ∈ W₂, Z w₁' w₂' ∧ R₂ w₂ w₂') ∧
  (∀ w₁ ∈ W₁, ∀ w₂ ∈ W₂, ∀ w₂' ∈ W₂, Z w₁ w₂ → R₂ w₂ w₂' →
    ∃ w₁' ∈ W₁, Z w₁' w₂' ∧ R₁ w₁ w₁')

/-- Unfolding equivalence for `IsBisimulation`. -/
@[simp]
theorem isBisimulation_iff {α : Type u} {β : Type v}
    (W₁ : Set α) (R₁ : α → α → Prop) (V₁ : String → α → Prop)
    (W₂ : Set β) (R₂ : β → β → Prop) (V₂ : String → β → Prop) (Z : α → β → Prop) :
    IsBisimulation W₁ R₁ V₁ W₂ R₂ V₂ Z ↔
      (∀ w₁ ∈ W₁, ∀ w₂ ∈ W₂, Z w₁ w₂ → ∀ a : String, V₁ a w₁ ↔ V₂ a w₂) ∧
      (∀ w₁ ∈ W₁, ∀ w₂ ∈ W₂, ∀ w₁' ∈ W₁, Z w₁ w₂ → R₁ w₁ w₁' →
        ∃ w₂' ∈ W₂, Z w₁' w₂' ∧ R₂ w₂ w₂') ∧
      (∀ w₁ ∈ W₁, ∀ w₂ ∈ W₂, ∀ w₂' ∈ W₂, Z w₁ w₂ → R₂ w₂ w₂' →
        ∃ w₁' ∈ W₁, Z w₁' w₂' ∧ R₁ w₁ w₁') := Iff.rfl

/-- Relational bisimilarity (`BISIMILAR`, Listing 4.24). -/
def BISIMILAR {α : Type u} {β : Type v}
    (W₁ : Set α) (R₁ : α → α → Prop) (V₁ : String → α → Prop)
    (W₂ : Set β) (R₂ : β → β → Prop) (V₂ : String → β → Prop)
    (w₁ : α) (w₂ : β) : Prop :=
  w₁ ∈ W₁ ∧ w₂ ∈ W₂ ∧
    ∃ Z : α → β → Prop, IsBisimulation W₁ R₁ V₁ W₂ R₂ V₂ Z ∧ Z w₁ w₂

@[simp] theorem bisimilar_iff {α : Type u} {β : Type v}
    (W₁ : Set α) (R₁ : α → α → Prop) (V₁ : String → α → Prop)
    (W₂ : Set β) (R₂ : β → β → Prop) (V₂ : String → β → Prop) (w₁ : α) (w₂ : β) :
    BISIMILAR W₁ R₁ V₁ W₂ R₂ V₂ w₁ w₂ ↔
      w₁ ∈ W₁ ∧ w₂ ∈ W₂ ∧
        ∃ Z : α → β → Prop, IsBisimulation W₁ R₁ V₁ W₂ R₂ V₂ Z ∧ Z w₁ w₂ := Iff.rfl

/-- Functional bisimulation between Kripke models (Definition 1.7.1). -/
def BISIMIMULATION {α : Type u} {β : Type v}
    (W₁ : Set α) (R₁ : α → α → Prop) (V₁ : String → α → Prop)
    (W₂ : Set β) (R₂ : β → β → Prop) (V₂ : String → β → Prop)
    (f : α → β) : Prop :=
  ∀ w₁ ∈ W₁,
    f w₁ ∈ W₂ ∧
    (∀ a : String, V₁ a w₁ ↔ V₂ a (f w₁)) ∧
    (∀ w₁' ∈ W₁, R₁ w₁ w₁' → R₂ (f w₁) (f w₁')) ∧
    (∀ w₂' ∈ W₂, R₂ (f w₁) w₂' → ∃ w₁' ∈ W₁, f w₁' = w₂' ∧ R₁ w₁ w₁')

@[simp] theorem bisimimulation_iff {α : Type u} {β : Type v}
    (W₁ : Set α) (R₁ : α → α → Prop) (V₁ : String → α → Prop)
    (W₂ : Set β) (R₂ : β → β → Prop) (V₂ : String → β → Prop) (f : α → β) :
    BISIMIMULATION W₁ R₁ V₁ W₂ R₂ V₂ f ↔
      ∀ w₁ ∈ W₁,
        f w₁ ∈ W₂ ∧
        (∀ a : String, V₁ a w₁ ↔ V₂ a (f w₁)) ∧
        (∀ w₁' ∈ W₁, R₁ w₁ w₁' → R₂ (f w₁) (f w₁')) ∧
        (∀ w₂' ∈ W₂, R₂ (f w₁) w₂' → ∃ w₁' ∈ W₁, f w₁' = w₂' ∧ R₁ w₁ w₁') := Iff.rfl

/-- Functional bisimilarity (`BisimilarFun`, Definition 1.7.2). -/
def BisimilarFun {α : Type u} {β : Type v}
    (W₁ : Set α) (R₁ : α → α → Prop) (V₁ : String → α → Prop)
    (W₂ : Set β) (R₂ : β → β → Prop) (V₂ : String → β → Prop)
    (w₁ : α) (w₂ : β) : Prop :=
  w₁ ∈ W₁ ∧ w₂ ∈ W₂ ∧
    ∃ f : α → β, BISIMIMULATION W₁ R₁ V₁ W₂ R₂ V₂ f ∧ f w₁ = w₂

@[simp] theorem bisimilarFun_iff {α : Type u} {β : Type v}
    (W₁ : Set α) (R₁ : α → α → Prop) (V₁ : String → α → Prop)
    (W₂ : Set β) (R₂ : β → β → Prop) (V₂ : String → β → Prop) (w₁ : α) (w₂ : β) :
    BisimilarFun W₁ R₁ V₁ W₂ R₂ V₂ w₁ w₂ ↔
      w₁ ∈ W₁ ∧ w₂ ∈ W₂ ∧
        ∃ f : α → β, BISIMIMULATION W₁ R₁ V₁ W₂ R₂ V₂ f ∧ f w₁ = w₂ := Iff.rfl

/-! ## Section 3.1.1: Harrison's Shallow Embedding of Linear Temporal Logic -/

/-- In Harrison's shallow embedding of LTL (Section 3.1.1), temporal formulas are predicates
`ℕ → Prop` on discrete time points. -/
abbrev LTLProp : Type := ℕ → Prop

/-- Shallow LTL constant `FALSE` (`⊥`) in Harrison's embedding (§3.1.1). -/
def ltlFalse : LTLProp := fun t => t ∈ (∅ : Set ℕ)
/-- Shallow LTL constant `TRUE` (`⊤`) in Harrison's embedding (§3.1.1). -/
def ltlTrue : LTLProp := fun t => t ∈ (Set.univ : Set ℕ)
/-- Shallow LTL negation `NOT p` at time `t`. -/
def ltlNot (p : LTLProp) : LTLProp := fun t => ¬ p t
/-- Shallow LTL conjunction `p AND q` at time `t`. -/
def ltlAnd (p q : LTLProp) : LTLProp := fun t => p t ∧ q t
/-- Shallow LTL disjunction `p OR q` at time `t`. -/
def ltlOr (p q : LTLProp) : LTLProp := fun t => p t ∨ q t
/-- Shallow LTL implication `p IMP q` at time `t`. -/
def ltlImp (p q : LTLProp) : LTLProp := fun t => p t → q t
/-- Shallow LTL bi-implication `p IFF q` at time `t`. -/
def ltlIff (p q : LTLProp) : LTLProp := fun t => p t ↔ q t
/-- Shallow LTL next-step operator `Next p` (`p (t + 1)`). -/
def ltlNext (p : LTLProp) : LTLProp := fun t => p (t + 1)
/-- Shallow LTL always operator `Always p` (`∀ t' ≥ t, p t'`). -/
def ltlAlways (p : LTLProp) : LTLProp := fun t => ∀ t', t ≤ t' → p t'
/-- Shallow LTL eventually operator `Eventually p` (`∃ t' ≥ t, p t'`). -/
def ltlEventually (p : LTLProp) : LTLProp := fun t => ∃ t', t ≤ t' ∧ p t'
/-- Shallow LTL weak/strong until operator `p Until q` in Harrison's embedding. -/
def ltlUntil (p q : LTLProp) : LTLProp :=
  fun t => ∃ t', t ≤ t' ∧ (∀ t'', t ≤ t'' → t'' < t' → p t'') ∧ q t'
/-- Shallow LTL dual release operator `p Release q := NOT ((NOT p) Until (NOT q))`. -/
def ltlRelease (p q : LTLProp) : LTLProp :=
  ltlNot (ltlUntil (ltlNot p) (ltlNot q))
/-- Shallow LTL trace validity `∀ t : ℕ, p t`. -/
def ltlValid (p : LTLProp) : Prop := ∀ t : ℕ, p t

@[simp] theorem ltlFalse_apply (t : ℕ) : ltlFalse t ↔ False := Set.mem_empty_iff_false t
@[simp] theorem ltlTrue_apply (t : ℕ) : ltlTrue t ↔ True := iff_true_intro (Set.mem_univ t)
@[simp] theorem ltlNot_apply (p : LTLProp) (t : ℕ) : ltlNot p t ↔ ¬ p t := Iff.rfl
@[simp] theorem ltlAnd_apply (p q : LTLProp) (t : ℕ) : ltlAnd p q t ↔ p t ∧ q t := Iff.rfl
@[simp] theorem ltlOr_apply (p q : LTLProp) (t : ℕ) : ltlOr p q t ↔ p t ∨ q t := Iff.rfl
@[simp] theorem ltlImp_apply (p q : LTLProp) (t : ℕ) : ltlImp p q t ↔ (p t → q t) := Iff.rfl
@[simp] theorem ltlIff_apply (p q : LTLProp) (t : ℕ) : ltlIff p q t ↔ (p t ↔ q t) := Iff.rfl
@[simp] theorem ltlNext_apply (p : LTLProp) (t : ℕ) : ltlNext p t ↔ p (t + 1) := Iff.rfl
@[simp] theorem ltlAlways_apply (p : LTLProp) (t : ℕ) :
    ltlAlways p t ↔ ∀ t', t ≤ t' → p t' := Iff.rfl
@[simp] theorem ltlEventually_apply (p : LTLProp) (t : ℕ) :
    ltlEventually p t ↔ ∃ t', t ≤ t' ∧ p t' := Iff.rfl
@[simp] theorem ltlUntil_apply (p q : LTLProp) (t : ℕ) :
    ltlUntil p q t ↔ ∃ t', t ≤ t' ∧ (∀ t'', t ≤ t'' → t'' < t' → p t'') ∧ q t' := Iff.rfl
@[simp] theorem ltlRelease_apply (p q : LTLProp) (t : ℕ) :
    ltlRelease p q t ↔ ¬ ltlUntil (ltlNot p) (ltlNot q) t := Iff.rfl
@[simp] theorem ltlValid_iff (p : LTLProp) : ltlValid p ↔ ∀ t : ℕ, p t := Iff.rfl

/-- Harrison's canonical frame `LTL (W, R)` for linear time `(Set.univ, (· ≤ ·))`
(Section 3.1.1). -/
def LTLFrame : Set ℕ × (ℕ → ℕ → Prop) :=
  (Set.univ, fun x y => x ≤ y)

@[simp] theorem LTLFrame_fst : LTLFrame.1 = Set.univ := rfl
@[simp] theorem LTLFrame_snd (x y : ℕ) : LTLFrame.2 x y ↔ x ≤ y := Iff.rfl

/-! ## Sections 1.6 & 4.4.2: Maximal Consistency and Standard Completeness Models -/

/-- `S`-consistency of a list of formulas `l` (`CONSISTENT S l`, Listing 4.20). -/
def CONSISTENT (S : Form → Prop) (l : List Form) : Prop :=
  ¬ Proves S (.neg (conjList l))

@[simp] theorem consistent_iff (S : Form → Prop) (l : List Form) :
    CONSISTENT S l ↔ ¬ Proves S (.neg (conjList l)) := Iff.rfl

/-- `S, p`-maximal consistency of a duplicate-free list `X` (`MAXIMAL_CONSISTENT S p X`,
Listing 4.21). -/
def MAXIMAL_CONSISTENT (S : Form → Prop) (p : Form) (X : List Form) : Prop :=
  CONSISTENT S X ∧ X.Nodup ∧ ∀ q : Form, Form.Subformula q p → q ∈ X ∨ Form.neg q ∈ X

@[simp] theorem maximal_consistent_iff (S : Form → Prop) (p : Form) (X : List Form) :
    MAXIMAL_CONSISTENT S p X ↔
      CONSISTENT S X ∧ X.Nodup ∧ ∀ q : Form, Form.Subformula q p → q ∈ X ∨ Form.neg q ∈ X :=
  Iff.rfl

/-- Parametric standard frame class `GEN_STANDARD_FRAME S p` (Listing 4.22). -/
def GEN_STANDARD_FRAME (S : Form → Prop) (p : Form) :
    Set (Set (List Form) × (List Form → List Form → Prop)) :=
  {f | f ∈ APPR S ∧
    f.1 = {w : List Form | MAXIMAL_CONSISTENT S p w ∧ ∀ q ∈ w, Form.Subsentence q p} ∧
    ∀ q : Form, ∀ w : List Form, Form.Subformula (.box q) p → w ∈ f.1 →
      ((.box q) ∈ w ↔ ∀ x : List Form, f.2 w x → q ∈ x)}

@[simp] theorem mem_GEN_STANDARD_FRAME_iff (S : Form → Prop) (p : Form)
    (f : Set (List Form) × (List Form → List Form → Prop)) :
    f ∈ GEN_STANDARD_FRAME S p ↔
      f ∈ APPR S ∧
      f.1 = {w : List Form | MAXIMAL_CONSISTENT S p w ∧ ∀ q ∈ w, Form.Subsentence q p} ∧
      ∀ q : Form, ∀ w : List Form, Form.Subformula (.box q) p → w ∈ f.1 →
        ((.box q) ∈ w ↔ ∀ x : List Form, f.2 w x → q ∈ x) := Iff.rfl

/-- Parametric standard model predicate `GEN_STANDARD_MODEL S p (W, R) V` (Listing 4.22). -/
def GEN_STANDARD_MODEL (S : Form → Prop) (p : Form)
    (W : Set (List Form)) (R : List Form → List Form → Prop)
    (V : String → List Form → Prop) : Prop :=
  (W, R) ∈ GEN_STANDARD_FRAME S p ∧
    ∀ a : String, ∀ w ∈ W, V a w ↔ Form.atom a ∈ w ∧ Form.Subformula (.atom a) p

@[simp] theorem gen_standard_model_iff (S : Form → Prop) (p : Form)
    (W : Set (List Form)) (R : List Form → List Form → Prop)
    (V : String → List Form → Prop) :
    GEN_STANDARD_MODEL S p W R V ↔
      (W, R) ∈ GEN_STANDARD_FRAME S p ∧
      ∀ a : String, ∀ w ∈ W, V a w ↔ Form.atom a ∈ w ∧ Form.Subformula (.atom a) p :=
  Iff.rfl

/-- Parametric base standard accessibility relation `GEN_STANDARD_REL S p w x` (Listing 4.23). -/
def GEN_STANDARD_REL (S : Form → Prop) (p : Form) (w x : List Form) : Prop :=
  MAXIMAL_CONSISTENT S p w ∧ (∀ q ∈ w, Form.Subsentence q p) ∧
  MAXIMAL_CONSISTENT S p x ∧ (∀ q ∈ x, Form.Subsentence q p) ∧
  ∀ B : Form, Form.box B ∈ w → B ∈ x

@[simp] theorem gen_standard_rel_iff (S : Form → Prop) (p : Form) (w x : List Form) :
    GEN_STANDARD_REL S p w x ↔
      MAXIMAL_CONSISTENT S p w ∧ (∀ q ∈ w, Form.Subsentence q p) ∧
      MAXIMAL_CONSISTENT S p x ∧ (∀ q ∈ x, Form.Subsentence q p) ∧
      ∀ B : Form, Form.box B ∈ w → B ∈ x := Iff.rfl

/-- Standard accessibility relation for `K` (Table 1.4, Table 4.2). -/
def K_STANDARD_REL (p : Form) (w x : List Form) : Prop :=
  GEN_STANDARD_REL KAx p w x
/-- Standard accessibility relation for `D` (Table 1.4). -/
def D_STANDARD_REL (p : Form) (w x : List Form) : Prop :=
  GEN_STANDARD_REL DAx p w x
/-- Standard accessibility relation for `T` (Table 1.4, Table 4.2). -/
def T_STANDARD_REL (p : Form) (w x : List Form) : Prop :=
  GEN_STANDARD_REL TAx p w x
/-- Standard accessibility relation for `K4` (Table 1.4, Table 4.2). -/
def K4_STANDARD_REL (p : Form) (w x : List Form) : Prop :=
  GEN_STANDARD_REL K4Ax p w x ∧ ∀ B : Form, Form.box B ∈ w → Form.box B ∈ x
/-- Standard accessibility relation for `S4` (Table 1.4). -/
def S4_STANDARD_REL (p : Form) (w x : List Form) : Prop :=
  GEN_STANDARD_REL S4Ax p w x ∧ ∀ B : Form, Form.box B ∈ w → Form.box B ∈ x
/-- Standard accessibility relation for `B` (Table 1.4). -/
def B_STANDARD_REL (p : Form) (w x : List Form) : Prop :=
  GEN_STANDARD_REL BAx p w x ∧ ∀ B : Form, Form.box B ∈ x → B ∈ w
/-- Standard accessibility relation for `S5` (Table 1.4). -/
def S5_STANDARD_REL (p : Form) (w x : List Form) : Prop :=
  MAXIMAL_CONSISTENT S5Ax p w ∧ (∀ q ∈ w, Form.Subsentence q p) ∧
  MAXIMAL_CONSISTENT S5Ax p x ∧ (∀ q ∈ x, Form.Subsentence q p) ∧
  ∀ B : Form, Form.box B ∈ w ↔ Form.box B ∈ x
/-- Standard accessibility relation for `GL` (Table 1.4, Table 4.2). -/
def GL_STANDARD_REL (p : Form) (w x : List Form) : Prop :=
  GEN_STANDARD_REL GLAx p w x ∧ (∀ B : Form, Form.box B ∈ w → Form.box B ∈ x) ∧
    ∃ E : Form, Form.box E ∈ x ∧ Form.neg (.box E) ∈ w

@[simp] theorem k_standard_rel_iff (p : Form) (w x : List Form) :
    K_STANDARD_REL p w x ↔ GEN_STANDARD_REL KAx p w x := Iff.rfl
@[simp] theorem d_standard_rel_iff (p : Form) (w x : List Form) :
    D_STANDARD_REL p w x ↔ GEN_STANDARD_REL DAx p w x := Iff.rfl
@[simp] theorem t_standard_rel_iff (p : Form) (w x : List Form) :
    T_STANDARD_REL p w x ↔ GEN_STANDARD_REL TAx p w x := Iff.rfl
@[simp] theorem k4_standard_rel_iff (p : Form) (w x : List Form) :
    K4_STANDARD_REL p w x ↔
      GEN_STANDARD_REL K4Ax p w x ∧ ∀ B : Form, Form.box B ∈ w → Form.box B ∈ x := Iff.rfl
@[simp] theorem s4_standard_rel_iff (p : Form) (w x : List Form) :
    S4_STANDARD_REL p w x ↔
      GEN_STANDARD_REL S4Ax p w x ∧ ∀ B : Form, Form.box B ∈ w → Form.box B ∈ x := Iff.rfl
@[simp] theorem b_standard_rel_iff (p : Form) (w x : List Form) :
    B_STANDARD_REL p w x ↔
      GEN_STANDARD_REL BAx p w x ∧ ∀ B : Form, Form.box B ∈ x → B ∈ w := Iff.rfl
@[simp] theorem s5_standard_rel_iff (p : Form) (w x : List Form) :
    S5_STANDARD_REL p w x ↔
      MAXIMAL_CONSISTENT S5Ax p w ∧ (∀ q ∈ w, Form.Subsentence q p) ∧
      MAXIMAL_CONSISTENT S5Ax p x ∧ (∀ q ∈ x, Form.Subsentence q p) ∧
      ∀ B : Form, Form.box B ∈ w ↔ Form.box B ∈ x := Iff.rfl
@[simp] theorem gl_standard_rel_iff (p : Form) (w x : List Form) :
    GL_STANDARD_REL p w x ↔
      GEN_STANDARD_REL GLAx p w x ∧ (∀ B : Form, Form.box B ∈ w → Form.box B ∈ x) ∧
      ∃ E : Form, Form.box E ∈ x ∧ Form.neg (.box E) ∈ w := Iff.rfl

end Papers.arxiv_2506_10048

end
