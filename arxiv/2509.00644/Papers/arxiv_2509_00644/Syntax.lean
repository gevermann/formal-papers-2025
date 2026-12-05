module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Suzuki, Katsuhiko Sano, "Undecidability
   of Linear Logics without Weakening", arXiv:2509.00644, https://arxiv.org/abs/2509.00644.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.AddSub

/-!
# Syntax and Sequent Calculi for Classical and Intuitionistic Linear Logics

This module defines the formula languages and two-sided sequent calculi studied in
Suzuki and Sano, *Undecidability of Linear Logics without Weakening* (`arXiv:2509.00644`):

* Classical linear logic syntax `Formula` ($\mathcal{L}$, Section 2.1) and its unit-free fragment
  `FormulaMinus` ($\mathcal{L}^-$, Section 4);
* Intuitionistic linear logic syntax `IFormula` ($\mathcal{L}_{\mathbf{I}}$, Section 5) and its
  unit-free fragment `IFormulaMinus` ($\mathcal{L}_{\mathbf{I}}^-$, Section 5);
* The six two-sided multiset sequent calculi `CLLProvable` ($\mathbf{CLL}$, Table 1),
  `CLLRProvable` ($\mathbf{CLLR}$, Section 3), `CLLRRProvable` ($\mathbf{CLLRR}$, Section 4),
  `ILLProvable` ($\mathbf{ILL}$, Table 2), `ILLRProvable` ($\mathbf{ILLR}$, Section 5), and
  `ILLRRProvable` ($\mathbf{ILLRR}$, Section 5);
* Canonical syntactic embeddings between the fragments and provability inclusion theorems,
  together with derived multi-cut and additive-projection rules.
-/

public section

namespace Papers.arxiv_2509_00644

universe u

/-! ## Classical Linear Logic Syntax ($\mathcal{L}$ and $\mathcal{L}^-$) -/

/-- Formulas of classical propositional linear logic $\mathcal{L}$ over propositional variables
`α` (Section 2.1 of `arXiv:2509.00644`). -/
inductive Formula (α : Type u) : Type u where
  /-- Propositional variable $p$. -/
  | var (p : α)
  /-- Multiplicative truth unit $\mathbf{1}$. -/
  | one
  /-- Multiplicative falsity unit $\bot$. -/
  | bot
  /-- Additive truth unit $\top$. -/
  | top
  /-- Additive falsity unit $\mathbf{0}$. -/
  | zero
  /-- Linear negation ${\sim}A$. -/
  | neg (A : Formula α)
  /-- Multiplicative conjunction $A \otimes B$. -/
  | tensor (A B : Formula α)
  /-- Multiplicative disjunction $A \parr B$. -/
  | parr (A B : Formula α)
  /-- Additive conjunction $A \with B$. -/
  | amp (A B : Formula α)
  /-- Additive disjunction $A \oplus B$. -/
  | oplus (A B : Formula α)
  /-- Linear implication $A \multimap B$. -/
  | lolli (A B : Formula α)
  /-- Exponential modality $\oc A$. -/
  | bang (A : Formula α)
  /-- Dual exponential modality $\wn A$. -/
  | quest (A : Formula α)
deriving DecidableEq

/-- A two-sided classical linear logic sequent $\Gamma \Rightarrow \Delta$ of $\mathcal{L}$,
consisting of finite multisets of formulas as antecedent and succedent. -/
@[ext]
structure Sequent (α : Type u) : Type u where
  /-- The antecedent multiset $\Gamma$. -/
  ant : Multiset (Formula α)
  /-- The succedent multiset $\Delta$. -/
  suc : Multiset (Formula α)

/-- Formulas of the unit-free classical fragment $\mathcal{L}^-$ obtained by omitting
$\mathbf{1}$ and $\bot$ from $\mathcal{L}$ (Section 4 of `arXiv:2509.00644`). -/
inductive FormulaMinus (α : Type u) : Type u where
  /-- Propositional variable $p$. -/
  | var (p : α)
  /-- Additive truth unit $\top$. -/
  | top
  /-- Additive falsity unit $\mathbf{0}$. -/
  | zero
  /-- Linear negation ${\sim}A$. -/
  | neg (A : FormulaMinus α)
  /-- Multiplicative conjunction $A \otimes B$. -/
  | tensor (A B : FormulaMinus α)
  /-- Multiplicative disjunction $A \parr B$. -/
  | parr (A B : FormulaMinus α)
  /-- Additive conjunction $A \with B$. -/
  | amp (A B : FormulaMinus α)
  /-- Additive disjunction $A \oplus B$. -/
  | oplus (A B : FormulaMinus α)
  /-- Linear implication $A \multimap B$. -/
  | lolli (A B : FormulaMinus α)
  /-- Exponential modality $\oc A$. -/
  | bang (A : FormulaMinus α)
  /-- Dual exponential modality $\wn A$. -/
  | quest (A : FormulaMinus α)
deriving DecidableEq

/-- A two-sided sequent $\Gamma \Rightarrow \Delta$ of the unit-free classical fragment
$\mathcal{L}^-$. -/
@[ext]
structure SequentMinus (α : Type u) : Type u where
  /-- The antecedent multiset $\Gamma$. -/
  ant : Multiset (FormulaMinus α)
  /-- The succedent multiset $\Delta$. -/
  suc : Multiset (FormulaMinus α)

/-- Canonical inclusion of the unit-free classical fragment $\mathcal{L}^-$ into $\mathcal{L}$. -/
@[expose]
def FormulaMinus.toFormula {α : Type u} : FormulaMinus α → Formula α
  | .var p => .var p
  | .top => .top
  | .zero => .zero
  | .neg A => .neg A.toFormula
  | .tensor A B => .tensor A.toFormula B.toFormula
  | .parr A B => .parr A.toFormula B.toFormula
  | .amp A B => .amp A.toFormula B.toFormula
  | .oplus A B => .oplus A.toFormula B.toFormula
  | .lolli A B => .lolli A.toFormula B.toFormula
  | .bang A => .bang A.toFormula
  | .quest A => .quest A.toFormula

section FormulaMinusSimp

variable {α : Type u}

/-- Embedding a variable from $\mathcal{L}^-$ into $\mathcal{L}$. -/
@[simp] theorem FormulaMinus.toFormula_var (p : α) :
    (FormulaMinus.var p).toFormula = .var p := rfl
/-- Embedding $\top$ from $\mathcal{L}^-$ into $\mathcal{L}$. -/
@[simp] theorem FormulaMinus.toFormula_top :
    (FormulaMinus.top : FormulaMinus α).toFormula = .top := rfl
/-- Embedding $\mathbf{0}$ from $\mathcal{L}^-$ into $\mathcal{L}$. -/
@[simp] theorem FormulaMinus.toFormula_zero :
    (FormulaMinus.zero : FormulaMinus α).toFormula = .zero := rfl
/-- Embedding negation from $\mathcal{L}^-$ into $\mathcal{L}$. -/
@[simp] theorem FormulaMinus.toFormula_neg (A : FormulaMinus α) :
    A.neg.toFormula = A.toFormula.neg := rfl
/-- Embedding tensor from $\mathcal{L}^-$ into $\mathcal{L}$. -/
@[simp] theorem FormulaMinus.toFormula_tensor (A B : FormulaMinus α) :
    (A.tensor B).toFormula = A.toFormula.tensor B.toFormula := rfl
/-- Embedding par from $\mathcal{L}^-$ into $\mathcal{L}$. -/
@[simp] theorem FormulaMinus.toFormula_parr (A B : FormulaMinus α) :
    (A.parr B).toFormula = A.toFormula.parr B.toFormula := rfl
/-- Embedding with from $\mathcal{L}^-$ into $\mathcal{L}$. -/
@[simp] theorem FormulaMinus.toFormula_amp (A B : FormulaMinus α) :
    (A.amp B).toFormula = A.toFormula.amp B.toFormula := rfl
/-- Embedding oplus from $\mathcal{L}^-$ into $\mathcal{L}$. -/
@[simp] theorem FormulaMinus.toFormula_oplus (A B : FormulaMinus α) :
    (A.oplus B).toFormula = A.toFormula.oplus B.toFormula := rfl
/-- Embedding linear implication from $\mathcal{L}^-$ into $\mathcal{L}$. -/
@[simp] theorem FormulaMinus.toFormula_lolli (A B : FormulaMinus α) :
    (A.lolli B).toFormula = A.toFormula.lolli B.toFormula := rfl
/-- Embedding bang from $\mathcal{L}^-$ into $\mathcal{L}$. -/
@[simp] theorem FormulaMinus.toFormula_bang (A : FormulaMinus α) :
    A.bang.toFormula = A.toFormula.bang := rfl
/-- Embedding quest from $\mathcal{L}^-$ into $\mathcal{L}$. -/
@[simp] theorem FormulaMinus.toFormula_quest (A : FormulaMinus α) :
    A.quest.toFormula = A.toFormula.quest := rfl

end FormulaMinusSimp

/-! ## Intuitionistic Linear Logic Syntax ($\mathcal{L}_{\mathbf{I}}$ and
$\mathcal{L}_{\mathbf{I}}^-$) -/

/-- Formulas of intuitionistic propositional linear logic $\mathcal{L}_{\mathbf{I}}$ over
propositional variables `α` (Section 5 of `arXiv:2509.00644`). -/
inductive IFormula (α : Type u) : Type u where
  /-- Propositional variable $p$. -/
  | var (p : α)
  /-- Multiplicative truth unit $\mathbf{1}$. -/
  | one
  /-- Additive truth unit $\top$. -/
  | top
  /-- Additive falsity unit $\mathbf{0}$. -/
  | zero
  /-- Multiplicative conjunction $A \otimes B$. -/
  | tensor (A B : IFormula α)
  /-- Additive conjunction $A \with B$. -/
  | amp (A B : IFormula α)
  /-- Additive disjunction $A \oplus B$. -/
  | oplus (A B : IFormula α)
  /-- Linear implication $A \multimap B$. -/
  | lolli (A B : IFormula α)
  /-- Exponential modality $\oc A$. -/
  | bang (A : IFormula α)
deriving DecidableEq

/-- An intuitionistic linear logic sequent $\Gamma \Rightarrow C$ of $\mathcal{L}_{\mathbf{I}}$. -/
@[ext]
structure ISequent (α : Type u) : Type u where
  /-- The antecedent multiset $\Gamma$. -/
  ant : Multiset (IFormula α)
  /-- The single succedent formula $C$. -/
  suc : IFormula α

/-- Formulas of the unit-free intuitionistic fragment $\mathcal{L}_{\mathbf{I}}^-$ obtained by
omitting $\mathbf{1}$ from $\mathcal{L}_{\mathbf{I}}$ (Section 5 of `arXiv:2509.00644`). -/
inductive IFormulaMinus (α : Type u) : Type u where
  /-- Propositional variable $p$. -/
  | var (p : α)
  /-- Additive truth unit $\top$. -/
  | top
  /-- Additive falsity unit $\mathbf{0}$. -/
  | zero
  /-- Multiplicative conjunction $A \otimes B$. -/
  | tensor (A B : IFormulaMinus α)
  /-- Additive conjunction $A \with B$. -/
  | amp (A B : IFormulaMinus α)
  /-- Additive disjunction $A \oplus B$. -/
  | oplus (A B : IFormulaMinus α)
  /-- Linear implication $A \multimap B$. -/
  | lolli (A B : IFormulaMinus α)
  /-- Exponential modality $\oc A$. -/
  | bang (A : IFormulaMinus α)
deriving DecidableEq

/-- An intuitionistic sequent $\Gamma \Rightarrow C$ of the unit-free fragment
$\mathcal{L}_{\mathbf{I}}^-$. -/
@[ext]
structure ISequentMinus (α : Type u) : Type u where
  /-- The antecedent multiset $\Gamma$. -/
  ant : Multiset (IFormulaMinus α)
  /-- The single succedent formula $C$. -/
  suc : IFormulaMinus α

/-- Canonical inclusion of $\mathcal{L}_{\mathbf{I}}$ into $\mathcal{L}$. -/
@[expose]
def IFormula.toFormula {α : Type u} : IFormula α → Formula α
  | .var p => .var p
  | .one => .one
  | .top => .top
  | .zero => .zero
  | .tensor A B => .tensor A.toFormula B.toFormula
  | .amp A B => .amp A.toFormula B.toFormula
  | .oplus A B => .oplus A.toFormula B.toFormula
  | .lolli A B => .lolli A.toFormula B.toFormula
  | .bang A => .bang A.toFormula

/-- Canonical inclusion of $\mathcal{L}_{\mathbf{I}}^-$ into $\mathcal{L}_{\mathbf{I}}$. -/
@[expose]
def IFormulaMinus.toIFormula {α : Type u} : IFormulaMinus α → IFormula α
  | .var p => .var p
  | .top => .top
  | .zero => .zero
  | .tensor A B => .tensor A.toIFormula B.toIFormula
  | .amp A B => .amp A.toIFormula B.toIFormula
  | .oplus A B => .oplus A.toIFormula B.toIFormula
  | .lolli A B => .lolli A.toIFormula B.toIFormula
  | .bang A => .bang A.toIFormula

/-- Canonical inclusion of $\mathcal{L}_{\mathbf{I}}^-$ into $\mathcal{L}^-$. -/
@[expose]
def IFormulaMinus.toFormulaMinus {α : Type u} : IFormulaMinus α → FormulaMinus α
  | .var p => .var p
  | .top => .top
  | .zero => .zero
  | .tensor A B => .tensor A.toFormulaMinus B.toFormulaMinus
  | .amp A B => .amp A.toFormulaMinus B.toFormulaMinus
  | .oplus A B => .oplus A.toFormulaMinus B.toFormulaMinus
  | .lolli A B => .lolli A.toFormulaMinus B.toFormulaMinus
  | .bang A => .bang A.toFormulaMinus

section IFormulaSimp

variable {α : Type u}

/-- Embedding a variable from $\mathcal{L}_{\mathbf{I}}$ into $\mathcal{L}$. -/
@[simp] theorem IFormula.toFormula_var (p : α) :
    (IFormula.var p).toFormula = .var p := rfl
/-- Embedding $\mathbf{1}$ from $\mathcal{L}_{\mathbf{I}}$ into $\mathcal{L}$. -/
@[simp] theorem IFormula.toFormula_one :
    (IFormula.one : IFormula α).toFormula = .one := rfl
/-- Embedding $\top$ from $\mathcal{L}_{\mathbf{I}}$ into $\mathcal{L}$. -/
@[simp] theorem IFormula.toFormula_top :
    (IFormula.top : IFormula α).toFormula = .top := rfl
/-- Embedding $\mathbf{0}$ from $\mathcal{L}_{\mathbf{I}}$ into $\mathcal{L}$. -/
@[simp] theorem IFormula.toFormula_zero :
    (IFormula.zero : IFormula α).toFormula = .zero := rfl
/-- Embedding tensor from $\mathcal{L}_{\mathbf{I}}$ into $\mathcal{L}$. -/
@[simp] theorem IFormula.toFormula_tensor (A B : IFormula α) :
    (A.tensor B).toFormula = A.toFormula.tensor B.toFormula := rfl
/-- Embedding with from $\mathcal{L}_{\mathbf{I}}$ into $\mathcal{L}$. -/
@[simp] theorem IFormula.toFormula_amp (A B : IFormula α) :
    (A.amp B).toFormula = A.toFormula.amp B.toFormula := rfl
/-- Embedding oplus from $\mathcal{L}_{\mathbf{I}}$ into $\mathcal{L}$. -/
@[simp] theorem IFormula.toFormula_oplus (A B : IFormula α) :
    (A.oplus B).toFormula = A.toFormula.oplus B.toFormula := rfl
/-- Embedding linear implication from $\mathcal{L}_{\mathbf{I}}$ into $\mathcal{L}$. -/
@[simp] theorem IFormula.toFormula_lolli (A B : IFormula α) :
    (A.lolli B).toFormula = A.toFormula.lolli B.toFormula := rfl
/-- Embedding bang from $\mathcal{L}_{\mathbf{I}}$ into $\mathcal{L}$. -/
@[simp] theorem IFormula.toFormula_bang (A : IFormula α) :
    A.bang.toFormula = A.toFormula.bang := rfl

/-- Embedding a variable from $\mathcal{L}_{\mathbf{I}}^-$ into $\mathcal{L}_{\mathbf{I}}$. -/
@[simp] theorem IFormulaMinus.toIFormula_var (p : α) :
    (IFormulaMinus.var p).toIFormula = .var p := rfl
/-- Embedding $\top$ from $\mathcal{L}_{\mathbf{I}}^-$ into $\mathcal{L}_{\mathbf{I}}$. -/
@[simp] theorem IFormulaMinus.toIFormula_top :
    (IFormulaMinus.top : IFormulaMinus α).toIFormula = .top := rfl
/-- Embedding $\mathbf{0}$ from $\mathcal{L}_{\mathbf{I}}^-$ into $\mathcal{L}_{\mathbf{I}}$. -/
@[simp] theorem IFormulaMinus.toIFormula_zero :
    (IFormulaMinus.zero : IFormulaMinus α).toIFormula = .zero := rfl
/-- Embedding tensor from $\mathcal{L}_{\mathbf{I}}^-$ into $\mathcal{L}_{\mathbf{I}}$. -/
@[simp] theorem IFormulaMinus.toIFormula_tensor (A B : IFormulaMinus α) :
    (A.tensor B).toIFormula = A.toIFormula.tensor B.toIFormula := rfl
/-- Embedding with from $\mathcal{L}_{\mathbf{I}}^-$ into $\mathcal{L}_{\mathbf{I}}$. -/
@[simp] theorem IFormulaMinus.toIFormula_amp (A B : IFormulaMinus α) :
    (A.amp B).toIFormula = A.toIFormula.amp B.toIFormula := rfl
/-- Embedding oplus from $\mathcal{L}_{\mathbf{I}}^-$ into $\mathcal{L}_{\mathbf{I}}$. -/
@[simp] theorem IFormulaMinus.toIFormula_oplus (A B : IFormulaMinus α) :
    (A.oplus B).toIFormula = A.toIFormula.oplus B.toIFormula := rfl
/-- Embedding linear implication from $\mathcal{L}_{\mathbf{I}}^-$ into
$\mathcal{L}_{\mathbf{I}}$. -/
@[simp] theorem IFormulaMinus.toIFormula_lolli (A B : IFormulaMinus α) :
    (A.lolli B).toIFormula = A.toIFormula.lolli B.toIFormula := rfl
/-- Embedding bang from $\mathcal{L}_{\mathbf{I}}^-$ into $\mathcal{L}_{\mathbf{I}}$. -/
@[simp] theorem IFormulaMinus.toIFormula_bang (A : IFormulaMinus α) :
    A.bang.toIFormula = A.toIFormula.bang := rfl

/-- Embedding a variable from $\mathcal{L}_{\mathbf{I}}^-$ into $\mathcal{L}^-$. -/
@[simp] theorem IFormulaMinus.toFormulaMinus_var (p : α) :
    (IFormulaMinus.var p).toFormulaMinus = .var p := rfl
/-- Embedding $\top$ from $\mathcal{L}_{\mathbf{I}}^-$ into $\mathcal{L}^-$. -/
@[simp] theorem IFormulaMinus.toFormulaMinus_top :
    (IFormulaMinus.top : IFormulaMinus α).toFormulaMinus = .top := rfl
/-- Embedding $\mathbf{0}$ from $\mathcal{L}_{\mathbf{I}}^-$ into $\mathcal{L}^-$. -/
@[simp] theorem IFormulaMinus.toFormulaMinus_zero :
    (IFormulaMinus.zero : IFormulaMinus α).toFormulaMinus = .zero := rfl
/-- Embedding tensor from $\mathcal{L}_{\mathbf{I}}^-$ into $\mathcal{L}^-$. -/
@[simp] theorem IFormulaMinus.toFormulaMinus_tensor (A B : IFormulaMinus α) :
    (A.tensor B).toFormulaMinus = A.toFormulaMinus.tensor B.toFormulaMinus := rfl
/-- Embedding with from $\mathcal{L}_{\mathbf{I}}^-$ into $\mathcal{L}^-$. -/
@[simp] theorem IFormulaMinus.toFormulaMinus_amp (A B : IFormulaMinus α) :
    (A.amp B).toFormulaMinus = A.toFormulaMinus.amp B.toFormulaMinus := rfl
/-- Embedding oplus from $\mathcal{L}_{\mathbf{I}}^-$ into $\mathcal{L}^-$. -/
@[simp] theorem IFormulaMinus.toFormulaMinus_oplus (A B : IFormulaMinus α) :
    (A.oplus B).toFormulaMinus = A.toFormulaMinus.oplus B.toFormulaMinus := rfl
/-- Embedding linear implication from $\mathcal{L}_{\mathbf{I}}^-$ into $\mathcal{L}^-$. -/
@[simp] theorem IFormulaMinus.toFormulaMinus_lolli (A B : IFormulaMinus α) :
    (A.lolli B).toFormulaMinus = A.toFormulaMinus.lolli B.toFormulaMinus := rfl
/-- Embedding bang from $\mathcal{L}_{\mathbf{I}}^-$ into $\mathcal{L}^-$. -/
@[simp] theorem IFormulaMinus.toFormulaMinus_bang (A : IFormulaMinus α) :
    A.bang.toFormulaMinus = A.toFormulaMinus.bang := rfl

end IFormulaSimp

/-- Compatibility of the two embeddings from $\mathcal{L}_{\mathbf{I}}^-$ into $\mathcal{L}$. -/
theorem IFormulaMinus.toIFormula_toFormula {α : Type u} (A : IFormulaMinus α) :
    A.toIFormula.toFormula = A.toFormulaMinus.toFormula := by
  induction A with
  | var _ | top | zero => rfl
  | tensor _ _ ih₁ ih₂ | amp _ _ ih₁ ih₂ | oplus _ _ ih₁ ih₂ | lolli _ _ ih₁ ih₂ =>
      simp only [toIFormula, IFormula.toFormula, toFormulaMinus, FormulaMinus.toFormula, ih₁, ih₂]
  | bang _ ih =>
      simp only [toIFormula, IFormula.toFormula, toFormulaMinus, FormulaMinus.toFormula, ih]

/-! ## Classical Sequent Calculi ($\mathbf{CLL}$, $\mathbf{CLLR}$, $\mathbf{CLLRR}$) -/

/-- Provability in the two-sided sequent calculus $\mathbf{CLL}$ of classical propositional
linear logic (Table 1 of `arXiv:2509.00644`). -/
inductive CLLProvable {α : Type u} :
    Multiset (Formula α) → Multiset (Formula α) → Prop where
  | id (A : Formula α) : CLLProvable {A} {A}
  | cut (A : Formula α) {Γ Δ Γ' Δ' : Multiset (Formula α)} :
      CLLProvable Γ (A ::ₘ Δ) → CLLProvable (A ::ₘ Γ') Δ' →
      CLLProvable (Γ + Γ') (Δ + Δ')
  | negR {A : Formula α} {Γ Δ : Multiset (Formula α)} :
      CLLProvable (A ::ₘ Γ) Δ → CLLProvable Γ ((.neg A) ::ₘ Δ)
  | negL {A : Formula α} {Γ Δ : Multiset (Formula α)} :
      CLLProvable Γ (A ::ₘ Δ) → CLLProvable ((.neg A) ::ₘ Γ) Δ
  | botR {Γ Δ : Multiset (Formula α)} :
      CLLProvable Γ Δ → CLLProvable Γ (.bot ::ₘ Δ)
  | botL : CLLProvable {.bot} 0
  | oneR : CLLProvable 0 {.one}
  | oneL {Γ Δ : Multiset (Formula α)} :
      CLLProvable Γ Δ → CLLProvable (.one ::ₘ Γ) Δ
  | topR (Γ Δ : Multiset (Formula α)) : CLLProvable Γ (.top ::ₘ Δ)
  | zeroL (Γ Δ : Multiset (Formula α)) : CLLProvable (.zero ::ₘ Γ) Δ
  | tensorR {A B : Formula α} {Γ Δ Γ' Δ' : Multiset (Formula α)} :
      CLLProvable Γ (A ::ₘ Δ) → CLLProvable Γ' (B ::ₘ Δ') →
      CLLProvable (Γ + Γ') ((.tensor A B) ::ₘ (Δ + Δ'))
  | tensorL {A B : Formula α} {Γ Δ : Multiset (Formula α)} :
      CLLProvable (A ::ₘ B ::ₘ Γ) Δ → CLLProvable ((.tensor A B) ::ₘ Γ) Δ
  | withR {A B : Formula α} {Γ Δ : Multiset (Formula α)} :
      CLLProvable Γ (A ::ₘ Δ) → CLLProvable Γ (B ::ₘ Δ) →
      CLLProvable Γ ((.amp A B) ::ₘ Δ)
  | withL0 {A : Formula α} (B : Formula α) {Γ Δ : Multiset (Formula α)} :
      CLLProvable (A ::ₘ Γ) Δ → CLLProvable ((.amp A B) ::ₘ Γ) Δ
  | withL1 (A : Formula α) {B : Formula α} {Γ Δ : Multiset (Formula α)} :
      CLLProvable (B ::ₘ Γ) Δ → CLLProvable ((.amp A B) ::ₘ Γ) Δ
  | parrR {A B : Formula α} {Γ Δ : Multiset (Formula α)} :
      CLLProvable Γ (A ::ₘ B ::ₘ Δ) → CLLProvable Γ ((.parr A B) ::ₘ Δ)
  | parrL {A B : Formula α} {Γ Δ Γ' Δ' : Multiset (Formula α)} :
      CLLProvable (A ::ₘ Γ) Δ → CLLProvable (B ::ₘ Γ') Δ' →
      CLLProvable ((.parr A B) ::ₘ (Γ + Γ')) (Δ + Δ')
  | oplusR0 {A : Formula α} (B : Formula α) {Γ Δ : Multiset (Formula α)} :
      CLLProvable Γ (A ::ₘ Δ) → CLLProvable Γ ((.oplus A B) ::ₘ Δ)
  | oplusR1 (A : Formula α) {B : Formula α} {Γ Δ : Multiset (Formula α)} :
      CLLProvable Γ (B ::ₘ Δ) → CLLProvable Γ ((.oplus A B) ::ₘ Δ)
  | oplusL {A B : Formula α} {Γ Δ : Multiset (Formula α)} :
      CLLProvable (A ::ₘ Γ) Δ → CLLProvable (B ::ₘ Γ) Δ →
      CLLProvable ((.oplus A B) ::ₘ Γ) Δ
  | lolliR {A B : Formula α} {Γ Δ : Multiset (Formula α)} :
      CLLProvable (A ::ₘ Γ) (B ::ₘ Δ) → CLLProvable Γ ((.lolli A B) ::ₘ Δ)
  | lolliL {A B : Formula α} {Γ Δ Γ' Δ' : Multiset (Formula α)} :
      CLLProvable Γ (A ::ₘ Δ) → CLLProvable (B ::ₘ Γ') Δ' →
      CLLProvable ((.lolli A B) ::ₘ (Γ + Γ')) (Δ + Δ')
  | bangW (A : Formula α) {Γ Δ : Multiset (Formula α)} :
      CLLProvable Γ Δ → CLLProvable ((.bang A) ::ₘ Γ) Δ
  | bangC {A : Formula α} {Γ Δ : Multiset (Formula α)} :
      CLLProvable ((.bang A) ::ₘ (.bang A) ::ₘ Γ) Δ → CLLProvable ((.bang A) ::ₘ Γ) Δ
  | bangR {A : Formula α} {Γ Δ : Multiset (Formula α)} :
      CLLProvable (Γ.map .bang) (A ::ₘ Δ.map .quest) →
      CLLProvable (Γ.map .bang) ((.bang A) ::ₘ Δ.map .quest)
  | bangL {A : Formula α} {Γ Δ : Multiset (Formula α)} :
      CLLProvable (A ::ₘ Γ) Δ → CLLProvable ((.bang A) ::ₘ Γ) Δ
  | questW (A : Formula α) {Γ Δ : Multiset (Formula α)} :
      CLLProvable Γ Δ → CLLProvable Γ ((.quest A) ::ₘ Δ)
  | questC {A : Formula α} {Γ Δ : Multiset (Formula α)} :
      CLLProvable Γ ((.quest A) ::ₘ (.quest A) ::ₘ Δ) → CLLProvable Γ ((.quest A) ::ₘ Δ)
  | questR {A : Formula α} {Γ Δ : Multiset (Formula α)} :
      CLLProvable Γ (A ::ₘ Δ) → CLLProvable Γ ((.quest A) ::ₘ Δ)
  | questL {A : Formula α} {Γ Δ : Multiset (Formula α)} :
      CLLProvable (A ::ₘ Γ.map .bang) (Δ.map .quest) →
      CLLProvable ((.quest A) ::ₘ Γ.map .bang) (Δ.map .quest)

/-- Provability in $\mathbf{CLLR}$, obtained by excluding the weakening rules
$[\oc \mathbf{W}]$ and $[\wn \mathbf{W}]$ from $\mathbf{CLL}$
(Section 3, Definition at `main.tex:377-379` of `arXiv:2509.00644`). -/
inductive CLLRProvable {α : Type u} :
    Multiset (Formula α) → Multiset (Formula α) → Prop where
  | id (A : Formula α) : CLLRProvable {A} {A}
  | cut (A : Formula α) {Γ Δ Γ' Δ' : Multiset (Formula α)} :
      CLLRProvable Γ (A ::ₘ Δ) → CLLRProvable (A ::ₘ Γ') Δ' →
      CLLRProvable (Γ + Γ') (Δ + Δ')
  | negR {A : Formula α} {Γ Δ : Multiset (Formula α)} :
      CLLRProvable (A ::ₘ Γ) Δ → CLLRProvable Γ ((.neg A) ::ₘ Δ)
  | negL {A : Formula α} {Γ Δ : Multiset (Formula α)} :
      CLLRProvable Γ (A ::ₘ Δ) → CLLRProvable ((.neg A) ::ₘ Γ) Δ
  | botR {Γ Δ : Multiset (Formula α)} :
      CLLRProvable Γ Δ → CLLRProvable Γ (.bot ::ₘ Δ)
  | botL : CLLRProvable {.bot} 0
  | oneR : CLLRProvable 0 {.one}
  | oneL {Γ Δ : Multiset (Formula α)} :
      CLLRProvable Γ Δ → CLLRProvable (.one ::ₘ Γ) Δ
  | topR (Γ Δ : Multiset (Formula α)) : CLLRProvable Γ (.top ::ₘ Δ)
  | zeroL (Γ Δ : Multiset (Formula α)) : CLLRProvable (.zero ::ₘ Γ) Δ
  | tensorR {A B : Formula α} {Γ Δ Γ' Δ' : Multiset (Formula α)} :
      CLLRProvable Γ (A ::ₘ Δ) → CLLRProvable Γ' (B ::ₘ Δ') →
      CLLRProvable (Γ + Γ') ((.tensor A B) ::ₘ (Δ + Δ'))
  | tensorL {A B : Formula α} {Γ Δ : Multiset (Formula α)} :
      CLLRProvable (A ::ₘ B ::ₘ Γ) Δ → CLLRProvable ((.tensor A B) ::ₘ Γ) Δ
  | withR {A B : Formula α} {Γ Δ : Multiset (Formula α)} :
      CLLRProvable Γ (A ::ₘ Δ) → CLLRProvable Γ (B ::ₘ Δ) →
      CLLRProvable Γ ((.amp A B) ::ₘ Δ)
  | withL0 {A : Formula α} (B : Formula α) {Γ Δ : Multiset (Formula α)} :
      CLLRProvable (A ::ₘ Γ) Δ → CLLRProvable ((.amp A B) ::ₘ Γ) Δ
  | withL1 (A : Formula α) {B : Formula α} {Γ Δ : Multiset (Formula α)} :
      CLLRProvable (B ::ₘ Γ) Δ → CLLRProvable ((.amp A B) ::ₘ Γ) Δ
  | parrR {A B : Formula α} {Γ Δ : Multiset (Formula α)} :
      CLLRProvable Γ (A ::ₘ B ::ₘ Δ) → CLLRProvable Γ ((.parr A B) ::ₘ Δ)
  | parrL {A B : Formula α} {Γ Δ Γ' Δ' : Multiset (Formula α)} :
      CLLRProvable (A ::ₘ Γ) Δ → CLLRProvable (B ::ₘ Γ') Δ' →
      CLLRProvable ((.parr A B) ::ₘ (Γ + Γ')) (Δ + Δ')
  | oplusR0 {A : Formula α} (B : Formula α) {Γ Δ : Multiset (Formula α)} :
      CLLRProvable Γ (A ::ₘ Δ) → CLLRProvable Γ ((.oplus A B) ::ₘ Δ)
  | oplusR1 (A : Formula α) {B : Formula α} {Γ Δ : Multiset (Formula α)} :
      CLLRProvable Γ (B ::ₘ Δ) → CLLRProvable Γ ((.oplus A B) ::ₘ Δ)
  | oplusL {A B : Formula α} {Γ Δ : Multiset (Formula α)} :
      CLLRProvable (A ::ₘ Γ) Δ → CLLRProvable (B ::ₘ Γ) Δ →
      CLLRProvable ((.oplus A B) ::ₘ Γ) Δ
  | lolliR {A B : Formula α} {Γ Δ : Multiset (Formula α)} :
      CLLRProvable (A ::ₘ Γ) (B ::ₘ Δ) → CLLRProvable Γ ((.lolli A B) ::ₘ Δ)
  | lolliL {A B : Formula α} {Γ Δ Γ' Δ' : Multiset (Formula α)} :
      CLLRProvable Γ (A ::ₘ Δ) → CLLRProvable (B ::ₘ Γ') Δ' →
      CLLRProvable ((.lolli A B) ::ₘ (Γ + Γ')) (Δ + Δ')
  | bangC {A : Formula α} {Γ Δ : Multiset (Formula α)} :
      CLLRProvable ((.bang A) ::ₘ (.bang A) ::ₘ Γ) Δ → CLLRProvable ((.bang A) ::ₘ Γ) Δ
  | bangR {A : Formula α} {Γ Δ : Multiset (Formula α)} :
      CLLRProvable (Γ.map .bang) (A ::ₘ Δ.map .quest) →
      CLLRProvable (Γ.map .bang) ((.bang A) ::ₘ Δ.map .quest)
  | bangL {A : Formula α} {Γ Δ : Multiset (Formula α)} :
      CLLRProvable (A ::ₘ Γ) Δ → CLLRProvable ((.bang A) ::ₘ Γ) Δ
  | questC {A : Formula α} {Γ Δ : Multiset (Formula α)} :
      CLLRProvable Γ ((.quest A) ::ₘ (.quest A) ::ₘ Δ) → CLLRProvable Γ ((.quest A) ::ₘ Δ)
  | questR {A : Formula α} {Γ Δ : Multiset (Formula α)} :
      CLLRProvable Γ (A ::ₘ Δ) → CLLRProvable Γ ((.quest A) ::ₘ Δ)
  | questL {A : Formula α} {Γ Δ : Multiset (Formula α)} :
      CLLRProvable (A ::ₘ Γ.map .bang) (Δ.map .quest) →
      CLLRProvable ((.quest A) ::ₘ Γ.map .bang) (Δ.map .quest)

/-- Provability in $\mathbf{CLLRR}$, obtained from $\mathbf{CLLR}$ by omitting $\mathbf{1}$,
$\bot$, and their inference rules (Section 4, Definition at `main.tex:535-538` of
`arXiv:2509.00644`). -/
inductive CLLRRProvable {α : Type u} :
    Multiset (FormulaMinus α) → Multiset (FormulaMinus α) → Prop where
  | id (A : FormulaMinus α) : CLLRRProvable {A} {A}
  | cut (A : FormulaMinus α) {Γ Δ Γ' Δ' : Multiset (FormulaMinus α)} :
      CLLRRProvable Γ (A ::ₘ Δ) → CLLRRProvable (A ::ₘ Γ') Δ' →
      CLLRRProvable (Γ + Γ') (Δ + Δ')
  | negR {A : FormulaMinus α} {Γ Δ : Multiset (FormulaMinus α)} :
      CLLRRProvable (A ::ₘ Γ) Δ → CLLRRProvable Γ ((.neg A) ::ₘ Δ)
  | negL {A : FormulaMinus α} {Γ Δ : Multiset (FormulaMinus α)} :
      CLLRRProvable Γ (A ::ₘ Δ) → CLLRRProvable ((.neg A) ::ₘ Γ) Δ
  | topR (Γ Δ : Multiset (FormulaMinus α)) : CLLRRProvable Γ (.top ::ₘ Δ)
  | zeroL (Γ Δ : Multiset (FormulaMinus α)) : CLLRRProvable (.zero ::ₘ Γ) Δ
  | tensorR {A B : FormulaMinus α} {Γ Δ Γ' Δ' : Multiset (FormulaMinus α)} :
      CLLRRProvable Γ (A ::ₘ Δ) → CLLRRProvable Γ' (B ::ₘ Δ') →
      CLLRRProvable (Γ + Γ') ((.tensor A B) ::ₘ (Δ + Δ'))
  | tensorL {A B : FormulaMinus α} {Γ Δ : Multiset (FormulaMinus α)} :
      CLLRRProvable (A ::ₘ B ::ₘ Γ) Δ → CLLRRProvable ((.tensor A B) ::ₘ Γ) Δ
  | withR {A B : FormulaMinus α} {Γ Δ : Multiset (FormulaMinus α)} :
      CLLRRProvable Γ (A ::ₘ Δ) → CLLRRProvable Γ (B ::ₘ Δ) →
      CLLRRProvable Γ ((.amp A B) ::ₘ Δ)
  | withL0 {A : FormulaMinus α} (B : FormulaMinus α) {Γ Δ : Multiset (FormulaMinus α)} :
      CLLRRProvable (A ::ₘ Γ) Δ → CLLRRProvable ((.amp A B) ::ₘ Γ) Δ
  | withL1 (A : FormulaMinus α) {B : FormulaMinus α} {Γ Δ : Multiset (FormulaMinus α)} :
      CLLRRProvable (B ::ₘ Γ) Δ → CLLRRProvable ((.amp A B) ::ₘ Γ) Δ
  | parrR {A B : FormulaMinus α} {Γ Δ : Multiset (FormulaMinus α)} :
      CLLRRProvable Γ (A ::ₘ B ::ₘ Δ) → CLLRRProvable Γ ((.parr A B) ::ₘ Δ)
  | parrL {A B : FormulaMinus α} {Γ Δ Γ' Δ' : Multiset (FormulaMinus α)} :
      CLLRRProvable (A ::ₘ Γ) Δ → CLLRRProvable (B ::ₘ Γ') Δ' →
      CLLRRProvable ((.parr A B) ::ₘ (Γ + Γ')) (Δ + Δ')
  | oplusR0 {A : FormulaMinus α} (B : FormulaMinus α) {Γ Δ : Multiset (FormulaMinus α)} :
      CLLRRProvable Γ (A ::ₘ Δ) → CLLRRProvable Γ ((.oplus A B) ::ₘ Δ)
  | oplusR1 (A : FormulaMinus α) {B : FormulaMinus α} {Γ Δ : Multiset (FormulaMinus α)} :
      CLLRRProvable Γ (B ::ₘ Δ) → CLLRRProvable Γ ((.oplus A B) ::ₘ Δ)
  | oplusL {A B : FormulaMinus α} {Γ Δ : Multiset (FormulaMinus α)} :
      CLLRRProvable (A ::ₘ Γ) Δ → CLLRRProvable (B ::ₘ Γ) Δ →
      CLLRRProvable ((.oplus A B) ::ₘ Γ) Δ
  | lolliR {A B : FormulaMinus α} {Γ Δ : Multiset (FormulaMinus α)} :
      CLLRRProvable (A ::ₘ Γ) (B ::ₘ Δ) → CLLRRProvable Γ ((.lolli A B) ::ₘ Δ)
  | lolliL {A B : FormulaMinus α} {Γ Δ Γ' Δ' : Multiset (FormulaMinus α)} :
      CLLRRProvable Γ (A ::ₘ Δ) → CLLRRProvable (B ::ₘ Γ') Δ' →
      CLLRRProvable ((.lolli A B) ::ₘ (Γ + Γ')) (Δ + Δ')
  | bangC {A : FormulaMinus α} {Γ Δ : Multiset (FormulaMinus α)} :
      CLLRRProvable ((.bang A) ::ₘ (.bang A) ::ₘ Γ) Δ → CLLRRProvable ((.bang A) ::ₘ Γ) Δ
  | bangR {A : FormulaMinus α} {Γ Δ : Multiset (FormulaMinus α)} :
      CLLRRProvable (Γ.map .bang) (A ::ₘ Δ.map .quest) →
      CLLRRProvable (Γ.map .bang) ((.bang A) ::ₘ Δ.map .quest)
  | bangL {A : FormulaMinus α} {Γ Δ : Multiset (FormulaMinus α)} :
      CLLRRProvable (A ::ₘ Γ) Δ → CLLRRProvable ((.bang A) ::ₘ Γ) Δ
  | questC {A : FormulaMinus α} {Γ Δ : Multiset (FormulaMinus α)} :
      CLLRRProvable Γ ((.quest A) ::ₘ (.quest A) ::ₘ Δ) → CLLRRProvable Γ ((.quest A) ::ₘ Δ)
  | questR {A : FormulaMinus α} {Γ Δ : Multiset (FormulaMinus α)} :
      CLLRRProvable Γ (A ::ₘ Δ) → CLLRRProvable Γ ((.quest A) ::ₘ Δ)
  | questL {A : FormulaMinus α} {Γ Δ : Multiset (FormulaMinus α)} :
      CLLRRProvable (A ::ₘ Γ.map .bang) (Δ.map .quest) →
      CLLRRProvable ((.quest A) ::ₘ Γ.map .bang) (Δ.map .quest)

/-! ## Intuitionistic Sequent Calculi ($\mathbf{ILL}$, $\mathbf{ILLR}$, $\mathbf{ILLRR}$) -/

/-- Provability in the sequent calculus $\mathbf{ILL}$ of intuitionistic propositional linear
logic (Table 2 of `arXiv:2509.00644`). -/
inductive ILLProvable {α : Type u} : Multiset (IFormula α) → IFormula α → Prop where
  | id (A : IFormula α) : ILLProvable {A} A
  | cut (A : IFormula α) {Γ Δ : Multiset (IFormula α)} {B : IFormula α} :
      ILLProvable Γ A → ILLProvable (A ::ₘ Δ) B → ILLProvable (Γ + Δ) B
  | oneR : ILLProvable 0 .one
  | oneL {Γ : Multiset (IFormula α)} {C : IFormula α} :
      ILLProvable Γ C → ILLProvable (.one ::ₘ Γ) C
  | topR (Γ : Multiset (IFormula α)) : ILLProvable Γ .top
  | zeroL (Γ : Multiset (IFormula α)) (C : IFormula α) : ILLProvable (.zero ::ₘ Γ) C
  | tensorR {A B : IFormula α} {Γ Δ : Multiset (IFormula α)} :
      ILLProvable Γ A → ILLProvable Δ B → ILLProvable (Γ + Δ) (.tensor A B)
  | tensorL {A B C : IFormula α} {Γ : Multiset (IFormula α)} :
      ILLProvable (A ::ₘ B ::ₘ Γ) C → ILLProvable ((.tensor A B) ::ₘ Γ) C
  | withR {A B : IFormula α} {Γ : Multiset (IFormula α)} :
      ILLProvable Γ A → ILLProvable Γ B → ILLProvable Γ (.amp A B)
  | withL0 {A : IFormula α} (B : IFormula α) {C : IFormula α} {Γ : Multiset (IFormula α)} :
      ILLProvable (A ::ₘ Γ) C → ILLProvable ((.amp A B) ::ₘ Γ) C
  | withL1 (A : IFormula α) {B C : IFormula α} {Γ : Multiset (IFormula α)} :
      ILLProvable (B ::ₘ Γ) C → ILLProvable ((.amp A B) ::ₘ Γ) C
  | oplusR0 {A : IFormula α} (B : IFormula α) {Γ : Multiset (IFormula α)} :
      ILLProvable Γ A → ILLProvable Γ (.oplus A B)
  | oplusR1 (A : IFormula α) {B : IFormula α} {Γ : Multiset (IFormula α)} :
      ILLProvable Γ B → ILLProvable Γ (.oplus A B)
  | oplusL {A B C : IFormula α} {Γ : Multiset (IFormula α)} :
      ILLProvable (A ::ₘ Γ) C → ILLProvable (B ::ₘ Γ) C → ILLProvable ((.oplus A B) ::ₘ Γ) C
  | lolliR {A B : IFormula α} {Γ : Multiset (IFormula α)} :
      ILLProvable (A ::ₘ Γ) B → ILLProvable Γ (.lolli A B)
  | lolliL {A B C : IFormula α} {Γ Δ : Multiset (IFormula α)} :
      ILLProvable Γ A → ILLProvable (B ::ₘ Δ) C → ILLProvable ((.lolli A B) ::ₘ (Γ + Δ)) C
  | bangW (A : IFormula α) {Γ : Multiset (IFormula α)} {C : IFormula α} :
      ILLProvable Γ C → ILLProvable ((.bang A) ::ₘ Γ) C
  | bangC {A C : IFormula α} {Γ : Multiset (IFormula α)} :
      ILLProvable ((.bang A) ::ₘ (.bang A) ::ₘ Γ) C → ILLProvable ((.bang A) ::ₘ Γ) C
  | bangR {A : IFormula α} {Γ : Multiset (IFormula α)} :
      ILLProvable (Γ.map .bang) A → ILLProvable (Γ.map .bang) (.bang A)
  | bangL {A C : IFormula α} {Γ : Multiset (IFormula α)} :
      ILLProvable (A ::ₘ Γ) C → ILLProvable ((.bang A) ::ₘ Γ) C

/-- Provability in $\mathbf{ILLR}$, obtained by excluding the weakening rule $[\mathbf{W}]$
from $\mathbf{ILL}$ (Section 5 of `arXiv:2509.00644`). -/
inductive ILLRProvable {α : Type u} : Multiset (IFormula α) → IFormula α → Prop where
  | id (A : IFormula α) : ILLRProvable {A} A
  | cut (A : IFormula α) {Γ Δ : Multiset (IFormula α)} {B : IFormula α} :
      ILLRProvable Γ A → ILLRProvable (A ::ₘ Δ) B → ILLRProvable (Γ + Δ) B
  | oneR : ILLRProvable 0 .one
  | oneL {Γ : Multiset (IFormula α)} {C : IFormula α} :
      ILLRProvable Γ C → ILLRProvable (.one ::ₘ Γ) C
  | topR (Γ : Multiset (IFormula α)) : ILLRProvable Γ .top
  | zeroL (Γ : Multiset (IFormula α)) (C : IFormula α) : ILLRProvable (.zero ::ₘ Γ) C
  | tensorR {A B : IFormula α} {Γ Δ : Multiset (IFormula α)} :
      ILLRProvable Γ A → ILLRProvable Δ B → ILLRProvable (Γ + Δ) (.tensor A B)
  | tensorL {A B C : IFormula α} {Γ : Multiset (IFormula α)} :
      ILLRProvable (A ::ₘ B ::ₘ Γ) C → ILLRProvable ((.tensor A B) ::ₘ Γ) C
  | withR {A B : IFormula α} {Γ : Multiset (IFormula α)} :
      ILLRProvable Γ A → ILLRProvable Γ B → ILLRProvable Γ (.amp A B)
  | withL0 {A : IFormula α} (B : IFormula α) {C : IFormula α} {Γ : Multiset (IFormula α)} :
      ILLRProvable (A ::ₘ Γ) C → ILLRProvable ((.amp A B) ::ₘ Γ) C
  | withL1 (A : IFormula α) {B C : IFormula α} {Γ : Multiset (IFormula α)} :
      ILLRProvable (B ::ₘ Γ) C → ILLRProvable ((.amp A B) ::ₘ Γ) C
  | oplusR0 {A : IFormula α} (B : IFormula α) {Γ : Multiset (IFormula α)} :
      ILLRProvable Γ A → ILLRProvable Γ (.oplus A B)
  | oplusR1 (A : IFormula α) {B : IFormula α} {Γ : Multiset (IFormula α)} :
      ILLRProvable Γ B → ILLRProvable Γ (.oplus A B)
  | oplusL {A B C : IFormula α} {Γ : Multiset (IFormula α)} :
      ILLRProvable (A ::ₘ Γ) C → ILLRProvable (B ::ₘ Γ) C → ILLRProvable ((.oplus A B) ::ₘ Γ) C
  | lolliR {A B : IFormula α} {Γ : Multiset (IFormula α)} :
      ILLRProvable (A ::ₘ Γ) B → ILLRProvable Γ (.lolli A B)
  | lolliL {A B C : IFormula α} {Γ Δ : Multiset (IFormula α)} :
      ILLRProvable Γ A → ILLRProvable (B ::ₘ Δ) C → ILLRProvable ((.lolli A B) ::ₘ (Γ + Δ)) C
  | bangC {A C : IFormula α} {Γ : Multiset (IFormula α)} :
      ILLRProvable ((.bang A) ::ₘ (.bang A) ::ₘ Γ) C → ILLRProvable ((.bang A) ::ₘ Γ) C
  | bangR {A : IFormula α} {Γ : Multiset (IFormula α)} :
      ILLRProvable (Γ.map .bang) A → ILLRProvable (Γ.map .bang) (.bang A)
  | bangL {A C : IFormula α} {Γ : Multiset (IFormula α)} :
      ILLRProvable (A ::ₘ Γ) C → ILLRProvable ((.bang A) ::ₘ Γ) C

/-- Provability in $\mathbf{ILLRR}$, obtained from $\mathbf{ILLR}$ by omitting $\mathbf{1}$
and its inference rules (Section 5 of `arXiv:2509.00644`). -/
inductive ILLRRProvable {α : Type u} :
    Multiset (IFormulaMinus α) → IFormulaMinus α → Prop where
  | id (A : IFormulaMinus α) : ILLRRProvable {A} A
  | cut (A : IFormulaMinus α) {Γ Δ : Multiset (IFormulaMinus α)} {B : IFormulaMinus α} :
      ILLRRProvable Γ A → ILLRRProvable (A ::ₘ Δ) B → ILLRRProvable (Γ + Δ) B
  | topR (Γ : Multiset (IFormulaMinus α)) : ILLRRProvable Γ .top
  | zeroL (Γ : Multiset (IFormulaMinus α)) (C : IFormulaMinus α) :
      ILLRRProvable (.zero ::ₘ Γ) C
  | tensorR {A B : IFormulaMinus α} {Γ Δ : Multiset (IFormulaMinus α)} :
      ILLRRProvable Γ A → ILLRRProvable Δ B → ILLRRProvable (Γ + Δ) (.tensor A B)
  | tensorL {A B C : IFormulaMinus α} {Γ : Multiset (IFormulaMinus α)} :
      ILLRRProvable (A ::ₘ B ::ₘ Γ) C → ILLRRProvable ((.tensor A B) ::ₘ Γ) C
  | withR {A B : IFormulaMinus α} {Γ : Multiset (IFormulaMinus α)} :
      ILLRRProvable Γ A → ILLRRProvable Γ B → ILLRRProvable Γ (.amp A B)
  | withL0 {A : IFormulaMinus α} (B : IFormulaMinus α) {C : IFormulaMinus α}
      {Γ : Multiset (IFormulaMinus α)} :
      ILLRRProvable (A ::ₘ Γ) C → ILLRRProvable ((.amp A B) ::ₘ Γ) C
  | withL1 (A : IFormulaMinus α) {B C : IFormulaMinus α}
      {Γ : Multiset (IFormulaMinus α)} :
      ILLRRProvable (B ::ₘ Γ) C → ILLRRProvable ((.amp A B) ::ₘ Γ) C
  | oplusR0 {A : IFormulaMinus α} (B : IFormulaMinus α) {Γ : Multiset (IFormulaMinus α)} :
      ILLRRProvable Γ A → ILLRRProvable Γ (.oplus A B)
  | oplusR1 (A : IFormulaMinus α) {B : IFormulaMinus α} {Γ : Multiset (IFormulaMinus α)} :
      ILLRRProvable Γ B → ILLRRProvable Γ (.oplus A B)
  | oplusL {A B C : IFormulaMinus α} {Γ : Multiset (IFormulaMinus α)} :
      ILLRRProvable (A ::ₘ Γ) C → ILLRRProvable (B ::ₘ Γ) C →
      ILLRRProvable ((.oplus A B) ::ₘ Γ) C
  | lolliR {A B : IFormulaMinus α} {Γ : Multiset (IFormulaMinus α)} :
      ILLRRProvable (A ::ₘ Γ) B → ILLRRProvable Γ (.lolli A B)
  | lolliL {A B C : IFormulaMinus α} {Γ Δ : Multiset (IFormulaMinus α)} :
      ILLRRProvable Γ A → ILLRRProvable (B ::ₘ Δ) C →
      ILLRRProvable ((.lolli A B) ::ₘ (Γ + Δ)) C
  | bangC {A C : IFormulaMinus α} {Γ : Multiset (IFormulaMinus α)} :
      ILLRRProvable ((.bang A) ::ₘ (.bang A) ::ₘ Γ) C → ILLRRProvable ((.bang A) ::ₘ Γ) C
  | bangR {A : IFormulaMinus α} {Γ : Multiset (IFormulaMinus α)} :
      ILLRRProvable (Γ.map .bang) A → ILLRRProvable (Γ.map .bang) (.bang A)
  | bangL {A C : IFormulaMinus α} {Γ : Multiset (IFormulaMinus α)} :
      ILLRRProvable (A ::ₘ Γ) C → ILLRRProvable ((.bang A) ::ₘ Γ) C

/-! ## Inclusion Theorems Between the Six Calculi -/

/-- Every sequent provable in $\mathbf{CLLR}$ is provable in $\mathbf{CLL}$. -/
theorem CLLRProvable.toCLL {α : Type u} {Γ Δ : Multiset (Formula α)}
    (h : CLLRProvable Γ Δ) : CLLProvable Γ Δ := by
  induction h with
  | id A => exact .id A
  | cut A _ _ ih₁ ih₂ => exact .cut A ih₁ ih₂
  | negR _ ih => exact .negR ih
  | negL _ ih => exact .negL ih
  | botR _ ih => exact .botR ih
  | botL => exact .botL
  | oneR => exact .oneR
  | oneL _ ih => exact .oneL ih
  | topR Γ Δ => exact .topR Γ Δ
  | zeroL Γ Δ => exact .zeroL Γ Δ
  | tensorR _ _ ih₁ ih₂ => exact .tensorR ih₁ ih₂
  | tensorL _ ih => exact .tensorL ih
  | withR _ _ ih₁ ih₂ => exact .withR ih₁ ih₂
  | withL0 B _ ih => exact .withL0 B ih
  | withL1 A _ ih => exact .withL1 A ih
  | parrR _ ih => exact .parrR ih
  | parrL _ _ ih₁ ih₂ => exact .parrL ih₁ ih₂
  | oplusR0 B _ ih => exact .oplusR0 B ih
  | oplusR1 A _ ih => exact .oplusR1 A ih
  | oplusL _ _ ih₁ ih₂ => exact .oplusL ih₁ ih₂
  | lolliR _ ih => exact .lolliR ih
  | lolliL _ _ ih₁ ih₂ => exact .lolliL ih₁ ih₂
  | bangC _ ih => exact .bangC ih
  | bangR _ ih => exact .bangR ih
  | bangL _ ih => exact .bangL ih
  | questC _ ih => exact .questC ih
  | questR _ ih => exact .questR ih
  | questL _ ih => exact .questL ih

/-- Every sequent provable in $\mathbf{CLLRR}$ is provable in $\mathbf{CLLR}$ under the canonical
embedding $\mathcal{L}^- \hookrightarrow \mathcal{L}$. -/
theorem CLLRRProvable.toCLLR {α : Type u} {Γ Δ : Multiset (FormulaMinus α)}
    (h : CLLRRProvable Γ Δ) :
    CLLRProvable (Γ.map FormulaMinus.toFormula) (Δ.map FormulaMinus.toFormula) := by
  induction h with
  | id A => simpa using CLLRProvable.id A.toFormula
  | cut A _ _ ih₁ ih₂ =>
      simp only [Multiset.map_cons, Multiset.map_add] at ih₁ ih₂ ⊢
      exact CLLRProvable.cut A.toFormula ih₁ ih₂
  | negR _ ih =>
      simp only [Multiset.map_cons, FormulaMinus.toFormula] at ih ⊢
      exact CLLRProvable.negR ih
  | negL _ ih =>
      simp only [Multiset.map_cons, FormulaMinus.toFormula] at ih ⊢
      exact CLLRProvable.negL ih
  | topR Γ Δ =>
      simp only [Multiset.map_cons, FormulaMinus.toFormula]
      exact CLLRProvable.topR _ _
  | zeroL Γ Δ =>
      simp only [Multiset.map_cons, FormulaMinus.toFormula]
      exact CLLRProvable.zeroL _ _
  | tensorR _ _ ih₁ ih₂ =>
      simp only [Multiset.map_cons, Multiset.map_add, FormulaMinus.toFormula] at ih₁ ih₂ ⊢
      exact CLLRProvable.tensorR ih₁ ih₂
  | tensorL _ ih =>
      simp only [Multiset.map_cons, FormulaMinus.toFormula] at ih ⊢
      exact CLLRProvable.tensorL ih
  | withR _ _ ih₁ ih₂ =>
      simp only [Multiset.map_cons, FormulaMinus.toFormula] at ih₁ ih₂ ⊢
      exact CLLRProvable.withR ih₁ ih₂
  | withL0 B _ ih =>
      simp only [Multiset.map_cons, FormulaMinus.toFormula] at ih ⊢
      exact CLLRProvable.withL0 B.toFormula ih
  | withL1 A _ ih =>
      simp only [Multiset.map_cons, FormulaMinus.toFormula] at ih ⊢
      exact CLLRProvable.withL1 A.toFormula ih
  | parrR _ ih =>
      simp only [Multiset.map_cons, FormulaMinus.toFormula] at ih ⊢
      exact CLLRProvable.parrR ih
  | parrL _ _ ih₁ ih₂ =>
      simp only [Multiset.map_cons, Multiset.map_add, FormulaMinus.toFormula] at ih₁ ih₂ ⊢
      exact CLLRProvable.parrL ih₁ ih₂
  | oplusR0 B _ ih =>
      simp only [Multiset.map_cons, FormulaMinus.toFormula] at ih ⊢
      exact CLLRProvable.oplusR0 B.toFormula ih
  | oplusR1 A _ ih =>
      simp only [Multiset.map_cons, FormulaMinus.toFormula] at ih ⊢
      exact CLLRProvable.oplusR1 A.toFormula ih
  | oplusL _ _ ih₁ ih₂ =>
      simp only [Multiset.map_cons, FormulaMinus.toFormula] at ih₁ ih₂ ⊢
      exact CLLRProvable.oplusL ih₁ ih₂
  | lolliR _ ih =>
      simp only [Multiset.map_cons, FormulaMinus.toFormula] at ih ⊢
      exact CLLRProvable.lolliR ih
  | lolliL _ _ ih₁ ih₂ =>
      simp only [Multiset.map_cons, Multiset.map_add, FormulaMinus.toFormula] at ih₁ ih₂ ⊢
      exact CLLRProvable.lolliL ih₁ ih₂
  | bangC _ ih =>
      simp only [Multiset.map_cons, FormulaMinus.toFormula] at ih ⊢
      exact CLLRProvable.bangC ih
  | bangR _ ih =>
      have h1 : ∀ s : Multiset (FormulaMinus α),
          (s.map FormulaMinus.bang).map FormulaMinus.toFormula =
          (s.map FormulaMinus.toFormula).map Formula.bang := fun s => by
        simp [Multiset.map_map, Function.comp_def, FormulaMinus.toFormula]
      have h2 : ∀ s : Multiset (FormulaMinus α),
          (s.map FormulaMinus.quest).map FormulaMinus.toFormula =
          (s.map FormulaMinus.toFormula).map Formula.quest := fun s => by
        simp [Multiset.map_map, Function.comp_def, FormulaMinus.toFormula]
      simp only [Multiset.map_cons, h1, h2, FormulaMinus.toFormula] at ih ⊢
      exact CLLRProvable.bangR ih
  | bangL _ ih =>
      simp only [Multiset.map_cons, FormulaMinus.toFormula] at ih ⊢
      exact CLLRProvable.bangL ih
  | questC _ ih =>
      simp only [Multiset.map_cons, FormulaMinus.toFormula] at ih ⊢
      exact CLLRProvable.questC ih
  | questR _ ih =>
      simp only [Multiset.map_cons, FormulaMinus.toFormula] at ih ⊢
      exact CLLRProvable.questR ih
  | questL _ ih =>
      have h1 : ∀ s : Multiset (FormulaMinus α),
          (s.map FormulaMinus.bang).map FormulaMinus.toFormula =
          (s.map FormulaMinus.toFormula).map Formula.bang := fun s => by
        simp [Multiset.map_map, Function.comp_def, FormulaMinus.toFormula]
      have h2 : ∀ s : Multiset (FormulaMinus α),
          (s.map FormulaMinus.quest).map FormulaMinus.toFormula =
          (s.map FormulaMinus.toFormula).map Formula.quest := fun s => by
        simp [Multiset.map_map, Function.comp_def, FormulaMinus.toFormula]
      simp only [Multiset.map_cons, h1, h2, FormulaMinus.toFormula] at ih ⊢
      exact CLLRProvable.questL ih

/-- Every sequent provable in $\mathbf{CLLRR}$ is provable in $\mathbf{CLL}$. -/
theorem CLLRRProvable.toCLL {α : Type u} {Γ Δ : Multiset (FormulaMinus α)}
    (h : CLLRRProvable Γ Δ) :
    CLLProvable (Γ.map FormulaMinus.toFormula) (Δ.map FormulaMinus.toFormula) :=
  h.toCLLR.toCLL

/-- Every sequent provable in $\mathbf{ILLR}$ is provable in $\mathbf{ILL}$. -/
theorem ILLRProvable.toILL {α : Type u} {Γ : Multiset (IFormula α)} {C : IFormula α}
    (h : ILLRProvable Γ C) : ILLProvable Γ C := by
  induction h with
  | id A => exact .id A
  | cut A _ _ ih₁ ih₂ => exact .cut A ih₁ ih₂
  | oneR => exact .oneR
  | oneL _ ih => exact .oneL ih
  | topR Γ => exact .topR Γ
  | zeroL Γ C => exact .zeroL Γ C
  | tensorR _ _ ih₁ ih₂ => exact .tensorR ih₁ ih₂
  | tensorL _ ih => exact .tensorL ih
  | withR _ _ ih₁ ih₂ => exact .withR ih₁ ih₂
  | withL0 B _ ih => exact .withL0 B ih
  | withL1 A _ ih => exact .withL1 A ih
  | oplusR0 B _ ih => exact .oplusR0 B ih
  | oplusR1 A _ ih => exact .oplusR1 A ih
  | oplusL _ _ ih₁ ih₂ => exact .oplusL ih₁ ih₂
  | lolliR _ ih => exact .lolliR ih
  | lolliL _ _ ih₁ ih₂ => exact .lolliL ih₁ ih₂
  | bangC _ ih => exact .bangC ih
  | bangR _ ih => exact .bangR ih
  | bangL _ ih => exact .bangL ih

/-- Every sequent provable in $\mathbf{ILLRR}$ is provable in $\mathbf{ILLR}$. -/
theorem ILLRRProvable.toILLR {α : Type u} {Γ : Multiset (IFormulaMinus α)} {C : IFormulaMinus α}
    (h : ILLRRProvable Γ C) :
    ILLRProvable (Γ.map IFormulaMinus.toIFormula) C.toIFormula := by
  induction h with
  | id A => simpa using ILLRProvable.id A.toIFormula
  | cut A _ _ ih₁ ih₂ =>
      simp only [Multiset.map_cons, Multiset.map_add] at ih₁ ih₂ ⊢
      exact ILLRProvable.cut A.toIFormula ih₁ ih₂
  | topR Γ => exact ILLRProvable.topR _
  | zeroL Γ C =>
      simp only [Multiset.map_cons, IFormulaMinus.toIFormula]
      exact ILLRProvable.zeroL _ C.toIFormula
  | tensorR _ _ ih₁ ih₂ =>
      simp only [Multiset.map_add, IFormulaMinus.toIFormula] at ih₁ ih₂ ⊢
      exact ILLRProvable.tensorR ih₁ ih₂
  | tensorL _ ih =>
      simp only [Multiset.map_cons, IFormulaMinus.toIFormula] at ih ⊢
      exact ILLRProvable.tensorL ih
  | withR _ _ ih₁ ih₂ =>
      simp only [IFormulaMinus.toIFormula] at ih₁ ih₂ ⊢
      exact ILLRProvable.withR ih₁ ih₂
  | withL0 B _ ih =>
      simp only [Multiset.map_cons, IFormulaMinus.toIFormula] at ih ⊢
      exact ILLRProvable.withL0 B.toIFormula ih
  | withL1 A _ ih =>
      simp only [Multiset.map_cons, IFormulaMinus.toIFormula] at ih ⊢
      exact ILLRProvable.withL1 A.toIFormula ih
  | oplusR0 B _ ih =>
      simp only [IFormulaMinus.toIFormula] at ih ⊢
      exact ILLRProvable.oplusR0 B.toIFormula ih
  | oplusR1 A _ ih =>
      simp only [IFormulaMinus.toIFormula] at ih ⊢
      exact ILLRProvable.oplusR1 A.toIFormula ih
  | oplusL _ _ ih₁ ih₂ =>
      simp only [Multiset.map_cons, IFormulaMinus.toIFormula] at ih₁ ih₂ ⊢
      exact ILLRProvable.oplusL ih₁ ih₂
  | lolliR _ ih =>
      simp only [Multiset.map_cons, IFormulaMinus.toIFormula] at ih ⊢
      exact ILLRProvable.lolliR ih
  | lolliL _ _ ih₁ ih₂ =>
      simp only [Multiset.map_cons, Multiset.map_add, IFormulaMinus.toIFormula] at ih₁ ih₂ ⊢
      exact ILLRProvable.lolliL ih₁ ih₂
  | bangC _ ih =>
      simp only [Multiset.map_cons, IFormulaMinus.toIFormula] at ih ⊢
      exact ILLRProvable.bangC ih
  | bangR _ ih =>
      have h1 : ∀ s : Multiset (IFormulaMinus α),
          (s.map IFormulaMinus.bang).map IFormulaMinus.toIFormula =
          (s.map IFormulaMinus.toIFormula).map IFormula.bang := fun s => by
        simp [Multiset.map_map, Function.comp_def, IFormulaMinus.toIFormula]
      simp only [h1, IFormulaMinus.toIFormula] at ih ⊢
      exact ILLRProvable.bangR ih
  | bangL _ ih =>
      simp only [Multiset.map_cons, IFormulaMinus.toIFormula] at ih ⊢
      exact ILLRProvable.bangL ih

/-- Every sequent provable in $\mathbf{ILLRR}$ is provable in $\mathbf{CLLRR}$. -/
theorem ILLRRProvable.toCLLRR {α : Type u} {Γ : Multiset (IFormulaMinus α)}
    {C : IFormulaMinus α} (h : ILLRRProvable Γ C) :
    CLLRRProvable (Γ.map IFormulaMinus.toFormulaMinus) {C.toFormulaMinus} := by
  induction h with
  | id A => simpa using CLLRRProvable.id A.toFormulaMinus
  | cut A _ _ ih₁ ih₂ =>
      simp only [Multiset.map_cons, Multiset.map_add] at ih₁ ih₂ ⊢
      simpa only [Multiset.zero_add] using CLLRRProvable.cut A.toFormulaMinus (Δ := 0) ih₁ ih₂
  | topR Γ => exact CLLRRProvable.topR _ 0
  | zeroL Γ C =>
      simp only [Multiset.map_cons, IFormulaMinus.toFormulaMinus]
      exact CLLRRProvable.zeroL _ {C.toFormulaMinus}
  | tensorR _ _ ih₁ ih₂ =>
      simp only [Multiset.map_add, IFormulaMinus.toFormulaMinus] at ih₁ ih₂ ⊢
      simpa only [Multiset.zero_add, Multiset.cons_zero] using
        CLLRRProvable.tensorR (Δ := 0) (Δ' := 0) ih₁ ih₂
  | tensorL _ ih =>
      simp only [Multiset.map_cons, IFormulaMinus.toFormulaMinus] at ih ⊢
      exact CLLRRProvable.tensorL ih
  | withR _ _ ih₁ ih₂ =>
      simp only [IFormulaMinus.toFormulaMinus] at ih₁ ih₂ ⊢
      exact CLLRRProvable.withR (Δ := 0) ih₁ ih₂
  | withL0 B _ ih =>
      simp only [Multiset.map_cons, IFormulaMinus.toFormulaMinus] at ih ⊢
      exact CLLRRProvable.withL0 B.toFormulaMinus ih
  | withL1 A _ ih =>
      simp only [Multiset.map_cons, IFormulaMinus.toFormulaMinus] at ih ⊢
      exact CLLRRProvable.withL1 A.toFormulaMinus ih
  | oplusR0 B _ ih =>
      simp only [IFormulaMinus.toFormulaMinus] at ih ⊢
      exact CLLRRProvable.oplusR0 B.toFormulaMinus (Δ := 0) ih
  | oplusR1 A _ ih =>
      simp only [IFormulaMinus.toFormulaMinus] at ih ⊢
      exact CLLRRProvable.oplusR1 A.toFormulaMinus (Δ := 0) ih
  | oplusL _ _ ih₁ ih₂ =>
      simp only [Multiset.map_cons, IFormulaMinus.toFormulaMinus] at ih₁ ih₂ ⊢
      exact CLLRRProvable.oplusL ih₁ ih₂
  | lolliR _ ih =>
      simp only [Multiset.map_cons, IFormulaMinus.toFormulaMinus] at ih ⊢
      exact CLLRRProvable.lolliR (Δ := 0) ih
  | lolliL _ _ ih₁ ih₂ =>
      simp only [Multiset.map_cons, Multiset.map_add, IFormulaMinus.toFormulaMinus] at ih₁ ih₂ ⊢
      simpa only [Multiset.zero_add] using CLLRRProvable.lolliL (Δ := 0) ih₁ ih₂
  | bangC _ ih =>
      simp only [Multiset.map_cons, IFormulaMinus.toFormulaMinus] at ih ⊢
      exact CLLRRProvable.bangC ih
  | bangR _ ih =>
      have h1 : ∀ s : Multiset (IFormulaMinus α),
          (s.map IFormulaMinus.bang).map IFormulaMinus.toFormulaMinus =
          (s.map IFormulaMinus.toFormulaMinus).map FormulaMinus.bang := fun s => by
        simp [Multiset.map_map, Function.comp_def, IFormulaMinus.toFormulaMinus]
      simp only [h1, IFormulaMinus.toFormulaMinus] at ih ⊢
      exact CLLRRProvable.bangR (Δ := 0) ih
  | bangL _ ih =>
      simp only [Multiset.map_cons, IFormulaMinus.toFormulaMinus] at ih ⊢
      exact CLLRRProvable.bangL ih

/-- Every sequent provable in $\mathbf{ILL}$ is provable in $\mathbf{CLL}$. -/
theorem ILLProvable.toCLL {α : Type u} {Γ : Multiset (IFormula α)} {C : IFormula α}
    (h : ILLProvable Γ C) :
    CLLProvable (Γ.map IFormula.toFormula) {C.toFormula} := by
  induction h with
  | id A => simpa using CLLProvable.id A.toFormula
  | cut A _ _ ih₁ ih₂ =>
      simp only [Multiset.map_cons, Multiset.map_add] at ih₁ ih₂ ⊢
      simpa only [Multiset.zero_add] using CLLProvable.cut A.toFormula (Δ := 0) ih₁ ih₂
  | oneR => exact CLLProvable.oneR
  | oneL _ ih =>
      simp only [Multiset.map_cons, IFormula.toFormula] at ih ⊢
      exact CLLProvable.oneL ih
  | topR Γ => exact CLLProvable.topR _ 0
  | zeroL Γ C =>
      simp only [Multiset.map_cons, IFormula.toFormula]
      exact CLLProvable.zeroL _ {C.toFormula}
  | tensorR _ _ ih₁ ih₂ =>
      simp only [Multiset.map_add, IFormula.toFormula] at ih₁ ih₂ ⊢
      simpa only [Multiset.zero_add, Multiset.cons_zero] using
        CLLProvable.tensorR (Δ := 0) (Δ' := 0) ih₁ ih₂
  | tensorL _ ih =>
      simp only [Multiset.map_cons, IFormula.toFormula] at ih ⊢
      exact CLLProvable.tensorL ih
  | withR _ _ ih₁ ih₂ =>
      simp only [IFormula.toFormula] at ih₁ ih₂ ⊢
      exact CLLProvable.withR (Δ := 0) ih₁ ih₂
  | withL0 B _ ih =>
      simp only [Multiset.map_cons, IFormula.toFormula] at ih ⊢
      exact CLLProvable.withL0 B.toFormula ih
  | withL1 A _ ih =>
      simp only [Multiset.map_cons, IFormula.toFormula] at ih ⊢
      exact CLLProvable.withL1 A.toFormula ih
  | oplusR0 B _ ih =>
      simp only [IFormula.toFormula] at ih ⊢
      exact CLLProvable.oplusR0 B.toFormula (Δ := 0) ih
  | oplusR1 A _ ih =>
      simp only [IFormula.toFormula] at ih ⊢
      exact CLLProvable.oplusR1 A.toFormula (Δ := 0) ih
  | oplusL _ _ ih₁ ih₂ =>
      simp only [Multiset.map_cons, IFormula.toFormula] at ih₁ ih₂ ⊢
      exact CLLProvable.oplusL ih₁ ih₂
  | lolliR _ ih =>
      simp only [Multiset.map_cons, IFormula.toFormula] at ih ⊢
      exact CLLProvable.lolliR (Δ := 0) ih
  | lolliL _ _ ih₁ ih₂ =>
      simp only [Multiset.map_cons, Multiset.map_add, IFormula.toFormula] at ih₁ ih₂ ⊢
      simpa only [Multiset.zero_add] using CLLProvable.lolliL (Δ := 0) ih₁ ih₂
  | bangW A _ ih =>
      simp only [Multiset.map_cons, IFormula.toFormula] at ih ⊢
      exact CLLProvable.bangW A.toFormula ih
  | bangC _ ih =>
      simp only [Multiset.map_cons, IFormula.toFormula] at ih ⊢
      exact CLLProvable.bangC ih
  | bangR _ ih =>
      have h1 : ∀ s : Multiset (IFormula α),
          (s.map IFormula.bang).map IFormula.toFormula =
          (s.map IFormula.toFormula).map Formula.bang := fun s => by
        simp [Multiset.map_map, Function.comp_def, IFormula.toFormula]
      simp only [h1, IFormula.toFormula] at ih ⊢
      exact CLLProvable.bangR (Δ := 0) ih
  | bangL _ ih =>
      simp only [Multiset.map_cons, IFormula.toFormula] at ih ⊢
      exact CLLProvable.bangL ih

/-! ## Derived Multi-Cut Helpers -/

/-- Repeatedly replace antecedent formulas `f A` by `g A` in $\mathbf{CLL}$ using cuts with
`g A ⇒ f A`. -/
theorem CLLProvable.cut_map_left {α : Type u} (f g : Formula α → Formula α)
    (hcut : ∀ A, CLLProvable {g A} {f A}) {Γ₀ Γ Δ : Multiset (Formula α)}
    (h : CLLProvable (Γ₀ + Γ.map f) Δ) : CLLProvable (Γ₀ + Γ.map g) Δ := by
  induction Γ using Multiset.induction_on generalizing Γ₀ Δ with
  | empty => simpa using h
  | cons A Γ ih =>
      have h1 : CLLProvable (f A ::ₘ (Γ₀ + Γ.map f)) Δ := by
        simpa only [Multiset.map_cons, Multiset.add_cons] using h
      have h2 : CLLProvable ({g A} + (Γ₀ + Γ.map f)) (0 + Δ) :=
        CLLProvable.cut (f A) (hcut A) h1
      have h3 : CLLProvable ((g A ::ₘ Γ₀) + Γ.map f) Δ := by
        simpa only [Multiset.singleton_add, Multiset.cons_add, Multiset.zero_add] using h2
      have h4 := ih h3
      simpa only [Multiset.map_cons, Multiset.cons_add, Multiset.add_cons] using h4

/-- Repeatedly replace succedent formulas `f A` by `g A` in $\mathbf{CLL}$ using cuts with
`f A ⇒ g A`. -/
theorem CLLProvable.cut_map_right {α : Type u} (f g : Formula α → Formula α)
    (hcut : ∀ A, CLLProvable {f A} {g A}) {Γ Δ₀ Δ : Multiset (Formula α)}
    (h : CLLProvable Γ (Δ₀ + Δ.map f)) : CLLProvable Γ (Δ₀ + Δ.map g) := by
  induction Δ using Multiset.induction_on generalizing Γ Δ₀ with
  | empty => simpa using h
  | cons A Δ ih =>
      have h1 : CLLProvable Γ (f A ::ₘ (Δ₀ + Δ.map f)) := by
        simpa only [Multiset.map_cons, Multiset.add_cons] using h
      have h2 : CLLProvable (Γ + 0) ((Δ₀ + Δ.map f) + {g A}) :=
        CLLProvable.cut (f A) h1 (hcut A)
      have h3 : CLLProvable Γ ((g A ::ₘ Δ₀) + Δ.map f) := by
        rw [Multiset.add_zero, Multiset.add_comm (Δ₀ + Δ.map f) {g A}, Multiset.singleton_add,
          ← Multiset.cons_add] at h2
        exact h2
      have h4 := ih h3
      simpa only [Multiset.map_cons, Multiset.cons_add, Multiset.add_cons] using h4

/-- Repeatedly replace antecedent formulas `f A` by `g A` in $\mathbf{CLLR}$ using cuts with
`g A ⇒ f A`. -/
theorem CLLRProvable.cut_map_left {α : Type u} (f g : Formula α → Formula α)
    (hcut : ∀ A, CLLRProvable {g A} {f A}) {Γ₀ Γ Δ : Multiset (Formula α)}
    (h : CLLRProvable (Γ₀ + Γ.map f) Δ) : CLLRProvable (Γ₀ + Γ.map g) Δ := by
  induction Γ using Multiset.induction_on generalizing Γ₀ Δ with
  | empty => simpa using h
  | cons A Γ ih =>
      have h1 : CLLRProvable (f A ::ₘ (Γ₀ + Γ.map f)) Δ := by
        simpa only [Multiset.map_cons, Multiset.add_cons] using h
      have h2 : CLLRProvable ({g A} + (Γ₀ + Γ.map f)) (0 + Δ) :=
        CLLRProvable.cut (f A) (hcut A) h1
      have h3 : CLLRProvable ((g A ::ₘ Γ₀) + Γ.map f) Δ := by
        simpa only [Multiset.singleton_add, Multiset.cons_add, Multiset.zero_add] using h2
      have h4 := ih h3
      simpa only [Multiset.map_cons, Multiset.cons_add, Multiset.add_cons] using h4

/-- Repeatedly replace succedent formulas `f A` by `g A` in $\mathbf{CLLR}$ using cuts with
`f A ⇒ g A`. -/
theorem CLLRProvable.cut_map_right {α : Type u} (f g : Formula α → Formula α)
    (hcut : ∀ A, CLLRProvable {f A} {g A}) {Γ Δ₀ Δ : Multiset (Formula α)}
    (h : CLLRProvable Γ (Δ₀ + Δ.map f)) : CLLRProvable Γ (Δ₀ + Δ.map g) := by
  induction Δ using Multiset.induction_on generalizing Γ Δ₀ with
  | empty => simpa using h
  | cons A Δ ih =>
      have h1 : CLLRProvable Γ (f A ::ₘ (Δ₀ + Δ.map f)) := by
        simpa only [Multiset.map_cons, Multiset.add_cons] using h
      have h2 : CLLRProvable (Γ + 0) ((Δ₀ + Δ.map f) + {g A}) :=
        CLLRProvable.cut (f A) h1 (hcut A)
      have h3 : CLLRProvable Γ ((g A ::ₘ Δ₀) + Δ.map f) := by
        rw [Multiset.add_zero, Multiset.add_comm (Δ₀ + Δ.map f) {g A}, Multiset.singleton_add,
          ← Multiset.cons_add] at h2
        exact h2
      have h4 := ih h3
      simpa only [Multiset.map_cons, Multiset.cons_add, Multiset.add_cons] using h4

/-- Repeatedly replace antecedent formulas `f A` by `g A` in $\mathbf{ILL}$ using cuts with
`g A ⇒ f A`. -/
theorem ILLProvable.cut_map_left {α : Type u} (f g : IFormula α → IFormula α)
    (hcut : ∀ A, ILLProvable {g A} (f A)) {Γ₀ Γ : Multiset (IFormula α)} {C : IFormula α}
    (h : ILLProvable (Γ₀ + Γ.map f) C) : ILLProvable (Γ₀ + Γ.map g) C := by
  induction Γ using Multiset.induction_on generalizing Γ₀ C with
  | empty => simpa using h
  | cons A Γ ih =>
      have h1 : ILLProvable (f A ::ₘ (Γ₀ + Γ.map f)) C := by
        simpa only [Multiset.map_cons, Multiset.add_cons] using h
      have h2 : ILLProvable ({g A} + (Γ₀ + Γ.map f)) C :=
        ILLProvable.cut (f A) (hcut A) h1
      have h3 : ILLProvable ((g A ::ₘ Γ₀) + Γ.map f) C := by
        simpa only [Multiset.singleton_add, Multiset.cons_add] using h2
      have h4 := ih h3
      simpa only [Multiset.map_cons, Multiset.cons_add, Multiset.add_cons] using h4

end Papers.arxiv_2509_00644
