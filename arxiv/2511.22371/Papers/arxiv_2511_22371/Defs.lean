module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Khaitovich and Aybüke Özgün,
   "Hyperintensional Intention", arXiv:2511.22371 (v1), https://arxiv.org/abs/2511.22371
   (EPTCS 437, 2025, pp. 48–64, doi:10.4204/EPTCS.437.8). Original paper copyright (c) 2025
   Khaitovich & Özgün, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Logic.Modal.Correspondence
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Partition.Basic
public import Mathlib.Order.UpperLower.CompleteLattice

/-!
# Hyperintensional Intention: Core Syntax, Semantics, and Axiomatic Definitions

Core syntactic types, semantic relations, decision-partition carrier, and Hilbert system
definitions for Daniil Khaitovich and Aybüke Özgün, *"Hyperintensional Intention"*
(`arXiv:2511.22371v1`, EPTCS 437, 2025, pp. 48–64).
-/

public section

namespace Papers.arxiv_2511_22371

universe u w v

/-- Formulas of the classical propositional language $\mathcal{L}_{CPL}$ over `Atom`. -/
inductive CPLFormula (Atom : Type u) : Type u
  | top : CPLFormula Atom
  | var (p : Atom) : CPLFormula Atom
  | neg (φ : CPLFormula Atom) : CPLFormula Atom
  | or (φ ψ : CPLFormula Atom) : CPLFormula Atom
  | and (φ ψ : CPLFormula Atom) : CPLFormula Atom
  deriving DecidableEq

namespace CPLFormula

/-- Default classical propositional formula $\top$. -/
instance instInhabited (Atom : Type u) : Inhabited (CPLFormula Atom) := ⟨.top⟩

/-- Derived falsum $\bot := \neg \top$ in $\mathcal{L}_{CPL}$. -/
@[expose] def bot {Atom : Type u} : CPLFormula Atom := .neg .top

/-- Derived material implication $\varphi \to \psi := \neg \varphi \lor \psi$. -/
@[expose] def imp {Atom : Type u} (φ ψ : CPLFormula Atom) : CPLFormula Atom := φ.neg.or ψ

/-- Derived material biconditional $\varphi \leftrightarrow \psi$. -/
@[expose] def biimp {Atom : Type u} (φ ψ : CPLFormula Atom) : CPLFormula Atom :=
  (φ.imp ψ).and (ψ.imp φ)

/-- Finite set $\mathrm{Var}(\varphi)$ of atomic propositions occurring in $\varphi$. -/
@[expose] def vars {Atom : Type u} [DecidableEq Atom] : CPLFormula Atom → Finset Atom
  | .top => ∅
  | .var p => {p}
  | .neg φ => φ.vars
  | .or φ ψ => φ.vars ∪ ψ.vars
  | .and φ ψ => φ.vars ∪ ψ.vars

/-- Non-empty-preserving conjunction of a list of $\mathcal{L}_{CPL}$ formulas. -/
@[expose] def conjList {Atom : Type u} : List (CPLFormula Atom) → CPLFormula Atom
  | [] => .top
  | [φ] => φ
  | φ :: ψ :: L => φ.and (conjList (ψ :: L))

/-- Non-empty-preserving disjunction of a list of $\mathcal{L}_{CPL}$ formulas. -/
@[expose] def disjList {Atom : Type u} : List (CPLFormula Atom) → CPLFormula Atom
  | [] => bot
  | [φ] => φ
  | φ :: ψ :: L => φ.or (disjList (ψ :: L))

/-- Pure atomic tautology $p \lor \neg p$ for an atomic proposition $p$. -/
@[expose] def atomTaut {Atom : Type u} (p : Atom) : CPLFormula Atom := (var p).or (var p).neg

/-- Variable-tautology abbreviation $\overline{\varphi} := \bigwedge_{p \in \mathrm{Var}(\varphi)}
(p \lor \neg p)$ ordered along `Atom`. -/
@[expose] def bar {Atom : Type u} [LinearOrder Atom] (φ : CPLFormula Atom) : CPLFormula Atom :=
  conjList ((φ.vars.sort (· ≤ ·)).map atomTaut)

/-- Classical truth set $\llbracket \varphi \rrbracket_V \subseteq W$ under `V : Atom → Set W`. -/
@[expose] def truthSet {Atom : Type u} {W : Type w} (V : Atom → Set W) : CPLFormula Atom → Set W
  | .top => Set.univ
  | .var p => V p
  | .neg φ => (φ.truthSet V)ᶜ
  | .or φ ψ => φ.truthSet V ∪ ψ.truthSet V
  | .and φ ψ => φ.truthSet V ∩ ψ.truthSet V

/-- Classical satisfaction $V, w \models \varphi$ for $\varphi \in \mathcal{L}_{CPL}$. -/
@[expose] def Satisfies {Atom : Type u} {W : Type w} (V : Atom → Set W) (w : W)
    (φ : CPLFormula Atom) : Prop :=
  w ∈ φ.truthSet V

end CPLFormula

/-- Full bi-modal language $\mathcal{L}$ of hyperintensional intention over `Atom`. -/
inductive IntFormula (Atom : Type u) : Type u
  | top : IntFormula Atom
  | var (p : Atom) : IntFormula Atom
  | neg (φ : IntFormula Atom) : IntFormula Atom
  | or (φ ψ : IntFormula Atom) : IntFormula Atom
  | and (φ ψ : IntFormula Atom) : IntFormula Atom
  | nec (φ : IntFormula Atom) : IntFormula Atom
  | intend (α : CPLFormula Atom) : IntFormula Atom
  deriving DecidableEq

namespace IntFormula

/-- Default formula $\top$ of $\mathcal{L}$. -/
instance instInhabited (Atom : Type u) : Inhabited (IntFormula Atom) := ⟨.top⟩

/-- Derived falsum $\bot := \neg \top$ in $\mathcal{L}$. -/
@[expose] def bot {Atom : Type u} : IntFormula Atom := .neg .top

/-- Derived material implication $\varphi \to \psi := \neg \varphi \lor \psi$ in $\mathcal{L}$. -/
@[expose] def imp {Atom : Type u} (φ ψ : IntFormula Atom) : IntFormula Atom := φ.neg.or ψ

/-- Derived material biconditional $\varphi \leftrightarrow \psi$ in $\mathcal{L}$. -/
@[expose] def biimp {Atom : Type u} (φ ψ : IntFormula Atom) : IntFormula Atom :=
  (φ.imp ψ).and (ψ.imp φ)

/-- Derived global possibility $\Diamond \varphi := \neg \boxplus \neg \varphi$ in $\mathcal{L}$. -/
@[expose] def dia {Atom : Type u} (φ : IntFormula Atom) : IntFormula Atom := φ.neg.nec.neg

/-- Non-empty-preserving conjunction of a list of $\mathcal{L}$ formulas. -/
@[expose] def conjList {Atom : Type u} : List (IntFormula Atom) → IntFormula Atom
  | [] => .top
  | [φ] => φ
  | φ :: ψ :: L => φ.and (conjList (ψ :: L))

end IntFormula

/-- Canonical syntactic embedding $\mathcal{L}_{CPL} \hookrightarrow \mathcal{L}$. -/
@[expose] def CPLFormula.toInt {Atom : Type u} : CPLFormula Atom → IntFormula Atom
  | .top => .top
  | .var p => .var p
  | .neg α => α.toInt.neg
  | .or α β => α.toInt.or β.toInt
  | .and α β => α.toInt.and β.toInt

/-- Unrestricted nonempty fusion on a partially ordered set $P$ of decision problems. -/
@[expose] def HasUnrestrictedFusion (P : Type v) [PartialOrder P] : Prop :=
  ∀ A : Set P, A.Nonempty → ∃ a : P, IsLUB A a

/-- Unrestricted fusion on $P$ for all subsets $A \subseteq P$ (including empty fusion). -/
@[expose] def HasAllFusions (P : Type v) [PartialOrder P] : Prop :=
  ∀ A : Set P, ∃ a : P, IsLUB A a

/-- Constructs an upward-closed atomic solution assignment `Atom → UpperSet P`. -/
@[expose] def mkSolAtom {Atom : Type u} {P : Type v} [LE P] (s₀ : Atom → Set P)
    (hmono : ∀ p ⦃a b : P⦄, a ≤ b → a ∈ s₀ p → b ∈ s₀ p) : Atom → UpperSet P :=
  fun p ↦ ⟨s₀ p, fun _ _ hab ha ↦ hmono p hab ha⟩

/-- Recursive solution-set extension $s : \mathcal{L}_{CPL} \to 2^P$. -/
@[expose] def CPLFormula.sol {Atom : Type u} {P : Type v} [SemilatticeSup P]
    (s : Atom → UpperSet P) : CPLFormula Atom → Set P
  | .top => Set.univ
  | .var p => (s p : Set P)
  | .neg φ => φ.sol s
  | .or φ ψ => φ.sol s ∩ ψ.sol s
  | .and φ ψ => {x : P | ∃ a ∈ φ.sol s, ∃ b ∈ ψ.sol s, a ⊔ b = x}

/-- Satisfaction relation $\mathcal{M}, w \models \varphi$ on a problem-sensitive model. -/
@[expose] def IntFormula.Satisfies {Atom : Type u} {W : Type w} {P : Type v} [SemilatticeSup P]
    (R : SetRel W W) (s : Atom → UpperSet P) (f : W → P) (V : Atom → Set W) (w : W) :
    IntFormula Atom → Prop
  | .top => True
  | .var p => w ∈ V p
  | .neg φ => ¬ φ.Satisfies R s f V w
  | .or φ ψ => φ.Satisfies R s f V w ∨ ψ.Satisfies R s f V w
  | .and φ ψ => φ.Satisfies R s f V w ∧ ψ.Satisfies R s f V w
  | .nec φ => ∀ v : W, φ.Satisfies R s f V v
  | .intend α => R.succ w ⊆ α.truthSet V ∧ f w ∈ α.sol s

/-- Model validity $\mathcal{M} \models \varphi$. -/
@[expose] def IntFormula.ValidInModel {Atom : Type u} {W : Type w} {P : Type v} [SemilatticeSup P]
    (R : SetRel W W) (s : Atom → UpperSet P) (f : W → P) (V : Atom → Set W)
    (φ : IntFormula Atom) : Prop :=
  ∀ w : W, φ.Satisfies R s f V w

/-- Logical validity $\models \varphi$ over all problem-sensitive models with nonempty fusion. -/
@[expose] def IntFormula.Valid {Atom : Type u} (φ : IntFormula Atom) : Prop :=
  ∀ (W P : Type u) [Nonempty W] [Nonempty P] [SemilatticeSup P], HasUnrestrictedFusion P →
    ∀ (R : SetRel W W), R.IsSerial → ∀ (s : Atom → UpperSet P) (f : W → P) (V : Atom → Set W),
      φ.ValidInModel R s f V

/-- Logical validity over all complete-lattice problem-sensitive models (all-subset fusion). -/
@[expose] def IntFormula.ValidCompleteLattice {Atom : Type u} (φ : IntFormula Atom) : Prop :=
  ∀ (W P : Type u) [Nonempty W] [CompleteLattice P] (R : SetRel W W), R.IsSerial →
    ∀ (s : Atom → UpperSet P) (f : W → P) (V : Atom → Set W), φ.ValidInModel R s f V

/-- Local semantic consequence $\Gamma \models \varphi$ over all problem-sensitive models. -/
@[expose] def IntFormula.SemanticEntails {Atom : Type u} (Γ : Set (IntFormula Atom))
    (φ : IntFormula Atom) : Prop :=
  ∀ (W P : Type u) [Nonempty W] [Nonempty P] [SemilatticeSup P], HasUnrestrictedFusion P →
    ∀ (R : SetRel W W), R.IsSerial → ∀ (s : Atom → UpperSet P) (f : W → P) (V : Atom → Set W)
      (w : W), (∀ ψ ∈ Γ, ψ.Satisfies R s f V w) → φ.Satisfies R s f V w

/-- Local semantic consequence over all complete-lattice problem-sensitive models. -/
@[expose] def IntFormula.SemanticEntailsCompleteLattice {Atom : Type u}
    (Γ : Set (IntFormula Atom)) (φ : IntFormula Atom) : Prop :=
  ∀ (W P : Type u) [Nonempty W] [CompleteLattice P] (R : SetRel W W), R.IsSerial →
    ∀ (s : Atom → UpperSet P) (f : W → P) (V : Atom → Set W) (w : W),
      (∀ ψ ∈ Γ, ψ.Satisfies R s f V w) → φ.Satisfies R s f V w

/-- Explicit 3-element decision-problem join-semilattice `{a, b, c}` with $a \sqcup b = c$. -/
inductive ThreeProblem : Type u
  | a : ThreeProblem
  | b : ThreeProblem
  | c : ThreeProblem
  deriving DecidableEq

/-- Boolean truth evaluation treating atomic propositions and modal subformulas as atoms. -/
@[expose] def IntFormula.evalBool {Atom : Type u} (v : IntFormula Atom → Bool) :
    IntFormula Atom → Bool
  | .top => true
  | .var p => v (.var p)
  | .neg φ => !φ.evalBool v
  | .or φ ψ => φ.evalBool v || ψ.evalBool v
  | .and φ ψ => φ.evalBool v && ψ.evalBool v
  | .nec φ => v (.nec φ)
  | .intend α => v (.intend α)

/-- Classical propositional tautology predicate in $\mathcal{L}$. -/
@[expose] def IntFormula.IsPropTautology {Atom : Type u} (φ : IntFormula Atom) : Prop :=
  ∀ v : IntFormula Atom → Bool, φ.evalBool v = true

/-- Theorems $\vdash \varphi$ of the Hilbert axiomatization $\mathsf{Log}$ (Table 1). -/
inductive LogTheorem {Atom : Type u} [LinearOrder Atom] : IntFormula Atom → Prop
  | cpl {φ : IntFormula Atom} (h : φ.IsPropTautology) : LogTheorem φ
  | mp {φ ψ : IntFormula Atom} : LogTheorem (φ.imp ψ) → LogTheorem φ → LogTheorem ψ
  | kNec (φ ψ : IntFormula Atom) : LogTheorem ((φ.imp ψ).nec.imp (φ.nec.imp ψ.nec))
  | tNec (φ : IntFormula Atom) : LogTheorem (φ.nec.imp φ)
  | fourNec (φ : IntFormula Atom) : LogTheorem (φ.nec.imp φ.nec.nec)
  | fiveNec (φ : IntFormula Atom) : LogTheorem (φ.nec.neg.imp φ.nec.neg.nec)
  | nec {φ : IntFormula Atom} : LogTheorem φ → LogTheorem φ.nec
  | ax1 : LogTheorem (.intend .top)
  | ax2 (α : CPLFormula Atom) : LogTheorem ((IntFormula.intend α).imp (.intend α.bar))
  | ax3 (α : CPLFormula Atom) :
      LogTheorem ((IntFormula.intend α).imp (IntFormula.intend α.neg).neg)
  | ax4 (α β : CPLFormula Atom) :
      LogTheorem (((IntFormula.intend α).and (.intend β)).biimp (.intend (α.and β)))
  | ax5 (ψ α : CPLFormula Atom) :
      LogTheorem (((ψ.toInt.imp α.toInt).nec).imp
        (((IntFormula.intend ψ).and (.intend α.bar)).imp (.intend α)))

/-- Local derivability $\Gamma \vdash \varphi$ in $\mathsf{Log}$ from assumptions $\Gamma$. -/
inductive LogProves {Atom : Type u} [LinearOrder Atom] (Γ : Set (IntFormula Atom)) :
    IntFormula Atom → Prop
  | hyp {φ : IntFormula Atom} (h : φ ∈ Γ) : LogProves Γ φ
  | thm {φ : IntFormula Atom} (h : LogTheorem φ) : LogProves Γ φ
  | mp {φ ψ : IntFormula Atom} : LogProves Γ (φ.imp ψ) → LogProves Γ φ → LogProves Γ ψ

/-- A set of formulas $\Gamma \subseteq \mathcal{L}$ is $\mathsf{Log}$-consistent if
$\Gamma \not\vdash \bot$. -/
@[expose] def IsLogConsistent {Atom : Type u} [LinearOrder Atom] (Γ : Set (IntFormula Atom)) :
    Prop :=
  ¬ LogProves Γ .bot

/-- Maximally $\mathsf{Log}$-consistent set ($\mathsf{Log}$-mcs). -/
@[expose] def IsLogMaxConsistent {Atom : Type u} [LinearOrder Atom] (Γ : Set (IntFormula Atom)) :
    Prop :=
  IsLogConsistent Γ ∧ ∀ φ : IntFormula Atom, IsLogConsistent (insert φ Γ) → φ ∈ Γ

/-- Partition-based decision problem on a set of possible worlds `W`. -/
abbrev DecisionPartition (W : Type*) := Partition (Set.univ : Set W)

end Papers.arxiv_2511_22371
