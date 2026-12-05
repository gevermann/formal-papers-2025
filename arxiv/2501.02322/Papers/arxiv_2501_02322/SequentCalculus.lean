module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatemeh Shirmohammadzadeh Maleki, "Sequent
   calculus for the subintuitionistic logic ${\sf WF_{N_{2}}} $", arXiv:2501.02322,
   https://arxiv.org/abs/2501.02322. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02322.SyntaxSemantics
public import Mathlib.Algebra.BigOperators.Group.Multiset.Defs

/-!
# Gentzen-Style Sequent Calculus $\mathsf{GWF_{N_2}}$ and Structural Admissibility

This module formalizes the extended sequent languages $\mathsf{Frm_1}$ and $\mathsf{Frm_2}$,
the Gentzen-style sequent calculus $\mathsf{GWF_{N_2}}$, and the admissibility of identity,
height-preserving weakening, height-preserving rule invertibility, and height-preserving
contraction.

## Main declarations

- `Papers.arxiv_2501_02322.SeqForm`: extended formula language $\mathsf{Frm_2}$ extending
  `WFForm` with top-level material implication `matImp (A B : WFForm V)`, together with embeddings
  `WFForm.toSeqForm`, language predicates `SeqForm.IsFrm` and `SeqForm.IsFrm1`, and formula
  weight `SeqForm.weight`.
- `Papers.arxiv_2501_02322.GWFDeriv`: proof trees of $\mathsf{GWF_{N_2}}$ over finite
  multisets of `SeqForm V`, equipped with `GWFDeriv.height`, `GWFProvesAt`, and `GWFProves`.
- `Papers.arxiv_2501_02322.GWFDeriv.idGeneral`: admissibility of generalized identity
  $X, \Gamma \Rightarrow \Delta, X$.
- `Papers.arxiv_2501_02322.GWFDeriv.weakenL`, `Papers.arxiv_2501_02322.GWFDeriv.weakenR`:
  height-preserving left and right weakening.
- Height-preserving invertibility lemmas for `(L_∧)`, `(R_∧)`, `(L_∨)`, `(R_∨)`, `(L_⊃)`,
  `(R_⊃)`, and empty-context right implication invertibility `GWFDeriv.invImpR_empty`.
- `Papers.arxiv_2501_02322.GWFDeriv.contrL`, `Papers.arxiv_2501_02322.GWFDeriv.contrR`:
  height-preserving left and right contraction.

## Source correspondence

- `Gentzen-style_for_WFN2.tex`:
  - Table `\label{wfn2}` & Definition 3.1: `SeqForm`, `SeqForm.IsFrm`, `SeqForm.IsFrm1`,
    `GWFDeriv`, `GWFDeriv.height`, `GWFProvesAt`, `GWFProves`.
  - Lemma `\label{1}`: `GWFDeriv.idGeneral`, `gwfProves_idGeneral`.
  - Lemma `\label{2}`: height-preserving invertibility (`invAndL`, `invAndR_left`,
    `invAndR_right`, `invOrL_left`, `invOrL_right`, `invOrR`, `invMatImpL_left`,
    `invMatImpL_right`, `invMatImpR`).
  - Lemma `\label{3}`: `GWFDeriv.invImpR_empty`.
  - Lemma `\label{1b}`: `GWFDeriv.weakenL`, `GWFDeriv.weakenR`, `GWFProvesAt.weakenL`,
    `GWFProvesAt.weakenR`.
  - Lemma `\label{1c}`: `GWFDeriv.contrL`, `GWFDeriv.contrR`, `GWFProvesAt.contrL`,
    `GWFProvesAt.contrR`.
  - Definition 3.6: `SeqForm.weight`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_02322

universe u

/-! ### Extended Sequent Languages $\mathsf{Frm_1}$ and $\mathsf{Frm_2}$ -/

/-- Extended sequent formulas $\mathsf{Frm_2}$ over atomic variables `V`, generated from atoms,
$\bot$, strict implications $A \rightarrow B$ ($A, B \in \mathsf{Frm}$), and material implications
$A \supset B$ ($A, B \in \mathsf{Frm}$) by conjunction and disjunction without nested material
implications. -/
inductive SeqForm (V : Type u) : Type u
  /-- Atomic proposition $p \in V$. -/
  | var (p : V) : SeqForm V
  /-- Falsum constant $\bot$. -/
  | bot : SeqForm V
  /-- Conjunction $X \wedge Y$. -/
  | and (X Y : SeqForm V) : SeqForm V
  /-- Disjunction $X \vee Y$. -/
  | or (X Y : SeqForm V) : SeqForm V
  /-- Strict implication $A \rightarrow B$ with $A, B \in \mathsf{Frm}$. -/
  | imp (A B : WFForm V) : SeqForm V
  /-- Material implication $A \supset B$ with $A, B \in \mathsf{Frm}$. -/
  | matImp (A B : WFForm V) : SeqForm V
  deriving DecidableEq, Inhabited

namespace WFForm

variable {V : Type u}

/-- Canonical embedding of base formulas $\mathsf{Frm}$ into sequent formulas $\mathsf{Frm_2}$. -/
def toSeqForm : WFForm V → SeqForm V
  | .var p => .var p
  | .bot => .bot
  | .and A B => .and A.toSeqForm B.toSeqForm
  | .or A B => .or A.toSeqForm B.toSeqForm
  | .imp A B => .imp A B

/-- Definitional expansion of `WFForm.toSeqForm`. -/
lemma toSeqForm_def (A : WFForm V) :
    A.toSeqForm = match A with
      | .var p => .var p
      | .bot => .bot
      | .and B C => .and B.toSeqForm C.toSeqForm
      | .or B C => .or B.toSeqForm C.toSeqForm
      | .imp B C => .imp B C := by cases A <;> rfl

/-- `WFForm.toSeqForm` on an atomic variable. -/
@[simp, grind =] theorem toSeqForm_var (p : V) : (var p).toSeqForm = SeqForm.var p := rfl

/-- `WFForm.toSeqForm` on `WFForm.bot`. -/
@[simp, grind =] theorem toSeqForm_bot : (bot : WFForm V).toSeqForm = SeqForm.bot := rfl

/-- `WFForm.toSeqForm` on `A.and B`. -/
@[simp, grind =] theorem toSeqForm_and (A B : WFForm V) :
    (A.and B).toSeqForm = A.toSeqForm.and B.toSeqForm := rfl

/-- `WFForm.toSeqForm` on `A.or B`. -/
@[simp, grind =] theorem toSeqForm_or (A B : WFForm V) :
    (A.or B).toSeqForm = A.toSeqForm.or B.toSeqForm := rfl

/-- `WFForm.toSeqForm` on `A.imp B`. -/
@[simp, grind =] theorem toSeqForm_imp (A B : WFForm V) :
    (A.imp B).toSeqForm = SeqForm.imp A B := rfl

/-- The canonical embedding `WFForm.toSeqForm` is injective. -/
theorem toSeqForm_injective : Function.Injective (toSeqForm (V := V)) := by
  intro A B h
  induction A generalizing B with
  | var p => cases B <;> simp_all
  | bot => cases B <;> simp_all
  | and A₁ A₂ ih₁ ih₂ =>
    cases B with
    | and B₁ B₂ =>
      simp only [toSeqForm_and, SeqForm.and.injEq] at h
      rw [ih₁ h.1, ih₂ h.2]
    | _ => simp at h
  | or A₁ A₂ ih₁ ih₂ =>
    cases B with
    | or B₁ B₂ =>
      simp only [toSeqForm_or, SeqForm.or.injEq] at h
      rw [ih₁ h.1, ih₂ h.2]
    | _ => simp at h
  | imp A₁ A₂ =>
    cases B with
    | imp B₁ B₂ =>
      simp only [toSeqForm_imp, SeqForm.imp.injEq] at h
      rw [h.1, h.2]
    | _ => simp at h

/-- Injectivity equivalence for `WFForm.toSeqForm`. -/
@[simp, grind =] theorem toSeqForm_inj {A B : WFForm V} : A.toSeqForm = B.toSeqForm ↔ A = B :=
  toSeqForm_injective.eq_iff

end WFForm

namespace SeqForm

variable {V : Type u}

/-- Predicate identifying sequent formulas belonging to the base language $\mathsf{Frm}$
(containing no material implication $\supset$). -/
def IsFrm : SeqForm V → Prop
  | .var _ => True
  | .bot => True
  | .and X Y => X.IsFrm ∧ Y.IsFrm
  | .or X Y => X.IsFrm ∧ Y.IsFrm
  | .imp _ _ => True
  | .matImp _ _ => False

/-- Definitional expansion of `SeqForm.IsFrm`. -/
lemma isFrm_def (X : SeqForm V) :
    X.IsFrm = match X with
      | .var _ => True
      | .bot => True
      | .and Y Z => Y.IsFrm ∧ Z.IsFrm
      | .or Y Z => Y.IsFrm ∧ Z.IsFrm
      | .imp _ _ => True
      | .matImp _ _ => False := by cases X <;> rfl

/-- `SeqForm.IsFrm` on atomic variables. -/
@[simp] theorem isFrm_var (p : V) : (var p).IsFrm := trivial

/-- `SeqForm.IsFrm` on `SeqForm.bot`. -/
@[simp] theorem isFrm_bot : (bot : SeqForm V).IsFrm := trivial

/-- `SeqForm.IsFrm` on conjunctions. -/
@[simp, grind =] theorem isFrm_and (X Y : SeqForm V) :
    (X.and Y).IsFrm ↔ X.IsFrm ∧ Y.IsFrm := Iff.rfl

/-- `SeqForm.IsFrm` on disjunctions. -/
@[simp, grind =] theorem isFrm_or (X Y : SeqForm V) : (X.or Y).IsFrm ↔ X.IsFrm ∧ Y.IsFrm := Iff.rfl

/-- `SeqForm.IsFrm` on strict implications. -/
@[simp] theorem isFrm_imp (A B : WFForm V) : (imp A B).IsFrm := trivial

/-- `SeqForm.IsFrm` on material implications. -/
@[simp] theorem not_isFrm_matImp (A B : WFForm V) : ¬ (matImp A B).IsFrm := id

/-- Every embedded `WFForm` satisfies `SeqForm.IsFrm`. -/
@[simp] theorem isFrm_toSeqForm (A : WFForm V) : A.toSeqForm.IsFrm := by
  induction A <;> simp [*]

/-- A `SeqForm` satisfies `IsFrm` if and only if it is in the range of `WFForm.toSeqForm`. -/
theorem isFrm_iff_exists_toSeqForm (X : SeqForm V) :
    X.IsFrm ↔ ∃ A : WFForm V, A.toSeqForm = X := by
  constructor
  · induction X with
    | var p => intro _; exact ⟨.var p, rfl⟩
    | bot => intro _; exact ⟨.bot, rfl⟩
    | and X Y ihX ihY =>
      rintro ⟨hX, hY⟩
      rcases ihX hX with ⟨A, rfl⟩
      rcases ihY hY with ⟨B, rfl⟩
      exact ⟨A.and B, rfl⟩
    | or X Y ihX ihY =>
      rintro ⟨hX, hY⟩
      rcases ihX hX with ⟨A, rfl⟩
      rcases ihY hY with ⟨B, rfl⟩
      exact ⟨A.or B, rfl⟩
    | imp A B => intro _; exact ⟨A.imp B, rfl⟩
    | matImp A B => intro h; exact False.elim h
  · rintro ⟨A, rfl⟩
    exact isFrm_toSeqForm A

/-- Predicate identifying sequent formulas belonging to $\mathsf{Frm_1} = \mathsf{Frm} \cup
\{A \supset B \mid A, B \in \mathsf{Frm}\}$. -/
def IsFrm1 : SeqForm V → Prop
  | .matImp _ _ => True
  | X => X.IsFrm

/-- Definitional expansion of `SeqForm.IsFrm1`. -/
lemma isFrm1_def (X : SeqForm V) :
    X.IsFrm1 = match X with
      | .matImp _ _ => True
      | Y => Y.IsFrm := by cases X <;> rfl

/-- `SeqForm.IsFrm1` on material implications. -/
@[simp] theorem isFrm1_matImp (A B : WFForm V) : (matImp A B).IsFrm1 := trivial

/-- Every formula in $\mathsf{Frm}$ belongs to $\mathsf{Frm_1}$. -/
theorem IsFrm.isFrm1 {X : SeqForm V} (h : X.IsFrm) : X.IsFrm1 := by
  cases X <;> simp_all [IsFrm1]

/-- Characterization of `SeqForm.IsFrm1` as `X.IsFrm ∨ ∃ A B, X = matImp A B`. -/
theorem isFrm1_iff (X : SeqForm V) :
    X.IsFrm1 ↔ X.IsFrm ∨ ∃ A B : WFForm V, X = matImp A B := by
  cases X <;> simp [IsFrm1]

/-- Predicate identifying *strict implicational* formulas of the form $B \rightarrow C$ with
$B, C \in \mathsf{Frm}$. -/
def IsStrictImplicational : SeqForm V → Prop
  | .imp _ _ => True
  | _ => False

/-- Definitional expansion of `SeqForm.IsStrictImplicational`. -/
lemma isStrictImplicational_def (X : SeqForm V) :
    X.IsStrictImplicational = match X with
      | .imp _ _ => True
      | _ => False := by cases X <;> rfl

/-- Characterization of `SeqForm.IsStrictImplicational` as `∃ B C, X = imp B C`. -/
@[simp, grind =] theorem isStrictImplicational_iff {X : SeqForm V} :
    X.IsStrictImplicational ↔ ∃ B C : WFForm V, X = imp B C := by
  cases X <;> simp [IsStrictImplicational]

/-- Syntactic weight of an extended sequent formula in $\mathsf{Frm_2}$, assigning `0` to atoms
and $\bot$, `w(A) + w(B) + 2` to $A \rightarrow B$, and `w(X) + w(Y) + 1` to $X \wedge Y$,
$X \vee Y$, and $A \supset B$. -/
def weight : SeqForm V → ℕ
  | .var _ | .bot => 0
  | .and X Y | .or X Y => X.weight + Y.weight + 1
  | .imp A B => A.weight + B.weight + 2
  | .matImp A B => A.weight + B.weight + 1

/-- Definitional expansion of `SeqForm.weight`. -/
lemma weight_def (X : SeqForm V) :
    X.weight = match X with
      | .var _ | .bot => 0
      | .and Y Z | .or Y Z => Y.weight + Z.weight + 1
      | .imp A B => A.weight + B.weight + 2
      | .matImp A B => A.weight + B.weight + 1 := by cases X <;> rfl

/-- Weight of an atomic variable is `0`. -/
@[simp, grind =] theorem weight_var (p : V) : (var p).weight = 0 := rfl
/-- Weight of `SeqForm.bot` is `0`. -/
@[simp, grind =] theorem weight_bot : (bot : SeqForm V).weight = 0 := rfl
/-- Weight of `X.and Y` is `X.weight + Y.weight + 1`. -/
@[simp, grind =] theorem weight_and (X Y : SeqForm V) :
    (X.and Y).weight = X.weight + Y.weight + 1 := rfl
/-- Weight of `X.or Y` is `X.weight + Y.weight + 1`. -/
@[simp, grind =] theorem weight_or (X Y : SeqForm V) :
    (X.or Y).weight = X.weight + Y.weight + 1 := rfl
/-- Weight of `imp A B` is `A.weight + B.weight + 2`. -/
@[simp, grind =] theorem weight_imp (A B : WFForm V) :
    (imp A B).weight = A.weight + B.weight + 2 := rfl
/-- Weight of `matImp A B` is `A.weight + B.weight + 1`. -/
@[simp, grind =] theorem weight_matImp (A B : WFForm V) :
    (matImp A B).weight = A.weight + B.weight + 1 := rfl
/-- `WFForm.toSeqForm` preserves syntactic weight. -/
@[simp, grind =] theorem weight_toSeqForm (A : WFForm V) : A.toSeqForm.weight = A.weight := by
  induction A <;> simp [*]

end SeqForm

/-! ### The Sequent Calculus $\mathsf{GWF_{N_2}}$ -/

/-- Proof trees of the Gentzen-style sequent calculus $\mathsf{GWF_{N_2}}$ deriving sequents
$\Gamma \Rightarrow \Delta$ of finite multisets of $\mathsf{Frm_2}$ formulas. -/
inductive GWFDeriv {V : Type u} : Multiset (SeqForm V) → Multiset (SeqForm V) → Type u
  /-- Identity axiom $p, \Gamma \Rightarrow \Delta, p$ for atomic variable $p$. -/
  | id (p : V) (Γ Δ : Multiset (SeqForm V)) :
      GWFDeriv (.var p ::ₘ Γ) (.var p ::ₘ Δ)
  /-- Left falsum axiom $\bot, \Gamma \Rightarrow \Delta$. -/
  | botL (Γ Δ : Multiset (SeqForm V)) :
      GWFDeriv (.bot ::ₘ Γ) Δ
  /-- Left conjunction rule $(L_\wedge)$ from $X, Y, \Gamma \Rightarrow \Delta$ to
  $X \wedge Y, \Gamma \Rightarrow \Delta$. -/
  | andL (X Y : SeqForm V) (Γ Δ : Multiset (SeqForm V)) :
      GWFDeriv (X ::ₘ Y ::ₘ Γ) Δ → GWFDeriv (X.and Y ::ₘ Γ) Δ
  /-- Right conjunction rule $(R_\wedge)$ from $\Gamma \Rightarrow \Delta, X$ and
  $\Gamma \Rightarrow \Delta, Y$ to $\Gamma \Rightarrow \Delta, X \wedge Y$. -/
  | andR (X Y : SeqForm V) (Γ Δ : Multiset (SeqForm V)) :
      GWFDeriv Γ (X ::ₘ Δ) → GWFDeriv Γ (Y ::ₘ Δ) → GWFDeriv Γ (X.and Y ::ₘ Δ)
  /-- Left disjunction rule $(L_\vee)$ from $X, \Gamma \Rightarrow \Delta$ and
  $Y, \Gamma \Rightarrow \Delta$ to $X \vee Y, \Gamma \Rightarrow \Delta$. -/
  | orL (X Y : SeqForm V) (Γ Δ : Multiset (SeqForm V)) :
      GWFDeriv (X ::ₘ Γ) Δ → GWFDeriv (Y ::ₘ Γ) Δ → GWFDeriv (X.or Y ::ₘ Γ) Δ
  /-- Right disjunction rule $(R_\vee)$ from $\Gamma \Rightarrow \Delta, X, Y$ to
  $\Gamma \Rightarrow \Delta, X \vee Y$. -/
  | orR (X Y : SeqForm V) (Γ Δ : Multiset (SeqForm V)) :
      GWFDeriv Γ (X ::ₘ Y ::ₘ Δ) → GWFDeriv Γ (X.or Y ::ₘ Δ)
  /-- Left material implication rule $(L_\supset)$ from $\Gamma \Rightarrow \Delta, A$ and
  $B, \Gamma \Rightarrow \Delta$ to $A \supset B, \Gamma \Rightarrow \Delta$. -/
  | matImpL (A B : WFForm V) (Γ Δ : Multiset (SeqForm V)) :
      GWFDeriv Γ (A.toSeqForm ::ₘ Δ) → GWFDeriv (B.toSeqForm ::ₘ Γ) Δ →
      GWFDeriv (SeqForm.matImp A B ::ₘ Γ) Δ
  /-- Right material implication rule $(R_\supset)$ from $A, \Gamma \Rightarrow \Delta, B$ to
  $\Gamma \Rightarrow \Delta, A \supset B$. -/
  | matImpR (A B : WFForm V) (Γ Δ : Multiset (SeqForm V)) :
      GWFDeriv (A.toSeqForm ::ₘ Γ) (B.toSeqForm ::ₘ Δ) →
      GWFDeriv Γ (SeqForm.matImp A B ::ₘ Δ)
  /-- Left-right strict implication rule $(LR_\rightarrow)$ from $C \supset D, A \Rightarrow B$
  to $\Gamma, C \rightarrow D \Rightarrow \Delta, A \rightarrow B$. -/
  | impLR (C D A B : WFForm V) (Γ Δ : Multiset (SeqForm V)) :
      GWFDeriv (SeqForm.matImp C D ::ₘ A.toSeqForm ::ₘ ∅) (B.toSeqForm ::ₘ ∅) →
      GWFDeriv (SeqForm.imp C D ::ₘ Γ) (SeqForm.imp A B ::ₘ Δ)
  /-- Right strict implication rule $(R_\rightarrow)$ from $A \Rightarrow B$ to
  $\Gamma \Rightarrow \Delta, A \rightarrow B$. -/
  | impR (A B : WFForm V) (Γ Δ : Multiset (SeqForm V)) :
      GWFDeriv (A.toSeqForm ::ₘ ∅) (B.toSeqForm ::ₘ ∅) →
      GWFDeriv Γ (SeqForm.imp A B ::ₘ Δ)

namespace GWFDeriv

variable {V : Type u}

/-- Transport a `GWFDeriv` proof tree along multiset equalities on the antecedent and
succedent. -/
def cast {Γ Γ' Δ Δ' : Multiset (SeqForm V)} (hΓ : Γ = Γ') (hΔ : Δ = Δ')
    (d : GWFDeriv Γ Δ) : GWFDeriv Γ' Δ' :=
  hΓ ▸ hΔ ▸ d

/-- Casting along reflexive equalities is the identity. -/
@[simp] theorem cast_rfl {Γ Δ : Multiset (SeqForm V)} (d : GWFDeriv Γ Δ) :
    d.cast rfl rfl = d := rfl

/-- Composing two `GWFDeriv.cast` transports yields a single `GWFDeriv.cast`. -/
@[simp] theorem cast_cast {Γ₁ Γ₂ Γ₃ Δ₁ Δ₂ Δ₃ : Multiset (SeqForm V)}
    (hΓ₁ : Γ₁ = Γ₂) (hΔ₁ : Δ₁ = Δ₂) (hΓ₂ : Γ₂ = Γ₃) (hΔ₂ : Δ₂ = Δ₃)
    (d : GWFDeriv Γ₁ Δ₁) :
    (d.cast hΓ₁ hΔ₁).cast hΓ₂ hΔ₂ = d.cast (hΓ₁.trans hΓ₂) (hΔ₁.trans hΔ₂) := by
  cases hΓ₁; cases hΔ₁; rfl

/-- Height of a `GWFDeriv` proof tree, defined as the maximum number of successive rule
applications with initial sequents having height `0`. -/
def height : {Γ Δ : Multiset (SeqForm V)} → GWFDeriv Γ Δ → ℕ
  | _, _, .id _ _ _ => 0
  | _, _, .botL _ _ => 0
  | _, _, .andL _ _ _ _ d => d.height + 1
  | _, _, .andR _ _ _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | _, _, .orL _ _ _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | _, _, .orR _ _ _ _ d => d.height + 1
  | _, _, .matImpL _ _ _ _ d₁ d₂ => max d₁.height d₂.height + 1
  | _, _, .matImpR _ _ _ _ d => d.height + 1
  | _, _, .impLR _ _ _ _ _ _ d => d.height + 1
  | _, _, .impR _ _ _ _ d => d.height + 1

/-- Height of `GWFDeriv.id` is `0`. -/
@[simp] theorem height_id (p : V) (Γ Δ : Multiset (SeqForm V)) : (id p Γ Δ).height = 0 := rfl
/-- Height of `GWFDeriv.botL` is `0`. -/
@[simp] theorem height_botL (Γ Δ : Multiset (SeqForm V)) : (botL Γ Δ).height = 0 := rfl
/-- Height of `GWFDeriv.andL` is `d.height + 1`. -/
@[simp] theorem height_andL (X Y : SeqForm V) (Γ Δ : Multiset (SeqForm V))
    (d : GWFDeriv (X ::ₘ Y ::ₘ Γ) Δ) : (andL X Y Γ Δ d).height = d.height + 1 := rfl
/-- Height of `GWFDeriv.andR` is `max d₁.height d₂.height + 1`. -/
@[simp] theorem height_andR (X Y : SeqForm V) (Γ Δ : Multiset (SeqForm V))
    (d₁ : GWFDeriv Γ (X ::ₘ Δ)) (d₂ : GWFDeriv Γ (Y ::ₘ Δ)) :
    (andR X Y Γ Δ d₁ d₂).height = max d₁.height d₂.height + 1 := rfl
/-- Height of `GWFDeriv.orL` is `max d₁.height d₂.height + 1`. -/
@[simp] theorem height_orL (X Y : SeqForm V) (Γ Δ : Multiset (SeqForm V))
    (d₁ : GWFDeriv (X ::ₘ Γ) Δ) (d₂ : GWFDeriv (Y ::ₘ Γ) Δ) :
    (orL X Y Γ Δ d₁ d₂).height = max d₁.height d₂.height + 1 := rfl
/-- Height of `GWFDeriv.orR` is `d.height + 1`. -/
@[simp] theorem height_orR (X Y : SeqForm V) (Γ Δ : Multiset (SeqForm V))
    (d : GWFDeriv Γ (X ::ₘ Y ::ₘ Δ)) : (orR X Y Γ Δ d).height = d.height + 1 := rfl
/-- Height of `GWFDeriv.matImpL` is `max d₁.height d₂.height + 1`. -/
@[simp] theorem height_matImpL (A B : WFForm V) (Γ Δ : Multiset (SeqForm V))
    (d₁ : GWFDeriv Γ (A.toSeqForm ::ₘ Δ)) (d₂ : GWFDeriv (B.toSeqForm ::ₘ Γ) Δ) :
    (matImpL A B Γ Δ d₁ d₂).height = max d₁.height d₂.height + 1 := rfl
/-- Height of `GWFDeriv.matImpR` is `d.height + 1`. -/
@[simp] theorem height_matImpR (A B : WFForm V) (Γ Δ : Multiset (SeqForm V))
    (d : GWFDeriv (A.toSeqForm ::ₘ Γ) (B.toSeqForm ::ₘ Δ)) :
    (matImpR A B Γ Δ d).height = d.height + 1 := rfl
/-- Height of `GWFDeriv.impLR` is `d.height + 1`. -/
@[simp] theorem height_impLR (C D A B : WFForm V) (Γ Δ : Multiset (SeqForm V))
    (d : GWFDeriv (SeqForm.matImp C D ::ₘ A.toSeqForm ::ₘ ∅) (B.toSeqForm ::ₘ ∅)) :
    (impLR C D A B Γ Δ d).height = d.height + 1 := rfl
/-- Height of `GWFDeriv.impR` is `d.height + 1`. -/
@[simp] theorem height_impR (A B : WFForm V) (Γ Δ : Multiset (SeqForm V))
    (d : GWFDeriv (A.toSeqForm ::ₘ ∅) (B.toSeqForm ::ₘ ∅)) :
    (impR A B Γ Δ d).height = d.height + 1 := rfl
/-- `GWFDeriv.cast` preserves proof-tree height. -/
@[simp] theorem height_cast {Γ Γ' Δ Δ' : Multiset (SeqForm V)} (hΓ : Γ = Γ') (hΔ : Δ = Δ')
    (d : GWFDeriv Γ Δ) : (d.cast hΓ hΔ).height = d.height := by
  cases hΓ; cases hΔ; rfl

end GWFDeriv

/-- Bounded-height derivability $\vdash_n \Gamma \Rightarrow \Delta$ in $\mathsf{GWF_{N_2}}$:
existence of a derivation of height at most `n`. -/
def GWFProvesAt {V : Type u} (n : ℕ) (Γ Δ : Multiset (SeqForm V)) : Prop :=
  ∃ d : GWFDeriv Γ Δ, d.height ≤ n

/-- Definitional expansion of `GWFProvesAt`. -/
lemma gwfProvesAt_def {V : Type u} (n : ℕ) (Γ Δ : Multiset (SeqForm V)) :
    GWFProvesAt n Γ Δ = ∃ d : GWFDeriv Γ Δ, d.height ≤ n := rfl

/-- Characterization of `GWFProvesAt`. -/
@[simp, grind =] theorem gwfProvesAt_iff {V : Type u} {n : ℕ} {Γ Δ : Multiset (SeqForm V)} :
    GWFProvesAt n Γ Δ ↔ ∃ d : GWFDeriv Γ Δ, d.height ≤ n := Iff.rfl

/-- Derivability $\vdash \Gamma \Rightarrow \Delta$ in $\mathsf{GWF_{N_2}}$. -/
def GWFProves {V : Type u} (Γ Δ : Multiset (SeqForm V)) : Prop := Nonempty (GWFDeriv Γ Δ)

/-- Definitional expansion of `GWFProves`. -/
lemma gwfProves_def {V : Type u} (Γ Δ : Multiset (SeqForm V)) :
    GWFProves Γ Δ = Nonempty (GWFDeriv Γ Δ) := rfl

/-- Characterization of `GWFProves`. -/
@[simp, grind =] theorem gwfProves_iff {V : Type u} {Γ Δ : Multiset (SeqForm V)} :
    GWFProves Γ Δ ↔ Nonempty (GWFDeriv Γ Δ) := Iff.rfl

/-- Monotonicity of bounded-height derivability in the height bound `n`. -/
theorem GWFProvesAt.mono {V : Type u} {m n : ℕ} (hmn : m ≤ n) {Γ Δ : Multiset (SeqForm V)}
    (h : GWFProvesAt m Γ Δ) : GWFProvesAt n Γ Δ :=
  let ⟨d, hd⟩ := h; ⟨d, hd.trans hmn⟩

/-- Bounded-height derivability implies unrestricted derivability. -/
theorem GWFProvesAt.toGWFProves {V : Type u} {n : ℕ} {Γ Δ : Multiset (SeqForm V)}
    (h : GWFProvesAt n Γ Δ) : GWFProves Γ Δ := ⟨h.choose⟩

/-- Unrestricted derivability is equivalent to bounded-height derivability for some bound `n`. -/
theorem gwfProves_iff_exists_provesAt {V : Type u} {Γ Δ : Multiset (SeqForm V)} :
    GWFProves Γ Δ ↔ ∃ n : ℕ, GWFProvesAt n Γ Δ :=
  ⟨fun ⟨d⟩ ↦ ⟨d.height, d, le_rfl⟩, fun ⟨_, h⟩ ↦ h.toGWFProves⟩

namespace GWFDeriv

variable {V : Type u}

/-! ### Generalized Identity -/

/-- Generalized identity $X, \Gamma \Rightarrow \Delta, X$ is derivable in $\mathsf{GWF_{N_2}}$ for
every formula $X \in \mathsf{Frm_2}$ and arbitrary side multisets $\Gamma, \Delta$. -/
def idGeneral : (X : SeqForm V) → (Γ Δ : Multiset (SeqForm V)) →
    GWFDeriv (X ::ₘ Γ) (X ::ₘ Δ)
  | .var p, Γ, Δ => id p Γ Δ
  | .bot, Γ, Δ => botL Γ (.bot ::ₘ Δ)
  | .and Y Z, Γ, Δ =>
    have h₁ : GWFDeriv (Y ::ₘ Z ::ₘ Γ) (Y ::ₘ Δ) := idGeneral Y (Z ::ₘ Γ) Δ
    have h₂ : GWFDeriv (Y ::ₘ Z ::ₘ Γ) (Z ::ₘ Δ) :=
      cast (Multiset.cons_swap Z Y Γ) rfl (idGeneral Z (Y ::ₘ Γ) Δ)
    andL Y Z Γ (Y.and Z ::ₘ Δ) (andR Y Z (Y ::ₘ Z ::ₘ Γ) Δ h₁ h₂)
  | .or Y Z, Γ, Δ =>
    have h₁ : GWFDeriv (Y ::ₘ Γ) (Y ::ₘ Z ::ₘ Δ) := idGeneral Y Γ (Z ::ₘ Δ)
    have h₂ : GWFDeriv (Z ::ₘ Γ) (Y ::ₘ Z ::ₘ Δ) :=
      cast rfl (Multiset.cons_swap Z Y Δ) (idGeneral Z Γ (Y ::ₘ Δ))
    orR Y Z (Y.or Z ::ₘ Γ) Δ (orL Y Z Γ (Y ::ₘ Z ::ₘ Δ) h₁ h₂)
  | .matImp A B, Γ, Δ =>
    have h₁ : GWFDeriv (A.toSeqForm ::ₘ Γ) (A.toSeqForm ::ₘ B.toSeqForm ::ₘ Δ) :=
      idGeneral A.toSeqForm Γ (B.toSeqForm ::ₘ Δ)
    have h₂ : GWFDeriv (B.toSeqForm ::ₘ A.toSeqForm ::ₘ Γ) (B.toSeqForm ::ₘ Δ) :=
      idGeneral B.toSeqForm (A.toSeqForm ::ₘ Γ) Δ
    have h₃ : GWFDeriv (A.toSeqForm ::ₘ SeqForm.matImp A B ::ₘ Γ) (B.toSeqForm ::ₘ Δ) :=
      cast (Multiset.cons_swap (SeqForm.matImp A B) A.toSeqForm Γ) rfl
        (matImpL A B (A.toSeqForm ::ₘ Γ) (B.toSeqForm ::ₘ Δ) h₁ h₂)
    matImpR A B (SeqForm.matImp A B ::ₘ Γ) Δ h₃
  | .imp A B, Γ, Δ =>
    have h₁ : GWFDeriv (A.toSeqForm ::ₘ ∅) (A.toSeqForm ::ₘ B.toSeqForm ::ₘ ∅) :=
      idGeneral A.toSeqForm ∅ (B.toSeqForm ::ₘ ∅)
    have h₂ : GWFDeriv (B.toSeqForm ::ₘ A.toSeqForm ::ₘ ∅) (B.toSeqForm ::ₘ ∅) :=
      idGeneral B.toSeqForm (A.toSeqForm ::ₘ ∅) ∅
    impLR A B A B Γ Δ (matImpL A B (A.toSeqForm ::ₘ ∅) (B.toSeqForm ::ₘ ∅) h₁ h₂)
termination_by X => X.weight
decreasing_by
  all_goals simp only [SeqForm.weight_and, SeqForm.weight_or, SeqForm.weight_matImp,
    SeqForm.weight_imp, SeqForm.weight_toSeqForm]; omega

/-! ### Height-Preserving Weakening -/

/-- Height-preserving left weakening: from $\Gamma \Rightarrow \Delta$ derive
$D, \Gamma \Rightarrow \Delta$. -/
def weakenL (D : SeqForm V) {Γ Δ : Multiset (SeqForm V)} :
    GWFDeriv Γ Δ → GWFDeriv (D ::ₘ Γ) Δ
  | .id p Γ' Δ' => (id p (D ::ₘ Γ') Δ').cast (Multiset.cons_swap (.var p) D Γ') rfl
  | .botL Γ' Δ' => (botL (D ::ₘ Γ') Δ').cast (Multiset.cons_swap .bot D Γ') rfl
  | .andL X Y Γ' Δ' d =>
    have d' := (d.weakenL D).cast
      (by rw [Multiset.cons_swap D X, Multiset.cons_swap D Y]) rfl
    (andL X Y (D ::ₘ Γ') Δ' d').cast (Multiset.cons_swap (X.and Y) D Γ') rfl
  | .andR X Y Γ' Δ' d₁ d₂ => andR X Y (D ::ₘ Γ') Δ' (d₁.weakenL D) (d₂.weakenL D)
  | .orL X Y Γ' Δ' d₁ d₂ =>
    have d₁' := (d₁.weakenL D).cast (Multiset.cons_swap D X Γ') rfl
    have d₂' := (d₂.weakenL D).cast (Multiset.cons_swap D Y Γ') rfl
    (orL X Y (D ::ₘ Γ') Δ' d₁' d₂').cast (Multiset.cons_swap (X.or Y) D Γ') rfl
  | .orR X Y Γ' Δ' d => orR X Y (D ::ₘ Γ') Δ' (d.weakenL D)
  | .matImpL A B Γ' Δ' d₁ d₂ =>
    have d₂' := (d₂.weakenL D).cast (Multiset.cons_swap D B.toSeqForm Γ') rfl
    (matImpL A B (D ::ₘ Γ') Δ' (d₁.weakenL D) d₂').cast
      (Multiset.cons_swap (SeqForm.matImp A B) D Γ') rfl
  | .matImpR A B Γ' Δ' d =>
    have d' := (d.weakenL D).cast (Multiset.cons_swap D A.toSeqForm Γ') rfl
    matImpR A B (D ::ₘ Γ') Δ' d'
  | .impLR C D' A B Γ' Δ' d =>
    (impLR C D' A B (D ::ₘ Γ') Δ' d).cast (Multiset.cons_swap (SeqForm.imp C D') D Γ') rfl
  | .impR A B Γ' Δ' d => impR A B (D ::ₘ Γ') Δ' d

/-- `GWFDeriv.weakenL` strictly preserves proof-tree height. -/
@[simp] theorem height_weakenL (D : SeqForm V) {Γ Δ : Multiset (SeqForm V)}
    (d : GWFDeriv Γ Δ) : (d.weakenL D).height = d.height := by
  induction d <;> simp [weakenL, *]

/-- Height-preserving right weakening: from $\Gamma \Rightarrow \Delta$ derive
$\Gamma \Rightarrow \Delta, D$. -/
def weakenR (D : SeqForm V) {Γ Δ : Multiset (SeqForm V)} :
    GWFDeriv Γ Δ → GWFDeriv Γ (D ::ₘ Δ)
  | .id p Γ' Δ' => (id p Γ' (D ::ₘ Δ')).cast rfl (Multiset.cons_swap (.var p) D Δ')
  | .botL Γ' Δ' => botL Γ' (D ::ₘ Δ')
  | .andL X Y Γ' Δ' d => andL X Y Γ' (D ::ₘ Δ') (d.weakenR D)
  | .andR X Y Γ' Δ' d₁ d₂ =>
    have d₁' := (d₁.weakenR D).cast rfl (Multiset.cons_swap D X Δ')
    have d₂' := (d₂.weakenR D).cast rfl (Multiset.cons_swap D Y Δ')
    (andR X Y Γ' (D ::ₘ Δ') d₁' d₂').cast rfl (Multiset.cons_swap (X.and Y) D Δ')
  | .orL X Y Γ' Δ' d₁ d₂ => orL X Y Γ' (D ::ₘ Δ') (d₁.weakenR D) (d₂.weakenR D)
  | .orR X Y Γ' Δ' d =>
    have d' := (d.weakenR D).cast rfl
      (by rw [Multiset.cons_swap D X, Multiset.cons_swap D Y])
    (orR X Y Γ' (D ::ₘ Δ') d').cast rfl (Multiset.cons_swap (X.or Y) D Δ')
  | .matImpL A B Γ' Δ' d₁ d₂ =>
    have d₁' := (d₁.weakenR D).cast rfl (Multiset.cons_swap D A.toSeqForm Δ')
    matImpL A B Γ' (D ::ₘ Δ') d₁' (d₂.weakenR D)
  | .matImpR A B Γ' Δ' d =>
    have d' := (d.weakenR D).cast rfl (Multiset.cons_swap D B.toSeqForm Δ')
    (matImpR A B Γ' (D ::ₘ Δ') d').cast rfl
      (Multiset.cons_swap (SeqForm.matImp A B) D Δ')
  | .impLR C D' A B Γ' Δ' d =>
    (impLR C D' A B Γ' (D ::ₘ Δ') d).cast rfl (Multiset.cons_swap (SeqForm.imp A B) D Δ')
  | .impR A B Γ' Δ' d =>
    (impR A B Γ' (D ::ₘ Δ') d).cast rfl (Multiset.cons_swap (SeqForm.imp A B) D Δ')

/-- `GWFDeriv.weakenR` strictly preserves proof-tree height. -/
@[simp] theorem height_weakenR (D : SeqForm V) {Γ Δ : Multiset (SeqForm V)}
    (d : GWFDeriv Γ Δ) : (d.weakenR D).height = d.height := by
  induction d <;> simp [weakenR, *]

/-- Height-preserving multiset left weakening: from $\Gamma \Rightarrow \Delta$ derive
$\Xi, \Gamma \Rightarrow \Delta$. -/
def weakenLMultiset (Ξ : Multiset (SeqForm V)) {Γ Δ : Multiset (SeqForm V)} :
    GWFDeriv Γ Δ → GWFDeriv (Ξ + Γ) Δ
  | .id p Γ' Δ' => (id p (Ξ + Γ') Δ').cast (Multiset.add_cons (.var p) Ξ Γ').symm rfl
  | .botL Γ' Δ' => (botL (Ξ + Γ') Δ').cast (Multiset.add_cons .bot Ξ Γ').symm rfl
  | .andL X Y Γ' Δ' d =>
    have d' := (d.weakenLMultiset Ξ).cast
      (by rw [Multiset.add_cons, Multiset.add_cons]) rfl
    (andL X Y (Ξ + Γ') Δ' d').cast (Multiset.add_cons (X.and Y) Ξ Γ').symm rfl
  | .andR X Y Γ' Δ' d₁ d₂ =>
    andR X Y (Ξ + Γ') Δ' (d₁.weakenLMultiset Ξ) (d₂.weakenLMultiset Ξ)
  | .orL X Y Γ' Δ' d₁ d₂ =>
    have d₁' := (d₁.weakenLMultiset Ξ).cast (Multiset.add_cons X Ξ Γ') rfl
    have d₂' := (d₂.weakenLMultiset Ξ).cast (Multiset.add_cons Y Ξ Γ') rfl
    (orL X Y (Ξ + Γ') Δ' d₁' d₂').cast (Multiset.add_cons (X.or Y) Ξ Γ').symm rfl
  | .orR X Y Γ' Δ' d => orR X Y (Ξ + Γ') Δ' (d.weakenLMultiset Ξ)
  | .matImpL A B Γ' Δ' d₁ d₂ =>
    have d₂' := (d₂.weakenLMultiset Ξ).cast (Multiset.add_cons B.toSeqForm Ξ Γ') rfl
    (matImpL A B (Ξ + Γ') Δ' (d₁.weakenLMultiset Ξ) d₂').cast
      (Multiset.add_cons (SeqForm.matImp A B) Ξ Γ').symm rfl
  | .matImpR A B Γ' Δ' d =>
    have d' := (d.weakenLMultiset Ξ).cast (Multiset.add_cons A.toSeqForm Ξ Γ') rfl
    matImpR A B (Ξ + Γ') Δ' d'
  | .impLR C D' A B Γ' Δ' d =>
    (impLR C D' A B (Ξ + Γ') Δ' d).cast
      (Multiset.add_cons (SeqForm.imp C D') Ξ Γ').symm rfl
  | .impR A B Γ' Δ' d => impR A B (Ξ + Γ') Δ' d

/-- `GWFDeriv.weakenLMultiset` strictly preserves proof-tree height. -/
@[simp] theorem height_weakenLMultiset (Ξ : Multiset (SeqForm V)) {Γ Δ : Multiset (SeqForm V)}
    (d : GWFDeriv Γ Δ) : (d.weakenLMultiset Ξ).height = d.height := by
  induction d <;> simp [weakenLMultiset, *]

/-- Height-preserving multiset right weakening: from $\Gamma \Rightarrow \Delta$ derive
$\Gamma \Rightarrow \Xi, \Delta$. -/
def weakenRMultiset (Ξ : Multiset (SeqForm V)) {Γ Δ : Multiset (SeqForm V)} :
    GWFDeriv Γ Δ → GWFDeriv Γ (Ξ + Δ)
  | .id p Γ' Δ' => (id p Γ' (Ξ + Δ')).cast rfl (Multiset.add_cons (.var p) Ξ Δ').symm
  | .botL Γ' Δ' => botL Γ' (Ξ + Δ')
  | .andL X Y Γ' Δ' d => andL X Y Γ' (Ξ + Δ') (d.weakenRMultiset Ξ)
  | .andR X Y Γ' Δ' d₁ d₂ =>
    have d₁' := (d₁.weakenRMultiset Ξ).cast rfl (Multiset.add_cons X Ξ Δ')
    have d₂' := (d₂.weakenRMultiset Ξ).cast rfl (Multiset.add_cons Y Ξ Δ')
    (andR X Y Γ' (Ξ + Δ') d₁' d₂').cast rfl (Multiset.add_cons (X.and Y) Ξ Δ').symm
  | .orL X Y Γ' Δ' d₁ d₂ =>
    orL X Y Γ' (Ξ + Δ') (d₁.weakenRMultiset Ξ) (d₂.weakenRMultiset Ξ)
  | .orR X Y Γ' Δ' d =>
    have d' := (d.weakenRMultiset Ξ).cast rfl
      (by rw [Multiset.add_cons, Multiset.add_cons])
    (orR X Y Γ' (Ξ + Δ') d').cast rfl (Multiset.add_cons (X.or Y) Ξ Δ').symm
  | .matImpL A B Γ' Δ' d₁ d₂ =>
    have d₁' := (d₁.weakenRMultiset Ξ).cast rfl (Multiset.add_cons A.toSeqForm Ξ Δ')
    matImpL A B Γ' (Ξ + Δ') d₁' (d₂.weakenRMultiset Ξ)
  | .matImpR A B Γ' Δ' d =>
    have d' := (d.weakenRMultiset Ξ).cast rfl (Multiset.add_cons B.toSeqForm Ξ Δ')
    (matImpR A B Γ' (Ξ + Δ') d').cast rfl
      (Multiset.add_cons (SeqForm.matImp A B) Ξ Δ').symm
  | .impLR C D' A B Γ' Δ' d =>
    (impLR C D' A B Γ' (Ξ + Δ') d).cast rfl
      (Multiset.add_cons (SeqForm.imp A B) Ξ Δ').symm
  | .impR A B Γ' Δ' d =>
    (impR A B Γ' (Ξ + Δ') d).cast rfl (Multiset.add_cons (SeqForm.imp A B) Ξ Δ').symm

/-- `GWFDeriv.weakenRMultiset` strictly preserves proof-tree height. -/
@[simp] theorem height_weakenRMultiset (Ξ : Multiset (SeqForm V)) {Γ Δ : Multiset (SeqForm V)}
    (d : GWFDeriv Γ Δ) : (d.weakenRMultiset Ξ).height = d.height := by
  induction d <;> simp [weakenRMultiset, *]

end GWFDeriv

/-- Generalized identity $X, \Gamma \Rightarrow \Delta, X$ is derivable in $\mathsf{GWF_{N_2}}$. -/
theorem gwfProves_idGeneral {V : Type u} (X : SeqForm V) (Γ Δ : Multiset (SeqForm V)) :
    GWFProves (X ::ₘ Γ) (X ::ₘ Δ) :=
  ⟨GWFDeriv.idGeneral X Γ Δ⟩

/-- Height-preserving left weakening for `GWFProvesAt`. -/
theorem GWFProvesAt.weakenL {V : Type u} (D : SeqForm V) {n : ℕ}
    {Γ Δ : Multiset (SeqForm V)} (h : GWFProvesAt n Γ Δ) : GWFProvesAt n (D ::ₘ Γ) Δ :=
  let ⟨d, hd⟩ := h; ⟨d.weakenL D, (d.height_weakenL D).trans_le hd⟩

/-- Height-preserving right weakening for `GWFProvesAt`. -/
theorem GWFProvesAt.weakenR {V : Type u} (D : SeqForm V) {n : ℕ}
    {Γ Δ : Multiset (SeqForm V)} (h : GWFProvesAt n Γ Δ) : GWFProvesAt n Γ (D ::ₘ Δ) :=
  let ⟨d, hd⟩ := h; ⟨d.weakenR D, (d.height_weakenR D).trans_le hd⟩

/-- Height-preserving multiset left weakening for `GWFProvesAt`. -/
theorem GWFProvesAt.weakenLMultiset {V : Type u} (Ξ : Multiset (SeqForm V)) {n : ℕ}
    {Γ Δ : Multiset (SeqForm V)} (h : GWFProvesAt n Γ Δ) : GWFProvesAt n (Ξ + Γ) Δ :=
  let ⟨d, hd⟩ := h; ⟨d.weakenLMultiset Ξ, (d.height_weakenLMultiset Ξ).trans_le hd⟩

/-- Height-preserving multiset right weakening for `GWFProvesAt`. -/
theorem GWFProvesAt.weakenRMultiset {V : Type u} (Ξ : Multiset (SeqForm V)) {n : ℕ}
    {Γ Δ : Multiset (SeqForm V)} (h : GWFProvesAt n Γ Δ) : GWFProvesAt n Γ (Ξ + Δ) :=
  let ⟨d, hd⟩ := h; ⟨d.weakenRMultiset Ξ, (d.height_weakenRMultiset Ξ).trans_le hd⟩

/-! ### Height-Preserving Invertibility -/

private lemma cons_cons_swap {α : Type u} (a b c : α) (s : Multiset α) :
    a ::ₘ b ::ₘ c ::ₘ s = c ::ₘ a ::ₘ b ::ₘ s := by
  rw [Multiset.cons_swap b c, Multiset.cons_swap a c]

private lemma cons_cons_swap_symm {α : Type u} (a b c : α) (s : Multiset α) :
    c ::ₘ a ::ₘ b ::ₘ s = a ::ₘ b ::ₘ c ::ₘ s :=
  (cons_cons_swap a b c s).symm

private lemma cons_eq_cons_cases {α : Type u} {a b : α} {s t : Multiset α}
    (h : a ::ₘ s = b ::ₘ t) :
    (a = b ∧ s = t) ∨ (∃ u, s = b ::ₘ u ∧ t = a ::ₘ u) :=
  (Multiset.cons_eq_cons.mp h).imp_right fun ⟨_, h'⟩ ↦ h'

private lemma cons_eq_cons_of_ne {α : Type u} {a b : α} {s t : Multiset α}
    (hne : a ≠ b) (h : a ::ₘ s = b ::ₘ t) :
    ∃ u, s = b ::ₘ u ∧ t = a ::ₘ u :=
  (cons_eq_cons_cases h).resolve_left fun ⟨hab, _⟩ ↦ hne hab

namespace GWFDeriv

variable {V : Type u}

private theorem invAndL_aux {X Y : SeqForm V} {Γ Δ : Multiset (SeqForm V)}
    (d : GWFDeriv Γ Δ) :
    ∀ {Γ' : Multiset (SeqForm V)}, Γ = X.and Y ::ₘ Γ' →
      ∃ d' : GWFDeriv (X ::ₘ Y ::ₘ Γ') Δ, d'.height ≤ d.height := by
  induction d with
  | id p Γ₀ Δ₀ =>
    intro Γ' hΓ; obtain ⟨u, _, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΓ
    exact ⟨(id p (X ::ₘ Y ::ₘ u) Δ₀).cast (cons_cons_swap_symm X Y (.var p) u) rfl, by simp⟩
  | botL Γ₀ Δ₀ =>
    intro Γ' hΓ; obtain ⟨u, _, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΓ
    exact ⟨(botL (X ::ₘ Y ::ₘ u) Δ₀).cast (cons_cons_swap_symm X Y .bot u) rfl, by simp⟩
  | andL X₀ Y₀ Γ₀ Δ₀ d₁ ih =>
    intro Γ' hΓ
    rcases cons_eq_cons_cases hΓ with ⟨h, rfl⟩ | ⟨u, rfl, rfl⟩
    · cases h; exact ⟨d₁, Nat.le_succ _⟩
    · obtain ⟨d₁', hd₁'⟩ := ih (cons_cons_swap X₀ Y₀ (X.and Y) u)
      exact ⟨(andL X₀ Y₀ (X ::ₘ Y ::ₘ u) Δ₀
        (d₁'.cast (by rw [cons_cons_swap X Y X₀, cons_cons_swap X Y Y₀]) rfl)).cast
        (cons_cons_swap_symm X Y (X₀.and Y₀) u) rfl, by simpa using Nat.succ_le_succ hd₁'⟩
  | andR X₀ Y₀ Γ₀ Δ₀ d₁ d₂ ih₁ ih₂ =>
    intro Γ' hΓ; obtain ⟨d₁', hd₁'⟩ := ih₁ hΓ; obtain ⟨d₂', hd₂'⟩ := ih₂ hΓ
    exact ⟨andR X₀ Y₀ (X ::ₘ Y ::ₘ Γ') Δ₀ d₁' d₂', by simp; omega⟩
  | orL X₀ Y₀ Γ₀ Δ₀ d₁ d₂ ih₁ ih₂ =>
    intro Γ' hΓ; obtain ⟨u, rfl, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΓ
    obtain ⟨d₁', hd₁'⟩ := ih₁ (Multiset.cons_swap X₀ (X.and Y) u)
    obtain ⟨d₂', hd₂'⟩ := ih₂ (Multiset.cons_swap Y₀ (X.and Y) u)
    exact ⟨(orL X₀ Y₀ (X ::ₘ Y ::ₘ u) Δ₀ (d₁'.cast (cons_cons_swap X Y X₀ u) rfl)
      (d₂'.cast (cons_cons_swap X Y Y₀ u) rfl)).cast
      (cons_cons_swap_symm X Y (X₀.or Y₀) u) rfl, by simp; omega⟩
  | orR X₀ Y₀ Γ₀ Δ₀ d₁ ih =>
    intro Γ' hΓ; obtain ⟨d₁', hd₁'⟩ := ih hΓ
    exact ⟨orR X₀ Y₀ (X ::ₘ Y ::ₘ Γ') Δ₀ d₁', by simpa using Nat.succ_le_succ hd₁'⟩
  | matImpL A B Γ₀ Δ₀ d₁ d₂ ih₁ ih₂ =>
    intro Γ' hΓ; obtain ⟨u, rfl, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΓ
    obtain ⟨d₁', hd₁'⟩ := ih₁ rfl
    obtain ⟨d₂', hd₂'⟩ := ih₂ (Multiset.cons_swap B.toSeqForm (X.and Y) u)
    exact ⟨(matImpL A B (X ::ₘ Y ::ₘ u) Δ₀ d₁'
      (d₂'.cast (cons_cons_swap X Y B.toSeqForm u) rfl)).cast
      (cons_cons_swap_symm X Y (SeqForm.matImp A B) u) rfl, by simp; omega⟩
  | matImpR A B Γ₀ Δ₀ d₁ ih =>
    intro Γ' hΓ; subst hΓ
    obtain ⟨d₁', hd₁'⟩ := ih (Multiset.cons_swap A.toSeqForm (X.and Y) Γ')
    exact ⟨matImpR A B (X ::ₘ Y ::ₘ Γ') Δ₀
      (d₁'.cast (cons_cons_swap X Y A.toSeqForm Γ') rfl), by simpa using Nat.succ_le_succ hd₁'⟩
  | impLR C D A B Γ₀ Δ₀ d₁ =>
    intro Γ' hΓ; obtain ⟨u, _, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΓ
    exact ⟨(impLR C D A B (X ::ₘ Y ::ₘ u) Δ₀ d₁).cast
      (cons_cons_swap_symm X Y (SeqForm.imp C D) u) rfl, by simp⟩
  | impR A B Γ₀ Δ₀ d₁ =>
    intro Γ' hΓ; exact ⟨impR A B (X ::ₘ Y ::ₘ Γ') Δ₀ d₁, by simp⟩

/-- Height-preserving invertibility of $(L_\wedge)$: from $X \wedge Y, \Gamma \Rightarrow \Delta$
obtain $X, Y, \Gamma \Rightarrow \Delta$ with at most the same height. -/
theorem invAndL {X Y : SeqForm V} {Γ Δ : Multiset (SeqForm V)}
    (d : GWFDeriv (X.and Y ::ₘ Γ) Δ) :
    ∃ d' : GWFDeriv (X ::ₘ Y ::ₘ Γ) Δ, d'.height ≤ d.height :=
  invAndL_aux d rfl

private theorem invAndR_aux {X Y Z : SeqForm V} (hZ : Z = X ∨ Z = Y)
    {Γ Δ : Multiset (SeqForm V)} (d : GWFDeriv Γ Δ) :
    ∀ {Δ' : Multiset (SeqForm V)}, Δ = X.and Y ::ₘ Δ' →
      ∃ d' : GWFDeriv Γ (Z ::ₘ Δ'), d'.height ≤ d.height := by
  induction d with
  | id p Γ₀ Δ₀ =>
    intro Δ' hΔ; obtain ⟨u, _, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΔ
    exact ⟨(id p Γ₀ (Z ::ₘ u)).cast rfl (Multiset.cons_swap (.var p) Z u), by simp⟩
  | botL Γ₀ Δ₀ =>
    intro Δ' _; exact ⟨botL Γ₀ (Z ::ₘ Δ'), by simp⟩
  | andL X₀ Y₀ Γ₀ Δ₀ d₁ ih =>
    intro Δ' hΔ; obtain ⟨d₁', hd₁'⟩ := ih hΔ
    exact ⟨andL X₀ Y₀ Γ₀ (Z ::ₘ Δ') d₁', by simpa using Nat.succ_le_succ hd₁'⟩
  | andR X₀ Y₀ Γ₀ Δ₀ d₁ d₂ ih₁ ih₂ =>
    intro Δ' hΔ
    rcases cons_eq_cons_cases hΔ with ⟨h, rfl⟩ | ⟨u, rfl, rfl⟩
    · cases h
      rcases hZ with rfl | rfl
      · exact ⟨d₁, by simp; omega⟩
      · exact ⟨d₂, by simp; omega⟩
    · obtain ⟨d₁', hd₁'⟩ := ih₁ (Multiset.cons_swap X₀ (X.and Y) u)
      obtain ⟨d₂', hd₂'⟩ := ih₂ (Multiset.cons_swap Y₀ (X.and Y) u)
      exact ⟨(andR X₀ Y₀ Γ₀ (Z ::ₘ u) (d₁'.cast rfl (Multiset.cons_swap Z X₀ u))
        (d₂'.cast rfl (Multiset.cons_swap Z Y₀ u))).cast rfl
        (Multiset.cons_swap (X₀.and Y₀) Z u), by simp; omega⟩
  | orL X₀ Y₀ Γ₀ Δ₀ d₁ d₂ ih₁ ih₂ =>
    intro Δ' hΔ; obtain ⟨d₁', hd₁'⟩ := ih₁ hΔ; obtain ⟨d₂', hd₂'⟩ := ih₂ hΔ
    exact ⟨orL X₀ Y₀ Γ₀ (Z ::ₘ Δ') d₁' d₂', by simp; omega⟩
  | orR X₀ Y₀ Γ₀ Δ₀ d₁ ih =>
    intro Δ' hΔ; obtain ⟨u, rfl, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΔ
    obtain ⟨d₁', hd₁'⟩ := ih (cons_cons_swap X₀ Y₀ (X.and Y) u)
    exact ⟨(orR X₀ Y₀ Γ₀ (Z ::ₘ u) (d₁'.cast rfl (cons_cons_swap_symm X₀ Y₀ Z u))).cast rfl
      (Multiset.cons_swap (X₀.or Y₀) Z u), by simpa using Nat.succ_le_succ hd₁'⟩
  | matImpL A B Γ₀ Δ₀ d₁ d₂ ih₁ ih₂ =>
    intro Δ' hΔ; subst hΔ
    obtain ⟨d₁', hd₁'⟩ := ih₁ (Multiset.cons_swap A.toSeqForm (X.and Y) Δ')
    obtain ⟨d₂', hd₂'⟩ := ih₂ rfl
    exact ⟨matImpL A B Γ₀ (Z ::ₘ Δ')
      (d₁'.cast rfl (Multiset.cons_swap Z A.toSeqForm Δ')) d₂', by simp; omega⟩
  | matImpR A B Γ₀ Δ₀ d₁ ih =>
    intro Δ' hΔ; obtain ⟨u, rfl, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΔ
    obtain ⟨d₁', hd₁'⟩ := ih (Multiset.cons_swap B.toSeqForm (X.and Y) u)
    exact ⟨(matImpR A B Γ₀ (Z ::ₘ u)
      (d₁'.cast rfl (Multiset.cons_swap Z B.toSeqForm u))).cast rfl
      (Multiset.cons_swap (SeqForm.matImp A B) Z u), by simpa using Nat.succ_le_succ hd₁'⟩
  | impLR C D A B Γ₀ Δ₀ d₁ =>
    intro Δ' hΔ; obtain ⟨u, _, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΔ
    exact ⟨(impLR C D A B Γ₀ (Z ::ₘ u) d₁).cast rfl
      (Multiset.cons_swap (SeqForm.imp A B) Z u), by simp⟩
  | impR A B Γ₀ Δ₀ d₁ =>
    intro Δ' hΔ; obtain ⟨u, _, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΔ
    exact ⟨(impR A B Γ₀ (Z ::ₘ u) d₁).cast rfl
      (Multiset.cons_swap (SeqForm.imp A B) Z u), by simp⟩

/-- Height-preserving left invertibility of $(R_\wedge)$: from
$\Gamma \Rightarrow \Delta, X \wedge Y$ obtain $\Gamma \Rightarrow \Delta, X$ with at most the
same height. -/
theorem invAndR_left {X Y : SeqForm V} {Γ Δ : Multiset (SeqForm V)}
    (d : GWFDeriv Γ (X.and Y ::ₘ Δ)) :
    ∃ d' : GWFDeriv Γ (X ::ₘ Δ), d'.height ≤ d.height :=
  invAndR_aux (Or.inl rfl) d rfl

/-- Height-preserving right invertibility of $(R_\wedge)$: from
$\Gamma \Rightarrow \Delta, X \wedge Y$ obtain $\Gamma \Rightarrow \Delta, Y$ with at most the
same height. -/
theorem invAndR_right {X Y : SeqForm V} {Γ Δ : Multiset (SeqForm V)}
    (d : GWFDeriv Γ (X.and Y ::ₘ Δ)) :
    ∃ d' : GWFDeriv Γ (Y ::ₘ Δ), d'.height ≤ d.height :=
  invAndR_aux (Or.inr rfl) d rfl

private theorem invOrL_aux {X Y Z : SeqForm V} (hZ : Z = X ∨ Z = Y)
    {Γ Δ : Multiset (SeqForm V)} (d : GWFDeriv Γ Δ) :
    ∀ {Γ' : Multiset (SeqForm V)}, Γ = X.or Y ::ₘ Γ' →
      ∃ d' : GWFDeriv (Z ::ₘ Γ') Δ, d'.height ≤ d.height := by
  induction d with
  | id p Γ₀ Δ₀ =>
    intro Γ' hΓ; obtain ⟨u, _, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΓ
    exact ⟨(id p (Z ::ₘ u) Δ₀).cast (Multiset.cons_swap (.var p) Z u) rfl, by simp⟩
  | botL Γ₀ Δ₀ =>
    intro Γ' hΓ; obtain ⟨u, _, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΓ
    exact ⟨(botL (Z ::ₘ u) Δ₀).cast (Multiset.cons_swap .bot Z u) rfl, by simp⟩
  | andL X₀ Y₀ Γ₀ Δ₀ d₁ ih =>
    intro Γ' hΓ; obtain ⟨u, rfl, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΓ
    obtain ⟨d₁', hd₁'⟩ := ih (cons_cons_swap X₀ Y₀ (X.or Y) u)
    exact ⟨(andL X₀ Y₀ (Z ::ₘ u) Δ₀ (d₁'.cast (cons_cons_swap_symm X₀ Y₀ Z u) rfl)).cast
      (Multiset.cons_swap (X₀.and Y₀) Z u) rfl, by simpa using Nat.succ_le_succ hd₁'⟩
  | andR X₀ Y₀ Γ₀ Δ₀ d₁ d₂ ih₁ ih₂ =>
    intro Γ' hΓ; obtain ⟨d₁', hd₁'⟩ := ih₁ hΓ; obtain ⟨d₂', hd₂'⟩ := ih₂ hΓ
    exact ⟨andR X₀ Y₀ (Z ::ₘ Γ') Δ₀ d₁' d₂', by simp; omega⟩
  | orL X₀ Y₀ Γ₀ Δ₀ d₁ d₂ ih₁ ih₂ =>
    intro Γ' hΓ
    rcases cons_eq_cons_cases hΓ with ⟨h, rfl⟩ | ⟨u, rfl, rfl⟩
    · cases h
      rcases hZ with rfl | rfl
      · exact ⟨d₁, by simp; omega⟩
      · exact ⟨d₂, by simp; omega⟩
    · obtain ⟨d₁', hd₁'⟩ := ih₁ (Multiset.cons_swap X₀ (X.or Y) u)
      obtain ⟨d₂', hd₂'⟩ := ih₂ (Multiset.cons_swap Y₀ (X.or Y) u)
      exact ⟨(orL X₀ Y₀ (Z ::ₘ u) Δ₀ (d₁'.cast (Multiset.cons_swap Z X₀ u) rfl)
        (d₂'.cast (Multiset.cons_swap Z Y₀ u) rfl)).cast
        (Multiset.cons_swap (X₀.or Y₀) Z u) rfl, by simp; omega⟩
  | orR X₀ Y₀ Γ₀ Δ₀ d₁ ih =>
    intro Γ' hΓ; obtain ⟨d₁', hd₁'⟩ := ih hΓ
    exact ⟨orR X₀ Y₀ (Z ::ₘ Γ') Δ₀ d₁', by simpa using Nat.succ_le_succ hd₁'⟩
  | matImpL A B Γ₀ Δ₀ d₁ d₂ ih₁ ih₂ =>
    intro Γ' hΓ; obtain ⟨u, rfl, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΓ
    obtain ⟨d₁', hd₁'⟩ := ih₁ rfl
    obtain ⟨d₂', hd₂'⟩ := ih₂ (Multiset.cons_swap B.toSeqForm (X.or Y) u)
    exact ⟨(matImpL A B (Z ::ₘ u) Δ₀ d₁'
      (d₂'.cast (Multiset.cons_swap Z B.toSeqForm u) rfl)).cast
      (Multiset.cons_swap (SeqForm.matImp A B) Z u) rfl, by simp; omega⟩
  | matImpR A B Γ₀ Δ₀ d₁ ih =>
    intro Γ' hΓ; subst hΓ
    obtain ⟨d₁', hd₁'⟩ := ih (Multiset.cons_swap A.toSeqForm (X.or Y) Γ')
    exact ⟨matImpR A B (Z ::ₘ Γ') Δ₀
      (d₁'.cast (Multiset.cons_swap Z A.toSeqForm Γ') rfl), by simpa using Nat.succ_le_succ hd₁'⟩
  | impLR C D A B Γ₀ Δ₀ d₁ =>
    intro Γ' hΓ; obtain ⟨u, _, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΓ
    exact ⟨(impLR C D A B (Z ::ₘ u) Δ₀ d₁).cast
      (Multiset.cons_swap (SeqForm.imp C D) Z u) rfl, by simp⟩
  | impR A B Γ₀ Δ₀ d₁ =>
    intro Γ' hΓ; exact ⟨impR A B (Z ::ₘ Γ') Δ₀ d₁, by simp⟩

/-- Height-preserving left invertibility of $(L_\vee)$: from $X \vee Y, \Gamma \Rightarrow \Delta$
obtain $X, \Gamma \Rightarrow \Delta$ with at most the same height. -/
theorem invOrL_left {X Y : SeqForm V} {Γ Δ : Multiset (SeqForm V)}
    (d : GWFDeriv (X.or Y ::ₘ Γ) Δ) :
    ∃ d' : GWFDeriv (X ::ₘ Γ) Δ, d'.height ≤ d.height :=
  invOrL_aux (Or.inl rfl) d rfl

/-- Height-preserving right invertibility of $(L_\vee)$: from $X \vee Y, \Gamma \Rightarrow \Delta$
obtain $Y, \Gamma \Rightarrow \Delta$ with at most the same height. -/
theorem invOrL_right {X Y : SeqForm V} {Γ Δ : Multiset (SeqForm V)}
    (d : GWFDeriv (X.or Y ::ₘ Γ) Δ) :
    ∃ d' : GWFDeriv (Y ::ₘ Γ) Δ, d'.height ≤ d.height :=
  invOrL_aux (Or.inr rfl) d rfl

private theorem invOrR_aux {X Y : SeqForm V} {Γ Δ : Multiset (SeqForm V)}
    (d : GWFDeriv Γ Δ) :
    ∀ {Δ' : Multiset (SeqForm V)}, Δ = X.or Y ::ₘ Δ' →
      ∃ d' : GWFDeriv Γ (X ::ₘ Y ::ₘ Δ'), d'.height ≤ d.height := by
  induction d with
  | id p Γ₀ Δ₀ =>
    intro Δ' hΔ; obtain ⟨u, _, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΔ
    exact ⟨(id p Γ₀ (X ::ₘ Y ::ₘ u)).cast rfl (cons_cons_swap_symm X Y (.var p) u), by simp⟩
  | botL Γ₀ Δ₀ =>
    intro Δ' _; exact ⟨botL Γ₀ (X ::ₘ Y ::ₘ Δ'), by simp⟩
  | andL X₀ Y₀ Γ₀ Δ₀ d₁ ih =>
    intro Δ' hΔ; obtain ⟨d₁', hd₁'⟩ := ih hΔ
    exact ⟨andL X₀ Y₀ Γ₀ (X ::ₘ Y ::ₘ Δ') d₁', by simpa using Nat.succ_le_succ hd₁'⟩
  | andR X₀ Y₀ Γ₀ Δ₀ d₁ d₂ ih₁ ih₂ =>
    intro Δ' hΔ; obtain ⟨u, rfl, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΔ
    obtain ⟨d₁', hd₁'⟩ := ih₁ (Multiset.cons_swap X₀ (X.or Y) u)
    obtain ⟨d₂', hd₂'⟩ := ih₂ (Multiset.cons_swap Y₀ (X.or Y) u)
    exact ⟨(andR X₀ Y₀ Γ₀ (X ::ₘ Y ::ₘ u) (d₁'.cast rfl (cons_cons_swap X Y X₀ u))
      (d₂'.cast rfl (cons_cons_swap X Y Y₀ u))).cast rfl
      (cons_cons_swap_symm X Y (X₀.and Y₀) u), by simp; omega⟩
  | orL X₀ Y₀ Γ₀ Δ₀ d₁ d₂ ih₁ ih₂ =>
    intro Δ' hΔ; obtain ⟨d₁', hd₁'⟩ := ih₁ hΔ; obtain ⟨d₂', hd₂'⟩ := ih₂ hΔ
    exact ⟨orL X₀ Y₀ Γ₀ (X ::ₘ Y ::ₘ Δ') d₁' d₂', by simp; omega⟩
  | orR X₀ Y₀ Γ₀ Δ₀ d₁ ih =>
    intro Δ' hΔ
    rcases cons_eq_cons_cases hΔ with ⟨h, rfl⟩ | ⟨u, rfl, rfl⟩
    · cases h; exact ⟨d₁, Nat.le_succ _⟩
    · obtain ⟨d₁', hd₁'⟩ := ih (cons_cons_swap X₀ Y₀ (X.or Y) u)
      exact ⟨(orR X₀ Y₀ Γ₀ (X ::ₘ Y ::ₘ u)
        (d₁'.cast rfl (by rw [cons_cons_swap X Y X₀, cons_cons_swap X Y Y₀]))).cast rfl
        (cons_cons_swap_symm X Y (X₀.or Y₀) u), by simpa using Nat.succ_le_succ hd₁'⟩
  | matImpL A B Γ₀ Δ₀ d₁ d₂ ih₁ ih₂ =>
    intro Δ' hΔ; subst hΔ
    obtain ⟨d₁', hd₁'⟩ := ih₁ (Multiset.cons_swap A.toSeqForm (X.or Y) Δ')
    obtain ⟨d₂', hd₂'⟩ := ih₂ rfl
    exact ⟨matImpL A B Γ₀ (X ::ₘ Y ::ₘ Δ')
      (d₁'.cast rfl (cons_cons_swap X Y A.toSeqForm Δ')) d₂', by simp; omega⟩
  | matImpR A B Γ₀ Δ₀ d₁ ih =>
    intro Δ' hΔ; obtain ⟨u, rfl, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΔ
    obtain ⟨d₁', hd₁'⟩ := ih (Multiset.cons_swap B.toSeqForm (X.or Y) u)
    exact ⟨(matImpR A B Γ₀ (X ::ₘ Y ::ₘ u)
      (d₁'.cast rfl (cons_cons_swap X Y B.toSeqForm u))).cast rfl
      (cons_cons_swap_symm X Y (SeqForm.matImp A B) u), by simpa using Nat.succ_le_succ hd₁'⟩
  | impLR C D A B Γ₀ Δ₀ d₁ =>
    intro Δ' hΔ; obtain ⟨u, _, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΔ
    exact ⟨(impLR C D A B Γ₀ (X ::ₘ Y ::ₘ u) d₁).cast rfl
      (cons_cons_swap_symm X Y (SeqForm.imp A B) u), by simp⟩
  | impR A B Γ₀ Δ₀ d₁ =>
    intro Δ' hΔ; obtain ⟨u, _, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΔ
    exact ⟨(impR A B Γ₀ (X ::ₘ Y ::ₘ u) d₁).cast rfl
      (cons_cons_swap_symm X Y (SeqForm.imp A B) u), by simp⟩

/-- Height-preserving invertibility of $(R_\vee)$: from $\Gamma \Rightarrow \Delta, X \vee Y$
obtain $\Gamma \Rightarrow \Delta, X, Y$ with at most the same height. -/
theorem invOrR {X Y : SeqForm V} {Γ Δ : Multiset (SeqForm V)}
    (d : GWFDeriv Γ (X.or Y ::ₘ Δ)) :
    ∃ d' : GWFDeriv Γ (X ::ₘ Y ::ₘ Δ), d'.height ≤ d.height :=
  invOrR_aux d rfl

private theorem invMatImpL_left_aux {A B : WFForm V} {Γ Δ : Multiset (SeqForm V)}
    (d : GWFDeriv Γ Δ) :
    ∀ {Γ' : Multiset (SeqForm V)}, Γ = SeqForm.matImp A B ::ₘ Γ' →
      ∃ d' : GWFDeriv Γ' (A.toSeqForm ::ₘ Δ), d'.height ≤ d.height := by
  induction d with
  | id p Γ₀ Δ₀ =>
    intro Γ' hΓ; obtain ⟨u, _, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΓ
    exact ⟨(id p u (A.toSeqForm ::ₘ Δ₀)).cast rfl
      (Multiset.cons_swap (.var p) A.toSeqForm Δ₀), by simp⟩
  | botL Γ₀ Δ₀ =>
    intro Γ' hΓ; obtain ⟨u, _, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΓ
    exact ⟨botL u (A.toSeqForm ::ₘ Δ₀), by simp⟩
  | andL X₀ Y₀ Γ₀ Δ₀ d₁ ih =>
    intro Γ' hΓ; obtain ⟨u, rfl, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΓ
    obtain ⟨d₁', hd₁'⟩ := ih (cons_cons_swap X₀ Y₀ (SeqForm.matImp A B) u)
    exact ⟨andL X₀ Y₀ u (A.toSeqForm ::ₘ Δ₀) d₁', by simpa using Nat.succ_le_succ hd₁'⟩
  | andR X₀ Y₀ Γ₀ Δ₀ d₁ d₂ ih₁ ih₂ =>
    intro Γ' hΓ; obtain ⟨d₁', hd₁'⟩ := ih₁ hΓ; obtain ⟨d₂', hd₂'⟩ := ih₂ hΓ
    exact ⟨(andR X₀ Y₀ Γ' (A.toSeqForm ::ₘ Δ₀)
      (d₁'.cast rfl (Multiset.cons_swap A.toSeqForm X₀ Δ₀))
      (d₂'.cast rfl (Multiset.cons_swap A.toSeqForm Y₀ Δ₀))).cast rfl
      (Multiset.cons_swap (X₀.and Y₀) A.toSeqForm Δ₀), by simp; omega⟩
  | orL X₀ Y₀ Γ₀ Δ₀ d₁ d₂ ih₁ ih₂ =>
    intro Γ' hΓ; obtain ⟨u, rfl, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΓ
    obtain ⟨d₁', hd₁'⟩ := ih₁ (Multiset.cons_swap X₀ (SeqForm.matImp A B) u)
    obtain ⟨d₂', hd₂'⟩ := ih₂ (Multiset.cons_swap Y₀ (SeqForm.matImp A B) u)
    exact ⟨orL X₀ Y₀ u (A.toSeqForm ::ₘ Δ₀) d₁' d₂', by simp; omega⟩
  | orR X₀ Y₀ Γ₀ Δ₀ d₁ ih =>
    intro Γ' hΓ; obtain ⟨d₁', hd₁'⟩ := ih hΓ
    exact ⟨(orR X₀ Y₀ Γ' (A.toSeqForm ::ₘ Δ₀)
      (d₁'.cast rfl (by rw [Multiset.cons_swap A.toSeqForm X₀,
        Multiset.cons_swap A.toSeqForm Y₀]))).cast rfl
      (Multiset.cons_swap (X₀.or Y₀) A.toSeqForm Δ₀), by simpa using Nat.succ_le_succ hd₁'⟩
  | matImpL A₀ B₀ Γ₀ Δ₀ d₁ d₂ ih₁ ih₂ =>
    intro Γ' hΓ
    rcases cons_eq_cons_cases hΓ with ⟨h, rfl⟩ | ⟨u, rfl, rfl⟩
    · cases h; exact ⟨d₁, by simp; omega⟩
    · obtain ⟨d₁', hd₁'⟩ := ih₁ rfl
      obtain ⟨d₂', hd₂'⟩ := ih₂ (Multiset.cons_swap B₀.toSeqForm (SeqForm.matImp A B) u)
      exact ⟨matImpL A₀ B₀ u (A.toSeqForm ::ₘ Δ₀)
        (d₁'.cast rfl (Multiset.cons_swap A.toSeqForm A₀.toSeqForm Δ₀)) d₂', by simp; omega⟩
  | matImpR A₀ B₀ Γ₀ Δ₀ d₁ ih =>
    intro Γ' hΓ; subst hΓ
    obtain ⟨d₁', hd₁'⟩ := ih (Multiset.cons_swap A₀.toSeqForm (SeqForm.matImp A B) Γ')
    exact ⟨(matImpR A₀ B₀ Γ' (A.toSeqForm ::ₘ Δ₀)
      (d₁'.cast rfl (Multiset.cons_swap A.toSeqForm B₀.toSeqForm Δ₀))).cast rfl
      (Multiset.cons_swap (SeqForm.matImp A₀ B₀) A.toSeqForm Δ₀),
      by simpa using Nat.succ_le_succ hd₁'⟩
  | impLR C D A₀ B₀ Γ₀ Δ₀ d₁ =>
    intro Γ' hΓ; obtain ⟨u, _, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΓ
    exact ⟨(impLR C D A₀ B₀ u (A.toSeqForm ::ₘ Δ₀) d₁).cast rfl
      (Multiset.cons_swap (SeqForm.imp A₀ B₀) A.toSeqForm Δ₀), by simp⟩
  | impR A₀ B₀ Γ₀ Δ₀ d₁ =>
    intro Γ' hΓ
    exact ⟨(impR A₀ B₀ Γ' (A.toSeqForm ::ₘ Δ₀) d₁).cast rfl
      (Multiset.cons_swap (SeqForm.imp A₀ B₀) A.toSeqForm Δ₀), by simp⟩

/-- Height-preserving left invertibility of $(L_\supset)$: from
$A \supset B, \Gamma \Rightarrow \Delta$ obtain $\Gamma \Rightarrow \Delta, A$ with at most the
same height. -/
theorem invMatImpL_left {A B : WFForm V} {Γ Δ : Multiset (SeqForm V)}
    (d : GWFDeriv (SeqForm.matImp A B ::ₘ Γ) Δ) :
    ∃ d' : GWFDeriv Γ (A.toSeqForm ::ₘ Δ), d'.height ≤ d.height :=
  invMatImpL_left_aux d rfl

private theorem invMatImpL_right_aux {A B : WFForm V} {Γ Δ : Multiset (SeqForm V)}
    (d : GWFDeriv Γ Δ) :
    ∀ {Γ' : Multiset (SeqForm V)}, Γ = SeqForm.matImp A B ::ₘ Γ' →
      ∃ d' : GWFDeriv (B.toSeqForm ::ₘ Γ') Δ, d'.height ≤ d.height := by
  induction d with
  | id p Γ₀ Δ₀ =>
    intro Γ' hΓ; obtain ⟨u, _, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΓ
    exact ⟨(id p (B.toSeqForm ::ₘ u) Δ₀).cast
      (Multiset.cons_swap (.var p) B.toSeqForm u) rfl, by simp⟩
  | botL Γ₀ Δ₀ =>
    intro Γ' hΓ; obtain ⟨u, _, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΓ
    exact ⟨(botL (B.toSeqForm ::ₘ u) Δ₀).cast
      (Multiset.cons_swap .bot B.toSeqForm u) rfl, by simp⟩
  | andL X₀ Y₀ Γ₀ Δ₀ d₁ ih =>
    intro Γ' hΓ; obtain ⟨u, rfl, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΓ
    obtain ⟨d₁', hd₁'⟩ := ih (cons_cons_swap X₀ Y₀ (SeqForm.matImp A B) u)
    exact ⟨(andL X₀ Y₀ (B.toSeqForm ::ₘ u) Δ₀
      (d₁'.cast (cons_cons_swap_symm X₀ Y₀ B.toSeqForm u) rfl)).cast
      (Multiset.cons_swap (X₀.and Y₀) B.toSeqForm u) rfl, by simpa using Nat.succ_le_succ hd₁'⟩
  | andR X₀ Y₀ Γ₀ Δ₀ d₁ d₂ ih₁ ih₂ =>
    intro Γ' hΓ; obtain ⟨d₁', hd₁'⟩ := ih₁ hΓ; obtain ⟨d₂', hd₂'⟩ := ih₂ hΓ
    exact ⟨andR X₀ Y₀ (B.toSeqForm ::ₘ Γ') Δ₀ d₁' d₂', by simp; omega⟩
  | orL X₀ Y₀ Γ₀ Δ₀ d₁ d₂ ih₁ ih₂ =>
    intro Γ' hΓ; obtain ⟨u, rfl, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΓ
    obtain ⟨d₁', hd₁'⟩ := ih₁ (Multiset.cons_swap X₀ (SeqForm.matImp A B) u)
    obtain ⟨d₂', hd₂'⟩ := ih₂ (Multiset.cons_swap Y₀ (SeqForm.matImp A B) u)
    exact ⟨(orL X₀ Y₀ (B.toSeqForm ::ₘ u) Δ₀
      (d₁'.cast (Multiset.cons_swap B.toSeqForm X₀ u) rfl)
      (d₂'.cast (Multiset.cons_swap B.toSeqForm Y₀ u) rfl)).cast
      (Multiset.cons_swap (X₀.or Y₀) B.toSeqForm u) rfl, by simp; omega⟩
  | orR X₀ Y₀ Γ₀ Δ₀ d₁ ih =>
    intro Γ' hΓ; obtain ⟨d₁', hd₁'⟩ := ih hΓ
    exact ⟨orR X₀ Y₀ (B.toSeqForm ::ₘ Γ') Δ₀ d₁', by simpa using Nat.succ_le_succ hd₁'⟩
  | matImpL A₀ B₀ Γ₀ Δ₀ d₁ d₂ ih₁ ih₂ =>
    intro Γ' hΓ
    rcases cons_eq_cons_cases hΓ with ⟨h, rfl⟩ | ⟨u, rfl, rfl⟩
    · cases h; exact ⟨d₂, by simp; omega⟩
    · obtain ⟨d₁', hd₁'⟩ := ih₁ rfl
      obtain ⟨d₂', hd₂'⟩ := ih₂ (Multiset.cons_swap B₀.toSeqForm (SeqForm.matImp A B) u)
      exact ⟨(matImpL A₀ B₀ (B.toSeqForm ::ₘ u) Δ₀ d₁'
        (d₂'.cast (Multiset.cons_swap B.toSeqForm B₀.toSeqForm u) rfl)).cast
        (Multiset.cons_swap (SeqForm.matImp A₀ B₀) B.toSeqForm u) rfl, by simp; omega⟩
  | matImpR A₀ B₀ Γ₀ Δ₀ d₁ ih =>
    intro Γ' hΓ; subst hΓ
    obtain ⟨d₁', hd₁'⟩ := ih (Multiset.cons_swap A₀.toSeqForm (SeqForm.matImp A B) Γ')
    exact ⟨matImpR A₀ B₀ (B.toSeqForm ::ₘ Γ') Δ₀
      (d₁'.cast (Multiset.cons_swap B.toSeqForm A₀.toSeqForm Γ') rfl),
      by simpa using Nat.succ_le_succ hd₁'⟩
  | impLR C D A₀ B₀ Γ₀ Δ₀ d₁ =>
    intro Γ' hΓ; obtain ⟨u, _, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΓ
    exact ⟨(impLR C D A₀ B₀ (B.toSeqForm ::ₘ u) Δ₀ d₁).cast
      (Multiset.cons_swap (SeqForm.imp C D) B.toSeqForm u) rfl, by simp⟩
  | impR A₀ B₀ Γ₀ Δ₀ d₁ =>
    intro Γ' hΓ; exact ⟨impR A₀ B₀ (B.toSeqForm ::ₘ Γ') Δ₀ d₁, by simp⟩

/-- Height-preserving right invertibility of $(L_\supset)$: from
$A \supset B, \Gamma \Rightarrow \Delta$ obtain $B, \Gamma \Rightarrow \Delta$ with at most the
same height. -/
theorem invMatImpL_right {A B : WFForm V} {Γ Δ : Multiset (SeqForm V)}
    (d : GWFDeriv (SeqForm.matImp A B ::ₘ Γ) Δ) :
    ∃ d' : GWFDeriv (B.toSeqForm ::ₘ Γ) Δ, d'.height ≤ d.height :=
  invMatImpL_right_aux d rfl

private theorem invMatImpR_aux {A B : WFForm V} {Γ Δ : Multiset (SeqForm V)}
    (d : GWFDeriv Γ Δ) :
    ∀ {Δ' : Multiset (SeqForm V)}, Δ = SeqForm.matImp A B ::ₘ Δ' →
      ∃ d' : GWFDeriv (A.toSeqForm ::ₘ Γ) (B.toSeqForm ::ₘ Δ'), d'.height ≤ d.height := by
  induction d with
  | id p Γ₀ Δ₀ =>
    intro Δ' hΔ; obtain ⟨u, _, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΔ
    exact ⟨(id p (A.toSeqForm ::ₘ Γ₀) (B.toSeqForm ::ₘ u)).cast
      (Multiset.cons_swap (.var p) A.toSeqForm Γ₀)
      (Multiset.cons_swap (.var p) B.toSeqForm u), by simp⟩
  | botL Γ₀ Δ₀ =>
    intro Δ' _
    exact ⟨(botL (A.toSeqForm ::ₘ Γ₀) (B.toSeqForm ::ₘ Δ')).cast
      (Multiset.cons_swap .bot A.toSeqForm Γ₀) rfl, by simp⟩
  | andL X₀ Y₀ Γ₀ Δ₀ d₁ ih =>
    intro Δ' hΔ; obtain ⟨d₁', hd₁'⟩ := ih hΔ
    exact ⟨(andL X₀ Y₀ (A.toSeqForm ::ₘ Γ₀) (B.toSeqForm ::ₘ Δ')
      (d₁'.cast (by rw [Multiset.cons_swap A.toSeqForm X₀,
        Multiset.cons_swap A.toSeqForm Y₀]) rfl)).cast
      (Multiset.cons_swap (X₀.and Y₀) A.toSeqForm Γ₀) rfl, by simpa using Nat.succ_le_succ hd₁'⟩
  | andR X₀ Y₀ Γ₀ Δ₀ d₁ d₂ ih₁ ih₂ =>
    intro Δ' hΔ; obtain ⟨u, rfl, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΔ
    obtain ⟨d₁', hd₁'⟩ := ih₁ (Multiset.cons_swap X₀ (SeqForm.matImp A B) u)
    obtain ⟨d₂', hd₂'⟩ := ih₂ (Multiset.cons_swap Y₀ (SeqForm.matImp A B) u)
    exact ⟨(andR X₀ Y₀ (A.toSeqForm ::ₘ Γ₀) (B.toSeqForm ::ₘ u)
      (d₁'.cast rfl (Multiset.cons_swap B.toSeqForm X₀ u))
      (d₂'.cast rfl (Multiset.cons_swap B.toSeqForm Y₀ u))).cast rfl
      (Multiset.cons_swap (X₀.and Y₀) B.toSeqForm u), by simp; omega⟩
  | orL X₀ Y₀ Γ₀ Δ₀ d₁ d₂ ih₁ ih₂ =>
    intro Δ' hΔ; obtain ⟨d₁', hd₁'⟩ := ih₁ hΔ; obtain ⟨d₂', hd₂'⟩ := ih₂ hΔ
    exact ⟨(orL X₀ Y₀ (A.toSeqForm ::ₘ Γ₀) (B.toSeqForm ::ₘ Δ')
      (d₁'.cast (Multiset.cons_swap A.toSeqForm X₀ Γ₀) rfl)
      (d₂'.cast (Multiset.cons_swap A.toSeqForm Y₀ Γ₀) rfl)).cast
      (Multiset.cons_swap (X₀.or Y₀) A.toSeqForm Γ₀) rfl, by simp; omega⟩
  | orR X₀ Y₀ Γ₀ Δ₀ d₁ ih =>
    intro Δ' hΔ; obtain ⟨u, rfl, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΔ
    obtain ⟨d₁', hd₁'⟩ := ih (cons_cons_swap X₀ Y₀ (SeqForm.matImp A B) u)
    exact ⟨(orR X₀ Y₀ (A.toSeqForm ::ₘ Γ₀) (B.toSeqForm ::ₘ u)
      (d₁'.cast rfl (by rw [Multiset.cons_swap B.toSeqForm X₀,
        Multiset.cons_swap B.toSeqForm Y₀]))).cast rfl
      (Multiset.cons_swap (X₀.or Y₀) B.toSeqForm u), by simpa using Nat.succ_le_succ hd₁'⟩
  | matImpL A₀ B₀ Γ₀ Δ₀ d₁ d₂ ih₁ ih₂ =>
    intro Δ' hΔ; subst hΔ
    obtain ⟨d₁', hd₁'⟩ := ih₁ (Multiset.cons_swap A₀.toSeqForm (SeqForm.matImp A B) Δ')
    obtain ⟨d₂', hd₂'⟩ := ih₂ rfl
    exact ⟨(matImpL A₀ B₀ (A.toSeqForm ::ₘ Γ₀) (B.toSeqForm ::ₘ Δ')
      (d₁'.cast rfl (Multiset.cons_swap B.toSeqForm A₀.toSeqForm Δ'))
      (d₂'.cast (Multiset.cons_swap A.toSeqForm B₀.toSeqForm Γ₀) rfl)).cast
      (Multiset.cons_swap (SeqForm.matImp A₀ B₀) A.toSeqForm Γ₀) rfl, by simp; omega⟩
  | matImpR A₀ B₀ Γ₀ Δ₀ d₁ ih =>
    intro Δ' hΔ
    rcases cons_eq_cons_cases hΔ with ⟨h, rfl⟩ | ⟨u, rfl, rfl⟩
    · cases h; exact ⟨d₁, Nat.le_succ _⟩
    · obtain ⟨d₁', hd₁'⟩ := ih (Multiset.cons_swap B₀.toSeqForm (SeqForm.matImp A B) u)
      exact ⟨(matImpR A₀ B₀ (A.toSeqForm ::ₘ Γ₀) (B.toSeqForm ::ₘ u)
        (d₁'.cast (Multiset.cons_swap A.toSeqForm A₀.toSeqForm Γ₀)
          (Multiset.cons_swap B.toSeqForm B₀.toSeqForm u))).cast rfl
        (Multiset.cons_swap (SeqForm.matImp A₀ B₀) B.toSeqForm u),
        by simpa using Nat.succ_le_succ hd₁'⟩
  | impLR C D A₀ B₀ Γ₀ Δ₀ d₁ =>
    intro Δ' hΔ; obtain ⟨u, _, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΔ
    exact ⟨(impLR C D A₀ B₀ (A.toSeqForm ::ₘ Γ₀) (B.toSeqForm ::ₘ u) d₁).cast
      (Multiset.cons_swap (SeqForm.imp C D) A.toSeqForm Γ₀)
      (Multiset.cons_swap (SeqForm.imp A₀ B₀) B.toSeqForm u), by simp⟩
  | impR A₀ B₀ Γ₀ Δ₀ d₁ =>
    intro Δ' hΔ; obtain ⟨u, _, rfl⟩ := cons_eq_cons_of_ne (by rintro ⟨⟩) hΔ
    exact ⟨(impR A₀ B₀ (A.toSeqForm ::ₘ Γ₀) (B.toSeqForm ::ₘ u) d₁).cast rfl
      (Multiset.cons_swap (SeqForm.imp A₀ B₀) B.toSeqForm u), by simp⟩

/-- Height-preserving invertibility of $(R_\supset)$: from $\Gamma \Rightarrow \Delta, A \supset B$
obtain $A, \Gamma \Rightarrow \Delta, B$ with at most the same height. -/
theorem invMatImpR {A B : WFForm V} {Γ Δ : Multiset (SeqForm V)}
    (d : GWFDeriv Γ (SeqForm.matImp A B ::ₘ Δ)) :
    ∃ d' : GWFDeriv (A.toSeqForm ::ₘ Γ) (B.toSeqForm ::ₘ Δ), d'.height ≤ d.height :=
  invMatImpR_aux d rfl

private theorem invImpR_empty_aux {A B : WFForm V} {Γ Δ : Multiset (SeqForm V)}
    (d : GWFDeriv Γ Δ) :
    Γ = ∅ → Δ = SeqForm.imp A B ::ₘ ∅ →
      ∃ d' : GWFDeriv (A.toSeqForm ::ₘ ∅) (B.toSeqForm ::ₘ ∅), d'.height ≤ d.height := by
  induction d with
  | impR A₀ B₀ Γ₀ Δ₀ d₁ =>
    intro _ hΔ
    rcases cons_eq_cons_cases hΔ with ⟨h, _⟩ | ⟨u, _, h₀⟩
    · cases h; exact ⟨d₁, Nat.le_succ _⟩
    · exact False.elim (Multiset.cons_ne_zero h₀.symm)
  | _ =>
    intro hΓ hΔ
    first
    | exact False.elim (Multiset.cons_ne_zero hΓ)
    | (rcases cons_eq_cons_cases hΔ with ⟨h, _⟩ | ⟨u, _, h₀⟩
       · cases h
       · exact False.elim (Multiset.cons_ne_zero h₀.symm))

/-- Empty-context height-preserving invertibility of $(R_\rightarrow)$: if
$\vdash_n \Rightarrow A \rightarrow B$, then $\vdash_n A \Rightarrow B$. -/
theorem invImpR_empty {A B : WFForm V}
    (d : GWFDeriv ∅ (SeqForm.imp A B ::ₘ ∅)) :
    ∃ d' : GWFDeriv (A.toSeqForm ::ₘ ∅) (B.toSeqForm ::ₘ ∅), d'.height ≤ d.height :=
  invImpR_empty_aux d rfl rfl

end GWFDeriv

/-- Height-preserving invertibility of $(L_\wedge)$ for `GWFProvesAt`. -/
theorem GWFProvesAt.invAndL {V : Type u} {n : ℕ} {X Y : SeqForm V}
    {Γ Δ : Multiset (SeqForm V)} (h : GWFProvesAt n (X.and Y ::ₘ Γ) Δ) :
    GWFProvesAt n (X ::ₘ Y ::ₘ Γ) Δ :=
  let ⟨d, hd⟩ := h; let ⟨d', hd'⟩ := d.invAndL; ⟨d', hd'.trans hd⟩

/-- Height-preserving left invertibility of $(R_\wedge)$ for `GWFProvesAt`. -/
theorem GWFProvesAt.invAndR_left {V : Type u} {n : ℕ} {X Y : SeqForm V}
    {Γ Δ : Multiset (SeqForm V)} (h : GWFProvesAt n Γ (X.and Y ::ₘ Δ)) :
    GWFProvesAt n Γ (X ::ₘ Δ) :=
  let ⟨d, hd⟩ := h; let ⟨d', hd'⟩ := d.invAndR_left; ⟨d', hd'.trans hd⟩

/-- Height-preserving right invertibility of $(R_\wedge)$ for `GWFProvesAt`. -/
theorem GWFProvesAt.invAndR_right {V : Type u} {n : ℕ} {X Y : SeqForm V}
    {Γ Δ : Multiset (SeqForm V)} (h : GWFProvesAt n Γ (X.and Y ::ₘ Δ)) :
    GWFProvesAt n Γ (Y ::ₘ Δ) :=
  let ⟨d, hd⟩ := h; let ⟨d', hd'⟩ := d.invAndR_right; ⟨d', hd'.trans hd⟩

/-- Height-preserving left invertibility of $(L_\vee)$ for `GWFProvesAt`. -/
theorem GWFProvesAt.invOrL_left {V : Type u} {n : ℕ} {X Y : SeqForm V}
    {Γ Δ : Multiset (SeqForm V)} (h : GWFProvesAt n (X.or Y ::ₘ Γ) Δ) :
    GWFProvesAt n (X ::ₘ Γ) Δ :=
  let ⟨d, hd⟩ := h; let ⟨d', hd'⟩ := d.invOrL_left; ⟨d', hd'.trans hd⟩

/-- Height-preserving right invertibility of $(L_\vee)$ for `GWFProvesAt`. -/
theorem GWFProvesAt.invOrL_right {V : Type u} {n : ℕ} {X Y : SeqForm V}
    {Γ Δ : Multiset (SeqForm V)} (h : GWFProvesAt n (X.or Y ::ₘ Γ) Δ) :
    GWFProvesAt n (Y ::ₘ Γ) Δ :=
  let ⟨d, hd⟩ := h; let ⟨d', hd'⟩ := d.invOrL_right; ⟨d', hd'.trans hd⟩

/-- Height-preserving invertibility of $(R_\vee)$ for `GWFProvesAt`. -/
theorem GWFProvesAt.invOrR {V : Type u} {n : ℕ} {X Y : SeqForm V}
    {Γ Δ : Multiset (SeqForm V)} (h : GWFProvesAt n Γ (X.or Y ::ₘ Δ)) :
    GWFProvesAt n Γ (X ::ₘ Y ::ₘ Δ) :=
  let ⟨d, hd⟩ := h; let ⟨d', hd'⟩ := d.invOrR; ⟨d', hd'.trans hd⟩

/-- Height-preserving left invertibility of $(L_\supset)$ for `GWFProvesAt`. -/
theorem GWFProvesAt.invMatImpL_left {V : Type u} {n : ℕ} {A B : WFForm V}
    {Γ Δ : Multiset (SeqForm V)} (h : GWFProvesAt n (SeqForm.matImp A B ::ₘ Γ) Δ) :
    GWFProvesAt n Γ (A.toSeqForm ::ₘ Δ) :=
  let ⟨d, hd⟩ := h; let ⟨d', hd'⟩ := d.invMatImpL_left; ⟨d', hd'.trans hd⟩

/-- Height-preserving right invertibility of $(L_\supset)$ for `GWFProvesAt`. -/
theorem GWFProvesAt.invMatImpL_right {V : Type u} {n : ℕ} {A B : WFForm V}
    {Γ Δ : Multiset (SeqForm V)} (h : GWFProvesAt n (SeqForm.matImp A B ::ₘ Γ) Δ) :
    GWFProvesAt n (B.toSeqForm ::ₘ Γ) Δ :=
  let ⟨d, hd⟩ := h; let ⟨d', hd'⟩ := d.invMatImpL_right; ⟨d', hd'.trans hd⟩

/-- Height-preserving invertibility of $(R_\supset)$ for `GWFProvesAt`. -/
theorem GWFProvesAt.invMatImpR {V : Type u} {n : ℕ} {A B : WFForm V}
    {Γ Δ : Multiset (SeqForm V)} (h : GWFProvesAt n Γ (SeqForm.matImp A B ::ₘ Δ)) :
    GWFProvesAt n (A.toSeqForm ::ₘ Γ) (B.toSeqForm ::ₘ Δ) :=
  let ⟨d, hd⟩ := h; let ⟨d', hd'⟩ := d.invMatImpR; ⟨d', hd'.trans hd⟩

/-- Empty-context height-preserving invertibility of $(R_\rightarrow)$ for `GWFProvesAt`. -/
theorem GWFProvesAt.invImpR_empty {V : Type u} {n : ℕ} {A B : WFForm V}
    (h : GWFProvesAt n ∅ (SeqForm.imp A B ::ₘ ∅)) :
    GWFProvesAt n (A.toSeqForm ::ₘ ∅) (B.toSeqForm ::ₘ ∅) :=
  let ⟨d, hd⟩ := h; let ⟨d', hd'⟩ := d.invImpR_empty; ⟨d', hd'.trans hd⟩

/-! ### Height-Preserving Contraction -/

private lemma cons_eq_cons_cons {α : Type u} {P D : α} {s t : Multiset α}
    (h : P ::ₘ s = D ::ₘ D ::ₘ t) :
    (D = P ∧ s = P ::ₘ t) ∨ (∃ v, t = P ::ₘ v ∧ s = D ::ₘ D ::ₘ v) := by
  rcases cons_eq_cons_cases h with ⟨rfl, rfl⟩ | ⟨u, rfl, hu⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · rcases cons_eq_cons_cases hu with ⟨rfl, rfl⟩ | ⟨v, rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨v, rfl, rfl⟩

namespace GWFDeriv

variable {V : Type u}

private theorem contr_aux : ∀ (n : ℕ) (D : SeqForm V) {Γ Δ : Multiset (SeqForm V)},
    (∀ d : GWFDeriv (D ::ₘ D ::ₘ Γ) Δ, d.height ≤ n →
      ∃ d' : GWFDeriv (D ::ₘ Γ) Δ, d'.height ≤ d.height) ∧
    (∀ d : GWFDeriv Γ (D ::ₘ D ::ₘ Δ), d.height ≤ n →
      ∃ d' : GWFDeriv Γ (D ::ₘ Δ), d'.height ≤ d.height) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro D Γ Δ
    refine ⟨?_, ?_⟩
    · suffices ∀ {Γ₀ : Multiset (SeqForm V)} (d : GWFDeriv Γ₀ Δ),
          Γ₀ = D ::ₘ D ::ₘ Γ → d.height ≤ n →
          ∃ d' : GWFDeriv (D ::ₘ Γ) Δ, d'.height ≤ d.height from
        fun d hd ↦ this d rfl hd
      intro Γ₀ d hΓ hd
      cases d with
      | id p Γ₁ _ =>
        rcases cons_eq_cons_cons hΓ with ⟨rfl, _⟩ | ⟨v, rfl, _⟩
        · exact ⟨id p Γ _, le_rfl⟩
        · exact ⟨(id p (D ::ₘ v) _).cast (Multiset.cons_swap (.var p) D v) rfl, by simp⟩
      | botL Γ₁ _ =>
        rcases cons_eq_cons_cons hΓ with ⟨rfl, _⟩ | ⟨v, rfl, _⟩
        · exact ⟨botL Γ Δ, le_rfl⟩
        · exact ⟨(botL (D ::ₘ v) Δ).cast (Multiset.cons_swap .bot D v) rfl, by simp⟩
      | andL X Y Γ₁ _ d₁ =>
        simp only [height_andL] at hd
        rcases cons_eq_cons_cons hΓ with ⟨rfl, rfl⟩ | ⟨v, rfl, rfl⟩
        · obtain ⟨d₂, hd₂⟩ := (d₁.cast (cons_cons_swap X Y (X.and Y) Γ) rfl).invAndL
          obtain ⟨d₃, hd₃⟩ := (ih d₁.height (by omega) X).1
            (d₂.cast (congrArg (X ::ₘ ·) (Multiset.cons_swap Y X (Y ::ₘ Γ))) rfl)
            (by simpa using hd₂)
          simp only [height_cast] at hd₂ hd₃
          obtain ⟨d₄, hd₄⟩ := (ih d₁.height (by omega) Y).1
            (d₃.cast (cons_cons_swap_symm Y Y X Γ) rfl) (by simpa using hd₃.trans hd₂)
          simp only [height_cast] at hd₄
          exact ⟨andL X Y Γ Δ (d₄.cast (Multiset.cons_swap Y X Γ) rfl), by simp; omega⟩
        · obtain ⟨d₂, hd₂⟩ := (ih d₁.height (by omega) D).1
            (d₁.cast (by rw [cons_cons_swap X Y D, cons_cons_swap X Y D]) rfl) (by simp)
          simp only [height_cast] at hd₂
          exact ⟨(andL X Y (D ::ₘ v) Δ (d₂.cast (cons_cons_swap_symm X Y D v) rfl)).cast
            (Multiset.cons_swap (X.and Y) D v) rfl, by simp; omega⟩
      | andR X Y Γ₁ _ d₁ d₂ =>
        subst hΓ; simp only [height_andR] at hd
        obtain ⟨d₁', hd₁'⟩ := (ih d₁.height (by omega) D).1 d₁ le_rfl
        obtain ⟨d₂', hd₂'⟩ := (ih d₂.height (by omega) D).1 d₂ le_rfl
        exact ⟨andR X Y (D ::ₘ Γ) _ d₁' d₂', by simp; omega⟩
      | orL X Y Γ₁ _ d₁ d₂ =>
        simp only [height_orL] at hd
        rcases cons_eq_cons_cons hΓ with ⟨rfl, rfl⟩ | ⟨v, rfl, rfl⟩
        · obtain ⟨d₁', hd₁'⟩ := (d₁.cast (Multiset.cons_swap X (X.or Y) Γ) rfl).invOrL_left
          obtain ⟨d₁'', hd₁''⟩ := (ih d₁.height (by omega) X).1 d₁' (by simpa using hd₁')
          obtain ⟨d₂', hd₂'⟩ := (d₂.cast (Multiset.cons_swap Y (X.or Y) Γ) rfl).invOrL_right
          obtain ⟨d₂'', hd₂''⟩ := (ih d₂.height (by omega) Y).1 d₂' (by simpa using hd₂')
          simp only [height_cast] at hd₁' hd₁'' hd₂' hd₂''
          exact ⟨orL X Y Γ Δ d₁'' d₂'', by simp; omega⟩
        · obtain ⟨d₁', hd₁'⟩ := (ih d₁.height (by omega) D).1
            (d₁.cast (by rw [Multiset.cons_swap X D, Multiset.cons_swap X D]) rfl) (by simp)
          obtain ⟨d₂', hd₂'⟩ := (ih d₂.height (by omega) D).1
            (d₂.cast (by rw [Multiset.cons_swap Y D, Multiset.cons_swap Y D]) rfl) (by simp)
          simp only [height_cast] at hd₁' hd₂'
          exact ⟨(orL X Y (D ::ₘ v) Δ (d₁'.cast (Multiset.cons_swap D X v) rfl)
            (d₂'.cast (Multiset.cons_swap D Y v) rfl)).cast
            (Multiset.cons_swap (X.or Y) D v) rfl, by simp; omega⟩
      | orR X Y Γ₁ _ d₁ =>
        subst hΓ; simp only [height_orR] at hd
        obtain ⟨d₁', hd₁'⟩ := (ih d₁.height (by omega) D).1 d₁ le_rfl
        exact ⟨orR X Y (D ::ₘ Γ) _ d₁', by simp; omega⟩
      | matImpL A B Γ₁ _ d₁ d₂ =>
        simp only [height_matImpL] at hd
        rcases cons_eq_cons_cons hΓ with ⟨rfl, rfl⟩ | ⟨v, rfl, rfl⟩
        · obtain ⟨d₁', hd₁'⟩ := d₁.invMatImpL_left
          obtain ⟨d₁'', hd₁''⟩ := (ih d₁.height (by omega) A.toSeqForm).2
            d₁' (by simpa using hd₁')
          obtain ⟨d₂', hd₂'⟩ :=
            (d₂.cast (Multiset.cons_swap B.toSeqForm (SeqForm.matImp A B) Γ) rfl).invMatImpL_right
          obtain ⟨d₂'', hd₂''⟩ := (ih d₂.height (by omega) B.toSeqForm).1
            d₂' (by simpa using hd₂')
          simp only [height_cast] at hd₂' hd₂''
          exact ⟨matImpL A B Γ Δ d₁'' d₂'', by simp; omega⟩
        · obtain ⟨d₁', hd₁'⟩ := (ih d₁.height (by omega) D).1 d₁ le_rfl
          obtain ⟨d₂', hd₂'⟩ := (ih d₂.height (by omega) D).1
            (d₂.cast (by rw [Multiset.cons_swap B.toSeqForm D,
              Multiset.cons_swap B.toSeqForm D]) rfl) (by simp)
          simp only [height_cast] at hd₂'
          exact ⟨(matImpL A B (D ::ₘ v) Δ d₁'
            (d₂'.cast (Multiset.cons_swap D B.toSeqForm v) rfl)).cast
            (Multiset.cons_swap (SeqForm.matImp A B) D v) rfl, by simp; omega⟩
      | matImpR A B Γ₁ _ d₁ =>
        subst hΓ; simp only [height_matImpR] at hd
        obtain ⟨d₁', hd₁'⟩ := (ih d₁.height (by omega) D).1
          (d₁.cast (by rw [Multiset.cons_swap A.toSeqForm D,
            Multiset.cons_swap A.toSeqForm D]) rfl) (by simp)
        simp only [height_cast] at hd₁'
        exact ⟨matImpR A B (D ::ₘ Γ) _
          (d₁'.cast (Multiset.cons_swap D A.toSeqForm Γ) rfl), by simp; omega⟩
      | impLR C E A B Γ₁ _ d₁ =>
        rcases cons_eq_cons_cons hΓ with ⟨rfl, _⟩ | ⟨v, rfl, _⟩
        · exact ⟨impLR C E A B Γ _ d₁, le_rfl⟩
        · exact ⟨(impLR C E A B (D ::ₘ v) _ d₁).cast
            (Multiset.cons_swap (SeqForm.imp C E) D v) rfl, by simp⟩
      | impR A B Γ₁ _ d₁ =>
        subst hΓ
        exact ⟨impR A B (D ::ₘ Γ) _ d₁, le_rfl⟩
    · suffices ∀ {Δ₀ : Multiset (SeqForm V)} (d : GWFDeriv Γ Δ₀),
          Δ₀ = D ::ₘ D ::ₘ Δ → d.height ≤ n →
          ∃ d' : GWFDeriv Γ (D ::ₘ Δ), d'.height ≤ d.height from
        fun d hd ↦ this d rfl hd
      intro Δ₀ d hΔ hd
      cases d with
      | id p _ Δ₁ =>
        rcases cons_eq_cons_cons hΔ with ⟨rfl, _⟩ | ⟨v, rfl, _⟩
        · exact ⟨id p _ Δ, le_rfl⟩
        · exact ⟨(id p _ (D ::ₘ v)).cast rfl (Multiset.cons_swap (.var p) D v), by simp⟩
      | botL _ Δ₁ =>
        subst hΔ
        exact ⟨botL _ (D ::ₘ Δ), le_rfl⟩
      | andL X Y _ Δ₁ d₁ =>
        subst hΔ; simp only [height_andL] at hd
        obtain ⟨d₁', hd₁'⟩ := (ih d₁.height (by omega) D).2 d₁ le_rfl
        exact ⟨andL X Y _ (D ::ₘ Δ) d₁', by simp; omega⟩
      | andR X Y _ Δ₁ d₁ d₂ =>
        simp only [height_andR] at hd
        rcases cons_eq_cons_cons hΔ with ⟨rfl, rfl⟩ | ⟨v, rfl, rfl⟩
        · obtain ⟨d₁', hd₁'⟩ := (d₁.cast rfl (Multiset.cons_swap X (X.and Y) Δ)).invAndR_left
          obtain ⟨d₁'', hd₁''⟩ := (ih d₁.height (by omega) X).2 d₁' (by simpa using hd₁')
          obtain ⟨d₂', hd₂'⟩ := (d₂.cast rfl (Multiset.cons_swap Y (X.and Y) Δ)).invAndR_right
          obtain ⟨d₂'', hd₂''⟩ := (ih d₂.height (by omega) Y).2 d₂' (by simpa using hd₂')
          simp only [height_cast] at hd₁' hd₁'' hd₂' hd₂''
          exact ⟨andR X Y Γ Δ d₁'' d₂'', by simp; omega⟩
        · obtain ⟨d₁', hd₁'⟩ := (ih d₁.height (by omega) D).2
            (d₁.cast rfl (by rw [Multiset.cons_swap X D, Multiset.cons_swap X D])) (by simp)
          obtain ⟨d₂', hd₂'⟩ := (ih d₂.height (by omega) D).2
            (d₂.cast rfl (by rw [Multiset.cons_swap Y D, Multiset.cons_swap Y D])) (by simp)
          simp only [height_cast] at hd₁' hd₂'
          exact ⟨(andR X Y Γ (D ::ₘ v) (d₁'.cast rfl (Multiset.cons_swap D X v))
            (d₂'.cast rfl (Multiset.cons_swap D Y v))).cast rfl
            (Multiset.cons_swap (X.and Y) D v), by simp; omega⟩
      | orL X Y _ Δ₁ d₁ d₂ =>
        subst hΔ; simp only [height_orL] at hd
        obtain ⟨d₁', hd₁'⟩ := (ih d₁.height (by omega) D).2 d₁ le_rfl
        obtain ⟨d₂', hd₂'⟩ := (ih d₂.height (by omega) D).2 d₂ le_rfl
        exact ⟨orL X Y _ (D ::ₘ Δ) d₁' d₂', by simp; omega⟩
      | orR X Y _ Δ₁ d₁ =>
        simp only [height_orR] at hd
        rcases cons_eq_cons_cons hΔ with ⟨rfl, rfl⟩ | ⟨v, rfl, rfl⟩
        · obtain ⟨d₂, hd₂⟩ := (d₁.cast rfl (cons_cons_swap X Y (X.or Y) Δ)).invOrR
          obtain ⟨d₃, hd₃⟩ := (ih d₁.height (by omega) X).2
            (d₂.cast rfl (congrArg (X ::ₘ ·) (Multiset.cons_swap Y X (Y ::ₘ Δ))))
            (by simpa using hd₂)
          simp only [height_cast] at hd₂ hd₃
          obtain ⟨d₄, hd₄⟩ := (ih d₁.height (by omega) Y).2
            (d₃.cast rfl (cons_cons_swap_symm Y Y X Δ)) (by simpa using hd₃.trans hd₂)
          simp only [height_cast] at hd₄
          exact ⟨orR X Y Γ Δ (d₄.cast rfl (Multiset.cons_swap Y X Δ)), by simp; omega⟩
        · obtain ⟨d₂, hd₂⟩ := (ih d₁.height (by omega) D).2
            (d₁.cast rfl (by rw [cons_cons_swap X Y D, cons_cons_swap X Y D])) (by simp)
          simp only [height_cast] at hd₂
          exact ⟨(orR X Y Γ (D ::ₘ v) (d₂.cast rfl (cons_cons_swap_symm X Y D v))).cast rfl
            (Multiset.cons_swap (X.or Y) D v), by simp; omega⟩
      | matImpL A B _ Δ₁ d₁ d₂ =>
        subst hΔ; simp only [height_matImpL] at hd
        obtain ⟨d₁', hd₁'⟩ := (ih d₁.height (by omega) D).2
          (d₁.cast rfl (by rw [Multiset.cons_swap A.toSeqForm D,
            Multiset.cons_swap A.toSeqForm D])) (by simp)
        obtain ⟨d₂', hd₂'⟩ := (ih d₂.height (by omega) D).2 d₂ le_rfl
        simp only [height_cast] at hd₁'
        exact ⟨matImpL A B _ (D ::ₘ Δ)
          (d₁'.cast rfl (Multiset.cons_swap D A.toSeqForm Δ)) d₂', by simp; omega⟩
      | matImpR A B _ Δ₁ d₁ =>
        simp only [height_matImpR] at hd
        rcases cons_eq_cons_cons hΔ with ⟨rfl, rfl⟩ | ⟨v, rfl, rfl⟩
        · obtain ⟨d₂, hd₂⟩ :=
            (d₁.cast rfl (Multiset.cons_swap B.toSeqForm (SeqForm.matImp A B) Δ)).invMatImpR
          obtain ⟨d₃, hd₃⟩ := (ih d₁.height (by omega) A.toSeqForm).1
            d₂ (by simpa using hd₂)
          obtain ⟨d₄, hd₄⟩ := (ih d₁.height (by omega) B.toSeqForm).2
            d₃ (by simpa using hd₃.trans hd₂)
          simp only [height_cast] at hd₂ hd₃ hd₄
          exact ⟨matImpR A B Γ Δ d₄, by simp; omega⟩
        · obtain ⟨d₂, hd₂⟩ := (ih d₁.height (by omega) D).2
            (d₁.cast rfl (by rw [Multiset.cons_swap B.toSeqForm D,
              Multiset.cons_swap B.toSeqForm D])) (by simp)
          simp only [height_cast] at hd₂
          exact ⟨(matImpR A B Γ (D ::ₘ v)
            (d₂.cast rfl (Multiset.cons_swap D B.toSeqForm v))).cast rfl
            (Multiset.cons_swap (SeqForm.matImp A B) D v), by simp; omega⟩
      | impLR C E A B _ Δ₁ d₁ =>
        rcases cons_eq_cons_cons hΔ with ⟨rfl, _⟩ | ⟨v, rfl, _⟩
        · exact ⟨impLR C E A B _ Δ d₁, le_rfl⟩
        · exact ⟨(impLR C E A B _ (D ::ₘ v) d₁).cast rfl
            (Multiset.cons_swap (SeqForm.imp A B) D v), by simp⟩
      | impR A B _ Δ₁ d₁ =>
        rcases cons_eq_cons_cons hΔ with ⟨rfl, _⟩ | ⟨v, rfl, _⟩
        · exact ⟨impR A B Γ Δ d₁, le_rfl⟩
        · exact ⟨(impR A B Γ (D ::ₘ v) d₁).cast rfl
            (Multiset.cons_swap (SeqForm.imp A B) D v), by simp⟩

/-- Height-preserving left contraction: from $D, D, \Gamma \Rightarrow \Delta$ obtain
$D, \Gamma \Rightarrow \Delta$ with at most the same height. -/
theorem contrL (D : SeqForm V) {Γ Δ : Multiset (SeqForm V)}
    (d : GWFDeriv (D ::ₘ D ::ₘ Γ) Δ) :
    ∃ d' : GWFDeriv (D ::ₘ Γ) Δ, d'.height ≤ d.height :=
  (contr_aux d.height D).1 d le_rfl

/-- Height-preserving right contraction: from $\Gamma \Rightarrow \Delta, D, D$ obtain
$\Gamma \Rightarrow \Delta, D$ with at most the same height. -/
theorem contrR (D : SeqForm V) {Γ Δ : Multiset (SeqForm V)}
    (d : GWFDeriv Γ (D ::ₘ D ::ₘ Δ)) :
    ∃ d' : GWFDeriv Γ (D ::ₘ Δ), d'.height ≤ d.height :=
  (contr_aux d.height D).2 d le_rfl

end GWFDeriv

/-- Height-preserving left contraction for `GWFProvesAt`. -/
theorem GWFProvesAt.contrL {V : Type u} (D : SeqForm V) {n : ℕ}
    {Γ Δ : Multiset (SeqForm V)} (h : GWFProvesAt n (D ::ₘ D ::ₘ Γ) Δ) :
    GWFProvesAt n (D ::ₘ Γ) Δ :=
  let ⟨d, hd⟩ := h; let ⟨d', hd'⟩ := d.contrL D; ⟨d', hd'.trans hd⟩

/-- Height-preserving right contraction for `GWFProvesAt`. -/
theorem GWFProvesAt.contrR {V : Type u} (D : SeqForm V) {n : ℕ}
    {Γ Δ : Multiset (SeqForm V)} (h : GWFProvesAt n Γ (D ::ₘ D ::ₘ Δ)) :
    GWFProvesAt n Γ (D ::ₘ Δ) :=
  let ⟨d, hd⟩ := h; let ⟨d', hd'⟩ := d.contrR D; ⟨d', hd'.trans hd⟩

end Papers.arxiv_2501_02322
