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

public import PaperLib.Logic.NeighborhoodModal.Canonical

/-!
# Classical Modal Language $\mathcal{L}_{\square}$ and Hilbert System $\mathsf{M_{Nec}}$

This module formalizes the classical modal propositional language $\mathcal{L}_{\square} =
\{\wedge, \vee, \supset, \bot, \square\}$ and its Hilbert-style axiomatic system $\mathsf{M_{Nec}}$
(extending classical propositional tautologies with the monotonicity axiom $(\mathrm{M})$,
necessitation axiom $\square\top$, modus ponens, $(RE)$, $(RM)$, and $(Nec)$), together with its
equivalence to the classical modal logic $\mathrm{EM} + \square\top$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_02322.ModalBoxForm`: modal formulas over atomic variables `V` with
  derived connectives `top`, `neg`, `iff`, `conjList`, `disjList`, and syntactic `weight`.
- `Papers.arxiv_2501_02322.ModalBoxForm.toModalFormula` and
  `Papers.arxiv_2501_02322.ModalFormula.elimDia`: injective embedding into `ModalFormula V` and
  its left inverse eliminating $\Diamond$ via $\neg \square \neg$.
- `Papers.arxiv_2501_02322.ModalBoxForm.propEval`,
  `Papers.arxiv_2501_02322.ModalBoxForm.IsTautology`, and
  `Papers.arxiv_2501_02322.ModalBoxForm.subst`: classical propositional truth valuation,
  propositional tautologies, and uniform substitution.
- `Papers.arxiv_2501_02322.MNecProves` and
  `Papers.arxiv_2501_02322.mNecProves_iff_mem_logicEM_add_boxTop`: Hilbert system
  $\mathsf{M_{Nec}}$ and its equivalence with `ModalLogic.add ModalLogic.logicEM
  {ModalFormula.top.box}`.

## Source correspondence

- `Gentzen-style_for_WFN2.tex`:
  - Language $\mathcal{L}_{\square}$ and $\Diamond$-free embedding: `ModalBoxForm`,
    `ModalBoxForm.toModalFormula`, `ModalFormula.elimDia`, `ModalBoxForm.elimDia_toModalFormula`.
  - Classical propositional tautologies and substitution: `ModalBoxForm.propEval`,
    `ModalBoxForm.IsTautology`, `ModalBoxForm.subst`, `ModalBoxForm.IsTautology.subst`.
  - Hilbert system $\mathsf{M_{Nec}}$ and equivalence with $\mathrm{EM} + \square\top$:
    `MNecProves`, `MNecProves.subst`, `mNecProves_iff_mem_logicEM_add_boxTop`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_02322

universe u

/-! ### Modal Propositional Language $\mathcal{L}_{\square}$ -/

/-- Formulas of the classical modal propositional language $\mathcal{L}_{\square} =
\{\wedge, \vee, \supset, \bot, \square\}$ over atomic variables `V`. -/
inductive ModalBoxForm (V : Type u) : Type u
  /-- Atomic proposition $p \in V$. -/
  | var (p : V) : ModalBoxForm V
  /-- Falsum constant $\bot$. -/
  | bot : ModalBoxForm V
  /-- Conjunction $A \wedge B$. -/
  | and (A B : ModalBoxForm V) : ModalBoxForm V
  /-- Disjunction $A \vee B$. -/
  | or (A B : ModalBoxForm V) : ModalBoxForm V
  /-- Material implication $A \supset B$. -/
  | imp (A B : ModalBoxForm V) : ModalBoxForm V
  /-- Necessity modality $\square A$. -/
  | box (A : ModalBoxForm V) : ModalBoxForm V
  deriving DecidableEq

namespace ModalBoxForm

variable {V : Type u}

/-- `ModalBoxForm V` is inhabited by `ModalBoxForm.bot`. -/
instance instInhabited : Inhabited (ModalBoxForm V) := ⟨.bot⟩

/-- Derived verum $\top \equiv \bot \supset \bot$. -/
def top : ModalBoxForm V := ModalBoxForm.bot.imp .bot

/-- Definitional expansion of `ModalBoxForm.top`. -/
lemma top_def : (top : ModalBoxForm V) = ModalBoxForm.bot.imp .bot := rfl

/-- Derived negation $\neg A \equiv A \supset \bot$. -/
def neg (A : ModalBoxForm V) : ModalBoxForm V := A.imp .bot

/-- Definitional expansion of `ModalBoxForm.neg`. -/
lemma neg_def (A : ModalBoxForm V) : A.neg = A.imp .bot := rfl

/-- Derived biconditional $A \leftrightarrow B \equiv (A \supset B) \wedge (B \supset A)$. -/
def iff (A B : ModalBoxForm V) : ModalBoxForm V := (A.imp B).and (B.imp A)

/-- Definitional expansion of `ModalBoxForm.iff`. -/
lemma iff_def (A B : ModalBoxForm V) : A.iff B = (A.imp B).and (B.imp A) := rfl

/-- Finite conjunction of a list of $\mathcal{L}_{\square}$ formulas. -/
def conjList : List (ModalBoxForm V) → ModalBoxForm V
  | [] => top
  | [A] => A
  | A :: B :: l => A.and (conjList (B :: l))

/-- Definitional expansion of `ModalBoxForm.conjList` on the empty list. -/
@[simp] theorem conjList_nil : (conjList ([] : List (ModalBoxForm V))) = top := rfl

/-- Definitional expansion of `ModalBoxForm.conjList` on a singleton list. -/
@[simp] theorem conjList_singleton (A : ModalBoxForm V) : conjList [A] = A := rfl

/-- Definitional expansion of `ModalBoxForm.conjList` on a list of length at least two. -/
@[simp] theorem conjList_cons_cons (A B : ModalBoxForm V) (l : List (ModalBoxForm V)) :
    conjList (A :: B :: l) = A.and (conjList (B :: l)) := rfl

/-- Finite disjunction of a list of $\mathcal{L}_{\square}$ formulas. -/
def disjList : List (ModalBoxForm V) → ModalBoxForm V
  | [] => .bot
  | [A] => A
  | A :: B :: l => A.or (disjList (B :: l))

/-- Definitional expansion of `ModalBoxForm.disjList` on the empty list. -/
@[simp] theorem disjList_nil : (disjList ([] : List (ModalBoxForm V))) = .bot := rfl

/-- Definitional expansion of `ModalBoxForm.disjList` on a singleton list. -/
@[simp] theorem disjList_singleton (A : ModalBoxForm V) : disjList [A] = A := rfl

/-- Definitional expansion of `ModalBoxForm.disjList` on a list of length at least two. -/
@[simp] theorem disjList_cons_cons (A B : ModalBoxForm V) (l : List (ModalBoxForm V)) :
    disjList (A :: B :: l) = A.or (disjList (B :: l)) := rfl

/-- Syntactic weight of an $\mathcal{L}_{\square}$ formula. -/
def weight : ModalBoxForm V → ℕ
  | .var _ | .bot => 0
  | .and A B | .or A B | .imp A B => A.weight + B.weight + 1
  | .box A => A.weight + 1

/-- Definitional expansion of `ModalBoxForm.weight`. -/
lemma weight_def (A : ModalBoxForm V) :
    A.weight = match A with
      | .var _ | .bot => 0 | .and B C | .or B C | .imp B C => B.weight + C.weight + 1
      | .box B => B.weight + 1 := by cases A <;> rfl

/-- Weight of an atomic proposition is `0`. -/
@[simp, grind =] theorem weight_var (p : V) : (var p).weight = 0 := rfl

/-- Weight of `ModalBoxForm.bot` is `0`. -/
@[simp, grind =] theorem weight_bot : (bot : ModalBoxForm V).weight = 0 := rfl

/-- Weight of `A.and B` is `A.weight + B.weight + 1`. -/
@[simp, grind =]
theorem weight_and (A B : ModalBoxForm V) : (A.and B).weight = A.weight + B.weight + 1 := rfl

/-- Weight of `A.or B` is `A.weight + B.weight + 1`. -/
@[simp, grind =]
theorem weight_or (A B : ModalBoxForm V) : (A.or B).weight = A.weight + B.weight + 1 := rfl

/-- Weight of `A.imp B` is `A.weight + B.weight + 1`. -/
@[simp, grind =]
theorem weight_imp (A B : ModalBoxForm V) : (A.imp B).weight = A.weight + B.weight + 1 := rfl

/-- Weight of `A.box` is `A.weight + 1`. -/
@[simp, grind =] theorem weight_box (A : ModalBoxForm V) : A.box.weight = A.weight + 1 := rfl

/-! ### Embedding into `ModalFormula` and $\Diamond$-Elimination -/

/-- Canonical embedding of $\mathcal{L}_{\square}$ formulas into `ModalFormula V`, mapping
material implication $A \supset B$ to `ModalFormula.nbhdImp` ($\neg A \vee B$). -/
def toModalFormula : ModalBoxForm V → ModalFormula V
  | .var p => .var p
  | .bot => .bot
  | .and A B => A.toModalFormula.and B.toModalFormula
  | .or A B => A.toModalFormula.or B.toModalFormula
  | .imp A B => A.toModalFormula.nbhdImp B.toModalFormula
  | .box A => A.toModalFormula.box

/-- Definitional expansion of `ModalBoxForm.toModalFormula`. -/
lemma toModalFormula_def (A : ModalBoxForm V) :
    A.toModalFormula = match A with
      | .var p => .var p | .bot => .bot
      | .and B C => B.toModalFormula.and C.toModalFormula
      | .or B C => B.toModalFormula.or C.toModalFormula
      | .imp B C => B.toModalFormula.nbhdImp C.toModalFormula
      | .box B => B.toModalFormula.box := by cases A <;> rfl

/-- `ModalBoxForm.toModalFormula` on an atomic variable. -/
@[simp, grind =]
theorem toModalFormula_var (p : V) : (var p).toModalFormula = ModalFormula.var p := rfl

/-- `ModalBoxForm.toModalFormula` on `ModalBoxForm.bot`. -/
@[simp, grind =]
theorem toModalFormula_bot : (bot : ModalBoxForm V).toModalFormula = ModalFormula.bot := rfl

/-- `ModalBoxForm.toModalFormula` on `A.and B`. -/
@[simp, grind =] theorem toModalFormula_and (A B : ModalBoxForm V) :
    (A.and B).toModalFormula = A.toModalFormula.and B.toModalFormula := rfl

/-- `ModalBoxForm.toModalFormula` on `A.or B`. -/
@[simp, grind =] theorem toModalFormula_or (A B : ModalBoxForm V) :
    (A.or B).toModalFormula = A.toModalFormula.or B.toModalFormula := rfl

/-- `ModalBoxForm.toModalFormula` on `A.imp B`. -/
@[simp, grind =] theorem toModalFormula_imp (A B : ModalBoxForm V) :
    (A.imp B).toModalFormula = A.toModalFormula.nbhdImp B.toModalFormula := rfl

/-- `ModalBoxForm.toModalFormula` on `A.box`. -/
@[simp, grind =]
theorem toModalFormula_box (A : ModalBoxForm V) : A.box.toModalFormula = A.toModalFormula.box := rfl

private lemma toModalFormula_ne_neg (A : ModalBoxForm V) (φ : ModalFormula V) :
    A.toModalFormula ≠ φ.neg := by cases A <;> simp [ModalFormula.nbhdImp_def]

/-- The canonical embedding `ModalBoxForm.toModalFormula` is injective. -/
theorem toModalFormula_injective : Function.Injective (toModalFormula (V := V)) := by
  intro A B h
  induction A generalizing B <;> cases B <;>
    simp only [toModalFormula_var, toModalFormula_bot, toModalFormula_and, toModalFormula_or,
      toModalFormula_imp, toModalFormula_box, ModalFormula.nbhdImp_def, ModalFormula.var.injEq,
      ModalFormula.and.injEq, ModalFormula.or.injEq, ModalFormula.neg.injEq,
      ModalFormula.box.injEq, reduceCtorEq] at h
  case var.var => subst h; rfl
  case bot.bot => rfl
  case and.and _ _ ih₁ ih₂ _ _ | imp.imp _ _ ih₁ ih₂ _ _ | or.or _ _ ih₁ ih₂ _ _ =>
    rw [ih₁ h.1, ih₂ h.2]
  case box.box _ ih _ => rw [ih h]
  case or.imp => exact False.elim (toModalFormula_ne_neg _ _ h.1)
  case imp.or => exact False.elim (toModalFormula_ne_neg _ _ h.1.symm)

/-- Injectivity equivalence for `ModalBoxForm.toModalFormula`. -/
@[simp, grind =] theorem toModalFormula_inj {A B : ModalBoxForm V} :
    A.toModalFormula = B.toModalFormula ↔ A = B := toModalFormula_injective.eq_iff

end ModalBoxForm

namespace ModalFormula

/-- Translation from `ModalFormula V` to `ModalBoxForm V` eliminating $\top$, $\neg$, and
$\Diamond$ via $\neg \square \neg$, while recovering material implication $A \supset B$ from
$\neg A \vee B$. -/
def elimDia {V : Type u} : ModalFormula V → ModalBoxForm V
  | .var p => .var p
  | .top => ModalBoxForm.top
  | .bot => .bot
  | .and φ ψ => (elimDia φ).and (elimDia ψ)
  | .or (.neg φ) ψ => (elimDia φ).imp (elimDia ψ)
  | .or φ ψ => (elimDia φ).or (elimDia ψ)
  | .neg φ => (elimDia φ).neg
  | .box φ => (elimDia φ).box
  | .dia φ => (elimDia φ).neg.box.neg

end ModalFormula

namespace ModalBoxForm

variable {V : Type u}

/-- `ModalFormula.elimDia` is a left inverse to `ModalBoxForm.toModalFormula`. -/
@[simp] theorem elimDia_toModalFormula (φ : ModalBoxForm V) :
    ModalFormula.elimDia φ.toModalFormula = φ := by
  induction φ with
  | var _ | bot => rfl
  | and A B ihA ihB => simp [ModalFormula.elimDia, ihA, ihB]
  | or A B ihA ihB =>
    cases A <;> simp [ModalFormula.elimDia, ModalFormula.nbhdImp_def] at ihA ⊢ <;> simp [ihA, ihB]
  | imp A B ihA ihB => simp [ModalFormula.elimDia, ModalFormula.nbhdImp_def, ihA, ihB]
  | box A ihA => simp [ModalFormula.elimDia, ihA]

/-! ### Classical Tautologies and Simultaneous Substitution -/

/-- Propositional Boolean valuation of an $\mathcal{L}_{\square}$ formula under variable
assignment `v : V → Bool` and boxed-subformula assignment `bBox : ModalBoxForm V → Bool`. -/
def propEval (v : V → Bool) (bBox : ModalBoxForm V → Bool) : ModalBoxForm V → Bool
  | .var p => v p
  | .bot => false
  | .and A B => propEval v bBox A && propEval v bBox B
  | .or A B => propEval v bBox A || propEval v bBox B
  | .imp A B => !(propEval v bBox A) || propEval v bBox B
  | .box A => bBox A

/-- Definitional expansion of `ModalBoxForm.propEval`. -/
lemma propEval_def (v : V → Bool) (bBox : ModalBoxForm V → Bool) (A : ModalBoxForm V) :
    A.propEval v bBox = match A with
      | .var p => v p | .bot => false
      | .and B C => B.propEval v bBox && C.propEval v bBox
      | .or B C => B.propEval v bBox || C.propEval v bBox
      | .imp B C => !(B.propEval v bBox) || C.propEval v bBox
      | .box B => bBox B := by cases A <;> rfl

/-- Evaluation of a propositional variable under `propEval`. -/
@[simp, grind =] theorem propEval_var (v : V → Bool) (bBox : ModalBoxForm V → Bool) (p : V) :
    (var p).propEval v bBox = v p := rfl

/-- Evaluation of $\bot$ under `propEval`. -/
@[simp, grind =] theorem propEval_bot (v : V → Bool) (bBox : ModalBoxForm V → Bool) :
    (bot : ModalBoxForm V).propEval v bBox = false := rfl

/-- Evaluation of conjunction under `propEval`. -/
@[simp, grind =] theorem propEval_and (v : V → Bool) (bBox : ModalBoxForm V → Bool)
    (A B : ModalBoxForm V) : (A.and B).propEval v bBox = (A.propEval v bBox && B.propEval v bBox) :=
  rfl

/-- Evaluation of disjunction under `propEval`. -/
@[simp, grind =] theorem propEval_or (v : V → Bool) (bBox : ModalBoxForm V → Bool)
    (A B : ModalBoxForm V) : (A.or B).propEval v bBox = (A.propEval v bBox || B.propEval v bBox) :=
  rfl

/-- Evaluation of implication under `propEval`. -/
@[simp, grind =] theorem propEval_imp (v : V → Bool) (bBox : ModalBoxForm V → Bool)
    (A B : ModalBoxForm V) :
    (A.imp B).propEval v bBox = (!(A.propEval v bBox) || B.propEval v bBox) := rfl

/-- Evaluation of $\square A$ under `propEval`. -/
@[simp, grind =] theorem propEval_box (v : V → Bool) (bBox : ModalBoxForm V → Bool)
    (A : ModalBoxForm V) : A.box.propEval v bBox = bBox A := rfl

/-- Evaluation of derived $\top$ under `propEval`. -/
@[simp, grind =] theorem propEval_top (v : V → Bool) (bBox : ModalBoxForm V → Bool) :
    (top : ModalBoxForm V).propEval v bBox = true := rfl

/-- Evaluation of derived negation under `propEval`. -/
@[simp, grind =] theorem propEval_neg (v : V → Bool) (bBox : ModalBoxForm V → Bool)
    (A : ModalBoxForm V) : A.neg.propEval v bBox = !(A.propEval v bBox) := by simp [neg_def]

/-- Evaluation of derived biconditional under `propEval`. -/
@[simp, grind =] theorem propEval_iff (v : V → Bool) (bBox : ModalBoxForm V → Bool)
    (A B : ModalBoxForm V) :
    (A.iff B).propEval v bBox = (A.propEval v bBox == B.propEval v bBox) := by
  rw [iff_def, propEval_and, propEval_imp, propEval_imp]
  cases A.propEval v bBox <;> cases B.propEval v bBox <;> rfl

/-- An $\mathcal{L}_{\square}$ formula is a *classical propositional tautology* if it evaluates to
`true` under every Boolean assignment to propositional variables and boxed subformulas. -/
def IsTautology (A : ModalBoxForm V) : Prop :=
  ∀ (v : V → Bool) (bBox : ModalBoxForm V → Bool), A.propEval v bBox = true

/-- Definitional expansion of `ModalBoxForm.IsTautology`. -/
lemma isTautology_def (A : ModalBoxForm V) :
    A.IsTautology =
      ∀ (v : V → Bool) (bBox : ModalBoxForm V → Bool), A.propEval v bBox = true := rfl

/-- Characterization of `ModalBoxForm.IsTautology`. -/
@[simp, grind =] theorem isTautology_iff {A : ModalBoxForm V} :
    A.IsTautology ↔ ∀ (v : V → Bool) (bBox : ModalBoxForm V → Bool), A.propEval v bBox = true :=
  Iff.rfl

/-- Simultaneous uniform substitution on $\mathcal{L}_{\square}$ formulas. -/
def subst (σ : V → ModalBoxForm V) : ModalBoxForm V → ModalBoxForm V
  | .var p => σ p
  | .bot => .bot
  | .and A B => (subst σ A).and (subst σ B)
  | .or A B => (subst σ A).or (subst σ B)
  | .imp A B => (subst σ A).imp (subst σ B)
  | .box A => (subst σ A).box

/-- `ModalBoxForm.subst` on an atomic variable. -/
@[simp, grind =] theorem subst_var (σ : V → ModalBoxForm V) (p : V) : (var p).subst σ = σ p := rfl

/-- `ModalBoxForm.subst` on `ModalBoxForm.bot`. -/
@[simp, grind =]
theorem subst_bot (σ : V → ModalBoxForm V) : (bot : ModalBoxForm V).subst σ = .bot := rfl

/-- `ModalBoxForm.subst` on `A.and B`. -/
@[simp, grind =] theorem subst_and (σ : V → ModalBoxForm V) (A B : ModalBoxForm V) :
    (A.and B).subst σ = (A.subst σ).and (B.subst σ) := rfl

/-- `ModalBoxForm.subst` on `A.or B`. -/
@[simp, grind =] theorem subst_or (σ : V → ModalBoxForm V) (A B : ModalBoxForm V) :
    (A.or B).subst σ = (A.subst σ).or (B.subst σ) := rfl

/-- `ModalBoxForm.subst` on `A.imp B`. -/
@[simp, grind =] theorem subst_imp (σ : V → ModalBoxForm V) (A B : ModalBoxForm V) :
    (A.imp B).subst σ = (A.subst σ).imp (B.subst σ) := rfl

/-- `ModalBoxForm.subst` on `A.box`. -/
@[simp, grind =]
theorem subst_box (σ : V → ModalBoxForm V) (A : ModalBoxForm V) : A.box.subst σ = (A.subst σ).box :=
  rfl

/-- `ModalBoxForm.subst` fixes `ModalBoxForm.top`. -/
@[simp, grind =]
theorem subst_top (σ : V → ModalBoxForm V) : (top : ModalBoxForm V).subst σ = top := rfl

/-- `ModalBoxForm.subst` commutes with `ModalBoxForm.neg`. -/
@[simp, grind =]
theorem subst_neg (σ : V → ModalBoxForm V) (A : ModalBoxForm V) : A.neg.subst σ = (A.subst σ).neg :=
  rfl

/-- `ModalBoxForm.subst` commutes with `ModalBoxForm.iff`. -/
@[simp, grind =] theorem subst_iff (σ : V → ModalBoxForm V) (A B : ModalBoxForm V) :
    (A.iff B).subst σ = (A.subst σ).iff (B.subst σ) := rfl

/-- Uniform substitution preserves classical propositional tautologies. -/
theorem IsTautology.subst {A : ModalBoxForm V} (h : A.IsTautology) (σ : V → ModalBoxForm V) :
    (A.subst σ).IsTautology := by
  intro v bBox
  have heval : ∀ B : ModalBoxForm V, (B.subst σ).propEval v bBox =
      B.propEval (fun p ↦ (σ p).propEval v bBox) (fun C ↦ bBox (C.subst σ)) := by
    intro B; induction B <;> simp [*]
  rw [heval A]; exact h _ _

end ModalBoxForm

/-! ### Hilbert System $\mathsf{M_{Nec}}$ and Equivalence with $\mathrm{EM} + \square\top$ -/

/-- Hilbert-style axiomatic system $\mathsf{M_{Nec}}$ over $\mathcal{L}_{\square}$, extending
classical propositional tautologies with the monotonicity axiom $(\mathrm{M})$, necessitation
axiom $\square\top$, modus ponens, congruence $(RE)$, monotonicity $(RM)$, and necessitation
$(Nec)$. -/
inductive MNecProves {V : Type u} : ModalBoxForm V → Prop
  /-- Classical propositional tautology. -/
  | taut {A : ModalBoxForm V} (h : A.IsTautology) : MNecProves A
  /-- Monotonicity axiom $\square(A \wedge B) \supset (\square A \wedge \square B)$. -/
  | axM (A B : ModalBoxForm V) : MNecProves ((A.and B).box.imp (A.box.and B.box))
  /-- Necessitation axiom $\square\top$. -/
  | axNec : MNecProves (ModalBoxForm.top.box : ModalBoxForm V)
  /-- Modus ponens from $A \supset B$ and $A$ to $B$. -/
  | mp {A B : ModalBoxForm V} : MNecProves (A.imp B) → MNecProves A → MNecProves B
  /-- Congruence rule $(RE)$ from $A \leftrightarrow B$ to $\square A \leftrightarrow \square B$. -/
  | re {A B : ModalBoxForm V} : MNecProves (A.iff B) → MNecProves (A.box.iff B.box)
  /-- Monotonicity rule $(RM)$ from $A \supset B$ to $\square A \supset \square B$. -/
  | rm {A B : ModalBoxForm V} : MNecProves (A.imp B) → MNecProves (A.box.imp B.box)
  /-- Necessitation rule $(Nec)$ from $A$ to $\square A$. -/
  | nec {A : ModalBoxForm V} : MNecProves A → MNecProves A.box

namespace MNecProves

variable {V : Type u}

private lemma taut_mp {A B : ModalBoxForm V} (ht : (A.imp B).IsTautology)
    (h : MNecProves A) : MNecProves B := mp (taut ht) h

private lemma taut_mp2 {A B C : ModalBoxForm V} (ht : (A.imp (B.imp C)).IsTautology)
    (h1 : MNecProves A) (h2 : MNecProves B) : MNecProves C := mp (mp (taut ht) h1) h2

/-- Reflexivity of implication in $\mathsf{M_{Nec}}$. -/
theorem imp_refl (A : ModalBoxForm V) : MNecProves (A.imp A) :=
  taut fun v b ↦ by simp only [ModalBoxForm.propEval_imp]; cases A.propEval v b <;> rfl

/-- Reflexivity of biconditional in $\mathsf{M_{Nec}}$. -/
theorem iff_refl (A : ModalBoxForm V) : MNecProves (A.iff A) := taut fun v b ↦ by simp

/-- Transitivity of implication in $\mathsf{M_{Nec}}$. -/
theorem imp_trans {A B C : ModalBoxForm V} (h1 : MNecProves (A.imp B))
    (h2 : MNecProves (B.imp C)) : MNecProves (A.imp C) :=
  taut_mp2 (fun v b ↦ by
    simp only [ModalBoxForm.propEval_imp]
    cases A.propEval v b <;> cases B.propEval v b <;> cases C.propEval v b <;> rfl) h1 h2

/-- Introduction of biconditional in $\mathsf{M_{Nec}}$. -/
theorem iff_intro {A B : ModalBoxForm V} (h1 : MNecProves (A.imp B))
    (h2 : MNecProves (B.imp A)) : MNecProves (A.iff B) :=
  taut_mp2 (fun v b ↦ by
    simp only [ModalBoxForm.propEval_imp, ModalBoxForm.propEval_iff]
    cases A.propEval v b <;> cases B.propEval v b <;> rfl) h1 h2

/-- Left elimination of biconditional in $\mathsf{M_{Nec}}$. -/
theorem iff_mp {A B : ModalBoxForm V} (h : MNecProves (A.iff B)) : MNecProves (A.imp B) :=
  taut_mp (fun v b ↦ by
    simp only [ModalBoxForm.propEval_imp, ModalBoxForm.propEval_iff]
    cases A.propEval v b <;> cases B.propEval v b <;> rfl) h

/-- Right elimination of biconditional in $\mathsf{M_{Nec}}$. -/
theorem iff_mpr {A B : ModalBoxForm V} (h : MNecProves (A.iff B)) : MNecProves (B.imp A) :=
  taut_mp (fun v b ↦ by
    simp only [ModalBoxForm.propEval_imp, ModalBoxForm.propEval_iff]
    cases A.propEval v b <;> cases B.propEval v b <;> rfl) h

/-- Uniform substitution preserves provability in $\mathsf{M_{Nec}}$. -/
theorem subst (σ : V → ModalBoxForm V) {A : ModalBoxForm V} (h : MNecProves A) :
    MNecProves (A.subst σ) := by
  induction h with
  | taut ht => exact taut (ht.subst σ)
  | axM B C => exact axM (B.subst σ) (C.subst σ)
  | axNec => exact axNec
  | mp _ _ ih1 ih2 => exact mp ih1 ih2
  | re _ ih => exact re ih
  | rm _ ih => exact rm ih
  | nec _ ih => exact nec ih

end MNecProves

private lemma mNecProves_elimDia_or {V : Type u} (α β : ModalFormula V) :
    MNecProves ((ModalFormula.elimDia (α.or β)).iff
      ((ModalFormula.elimDia α).or (ModalFormula.elimDia β))) := by
  cases α with
  | neg χ =>
    refine MNecProves.taut fun v b ↦ ?_
    simp only [ModalFormula.elimDia, ModalBoxForm.propEval_iff, ModalBoxForm.propEval_imp,
      ModalBoxForm.propEval_or, ModalBoxForm.propEval_neg]
    cases (ModalFormula.elimDia χ).propEval v b <;>
      cases (ModalFormula.elimDia β).propEval v b <;> rfl
  | var _ | top | bot | and _ _ | or _ _ | box _ | dia _ => exact MNecProves.iff_refl _

private lemma mNecProves_congr₂ {V : Type u} (f : ModalBoxForm V → ModalBoxForm V → ModalBoxForm V)
    (bf : Bool → Bool → Bool)
    (hf : ∀ v b A B, (f A B).propEval v b = bf (A.propEval v b) (B.propEval v b))
    {A₁ A₂ B₁ B₂ : ModalBoxForm V} (h1 : MNecProves (A₁.iff A₂)) (h2 : MNecProves (B₁.iff B₂)) :
    MNecProves ((f A₁ B₁).iff (f A₂ B₂)) :=
  MNecProves.taut_mp2 (fun v b ↦ by
    cases hA1 : A₁.propEval v b <;> cases hA2 : A₂.propEval v b <;>
      cases hB1 : B₁.propEval v b <;> cases hB2 : B₂.propEval v b <;>
      simp [hf, hA1, hA2, hB1, hB2]) h1 h2

private lemma mNecProves_congr_neg {V : Type u} {A₁ A₂ : ModalBoxForm V}
    (h : MNecProves (A₁.iff A₂)) : MNecProves (A₁.neg.iff A₂.neg) :=
  mNecProves_congr₂ ModalBoxForm.imp (fun a b ↦ !a || b) (fun _ _ _ _ ↦ rfl)
    h (MNecProves.iff_refl .bot)

private lemma mNecProves_iff_trans {V : Type u} {A B C : ModalBoxForm V}
    (h1 : MNecProves (A.iff B)) (h2 : MNecProves (B.iff C)) : MNecProves (A.iff C) :=
  MNecProves.iff_intro
    (MNecProves.imp_trans (MNecProves.iff_mp h1) (MNecProves.iff_mp h2))
    (MNecProves.imp_trans (MNecProves.iff_mpr h2) (MNecProves.iff_mpr h1))

private lemma mNecProves_elimDia_subst {V : Type u} :
    ∀ (φ : ModalFormula V) (σ : V → ModalFormula V),
      MNecProves ((ModalFormula.elimDia (φ.subst σ)).iff
        ((ModalFormula.elimDia φ).subst (fun k ↦ ModalFormula.elimDia (σ k))))
  | .var _, _ | .top, _ | .bot, _ => MNecProves.iff_refl _
  | .and φ ψ, σ =>
    mNecProves_congr₂ ModalBoxForm.and (· && ·) (fun _ _ _ _ ↦ rfl)
      (mNecProves_elimDia_subst φ σ) (mNecProves_elimDia_subst ψ σ)
  | .or φ ψ, σ => by
    cases φ with
    | neg χ =>
      exact mNecProves_congr₂ ModalBoxForm.imp (fun a b ↦ !a || b) (fun _ _ _ _ ↦ rfl)
        (mNecProves_elimDia_subst χ σ) (mNecProves_elimDia_subst ψ σ)
    | var _ | top | bot | and _ _ | or _ _ | box _ | dia _ =>
      exact mNecProves_iff_trans (mNecProves_elimDia_or _ (ψ.subst σ))
        (mNecProves_congr₂ ModalBoxForm.or (· || ·) (fun _ _ _ _ ↦ rfl)
          (mNecProves_elimDia_subst _ σ) (mNecProves_elimDia_subst ψ σ))
  | .neg φ, σ => mNecProves_congr_neg (mNecProves_elimDia_subst φ σ)
  | .box φ, σ => MNecProves.re (mNecProves_elimDia_subst φ σ)
  | .dia φ, σ =>
    mNecProves_congr_neg (MNecProves.re (mNecProves_congr_neg (mNecProves_elimDia_subst φ σ)))

private lemma propEval_elimDia {V : Type u} (v : V → Bool) (bBox : ModalBoxForm V → Bool) :
    ∀ ψ : ModalFormula V,
      ψ.propEval v (fun χ ↦ bBox (ModalFormula.elimDia χ)) =
        (ModalFormula.elimDia ψ).propEval v bBox
  | .var _ | .top | .bot | .box _ => rfl
  | .and ψ₁ ψ₂ => by
    simp [ModalFormula.elimDia, propEval_elimDia v bBox ψ₁, propEval_elimDia v bBox ψ₂]
  | .or ψ₁ ψ₂ => by
    have ih1 := propEval_elimDia v bBox ψ₁; have ih2 := propEval_elimDia v bBox ψ₂
    cases ψ₁ with
    | neg χ => have ihχ := propEval_elimDia v bBox χ; simp [ModalFormula.elimDia, ihχ, ih2]
    | var _ | top | bot | and _ _ | or _ _ | box _ | dia _ => simp [ModalFormula.elimDia, ih1, ih2]
  | .neg ψ₁ => by simp [ModalFormula.elimDia, propEval_elimDia v bBox ψ₁]
  | .dia ψ₁ => by simp [ModalFormula.elimDia]

private lemma mNecProves_elimDia_of_generated {φ : ModalFormula ℕ}
    (h : ModalLogic.Generated {ModalLogic.axM 0 1, ModalFormula.top.box} φ) :
    MNecProves (ModalFormula.elimDia φ) := by
  induction h with
  | ax hmem =>
    rcases hmem with rfl | rfl
    exacts [MNecProves.axM (.var 0) (.var 1), MNecProves.axNec]
  | @taut ψ ht =>
    exact MNecProves.taut fun v bBox ↦ by rw [← propEval_elimDia v bBox ψ]; exact ht v _
  | mp _ _ ih1 ih2 => exact MNecProves.mp ih1 ih2
  | subst σ _ ih =>
    exact MNecProves.mp (MNecProves.iff_mpr (mNecProves_elimDia_subst _ σ))
      (ih.subst (fun k ↦ ModalFormula.elimDia (σ k)))
  | re _ ih => exact MNecProves.re ih

/-- Equivalence between Hilbert provability in $\mathsf{M_{Nec}}$ and membership in the
classical modal logic $\mathrm{EM} + \square\top$ (`ModalLogic.add ModalLogic.logicEM
{ModalFormula.top.box}`). -/
theorem mNecProves_iff_mem_logicEM_add_boxTop (A : ModalBoxForm ℕ) :
    MNecProves A ↔
      A.toModalFormula ∈ ModalLogic.add ModalLogic.logicEM {ModalFormula.top.box} := by
  constructor
  · intro h
    let L : Set (ModalFormula ℕ) := ModalLogic.add ModalLogic.logicEM {ModalFormula.top.box}
    have hL : ModalLogic.IsClosed L := ModalLogic.isClosed_add _ _
    have hEM : ModalLogic.logicEM ⊆ L := ModalLogic.subset_add_left _ _
    have hboxTop : ModalFormula.top.box ∈ L := ModalLogic.subset_add_right _ _ rfl
    induction h with
    | taut ht =>
      refine hL.taut fun v bBox ↦ ?_
      have heval : ∀ B : ModalBoxForm ℕ,
          B.toModalFormula.propEval v bBox = B.propEval v (fun C ↦ bBox C.toModalFormula) := by
        intro B; induction B <;> simp [*]
      rw [heval]; exact ht v _
    | axM B C => exact ModalLogic.axM_instance_mem hL hEM B.toModalFormula C.toModalFormula
    | axNec => exact hL.mp (hL.iff_mp (hL.re (hL.taut fun _ _ ↦ rfl))) hboxTop
    | mp _ _ ih1 ih2 => exact hL.mp ih1 ih2
    | re _ ih => exact hL.re ih
    | rm _ ih => exact hL.rm_of_logicEM_subset hEM ih
    | @nec B _ ih =>
      have h1 : (B.toModalFormula.nbhdImp
          (ModalFormula.top.nbhdImp B.toModalFormula)).IsTautology := fun v b ↦ by
        simp only [ModalFormula.propEval_nbhdImp, ModalFormula.propEval_top]
        cases B.toModalFormula.propEval v b <;> rfl
      have h2 : (B.toModalFormula.nbhdImp ModalFormula.top).IsTautology := fun v b ↦ by
        simp only [ModalFormula.propEval_nbhdImp, ModalFormula.propEval_top]
        cases B.toModalFormula.propEval v b <;> rfl
      exact hL.mp (hL.iff_mp (hL.re (hL.iff_intro (hL.mp (hL.taut h1) ih) (hL.taut h2)))) hboxTop
  · intro h
    let G : Set (ModalFormula ℕ) := ModalLogic.ofAxioms {ModalLogic.axM 0 1, ModalFormula.top.box}
    have hG : ModalLogic.IsClosed G := ModalLogic.isClosed_ofAxioms _
    have hEM : ModalLogic.logicEM ⊆ G := ModalLogic.ofAxioms_subset hG
      (by rintro _ rfl; exact ModalLogic.subset_ofAxioms _ (Or.inl rfl))
    have hsub : ModalLogic.add ModalLogic.logicEM {ModalFormula.top.box} ⊆ G :=
      ModalLogic.ofAxioms_subset hG (by
        rintro φ (hφ | rfl); exacts [hEM hφ, ModalLogic.subset_ofAxioms _ (Or.inr rfl)])
    simpa only [ModalBoxForm.elimDia_toModalFormula] using mNecProves_elimDia_of_generated (hsub h)

end Papers.arxiv_2501_02322
