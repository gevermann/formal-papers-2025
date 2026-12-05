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

public import Papers.arxiv_2511_22371.Defs

/-!
# Hyperintensional Intention: Semantic and Solution-Set API

Basic unfolding lemmas, `@[simp]`/`@[grind]` equational APIs, and solution-set properties for
classical propositional formulas, bi-modal intention formulas, problem models, and
problem-sensitive Kripke models in Daniil Khaitovich and Aybüke Özgün,
*"Hyperintensional Intention"* (`arXiv:2511.22371v1`, Sections 4.1–4.2 and Appendix A Lemma 2).
-/

public section

namespace Papers.arxiv_2511_22371

universe u w v

variable {Atom : Type u}

namespace CPLFormula

/-! ### Classical Propositional Connectives, Variables, and Truth Sets -/

/-- Unfolding equation for derived falsum $\bot := \neg \top$ in $\mathcal{L}_{CPL}$. -/
theorem bot_def : (bot : CPLFormula Atom) = .neg .top := rfl
/-- Unfolding equation for derived implication $\varphi \to \psi := \neg \varphi \lor \psi$. -/
theorem imp_def (φ ψ : CPLFormula Atom) : φ.imp ψ = φ.neg.or ψ := rfl
/-- Unfolding equation for derived biconditional $\varphi \leftrightarrow \psi$. -/
theorem biimp_def (φ ψ : CPLFormula Atom) : φ.biimp ψ = (φ.imp ψ).and (ψ.imp φ) := rfl

/-- Structural equation for the finite set $\mathrm{Var}(\varphi)$ of propositional variables. -/
theorem vars_def [DecidableEq Atom] (φ : CPLFormula Atom) :
    φ.vars = match φ with
      | .top => ∅ | .var p => {p} | .neg ψ => ψ.vars
      | .or ψ χ => ψ.vars ∪ χ.vars | .and ψ χ => ψ.vars ∪ χ.vars := by
  cases φ <;> rfl

/-- Variables of $\top$ are empty. -/
@[simp, grind =] theorem vars_top [DecidableEq Atom] : (.top : CPLFormula Atom).vars = ∅ := rfl
/-- Variables of an atomic proposition $p$ form `{p}`. -/
@[simp, grind =] theorem vars_var [DecidableEq Atom] (p : Atom) : (var p).vars = {p} := rfl
/-- Negation preserves the variable set. -/
@[simp, grind =] theorem vars_neg [DecidableEq Atom] (φ : CPLFormula Atom) :
    φ.neg.vars = φ.vars := rfl
/-- Variables of a disjunction are the union of its disjuncts' variables. -/
@[simp, grind =] theorem vars_or [DecidableEq Atom] (φ ψ : CPLFormula Atom) :
    (φ.or ψ).vars = φ.vars ∪ ψ.vars := rfl
/-- Variables of a conjunction are the union of its conjuncts' variables. -/
@[simp, grind =] theorem vars_and [DecidableEq Atom] (φ ψ : CPLFormula Atom) :
    (φ.and ψ).vars = φ.vars ∪ ψ.vars := rfl
/-- Variables of $\bot$ are empty. -/
@[simp, grind =] theorem vars_bot [DecidableEq Atom] : (bot : CPLFormula Atom).vars = ∅ := rfl
/-- Variables of an implication are the union of antecedent and consequent variables. -/
@[simp, grind =] theorem vars_imp [DecidableEq Atom] (φ ψ : CPLFormula Atom) :
    (φ.imp ψ).vars = φ.vars ∪ ψ.vars := rfl
/-- Variables of a biconditional are the union of both sides' variables. -/
@[simp, grind =] theorem vars_biimp [DecidableEq Atom] (φ ψ : CPLFormula Atom) :
    (φ.biimp ψ).vars = φ.vars ∪ ψ.vars := by simp [biimp_def, Finset.union_comm]

/-- Structural unfolding equation for `CPLFormula.conjList`. -/
theorem conjList_def (L : List (CPLFormula Atom)) :
    conjList L = match L with
      | [] => .top | [φ] => φ | φ :: ψ :: rest => φ.and (conjList (ψ :: rest)) := by
  cases L with | nil => rfl | cons φ tail => cases tail <;> rfl

/-- Empty `conjList` evaluates to $\top$. -/
@[simp, grind =] theorem conjList_nil : conjList ([] : List (CPLFormula Atom)) = .top := rfl
/-- Singleton `conjList` evaluates to its sole element. -/
@[simp, grind =] theorem conjList_singleton (φ : CPLFormula Atom) : conjList [φ] = φ := rfl
/-- Multi-element `conjList` associates on the right via `and`. -/
@[simp, grind =] theorem conjList_cons_cons (φ ψ : CPLFormula Atom) (L : List (CPLFormula Atom)) :
    conjList (φ :: ψ :: L) = φ.and (conjList (ψ :: L)) := rfl

/-- Structural unfolding equation for `CPLFormula.disjList`. -/
theorem disjList_def (L : List (CPLFormula Atom)) :
    disjList L = match L with
      | [] => bot | [φ] => φ | φ :: ψ :: rest => φ.or (disjList (ψ :: rest)) := by
  cases L with | nil => rfl | cons φ tail => cases tail <;> rfl

/-- Empty `disjList` evaluates to $\bot$. -/
@[simp, grind =] theorem disjList_nil : disjList ([] : List (CPLFormula Atom)) = bot := rfl
/-- Singleton `disjList` evaluates to its sole element. -/
@[simp, grind =] theorem disjList_singleton (φ : CPLFormula Atom) : disjList [φ] = φ := rfl
/-- Multi-element `disjList` associates on the right via `or`. -/
@[simp, grind =] theorem disjList_cons_cons (φ ψ : CPLFormula Atom) (L : List (CPLFormula Atom)) :
    disjList (φ :: ψ :: L) = φ.or (disjList (ψ :: L)) := rfl

/-- Unfolding equation for `CPLFormula.atomTaut`. -/
theorem atomTaut_def (p : Atom) : atomTaut p = (var p).or (var p).neg := rfl
/-- Unfolding equation for `CPLFormula.bar`. -/
theorem bar_def [LinearOrder Atom] (φ : CPLFormula Atom) :
    φ.bar = conjList ((φ.vars.sort (· ≤ ·)).map atomTaut) := rfl

/-- Variables of `conjList L` equal the right-folded union of variable sets. -/
@[simp, grind =] theorem vars_conjList [DecidableEq Atom] (L : List (CPLFormula Atom)) :
    (conjList L).vars = L.foldr (fun φ acc ↦ φ.vars ∪ acc) ∅ := by
  induction L with | nil => rfl | cons φ tail ih => cases tail <;> simp [ih]

/-- Variables of `disjList L` equal the right-folded union of variable sets. -/
@[simp, grind =] theorem vars_disjList [DecidableEq Atom] (L : List (CPLFormula Atom)) :
    (disjList L).vars = L.foldr (fun φ acc ↦ φ.vars ∪ acc) ∅ := by
  induction L with | nil => rfl | cons φ tail ih => cases tail <;> simp [ih]

/-- Variables of $p \lor \neg p$ form `{p}`. -/
@[simp, grind =] theorem vars_atomTaut [DecidableEq Atom] (p : Atom) :
    (atomTaut p).vars = {p} := by simp [atomTaut_def]

private theorem foldr_vars_map_atomTaut [DecidableEq Atom] (l : List Atom) :
    (l.map atomTaut).foldr (fun ψ acc ↦ ψ.vars ∪ acc) ∅ = l.toFinset := by
  induction l with | nil => rfl | cons p l ih => simp [ih]

/-- Variables of $\overline{\varphi}$ coincide with $\mathrm{Var}(\varphi)$. -/
@[simp, grind =] theorem vars_bar [LinearOrder Atom] (φ : CPLFormula Atom) :
    φ.bar.vars = φ.vars := by simp [bar_def, foldr_vars_map_atomTaut]
/-- Variable tautology $\overline{\top}$ reduces to $\top$. -/
@[simp] theorem bar_top [LinearOrder Atom] : (.top : CPLFormula Atom).bar = .top := by
  simp [bar_def]
/-- Variable tautology $\overline{\bot}$ reduces to $\top$. -/
@[simp] theorem bar_bot [LinearOrder Atom] : (bot : CPLFormula Atom).bar = .top := by simp [bar_def]
/-- Variable tautology $\overline{p}$ reduces to $p \lor \neg p$. -/
@[simp] theorem bar_var [LinearOrder Atom] (p : Atom) : (var p).bar = atomTaut p := by
  simp [bar_def]
/-- Variable tautology is invariant under negation:
$\overline{\neg \varphi} = \overline{\varphi}$. -/
@[simp] theorem bar_neg [LinearOrder Atom] (φ : CPLFormula Atom) : φ.neg.bar = φ.bar := by
  simp [bar_def]

section ClassicalSemantics

variable {W : Type w} (V : Atom → Set W)

/-- Structural equation for the classical truth set $\llbracket \varphi \rrbracket_V$. -/
theorem truthSet_def (φ : CPLFormula Atom) :
    φ.truthSet V = match φ with
      | .top => Set.univ | .var p => V p | .neg ψ => (ψ.truthSet V)ᶜ
      | .or ψ χ => ψ.truthSet V ∪ χ.truthSet V | .and ψ χ => ψ.truthSet V ∩ χ.truthSet V := by
  cases φ <;> rfl

/-- Truth set of $\top$ is `Set.univ`. -/
@[simp, grind =] theorem truthSet_top : (.top : CPLFormula Atom).truthSet V = Set.univ := rfl
/-- Truth set of an atom $p$ is `V p`. -/
@[simp, grind =] theorem truthSet_var (p : Atom) : (var p).truthSet V = V p := rfl
/-- Truth set of $\neg \varphi$ is the complement of $\llbracket \varphi \rrbracket_V$. -/
@[simp, grind =] theorem truthSet_neg (φ : CPLFormula Atom) :
    φ.neg.truthSet V = (φ.truthSet V)ᶜ := rfl
/-- Truth set of $\varphi \lor \psi$ is the union of truth sets. -/
@[simp, grind =] theorem truthSet_or (φ ψ : CPLFormula Atom) :
    (φ.or ψ).truthSet V = φ.truthSet V ∪ ψ.truthSet V := rfl
/-- Truth set of $\varphi \land \psi$ is the intersection of truth sets. -/
@[simp, grind =] theorem truthSet_and (φ ψ : CPLFormula Atom) :
    (φ.and ψ).truthSet V = φ.truthSet V ∩ ψ.truthSet V := rfl
/-- Truth set of $\bot$ is empty. -/
@[simp, grind =] theorem truthSet_bot : (bot : CPLFormula Atom).truthSet V = ∅ := by simp [bot_def]
/-- Truth set of $\varphi \to \psi$ is
$\llbracket \varphi \rrbracket_V^c \cup \llbracket \psi \rrbracket_V$. -/
@[simp, grind =] theorem truthSet_imp (φ ψ : CPLFormula Atom) :
    (φ.imp ψ).truthSet V = (φ.truthSet V)ᶜ ∪ ψ.truthSet V := rfl
/-- Truth set of $\varphi \leftrightarrow \psi$. -/
@[simp, grind =] theorem truthSet_biimp (φ ψ : CPLFormula Atom) :
    (φ.biimp ψ).truthSet V =
      ((φ.truthSet V)ᶜ ∪ ψ.truthSet V) ∩ ((ψ.truthSet V)ᶜ ∪ φ.truthSet V) := rfl

/-- Truth set of `conjList L` is the right-folded intersection of truth sets. -/
@[simp, grind =] theorem truthSet_conjList (L : List (CPLFormula Atom)) :
    (conjList L).truthSet V = L.foldr (fun φ acc ↦ φ.truthSet V ∩ acc) Set.univ := by
  induction L with | nil => rfl | cons φ tail ih => cases tail <;> simp [ih]

/-- Truth set of `disjList L` is the right-folded union of truth sets. -/
@[simp, grind =] theorem truthSet_disjList (L : List (CPLFormula Atom)) :
    (disjList L).truthSet V = L.foldr (fun φ acc ↦ φ.truthSet V ∪ acc) ∅ := by
  induction L with | nil => simp | cons φ tail ih => cases tail <;> simp [ih]

/-- Truth set of $p \lor \neg p$ is `Set.univ`. -/
@[simp, grind =] theorem truthSet_atomTaut (p : Atom) :
    (atomTaut p).truthSet V = Set.univ := by simp [atomTaut_def]

private theorem foldr_truthSet_map_atomTaut (l : List Atom) :
    (l.map atomTaut).foldr (fun ψ acc ↦ ψ.truthSet V ∩ acc) Set.univ = Set.univ := by
  induction l with | nil => rfl | cons p l ih => simp [ih]

/-- Truth set of $\overline{\varphi}$ is `Set.univ`. -/
@[simp, grind =] theorem truthSet_bar [LinearOrder Atom] (φ : CPLFormula Atom) :
    φ.bar.truthSet V = Set.univ := by simp [bar_def, foldr_truthSet_map_atomTaut]

/-- Definitional equation for classical propositional satisfaction. -/
theorem satisfies_def (w : W) (φ : CPLFormula Atom) :
    φ.Satisfies V w = (w ∈ φ.truthSet V) := rfl
/-- Classical propositional satisfaction holds iff `w ∈ φ.truthSet V`. -/
theorem satisfies_iff (w : W) (φ : CPLFormula Atom) :
    φ.Satisfies V w ↔ w ∈ φ.truthSet V := Iff.rfl
/-- $\top$ is always classically satisfied. -/
@[simp] theorem satisfies_top (w : W) :
    (.top : CPLFormula Atom).Satisfies V w ↔ True := by simp [satisfies_iff]
/-- Classical satisfaction of an atomic proposition $p$. -/
@[simp, grind =] theorem satisfies_var (w : W) (p : Atom) :
    (var p).Satisfies V w ↔ w ∈ V p := Iff.rfl
/-- Classical satisfaction of $\neg \varphi$. -/
@[simp, grind =] theorem satisfies_neg (w : W) (φ : CPLFormula Atom) :
    φ.neg.Satisfies V w ↔ ¬ φ.Satisfies V w := Iff.rfl
/-- Classical satisfaction of $\varphi \lor \psi$. -/
@[simp, grind =] theorem satisfies_or (w : W) (φ ψ : CPLFormula Atom) :
    (φ.or ψ).Satisfies V w ↔ φ.Satisfies V w ∨ ψ.Satisfies V w := Iff.rfl
/-- Classical satisfaction of $\varphi \land \psi$. -/
@[simp, grind =] theorem satisfies_and (w : W) (φ ψ : CPLFormula Atom) :
    (φ.and ψ).Satisfies V w ↔ φ.Satisfies V w ∧ ψ.Satisfies V w := Iff.rfl
/-- $\bot$ is never classically satisfied. -/
@[simp] theorem satisfies_bot (w : W) :
    (bot : CPLFormula Atom).Satisfies V w ↔ False := by simp [satisfies_iff]
/-- Classical satisfaction of $\varphi \to \psi$. -/
@[simp, grind =] theorem satisfies_imp (w : W) (φ ψ : CPLFormula Atom) :
    (φ.imp ψ).Satisfies V w ↔ (φ.Satisfies V w → ψ.Satisfies V w) := by
  simp [imp_def, imp_iff_not_or]
/-- Classical satisfaction of $\varphi \leftrightarrow \psi$. -/
@[simp, grind =] theorem satisfies_biimp (w : W) (φ ψ : CPLFormula Atom) :
    (φ.biimp ψ).Satisfies V w ↔ (φ.Satisfies V w ↔ ψ.Satisfies V w) := by
  simp [biimp_def, iff_iff_implies_and_implies]

/-- Classical satisfaction of `conjList L` holds iff every element of `L` is satisfied. -/
@[simp, grind =] theorem satisfies_conjList (w : W) (L : List (CPLFormula Atom)) :
    (conjList L).Satisfies V w ↔ ∀ φ ∈ L, φ.Satisfies V w := by
  induction L with | nil => simp | cons φ tail ih => cases tail <;> simp [ih]

/-- Classical satisfaction of `disjList L` holds iff some element of `L` is satisfied. -/
@[simp, grind =] theorem satisfies_disjList (w : W) (L : List (CPLFormula Atom)) :
    (disjList L).Satisfies V w ↔ ∃ φ ∈ L, φ.Satisfies V w := by
  induction L with | nil => simp | cons φ tail ih => cases tail <;> simp [ih]

/-- Pure atomic tautology $p \lor \neg p$ is always classically satisfied. -/
@[simp] theorem satisfies_atomTaut (w : W) (p : Atom) :
    (atomTaut p).Satisfies V w ↔ True := by simp [satisfies_iff]
/-- Variable tautology $\overline{\varphi}$ is always classically satisfied. -/
@[simp] theorem satisfies_bar [LinearOrder Atom] (w : W) (φ : CPLFormula Atom) :
    φ.bar.Satisfies V w ↔ True := by simp [satisfies_iff]

end ClassicalSemantics

end CPLFormula

/-! ### Full Bi-Modal Language and Embedding $\mathcal{L}_{CPL} \hookrightarrow \mathcal{L}$ -/

namespace IntFormula

/-- Unfolding equation for derived falsum $\bot := \neg \top$ in $\mathcal{L}$. -/
theorem bot_def : (bot : IntFormula Atom) = .neg .top := rfl
/-- Unfolding equation for derived implication $\varphi \to \psi := \neg \varphi \lor \psi$
in $\mathcal{L}$. -/
theorem imp_def (φ ψ : IntFormula Atom) : φ.imp ψ = φ.neg.or ψ := rfl
/-- Unfolding equation for derived biconditional $\varphi \leftrightarrow \psi$ in $\mathcal{L}$. -/
theorem biimp_def (φ ψ : IntFormula Atom) : φ.biimp ψ = (φ.imp ψ).and (ψ.imp φ) := rfl
/-- Unfolding equation for derived global possibility
$\Diamond \varphi := \neg \boxplus \neg \varphi$. -/
theorem dia_def (φ : IntFormula Atom) : φ.dia = φ.neg.nec.neg := rfl

/-- Structural unfolding equation for `IntFormula.conjList`. -/
theorem conjList_def (L : List (IntFormula Atom)) :
    conjList L = match L with
      | [] => .top | [φ] => φ | φ :: ψ :: rest => φ.and (conjList (ψ :: rest)) := by
  cases L with | nil => rfl | cons φ tail => cases tail <;> rfl

/-- Empty `IntFormula.conjList` evaluates to $\top$. -/
@[simp, grind =] theorem conjList_nil : conjList ([] : List (IntFormula Atom)) = .top := rfl
/-- Singleton `IntFormula.conjList` evaluates to its sole element. -/
@[simp, grind =] theorem conjList_singleton (φ : IntFormula Atom) : conjList [φ] = φ := rfl
/-- Multi-element `IntFormula.conjList` associates on the right via `and`. -/
@[simp, grind =] theorem conjList_cons_cons (φ ψ : IntFormula Atom) (L : List (IntFormula Atom)) :
    conjList (φ :: ψ :: L) = φ.and (conjList (ψ :: L)) := rfl

end IntFormula

namespace CPLFormula

/-- Structural unfolding equation for the syntactic embedding
$\mathcal{L}_{CPL} \hookrightarrow \mathcal{L}$. -/
theorem toInt_def (φ : CPLFormula Atom) :
    φ.toInt = match φ with
      | .top => .top | .var p => .var p | .neg α => α.toInt.neg
      | .or α β => α.toInt.or β.toInt | .and α β => α.toInt.and β.toInt := by
  cases φ <;> rfl

/-- `toInt` maps $\top$ to $\top$. -/
@[simp, grind =] theorem toInt_top : (.top : CPLFormula Atom).toInt = .top := rfl
/-- `toInt` maps an atom $p$ to `IntFormula.var p`. -/
@[simp, grind =] theorem toInt_var (p : Atom) : (var p).toInt = .var p := rfl
/-- `toInt` commutes with negation. -/
@[simp, grind =] theorem toInt_neg (α : CPLFormula Atom) : α.neg.toInt = α.toInt.neg := rfl
/-- `toInt` commutes with disjunction. -/
@[simp, grind =] theorem toInt_or (α β : CPLFormula Atom) :
    (α.or β).toInt = α.toInt.or β.toInt := rfl
/-- `toInt` commutes with conjunction. -/
@[simp, grind =] theorem toInt_and (α β : CPLFormula Atom) :
    (α.and β).toInt = α.toInt.and β.toInt := rfl
/-- `toInt` maps $\bot$ to `IntFormula.bot`. -/
@[simp, grind =] theorem toInt_bot : (bot : CPLFormula Atom).toInt = IntFormula.bot := rfl
/-- `toInt` commutes with implication. -/
@[simp, grind =] theorem toInt_imp (α β : CPLFormula Atom) :
    (α.imp β).toInt = α.toInt.imp β.toInt := rfl
/-- `toInt` commutes with biconditional. -/
@[simp, grind =] theorem toInt_biimp (α β : CPLFormula Atom) :
    (α.biimp β).toInt = α.toInt.biimp β.toInt := rfl

/-- `toInt` maps `CPLFormula.conjList L` to `IntFormula.conjList (L.map toInt)`. -/
@[simp, grind =] theorem toInt_conjList (L : List (CPLFormula Atom)) :
    (conjList L).toInt = IntFormula.conjList (L.map toInt) := by
  induction L with | nil => rfl | cons φ tail ih => cases tail <;> simp [ih]

/-- `toInt` distributes recursively over `CPLFormula.disjList`. -/
theorem toInt_disjList (L : List (CPLFormula Atom)) :
    (disjList L).toInt = match L with
      | [] => IntFormula.bot | [φ] => φ.toInt
      | φ :: ψ :: rest => φ.toInt.or (disjList (ψ :: rest)).toInt := by
  cases L with | nil => rfl | cons φ tail => cases tail <;> rfl

/-- `toInt` maps `CPLFormula.disjList []` to `IntFormula.bot`. -/
@[simp, grind =] theorem toInt_disjList_nil :
    (disjList ([] : List (CPLFormula Atom))).toInt = IntFormula.bot := rfl

/-- `toInt` maps `CPLFormula.disjList [φ]` to `φ.toInt`. -/
@[simp, grind =] theorem toInt_disjList_singleton (φ : CPLFormula Atom) :
    (disjList [φ]).toInt = φ.toInt := rfl

/-- `toInt` maps `CPLFormula.disjList (φ :: ψ :: L)` to `φ.toInt.or (disjList (ψ :: L)).toInt`. -/
@[simp, grind =] theorem toInt_disjList_cons_cons (φ ψ : CPLFormula Atom)
    (L : List (CPLFormula Atom)) :
    (disjList (φ :: ψ :: L)).toInt = φ.toInt.or (disjList (ψ :: L)).toInt := rfl

/-- The syntactic embedding `CPLFormula.toInt` is injective. -/
theorem toInt_injective : Function.Injective (toInt : CPLFormula Atom → IntFormula Atom) := by
  intro α
  induction α with
  | top => intro β h; cases β <;> simp only [toInt_top, toInt_var, toInt_neg, toInt_or, toInt_and,
      reduceCtorEq] at h; rfl
  | var p => intro β h; cases β <;> simp only [toInt_top, toInt_var, toInt_neg, toInt_or, toInt_and,
      reduceCtorEq, IntFormula.var.injEq] at h; exact congrArg var h
  | neg α ih => intro β h; cases β <;> simp only [toInt_top, toInt_var, toInt_neg, toInt_or,
      toInt_and, reduceCtorEq, IntFormula.neg.injEq] at h; exact congrArg neg (ih h)
  | or α₁ α₂ ih₁ ih₂ => intro β h; cases β <;> simp only [toInt_top, toInt_var, toInt_neg, toInt_or,
      toInt_and, reduceCtorEq, IntFormula.or.injEq] at h; exact congrArg₂ or (ih₁ h.1) (ih₂ h.2)
  | and α₁ α₂ ih₁ ih₂ => intro β h; cases β <;> simp only [toInt_top, toInt_var, toInt_neg,
      toInt_or, toInt_and, reduceCtorEq,
        IntFormula.and.injEq] at h; exact congrArg₂ and (ih₁ h.1) (ih₂ h.2)

end CPLFormula

/-! ### Problems Models and Solution Sets (Section 4.1 & Appendix A Lemma 2) -/

/-- Definitional unfolding of `HasUnrestrictedFusion P`. -/
theorem hasUnrestrictedFusion_def {P : Type v} [PartialOrder P] :
    HasUnrestrictedFusion P = ∀ A : Set P, A.Nonempty → ∃ a : P, IsLUB A a := rfl
/-- Characterization of `HasUnrestrictedFusion P` via least upper bounds of nonempty subsets. -/
@[simp, grind =] theorem hasUnrestrictedFusion_iff {P : Type v} [PartialOrder P] :
    HasUnrestrictedFusion P ↔ ∀ A : Set P, A.Nonempty → ∃ a : P, IsLUB A a := Iff.rfl
/-- Every complete lattice satisfies `HasUnrestrictedFusion`. -/
theorem HasUnrestrictedFusion.of_completeLattice (P : Type v) [CompleteLattice P] :
    HasUnrestrictedFusion P := fun A _ ↦ ⟨sSup A, isLUB_sSup A⟩

/-- Every finite join-semilattice satisfies `HasUnrestrictedFusion`. -/
theorem HasUnrestrictedFusion.of_finite (P : Type v) [SemilatticeSup P] [Finite P] :
    HasUnrestrictedFusion P := by
  intro A hA
  have hfin : A.Finite := Set.toFinite A
  have hne : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.mpr hA
  exact ⟨hfin.toFinset.sup' hne id,
    ⟨fun _ hx ↦ Finset.le_sup' id (hfin.mem_toFinset.mpr hx),
     fun _ hx ↦ Finset.sup'_le hne id fun _ hy ↦ hx (hfin.mem_toFinset.mp hy)⟩⟩

/-- `HasAllFusions` implies `HasUnrestrictedFusion` on nonempty subsets. -/
theorem HasAllFusions.hasUnrestrictedFusion {P : Type v} [PartialOrder P] (h : HasAllFusions P) :
    HasUnrestrictedFusion P := fun A _ ↦ h A
/-- Every complete lattice satisfies `HasAllFusions`. -/
theorem HasAllFusions.of_completeLattice (P : Type v) [CompleteLattice P] :
    HasAllFusions P := fun A ↦ ⟨sSup A, isLUB_sSup A⟩

/-- Unfolding equation for `mkSolAtom`. -/
theorem mkSolAtom_def {P : Type v} [LE P] (s₀ : Atom → Set P)
    (hmono : ∀ p ⦃a b : P⦄, a ≤ b → a ∈ s₀ p → b ∈ s₀ p) (p : Atom) :
    mkSolAtom s₀ hmono p = ⟨s₀ p, fun _ _ hab ha ↦ hmono p hab ha⟩ := rfl
/-- Membership in `mkSolAtom s₀ hmono p` reduces to `a ∈ s₀ p`. -/
@[simp, grind =] theorem mem_mkSolAtom {P : Type v} [LE P] (s₀ : Atom → Set P)
    (hmono : ∀ p ⦃a b : P⦄, a ≤ b → a ∈ s₀ p → b ∈ s₀ p) (p : Atom) (a : P) :
    a ∈ mkSolAtom s₀ hmono p ↔ a ∈ s₀ p := Iff.rfl

namespace CPLFormula

section SolutionSets

variable {P : Type v} [SemilatticeSup P] (s : Atom → UpperSet P)

/-- Structural unfolding equation for the recursive solution-set map $s(\varphi)$. -/
theorem sol_def (φ : CPLFormula Atom) :
    φ.sol s = match φ with
      | .top => Set.univ | .var p => (s p : Set P) | .neg ψ => ψ.sol s
      | .or ψ χ => ψ.sol s ∩ χ.sol s
      | .and ψ χ => {x : P | ∃ a ∈ ψ.sol s, ∃ b ∈ χ.sol s, a ⊔ b = x} := by
  cases φ <;> rfl

/-- Every decision problem is solved by $\top$. -/
@[simp, grind =] theorem sol_top : (.top : CPLFormula Atom).sol s = Set.univ := rfl
/-- Solution set of an atom $p$ is `(s p : Set P)`. -/
@[simp, grind =] theorem sol_var (p : Atom) : (var p).sol s = (s p : Set P) := rfl
/-- Solution set is invariant under negation: $s(\neg \varphi) = s(\varphi)$. -/
@[simp, grind =] theorem sol_neg (φ : CPLFormula Atom) : φ.neg.sol s = φ.sol s := rfl
/-- Solution set of a disjunction is the intersection $s(\varphi) \cap s(\psi)$. -/
@[simp, grind =] theorem sol_or (φ ψ : CPLFormula Atom) :
    (φ.or ψ).sol s = φ.sol s ∩ ψ.sol s := rfl
/-- Solution set of a conjunction is the set of binary joins $a \sqcup b$ with
$a \in s(\varphi)$ and $b \in s(\psi)$. -/
@[simp, grind =] theorem sol_and (φ ψ : CPLFormula Atom) :
    (φ.and ψ).sol s = {x : P | ∃ a ∈ φ.sol s, ∃ b ∈ ψ.sol s, a ⊔ b = x} := rfl
/-- Solution set of $\bot := \neg \top$ is `Set.univ`. -/
@[simp, grind =] theorem sol_bot : (bot : CPLFormula Atom).sol s = Set.univ := rfl
/-- Solution set of $\varphi \to \psi$ is $s(\varphi) \cap s(\psi)$. -/
@[simp, grind =] theorem sol_imp (φ ψ : CPLFormula Atom) :
    (φ.imp ψ).sol s = φ.sol s ∩ ψ.sol s := rfl

/-- Upward closure of $s(\varphi)$ under problem parthood (`Lemma 1`, `\label{lemma:MON}`). -/
theorem sol_mono (φ : CPLFormula Atom) ⦃a b : P⦄ (hab : a ≤ b)
    (ha : a ∈ φ.sol s) : b ∈ φ.sol s := by
  induction φ generalizing a b with
  | top => trivial
  | var p => exact (s p).upper hab ha
  | neg ψ ih => exact ih hab ha
  | or ψ χ ihψ ihχ => exact ⟨ihψ hab ha.1, ihχ hab ha.2⟩
  | and ψ χ ihψ ihχ =>
    rcases ha with ⟨d, hd, c, hc, rfl⟩
    exact ⟨b, ihψ (le_trans le_sup_left hab) hd, b, ihχ (le_trans le_sup_right hab) hc, sup_idem b⟩

/-- Packages `φ.sol s` as an `UpperSet P` using `CPLFormula.sol_mono`. -/
@[expose] def solUpperSet (φ : CPLFormula Atom) : UpperSet P :=
  ⟨φ.sol s, fun _ _ hab ha ↦ φ.sol_mono s hab ha⟩
/-- Unfolding equation for `CPLFormula.solUpperSet`. -/
theorem solUpperSet_def (φ : CPLFormula Atom) :
    φ.solUpperSet s = ⟨φ.sol s, fun _ _ hab ha ↦ φ.sol_mono s hab ha⟩ := rfl
/-- Membership in `φ.solUpperSet s` coincides with `a ∈ φ.sol s`. -/
@[simp, grind =] theorem mem_solUpperSet (φ : CPLFormula Atom) (a : P) :
    a ∈ φ.solUpperSet s ↔ a ∈ φ.sol s := Iff.rfl

/-- Equivalence of membership in $s(\varphi \lor \psi)$ and $s(\varphi \land \psi)$
(`Appendix A Lemma 2`, `\label{prop:ext_part_conj_disj}`). -/
theorem mem_sol_or_iff_mem_sol_and (a : P) (φ ψ : CPLFormula Atom) :
    a ∈ (φ.or ψ).sol s ↔ a ∈ (φ.and ψ).sol s := by
  constructor
  · rintro ⟨hφ, hψ⟩; exact ⟨a, hφ, a, hψ, sup_idem a⟩
  · rintro ⟨b, hb, c, hc, rfl⟩; exact ⟨φ.sol_mono s le_sup_left hb, ψ.sol_mono s le_sup_right hc⟩

/-- Set equality $s(\varphi \land \psi) = s(\varphi) \cap s(\psi)$ derived from
`mem_sol_or_iff_mem_sol_and`. -/
theorem sol_and_eq_inter (φ ψ : CPLFormula Atom) :
    (φ.and ψ).sol s = φ.sol s ∩ ψ.sol s := by
  ext a; rw [← mem_sol_or_iff_mem_sol_and, sol_or]

/-- Solution set of $\varphi \leftrightarrow \psi$ equals $s(\varphi) \cap s(\psi)$. -/
@[simp, grind =] theorem sol_biimp (φ ψ : CPLFormula Atom) :
    (φ.biimp ψ).sol s = φ.sol s ∩ ψ.sol s := by
  rw [biimp_def, sol_and_eq_inter, sol_imp, sol_imp]; ext a; simp only [Set.mem_inter_iff]; tauto

/-- Solution set of `conjList L` equals the right-folded intersection of solution sets. -/
@[simp, grind =] theorem sol_conjList (L : List (CPLFormula Atom)) :
    (conjList L).sol s = L.foldr (fun φ acc ↦ φ.sol s ∩ acc) Set.univ := by
  induction L with
  | nil => rfl
  | cons φ tail ih =>
    cases tail with
    | nil => simp
    | cons ψ rest => rw [conjList_cons_cons, sol_and_eq_inter, ih]; rfl

/-- Solution set of `disjList L` equals the right-folded intersection of solution sets. -/
@[simp, grind =] theorem sol_disjList (L : List (CPLFormula Atom)) :
    (disjList L).sol s = L.foldr (fun φ acc ↦ φ.sol s ∩ acc) Set.univ := by
  induction L with
  | nil => rfl
  | cons φ tail ih => cases tail with | nil => simp | cons ψ rest => simp [ih]

/-- Solution set of $p \lor \neg p$ equals `(s p : Set P)`. -/
@[simp, grind =] theorem sol_atomTaut (p : Atom) :
    (atomTaut p).sol s = (s p : Set P) := by simp [atomTaut_def]

private theorem foldr_sol_map_atomTaut (l : List Atom) :
    (l.map atomTaut).foldr (fun ψ acc ↦ ψ.sol s ∩ acc) Set.univ = ⋂ p ∈ l, (s p : Set P) := by
  induction l with | nil => simp | cons p l ih => simp [ih]

/-- Solution set of $\overline{\varphi}$ equals $\bigcap_{p \in \mathrm{Var}(\varphi)} s(p)$. -/
@[simp, grind =] theorem sol_bar [LinearOrder Atom] (φ : CPLFormula Atom) :
    φ.bar.sol s = ⋂ p ∈ φ.vars, (s p : Set P) := by simp [bar_def, foldr_sol_map_atomTaut]

/-- A decision problem solves $\varphi$ iff it solves every variable occurring in $\varphi$. -/
theorem mem_sol_iff_forall_vars [DecidableEq Atom] (a : P) (φ : CPLFormula Atom) :
    a ∈ φ.sol s ↔ ∀ p ∈ φ.vars, a ∈ s p := by
  induction φ with
  | top => simp | var p => simp | neg ψ ih => simpa using ih
  | or ψ χ ihψ ihχ => simp [ihψ, ihχ, or_imp, forall_and]
  | and ψ χ ihψ ihχ => rw [sol_and_eq_inter]; simp [ihψ, ihχ, or_imp, forall_and]

end SolutionSets

end CPLFormula

/-! ### Satisfaction, Validity, and Semantic Consequence in Problem-Sensitive Models -/

namespace IntFormula

section ModalSatisfaction

variable {W : Type w} {P : Type v} [SemilatticeSup P] (R : SetRel W W)
  (s : Atom → UpperSet P) (f : W → P) (V : Atom → Set W) (w : W)

/-- Structural unfolding equation for `IntFormula.Satisfies`. -/
theorem satisfies_def (φ : IntFormula Atom) :
    φ.Satisfies R s f V w = match φ with
      | .top => True | .var p => w ∈ V p | .neg ψ => ¬ ψ.Satisfies R s f V w
      | .or ψ χ => ψ.Satisfies R s f V w ∨ χ.Satisfies R s f V w
      | .and ψ χ => ψ.Satisfies R s f V w ∧ χ.Satisfies R s f V w
      | .nec ψ => ∀ v : W, ψ.Satisfies R s f V v
      | .intend α => R.succ w ⊆ α.truthSet V ∧ f w ∈ α.sol s := by
  cases φ <;> rfl

/-- $\top$ is always satisfied in every problem-sensitive model. -/
@[simp] theorem satisfies_top : (.top : IntFormula Atom).Satisfies R s f V w ↔ True := Iff.rfl
/-- Satisfaction of an atomic proposition $p$ in $\mathcal{L}$. -/
@[simp, grind =] theorem satisfies_var (p : Atom) :
    (var p).Satisfies R s f V w ↔ w ∈ V p := Iff.rfl
/-- Satisfaction of $\neg \varphi$ in $\mathcal{L}$. -/
@[simp, grind =] theorem satisfies_neg (φ : IntFormula Atom) :
    φ.neg.Satisfies R s f V w ↔ ¬ φ.Satisfies R s f V w := Iff.rfl
/-- Satisfaction of $\varphi \lor \psi$ in $\mathcal{L}$. -/
@[simp, grind =] theorem satisfies_or (φ ψ : IntFormula Atom) :
    (φ.or ψ).Satisfies R s f V w ↔ φ.Satisfies R s f V w ∨ ψ.Satisfies R s f V w := Iff.rfl
/-- Satisfaction of $\varphi \land \psi$ in $\mathcal{L}$. -/
@[simp, grind =] theorem satisfies_and (φ ψ : IntFormula Atom) :
    (φ.and ψ).Satisfies R s f V w ↔ φ.Satisfies R s f V w ∧ ψ.Satisfies R s f V w := Iff.rfl
/-- Satisfaction of global necessity $\boxplus \varphi$ in $\mathcal{L}$. -/
@[simp, grind =] theorem satisfies_nec (φ : IntFormula Atom) :
    φ.nec.Satisfies R s f V w ↔ ∀ v : W, φ.Satisfies R s f V v := Iff.rfl
/-- Satisfaction of problem-sensitive intention $I \alpha$
(`Definition 6`, `\label{def:sat_for_problem_sensitive_models}`). -/
@[simp, grind =] theorem satisfies_intend (α : CPLFormula Atom) :
    (intend α).Satisfies R s f V w ↔ R.succ w ⊆ α.truthSet V ∧ f w ∈ α.sol s := Iff.rfl
/-- $\bot$ is never satisfied in any problem-sensitive model. -/
@[simp] theorem satisfies_bot :
    (bot : IntFormula Atom).Satisfies R s f V w ↔ False := by simp [bot_def]
/-- Satisfaction of implication $\varphi \to \psi$ in $\mathcal{L}$. -/
@[simp, grind =] theorem satisfies_imp (φ ψ : IntFormula Atom) :
    (φ.imp ψ).Satisfies R s f V w ↔ (φ.Satisfies R s f V w → ψ.Satisfies R s f V w) := by
  simp [imp_def, imp_iff_not_or]
/-- Satisfaction of biconditional $\varphi \leftrightarrow \psi$ in $\mathcal{L}$. -/
@[simp, grind =] theorem satisfies_biimp (φ ψ : IntFormula Atom) :
    (φ.biimp ψ).Satisfies R s f V w ↔ (φ.Satisfies R s f V w ↔ ψ.Satisfies R s f V w) := by
  simp [biimp_def, iff_iff_implies_and_implies]
/-- Satisfaction of global possibility $\Diamond \varphi$ in $\mathcal{L}$. -/
@[simp, grind =] theorem satisfies_dia (φ : IntFormula Atom) :
    φ.dia.Satisfies R s f V w ↔ ∃ v : W, φ.Satisfies R s f V v := by simp [dia_def]

/-- Satisfaction of `IntFormula.conjList L` holds iff every element of `L` is satisfied. -/
@[simp, grind =] theorem satisfies_conjList (L : List (IntFormula Atom)) :
    (conjList L).Satisfies R s f V w ↔ ∀ φ ∈ L, φ.Satisfies R s f V w := by
  induction L with
  | nil => simp
  | cons φ tail ih => cases tail with | nil => simp | cons ψ rest => simp [ih]

/-- Satisfaction of an embedded classical formula `α.toInt` agrees with `α.Satisfies V w`. -/
@[simp, grind =] theorem satisfies_toInt (α : CPLFormula Atom) :
    α.toInt.Satisfies R s f V w ↔ α.Satisfies V w := by
  induction α with
  | top => simp | var p => simp | neg β ih => simp [ih]
  | or β γ ihβ ihγ => simp [ihβ, ihγ] | and β γ ihβ ihγ => simp [ihβ, ihγ]

/-- $I \overline{\alpha}$ holds at $w$ iff $\alpha$ is a partial solution to $f(w)$
(Section 4.2). -/
theorem satisfies_intend_bar_iff [LinearOrder Atom] (α : CPLFormula Atom) :
    (intend α.bar).Satisfies R s f V w ↔ f w ∈ α.sol s := by
  simp [CPLFormula.mem_sol_iff_forall_vars]

end ModalSatisfaction

/-- Definitional unfolding of `IntFormula.ValidInModel`. -/
theorem validInModel_def {W : Type w} {P : Type v} [SemilatticeSup P]
    (R : SetRel W W) (s : Atom → UpperSet P) (f : W → P) (V : Atom → Set W)
    (φ : IntFormula Atom) :
    φ.ValidInModel R s f V = ∀ w : W, φ.Satisfies R s f V w := rfl
/-- Characterization of model validity $\mathcal{M} \models \varphi$. -/
@[simp, grind =] theorem validInModel_iff {W : Type w} {P : Type v} [SemilatticeSup P]
    (R : SetRel W W) (s : Atom → UpperSet P) (f : W → P) (V : Atom → Set W)
    (φ : IntFormula Atom) :
    φ.ValidInModel R s f V ↔ ∀ w : W, φ.Satisfies R s f V w := Iff.rfl

/-- Definitional unfolding of `IntFormula.Valid`. -/
theorem valid_def (φ : IntFormula Atom) :
    φ.Valid =
      ∀ (W P : Type u) [Nonempty W] [Nonempty P] [SemilatticeSup P], HasUnrestrictedFusion P →
        ∀ (R : SetRel W W), R.IsSerial → ∀ (s : Atom → UpperSet P) (f : W → P)
          (V : Atom → Set W), φ.ValidInModel R s f V := rfl
/-- Characterization of logical validity $\models \varphi$. -/
@[simp, grind =] theorem valid_iff (φ : IntFormula Atom) :
    φ.Valid ↔
      ∀ (W P : Type u) [Nonempty W] [Nonempty P] [SemilatticeSup P], HasUnrestrictedFusion P →
        ∀ (R : SetRel W W), R.IsSerial → ∀ (s : Atom → UpperSet P) (f : W → P)
          (V : Atom → Set W), φ.ValidInModel R s f V := Iff.rfl

/-- Definitional unfolding of `IntFormula.ValidCompleteLattice`. -/
theorem validCompleteLattice_def (φ : IntFormula Atom) :
    φ.ValidCompleteLattice =
      ∀ (W P : Type u) [Nonempty W] [CompleteLattice P] (R : SetRel W W), R.IsSerial →
        ∀ (s : Atom → UpperSet P) (f : W → P) (V : Atom → Set W), φ.ValidInModel R s f V := rfl
/-- Characterization of logical validity over complete-lattice problem models. -/
@[simp, grind =] theorem validCompleteLattice_iff (φ : IntFormula Atom) :
    φ.ValidCompleteLattice ↔
      ∀ (W P : Type u) [Nonempty W] [CompleteLattice P] (R : SetRel W W), R.IsSerial →
        ∀ (s : Atom → UpperSet P) (f : W → P) (V : Atom → Set W), φ.ValidInModel R s f V := Iff.rfl

/-- Definitional unfolding of `IntFormula.SemanticEntails`. -/
theorem semanticEntails_def (Γ : Set (IntFormula Atom)) (φ : IntFormula Atom) :
    SemanticEntails Γ φ =
      ∀ (W P : Type u) [Nonempty W] [Nonempty P] [SemilatticeSup P], HasUnrestrictedFusion P →
        ∀ (R : SetRel W W), R.IsSerial → ∀ (s : Atom → UpperSet P) (f : W → P)
          (V : Atom → Set W) (w : W),
          (∀ ψ ∈ Γ, ψ.Satisfies R s f V w) → φ.Satisfies R s f V w := rfl
/-- Characterization of local semantic consequence $\Gamma \models \varphi$. -/
@[simp, grind =] theorem semanticEntails_iff (Γ : Set (IntFormula Atom)) (φ : IntFormula Atom) :
    SemanticEntails Γ φ ↔
      ∀ (W P : Type u) [Nonempty W] [Nonempty P] [SemilatticeSup P], HasUnrestrictedFusion P →
        ∀ (R : SetRel W W), R.IsSerial → ∀ (s : Atom → UpperSet P) (f : W → P)
          (V : Atom → Set W) (w : W),
          (∀ ψ ∈ Γ, ψ.Satisfies R s f V w) → φ.Satisfies R s f V w := Iff.rfl

/-- Definitional unfolding of `IntFormula.SemanticEntailsCompleteLattice`. -/
theorem semanticEntailsCompleteLattice_def (Γ : Set (IntFormula Atom)) (φ : IntFormula Atom) :
    SemanticEntailsCompleteLattice Γ φ =
      ∀ (W P : Type u) [Nonempty W] [CompleteLattice P] (R : SetRel W W), R.IsSerial →
        ∀ (s : Atom → UpperSet P) (f : W → P) (V : Atom → Set W) (w : W),
          (∀ ψ ∈ Γ, ψ.Satisfies R s f V w) → φ.Satisfies R s f V w := rfl
/-- Characterization of local semantic consequence over complete-lattice problem models. -/
@[simp, grind =] theorem semanticEntailsCompleteLattice_iff (Γ : Set (IntFormula Atom))
    (φ : IntFormula Atom) :
    SemanticEntailsCompleteLattice Γ φ ↔
      ∀ (W P : Type u) [Nonempty W] [CompleteLattice P] (R : SetRel W W), R.IsSerial →
        ∀ (s : Atom → UpperSet P) (f : W → P) (V : Atom → Set W) (w : W),
          (∀ ψ ∈ Γ, ψ.Satisfies R s f V w) → φ.Satisfies R s f V w := Iff.rfl

/-- Logical validity $\models \varphi$ coincides with semantic consequence from $\emptyset$. -/
theorem valid_iff_semanticEntails_empty (φ : IntFormula Atom) :
    φ.Valid ↔ SemanticEntails (∅ : Set (IntFormula Atom)) φ := by
  simp [valid_iff, semanticEntails_iff, validInModel_iff]

/-- Complete-lattice logical validity coincides with complete-lattice semantic consequence
from $\emptyset$. -/
theorem validCompleteLattice_iff_semanticEntails_empty (φ : IntFormula Atom) :
    φ.ValidCompleteLattice ↔ SemanticEntailsCompleteLattice (∅ : Set (IntFormula Atom)) φ := by
  simp [validCompleteLattice_iff, semanticEntailsCompleteLattice_iff, validInModel_iff]

end IntFormula

end Papers.arxiv_2511_22371
