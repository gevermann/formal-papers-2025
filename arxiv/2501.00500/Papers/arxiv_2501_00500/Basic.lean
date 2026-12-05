module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hitoshi Omori, Jonas R. B. Arenhart, "A
   note on Grigoriev and Zaitsev's system CNL$^2_4$", arXiv:2501.00500,
   https://arxiv.org/abs/2501.00500, DOI: https://doi.org/10.4204/EPTCS.415.20. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.MatrixLogic.Consequence
public import Mathlib.Data.Fintype.Card

import Mathlib.Tactic.FinCases

/-!
# Propositional Signature, Four-Valued Semantics, and Basic Inferences for $\mathrm{CNL}^2_4$

This module formalizes the syntax, four-valued matrix semantics, and basic semantic validity and
invalidity results for Grigoriev and Zaitsev's four-valued logic $\mathrm{CNL}^2_4$, following
Sections 2 and 3.3 of Omori and Arenhart (`arXiv:2501.00500`):

1. **Propositional signature and formula constructors**: the algebraic signature `cnlLang` with
   unary cyclic negation `cnlNeg`, binary conjunction `cnlConj`, and binary disjunction `cnlDisj`
   over `FirstOrder.Language.Term`, together with definitional expansions, substitution,
   relabelling, variable-support, subformula, injectivity, and structural induction lemmas
   (`cnlTerm_ind`).
2. **Four-valued carrier and logical matrix**: the four-element truth-value type `Val4` (`v1`,
   `vi`, `vj`, `v0`), the cyclic negation `val4Neg`, the diamond-lattice meet `val4Conj` and join
   `val4Disj`, the `cnlLang`-algebra structure `instStructureVal4CnlLang`, the designated set
   `cnlDesignated = {v1, vi}`, the logical matrix `cnlMatrix`, its Tarskian $\textsc{Set-Fmla}$
   consequence relation `cnlSemEntails`, and designated-preservation characterizations.
3. **Valid and invalid inferences**: evaluation identities for `A ∨ ~~A`, `~(A ∨ ~~A)`,
   `A ∧ ~~A`, and `~(A ∧ ~~A)`, the four valid inferences (`cnlSemEntails_disj_dneg`,
   `cnlSemEntails_neg_disj_dneg`, `cnlSemEntails_conj_dneg`, `cnlSemEntails_neg_conj_dneg`), and
   countermodel proofs for the four invalid inferences (`not_cnlSemEntails_disj_neg`,
   `not_cnlSemEntails_conj_neg`, `not_cnlSemEntails_dneg_elim`, `not_cnlSemEntails_dneg_intro`).

## Main declarations

- `Papers.arxiv_2501_00500.cnlLang`, `Papers.arxiv_2501_00500.cnlNeg`,
  `Papers.arxiv_2501_00500.cnlConj`, `Papers.arxiv_2501_00500.cnlDisj`,
  `Papers.arxiv_2501_00500.cnlTerm_ind`.
- `Papers.arxiv_2501_00500.Val4`, `Papers.arxiv_2501_00500.val4Neg`,
  `Papers.arxiv_2501_00500.val4Conj`, `Papers.arxiv_2501_00500.val4Disj`,
  `Papers.arxiv_2501_00500.cnlDesignated`, `Papers.arxiv_2501_00500.cnlMatrix`,
  `Papers.arxiv_2501_00500.cnlSemEntails`.
- `Papers.arxiv_2501_00500.cnlSemEntails_disj_dneg`,
  `Papers.arxiv_2501_00500.cnlSemEntails_neg_disj_dneg`,
  `Papers.arxiv_2501_00500.cnlSemEntails_conj_dneg`,
  `Papers.arxiv_2501_00500.cnlSemEntails_neg_conj_dneg`.
- `Papers.arxiv_2501_00500.not_cnlSemEntails_disj_neg`,
  `Papers.arxiv_2501_00500.not_cnlSemEntails_conj_neg`,
  `Papers.arxiv_2501_00500.not_cnlSemEntails_dneg_elim`,
  `Papers.arxiv_2501_00500.not_cnlSemEntails_dneg_intro`.

## Source correspondence

- `final_paper19_.tex` (`arXiv:2501.00500`):
  - Section 2: propositional language `cnlLang`, truth tables
    `val4Neg`, `val4Conj`, `val4Disj`, designated set `cnlDesignated`, matrix `cnlMatrix`, and
    semantic consequence `cnlSemEntails`.
  - Section 3.3: `\label{prop:valid-inferences}` and the subsequent
    invalidity proposition.

## Formalization Notes

None.
-/

@[expose] public section

open FirstOrder FirstOrder.Language MatrixLogic

namespace Papers.arxiv_2501_00500

/-! ### Propositional Language and Formula Constructors -/

section Language

/-- Algebraic propositional signature $\mathcal{L} = \{\mathord{\sim}, \land, \lor\}$ for
$\mathrm{CNL}^2_4$, with unary negation `(1, ())`, binary conjunction `(2, false)`, and binary
disjunction `(2, true)`. -/
def cnlLang : Language.{0, 0} where
  Functions
    | 1 => Unit
    | 2 => Bool
    | _ => Empty
  Relations _ := Empty

/-- Decidable equality for function symbols of `cnlLang`. -/
instance instDecidableEqCnlLangFunctions (n : ℕ) : DecidableEq (cnlLang.Functions n) :=
  match n with
  | 0 => inferInstanceAs (DecidableEq Empty)
  | 1 => inferInstanceAs (DecidableEq Unit)
  | 2 => inferInstanceAs (DecidableEq Bool)
  | _ + 3 => inferInstanceAs (DecidableEq Empty)

/-- Unary cyclic negation $\mathord{\sim} a$ as a term of `cnlLang`. -/
def cnlNeg {P : Type*} (a : cnlLang.Term P) : cnlLang.Term P :=
  Term.func (l := 1) () (fun _ ↦ a)

/-- Binary conjunction $a \land b$ as a term of `cnlLang`. -/
def cnlConj {P : Type*} (a b : cnlLang.Term P) : cnlLang.Term P :=
  Term.func (l := 2) false ![a, b]

/-- Binary disjunction $a \lor b$ as a term of `cnlLang`. -/
def cnlDisj {P : Type*} (a b : cnlLang.Term P) : cnlLang.Term P :=
  Term.func (l := 2) true ![a, b]

/-- Definitional expansion of `cnlNeg`. -/
theorem cnlNeg_def {P : Type*} (a : cnlLang.Term P) :
    cnlNeg a = Term.func (l := 1) () (fun _ ↦ a) := rfl

/-- Definitional expansion of `cnlConj`. -/
theorem cnlConj_def {P : Type*} (a b : cnlLang.Term P) :
    cnlConj a b = Term.func (l := 2) false ![a, b] := rfl

/-- Definitional expansion of `cnlDisj`. -/
theorem cnlDisj_def {P : Type*} (a b : cnlLang.Term P) :
    cnlDisj a b = Term.func (l := 2) true ![a, b] := rfl

/-- Substitution distributes through `cnlNeg`. -/
@[simp, grind =]
theorem subst_cnlNeg {P Q : Type*} (σ : P → cnlLang.Term Q) (a : cnlLang.Term P) :
    (cnlNeg a).subst σ = cnlNeg (a.subst σ) := rfl

/-- Substitution distributes through `cnlConj`. -/
@[simp, grind =]
theorem subst_cnlConj {P Q : Type*} (σ : P → cnlLang.Term Q) (a b : cnlLang.Term P) :
    (cnlConj a b).subst σ = cnlConj (a.subst σ) (b.subst σ) := by
  simp only [cnlConj_def, Term.subst]
  refine congrArg (Term.func (L := cnlLang) (l := 2) (false : cnlLang.Functions 2))
    (funext fun i ↦ ?_)
  fin_cases i <;> rfl

/-- Substitution distributes through `cnlDisj`. -/
@[simp, grind =]
theorem subst_cnlDisj {P Q : Type*} (σ : P → cnlLang.Term Q) (a b : cnlLang.Term P) :
    (cnlDisj a b).subst σ = cnlDisj (a.subst σ) (b.subst σ) := by
  simp only [cnlDisj_def, Term.subst]
  refine congrArg (Term.func (L := cnlLang) (l := 2) (true : cnlLang.Functions 2))
    (funext fun i ↦ ?_)
  fin_cases i <;> rfl

/-- Relabelling distributes through `cnlNeg`. -/
@[simp, grind =]
theorem relabel_cnlNeg {P Q : Type*} (f : P → Q) (a : cnlLang.Term P) :
    (cnlNeg a).relabel f = cnlNeg (a.relabel f) := rfl

/-- Relabelling distributes through `cnlConj`. -/
@[simp, grind =]
theorem relabel_cnlConj {P Q : Type*} (f : P → Q) (a b : cnlLang.Term P) :
    (cnlConj a b).relabel f = cnlConj (a.relabel f) (b.relabel f) := by
  simp only [cnlConj_def, Term.relabel]
  refine congrArg (Term.func (L := cnlLang) (l := 2) (false : cnlLang.Functions 2))
    (funext fun i ↦ ?_)
  fin_cases i <;> rfl

/-- Relabelling distributes through `cnlDisj`. -/
@[simp, grind =]
theorem relabel_cnlDisj {P Q : Type*} (f : P → Q) (a b : cnlLang.Term P) :
    (cnlDisj a b).relabel f = cnlDisj (a.relabel f) (b.relabel f) := by
  simp only [cnlDisj_def, Term.relabel]
  refine congrArg (Term.func (L := cnlLang) (l := 2) (true : cnlLang.Functions 2))
    (funext fun i ↦ ?_)
  fin_cases i <;> rfl

/-- Variables occurring in `cnlNeg a` are precisely the variables of `a`. -/
@[simp, grind =]
theorem vars_cnlNeg {P : Type*} (a : cnlLang.Term P) : (cnlNeg a).vars = a.vars :=
  (Term.vars_func (L := cnlLang) (n := 1) () (fun _ ↦ a)).trans (Set.iUnion_const a.vars)

/-- Variables occurring in `cnlConj a b` are the union of the variables of `a` and `b`. -/
@[simp, grind =]
theorem vars_cnlConj {P : Type*} (a b : cnlLang.Term P) :
    (cnlConj a b).vars = a.vars ∪ b.vars := by
  refine (Term.vars_func (L := cnlLang) (n := 2) false ![a, b]).trans ?_
  ext x
  simp only [Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · rintro (hx | hx)
    · exact ⟨0, hx⟩
    · exact ⟨1, hx⟩

/-- Variables occurring in `cnlDisj a b` are the union of the variables of `a` and `b`. -/
@[simp, grind =]
theorem vars_cnlDisj {P : Type*} (a b : cnlLang.Term P) :
    (cnlDisj a b).vars = a.vars ∪ b.vars := by
  refine (Term.vars_func (L := cnlLang) (n := 2) true ![a, b]).trans ?_
  ext x
  simp only [Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · rintro (hx | hx)
    · exact ⟨0, hx⟩
    · exact ⟨1, hx⟩

/-- Subformula set of `cnlNeg a`. -/
@[simp]
theorem subtermSet_cnlNeg {P : Type*} (a : cnlLang.Term P) :
    (cnlNeg a).subtermSet = insert (cnlNeg a) a.subtermSet := by
  refine (Term.subtermSet_func (L := cnlLang) (n := 1) () (fun _ ↦ a)).trans ?_
  rw [Set.iUnion_const]
  rfl

/-- Subformula set of `cnlConj a b`. -/
@[simp]
theorem subtermSet_cnlConj {P : Type*} (a b : cnlLang.Term P) :
    (cnlConj a b).subtermSet = insert (cnlConj a b) (a.subtermSet ∪ b.subtermSet) := by
  refine (Term.subtermSet_func (L := cnlLang) (n := 2) false ![a, b]).trans ?_
  ext s
  simp only [Set.mem_insert_iff, Set.mem_iUnion, Set.mem_union]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · rintro (hs | hs)
    · exact ⟨0, hs⟩
    · exact ⟨1, hs⟩

/-- Subformula set of `cnlDisj a b`. -/
@[simp]
theorem subtermSet_cnlDisj {P : Type*} (a b : cnlLang.Term P) :
    (cnlDisj a b).subtermSet = insert (cnlDisj a b) (a.subtermSet ∪ b.subtermSet) := by
  refine (Term.subtermSet_func (L := cnlLang) (n := 2) true ![a, b]).trans ?_
  ext s
  simp only [Set.mem_insert_iff, Set.mem_iUnion, Set.mem_union]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · rintro (hs | hs)
    · exact ⟨0, hs⟩
    · exact ⟨1, hs⟩

private def unNeg {P : Type*} : cnlLang.Term P → Option (cnlLang.Term P)
  | .func (l := 1) _ ts => some (ts 0)
  | _ => none

private def unBin {P : Type*} : cnlLang.Term P → Option (cnlLang.Term P × cnlLang.Term P)
  | .func (l := 2) _ ts => some (ts 0, ts 1)
  | _ => none

/-- Injectivity of `cnlNeg`. -/
theorem cnlNeg_inj {P : Type*} {a b : cnlLang.Term P} : cnlNeg a = cnlNeg b ↔ a = b := by
  constructor
  · intro h
    exact Option.some.inj (congrArg unNeg h)
  · intro h
    rw [h]

/-- Injectivity of `cnlConj`. -/
theorem cnlConj_inj {P : Type*} {a b a' b' : cnlLang.Term P} :
    cnlConj a b = cnlConj a' b' ↔ a = a' ∧ b = b' := by
  constructor
  · intro h
    exact Prod.mk.inj (Option.some.inj (congrArg unBin h))
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Injectivity of `cnlDisj`. -/
theorem cnlDisj_inj {P : Type*} {a b a' b' : cnlLang.Term P} :
    cnlDisj a b = cnlDisj a' b' ↔ a = a' ∧ b = b' := by
  constructor
  · intro h
    exact Prod.mk.inj (Option.some.inj (congrArg unBin h))
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Structural induction principle for formulas `cnlLang.Term P`, decomposing terms into
propositional variables, negations `cnlNeg`, conjunctions `cnlConj`, and disjunctions `cnlDisj`.
-/
@[elab_as_elim]
theorem cnlTerm_ind {P : Type*} {motive : cnlLang.Term P → Prop}
    (var : ∀ p : P, motive (Term.var p))
    (neg : ∀ a : cnlLang.Term P, motive a → motive (cnlNeg a))
    (conj : ∀ a b : cnlLang.Term P, motive a → motive b → motive (cnlConj a b))
    (disj : ∀ a b : cnlLang.Term P, motive a → motive b → motive (cnlDisj a b))
    (t : cnlLang.Term P) : motive t := by
  induction t with
  | var p => exact var p
  | @func l f ts ih =>
    rcases l with _ | _ | _ | l
    · exact Empty.elim f
    · cases f
      have hts : ts = fun _ ↦ ts 0 := funext fun i ↦ by fin_cases i; rfl
      rw [hts]
      exact neg (ts 0) (ih 0)
    · have hts : ts = ![ts 0, ts 1] := funext fun i ↦ by fin_cases i <;> rfl
      rw [hts]
      cases f
      · exact conj (ts 0) (ts 1) (ih 0) (ih 1)
      · exact disj (ts 0) (ts 1) (ih 0) (ih 1)
    · exact Empty.elim f

end Language

/-! ### Four-Valued Carrier and Matrix Semantics -/

section MatrixSemantics

/-- The four truth values $\mathbf{1}, \mathbf{i}, \mathbf{j}, \mathbf{0}$ of $\mathrm{CNL}^2_4$.
-/
inductive Val4
  /-- Top truth value $\mathbf{1}$ (designated). -/
  | v1
  /-- Intermediate designated truth value $\mathbf{i}$. -/
  | vi
  /-- Intermediate undesignated truth value $\mathbf{j}$. -/
  | vj
  /-- Bottom truth value $\mathbf{0}$ (undesignated). -/
  | v0
  deriving DecidableEq, Repr

/-- Finite enumeration instance for `Val4`. -/
instance instFintypeVal4 : Fintype Val4 where
  elems := {.v1, .vi, .vj, .v0}
  complete := by
    intro x
    cases x <;> simp

/-- `Val4` is inhabited by `Val4.v1`. -/
instance instNonemptyVal4 : Nonempty Val4 := ⟨.v1⟩

/-- The truth-value carrier `Val4` has cardinality `4`. -/
@[simp]
theorem card_val4 : Fintype.card Val4 = 4 := rfl

/-- Cyclic negation $\mathord{\sim}$ on `Val4`: $\mathbf{1} \mapsto \mathbf{i} \mapsto \mathbf{0}
\mapsto \mathbf{j} \mapsto \mathbf{1}$. -/
def val4Neg : Val4 → Val4
  | .v1 => .vi
  | .vi => .v0
  | .vj => .v1
  | .v0 => .vj

/-- Four-valued conjunction $\land$ on `Val4`, given by the meet in the diamond lattice
$\mathbf{0} < \mathbf{i}, \mathbf{j} < \mathbf{1}$. -/
def val4Conj : Val4 → Val4 → Val4
  | .v1, b => b
  | .vi, .v1 => .vi
  | .vi, .vi => .vi
  | .vi, .vj => .v0
  | .vi, .v0 => .v0
  | .vj, .v1 => .vj
  | .vj, .vi => .v0
  | .vj, .vj => .vj
  | .vj, .v0 => .v0
  | .v0, _ => .v0

/-- Four-valued disjunction $\lor$ on `Val4`, given by the join in the diamond lattice
$\mathbf{0} < \mathbf{i}, \mathbf{j} < \mathbf{1}$. -/
def val4Disj : Val4 → Val4 → Val4
  | .v1, _ => .v1
  | .vi, .v1 => .v1
  | .vi, .vi => .vi
  | .vi, .vj => .v1
  | .vi, .v0 => .vi
  | .vj, .v1 => .v1
  | .vj, .vi => .v1
  | .vj, .vj => .vj
  | .vj, .v0 => .vj
  | .v0, b => b

/-- Negation of `Val4.v1` is `Val4.vi`. -/
@[simp, grind =]
theorem val4Neg_v1 : val4Neg .v1 = .vi := rfl

/-- Negation of `Val4.vi` is `Val4.v0`. -/
@[simp, grind =]
theorem val4Neg_vi : val4Neg .vi = .v0 := rfl

/-- Negation of `Val4.vj` is `Val4.v1`. -/
@[simp, grind =]
theorem val4Neg_vj : val4Neg .vj = .v1 := rfl

/-- Negation of `Val4.v0` is `Val4.vj`. -/
@[simp, grind =]
theorem val4Neg_v0 : val4Neg .v0 = .vj := rfl

/-- Fourfold iteration of `val4Neg` is the identity on `Val4`. -/
theorem val4Neg_iter_four (a : Val4) : val4Neg (val4Neg (val4Neg (val4Neg a))) = a := by
  cases a <;> rfl

/-- `Val4.v1` is a left identity for `val4Conj`. -/
@[simp, grind =]
theorem val4Conj_v1_left (a : Val4) : val4Conj .v1 a = a := rfl

/-- `Val4.v1` is a right identity for `val4Conj`. -/
@[simp, grind =]
theorem val4Conj_v1_right (a : Val4) : val4Conj a .v1 = a := by
  cases a <;> rfl

/-- `Val4.v0` is a left zero for `val4Conj`. -/
@[simp, grind =]
theorem val4Conj_v0_left (a : Val4) : val4Conj .v0 a = .v0 := rfl

/-- `Val4.v0` is a right zero for `val4Conj`. -/
@[simp, grind =]
theorem val4Conj_v0_right (a : Val4) : val4Conj a .v0 = .v0 := by
  cases a <;> rfl

/-- Conjunction of `Val4.vi` and `Val4.vi` is `Val4.vi`. -/
@[simp, grind =]
theorem val4Conj_vi_vi : val4Conj .vi .vi = .vi := rfl

/-- Conjunction of `Val4.vi` and `Val4.vj` is `Val4.v0`. -/
@[simp, grind =]
theorem val4Conj_vi_vj : val4Conj .vi .vj = .v0 := rfl

/-- Conjunction of `Val4.vj` and `Val4.vi` is `Val4.v0`. -/
@[simp, grind =]
theorem val4Conj_vj_vi : val4Conj .vj .vi = .v0 := rfl

/-- Conjunction of `Val4.vj` and `Val4.vj` is `Val4.vj`. -/
@[simp, grind =]
theorem val4Conj_vj_vj : val4Conj .vj .vj = .vj := rfl

/-- Commutativity of `val4Conj`. -/
theorem val4Conj_comm (a b : Val4) : val4Conj a b = val4Conj b a := by
  cases a <;> cases b <;> rfl

/-- Idempotence of `val4Conj`. -/
theorem val4Conj_idem (a : Val4) : val4Conj a a = a := by
  cases a <;> rfl

/-- `Val4.v1` is a left absorbing element for `val4Disj`. -/
@[simp, grind =]
theorem val4Disj_v1_left (a : Val4) : val4Disj .v1 a = .v1 := rfl

/-- `Val4.v1` is a right absorbing element for `val4Disj`. -/
@[simp, grind =]
theorem val4Disj_v1_right (a : Val4) : val4Disj a .v1 = .v1 := by
  cases a <;> rfl

/-- `Val4.v0` is a left identity for `val4Disj`. -/
@[simp, grind =]
theorem val4Disj_v0_left (a : Val4) : val4Disj .v0 a = a := rfl

/-- `Val4.v0` is a right identity for `val4Disj`. -/
@[simp, grind =]
theorem val4Disj_v0_right (a : Val4) : val4Disj a .v0 = a := by
  cases a <;> rfl

/-- Disjunction of `Val4.vi` and `Val4.vi` is `Val4.vi`. -/
@[simp, grind =]
theorem val4Disj_vi_vi : val4Disj .vi .vi = .vi := rfl

/-- Disjunction of `Val4.vi` and `Val4.vj` is `Val4.v1`. -/
@[simp, grind =]
theorem val4Disj_vi_vj : val4Disj .vi .vj = .v1 := rfl

/-- Disjunction of `Val4.vj` and `Val4.vi` is `Val4.v1`. -/
@[simp, grind =]
theorem val4Disj_vj_vi : val4Disj .vj .vi = .v1 := rfl

/-- Disjunction of `Val4.vj` and `Val4.vj` is `Val4.vj`. -/
@[simp, grind =]
theorem val4Disj_vj_vj : val4Disj .vj .vj = .vj := rfl

/-- Commutativity of `val4Disj`. -/
theorem val4Disj_comm (a b : Val4) : val4Disj a b = val4Disj b a := by
  cases a <;> cases b <;> rfl

/-- Idempotence of `val4Disj`. -/
theorem val4Disj_idem (a : Val4) : val4Disj a a = a := by
  cases a <;> rfl

/-- `cnlLang.Structure` instance on `Val4`, interpreting unary negation by `val4Neg`, binary
conjunction by `val4Conj`, and binary disjunction by `val4Disj`. -/
instance instStructureVal4CnlLang : cnlLang.Structure Val4 where
  funMap {n} f x :=
    match n, f, x with
    | 0, f, _ => Empty.elim f
    | 1, (), x => val4Neg (x 0)
    | 2, false, x => val4Conj (x 0) (x 1)
    | 2, true, x => val4Disj (x 0) (x 1)
    | _ + 3, f, _ => Empty.elim f
  RelMap {_} r _ := Empty.elim r

/-- Evaluation of the unary negation function symbol in `Val4`. -/
@[simp, grind =]
theorem funMap_cnlNeg (x : Fin 1 → Val4) :
    Structure.funMap (L := cnlLang) (M := Val4) (n := 1) () x = val4Neg (x 0) := rfl

/-- Evaluation of the binary conjunction function symbol in `Val4`. -/
@[simp, grind =]
theorem funMap_cnlConj (x : Fin 2 → Val4) :
    Structure.funMap (L := cnlLang) (M := Val4) (n := 2) false x = val4Conj (x 0) (x 1) := rfl

/-- Evaluation of the binary disjunction function symbol in `Val4`. -/
@[simp, grind =]
theorem funMap_cnlDisj (x : Fin 2 → Val4) :
    Structure.funMap (L := cnlLang) (M := Val4) (n := 2) true x = val4Disj (x 0) (x 1) := rfl

/-- Realization of `cnlNeg a` under a valuation `v : P → Val4`. -/
@[simp, grind =]
theorem realize_cnlNeg {P : Type*} (a : cnlLang.Term P) (v : P → Val4) :
    (cnlNeg a).realize v = val4Neg (a.realize v) := rfl

/-- Realization of `cnlConj a b` under a valuation `v : P → Val4`. -/
@[simp, grind =]
theorem realize_cnlConj {P : Type*} (a b : cnlLang.Term P) (v : P → Val4) :
    (cnlConj a b).realize v = val4Conj (a.realize v) (b.realize v) := rfl

/-- Realization of `cnlDisj a b` under a valuation `v : P → Val4`. -/
@[simp, grind =]
theorem realize_cnlDisj {P : Type*} (a b : cnlLang.Term P) (v : P → Val4) :
    (cnlDisj a b).realize v = val4Disj (a.realize v) (b.realize v) := rfl

/-- Designated truth values $\mathcal{D} = \{\mathbf{1}, \mathbf{i}\}$ of $\mathrm{CNL}^2_4$. -/
def cnlDesignated : Set Val4 := {Val4.v1, Val4.vi}

/-- Definitional expansion of `cnlDesignated`. -/
theorem cnlDesignated_def : cnlDesignated = {Val4.v1, Val4.vi} := rfl

/-- Membership characterization for `cnlDesignated`. -/
@[simp, grind =]
theorem mem_cnlDesignated_iff (a : Val4) : a ∈ cnlDesignated ↔ a = .v1 ∨ a = .vi := Iff.rfl

/-- `Val4.v1` is designated. -/
@[simp high]
theorem v1_mem_cnlDesignated : Val4.v1 ∈ cnlDesignated := Or.inl rfl

/-- `Val4.vi` is designated. -/
@[simp high]
theorem vi_mem_cnlDesignated : Val4.vi ∈ cnlDesignated := Or.inr rfl

/-- `Val4.vj` is not designated. -/
@[simp high]
theorem vj_notMem_cnlDesignated : Val4.vj ∉ cnlDesignated := by
  intro h
  cases h with
  | inl h1 => cases h1
  | inr hi => cases hi

/-- `Val4.v0` is not designated. -/
@[simp high]
theorem v0_notMem_cnlDesignated : Val4.v0 ∉ cnlDesignated := by
  intro h
  cases h with
  | inl h1 => cases h1
  | inr hi => cases hi

/-- Logical matrix $\langle \langle \{\mathbf{1}, \mathbf{i}, \mathbf{j}, \mathbf{0}\},
\mathord{\sim}, \land, \lor \rangle, \{\mathbf{1}, \mathbf{i}\} \rangle$ for
$\mathrm{CNL}^2_4$. -/
def cnlMatrix : LogicalMatrix cnlLang Val4 := ⟨cnlDesignated⟩

/-- Definitional expansion of `cnlMatrix`. -/
theorem cnlMatrix_def : cnlMatrix = ⟨cnlDesignated⟩ := rfl

/-- The designated set of `cnlMatrix` is `cnlDesignated`. -/
@[simp, grind =]
theorem cnlMatrix_designated : cnlMatrix.designated = cnlDesignated := rfl

/-- `val4Neg a` is designated iff `a = .v1` or `a = .vj`. -/
theorem mem_cnlDesignated_val4Neg_iff (a : Val4) :
    val4Neg a ∈ cnlDesignated ↔ a = .v1 ∨ a = .vj := by
  cases a <;> simp

/-- `val4Conj a b` is designated iff both `a` and `b` are designated. -/
theorem mem_cnlDesignated_val4Conj_iff (a b : Val4) :
    val4Conj a b ∈ cnlDesignated ↔ a ∈ cnlDesignated ∧ b ∈ cnlDesignated := by
  cases a <;> cases b <;> simp

/-- `val4Disj a b` is designated iff either `a` or `b` is designated. -/
theorem mem_cnlDesignated_val4Disj_iff (a b : Val4) :
    val4Disj a b ∈ cnlDesignated ↔ a ∈ cnlDesignated ∨ b ∈ cnlDesignated := by
  cases a <;> cases b <;> simp

/-- `val4Neg (val4Conj a b)` is designated iff both `val4Neg a` and `val4Neg b` are designated. -/
theorem mem_cnlDesignated_val4Neg_val4Conj_iff (a b : Val4) :
    val4Neg (val4Conj a b) ∈ cnlDesignated ↔
      val4Neg a ∈ cnlDesignated ∧ val4Neg b ∈ cnlDesignated := by
  cases a <;> cases b <;> simp

/-- `val4Neg (val4Disj a b)` is designated iff either `val4Neg a` or `val4Neg b` is designated. -/
theorem mem_cnlDesignated_val4Neg_val4Disj_iff (a b : Val4) :
    val4Neg (val4Disj a b) ∈ cnlDesignated ↔
      val4Neg a ∈ cnlDesignated ∨ val4Neg b ∈ cnlDesignated := by
  cases a <;> cases b <;> simp

/-- Double negation `val4Neg (val4Neg a)` is designated iff `a` is not designated. -/
theorem mem_cnlDesignated_dneg_iff (a : Val4) :
    val4Neg (val4Neg a) ∈ cnlDesignated ↔ a ∉ cnlDesignated := by
  cases a <;> simp

/-- No truth value in `Val4` has both `a` and `val4Neg (val4Neg a)` designated. -/
theorem not_mem_cnlDesignated_both_dneg (a : Val4) :
    ¬ (a ∈ cnlDesignated ∧ val4Neg (val4Neg a) ∈ cnlDesignated) := by
  cases a <;> simp

/-- For every truth value `a : Val4`, either `a` or `val4Neg (val4Neg a)` is designated. -/
theorem mem_cnlDesignated_or_dneg (a : Val4) :
    a ∈ cnlDesignated ∨ val4Neg (val4Neg a) ∈ cnlDesignated := by
  cases a <;> simp

/-- `val4Disj a (val4Neg (val4Neg a))` is identically `Val4.v1`. -/
@[simp, grind =]
theorem val4Disj_dneg_eq_v1 (a : Val4) : val4Disj a (val4Neg (val4Neg a)) = .v1 := by
  cases a <;> rfl

/-- `val4Conj a (val4Neg (val4Neg a))` is identically `Val4.v0`. -/
@[simp, grind =]
theorem val4Conj_dneg_eq_v0 (a : Val4) : val4Conj a (val4Neg (val4Neg a)) = .v0 := by
  cases a <;> rfl

/-- `a = .v1` iff both `a` and `val4Neg a` are designated. -/
theorem eq_v1_iff_mem_cnlDesignated (a : Val4) :
    a = .v1 ↔ a ∈ cnlDesignated ∧ val4Neg a ∈ cnlDesignated := by
  cases a <;> simp

/-- `a = .vi` iff `a` is designated and `val4Neg a` is not designated. -/
theorem eq_vi_iff_mem_cnlDesignated (a : Val4) :
    a = .vi ↔ a ∈ cnlDesignated ∧ val4Neg a ∉ cnlDesignated := by
  cases a <;> simp

/-- `a = .vj` iff `a` is not designated and `val4Neg a` is designated. -/
theorem eq_vj_iff_mem_cnlDesignated (a : Val4) :
    a = .vj ↔ a ∉ cnlDesignated ∧ val4Neg a ∈ cnlDesignated := by
  cases a <;> simp

/-- `a = .v0` iff neither `a` nor `val4Neg a` is designated. -/
theorem eq_v0_iff_mem_cnlDesignated (a : Val4) :
    a = .v0 ↔ a ∉ cnlDesignated ∧ val4Neg a ∉ cnlDesignated := by
  cases a <;> simp

/-- Semantic consequence relation $\Gamma \models_{\mathrm{CNL}^2_4} A$ induced by `cnlMatrix`.
-/
def cnlSemEntails {P : Type*} (Γ : Set (cnlLang.Term P)) (A : cnlLang.Term P) : Prop :=
  cnlMatrix.setFmlaRel P Γ A

/-- Definitional expansion of `cnlSemEntails`. -/
theorem cnlSemEntails_def {P : Type*} (Γ : Set (cnlLang.Term P)) (A : cnlLang.Term P) :
    cnlSemEntails Γ A ↔ cnlMatrix.setFmlaRel P Γ A := Iff.rfl

/-- Valuation characterization of semantic consequence `cnlSemEntails`. -/
@[simp, grind =]
theorem cnlSemEntails_iff {P : Type*} (Γ : Set (cnlLang.Term P)) (A : cnlLang.Term P) :
    cnlSemEntails Γ A ↔
      ∀ v : P → Val4, (∀ B ∈ Γ, B.realize v ∈ cnlDesignated) →
        A.realize v ∈ cnlDesignated := by
  simp only [cnlSemEntails, LogicalMatrix.setFmlaRel_iff, cnlMatrix_designated]

/-- `cnlSemEntails` is a finitary Tarskian $\textsc{Set-Fmla}$ consequence relation. -/
instance instIsSetFmlaLogicCnlSemEntails {P : Type*} :
    IsSetFmlaLogic (cnlSemEntails (P := P)) :=
  cnlMatrix.isSetFmlaLogic_setFmlaRel

end MatrixSemantics

/-! ### Valid and Invalid Inferences -/

section BasicInferences

/-- Every formula of the form $A \lor \mathord{\sim}\mathord{\sim} A$ evaluates to $\mathbf{1}$
under every valuation. -/
theorem realize_disj_dneg_eq_v1 {P : Type*} (A : cnlLang.Term P) (v : P → Val4) :
    (cnlDisj A (cnlNeg (cnlNeg A))).realize v = .v1 := by
  simp only [realize_cnlDisj, realize_cnlNeg, val4Disj_dneg_eq_v1]

/-- Every formula of the form $\mathord{\sim}(A \lor \mathord{\sim}\mathord{\sim} A)$ evaluates
to $\mathbf{i}$ under every valuation. -/
theorem realize_neg_disj_dneg_eq_vi {P : Type*} (A : cnlLang.Term P) (v : P → Val4) :
    (cnlNeg (cnlDisj A (cnlNeg (cnlNeg A)))).realize v = .vi := by
  simp only [realize_cnlNeg, realize_disj_dneg_eq_v1, val4Neg_v1]

/-- Every formula of the form $A \land \mathord{\sim}\mathord{\sim} A$ evaluates to $\mathbf{0}$
under every valuation. -/
theorem realize_conj_dneg_eq_v0 {P : Type*} (A : cnlLang.Term P) (v : P → Val4) :
    (cnlConj A (cnlNeg (cnlNeg A))).realize v = .v0 := by
  simp only [realize_cnlConj, realize_cnlNeg, val4Conj_dneg_eq_v0]

/-- Every formula of the form $\mathord{\sim}(A \land \mathord{\sim}\mathord{\sim} A)$ evaluates
to $\mathbf{j}$ under every valuation. -/
theorem realize_neg_conj_dneg_eq_vj {P : Type*} (A : cnlLang.Term P) (v : P → Val4) :
    (cnlNeg (cnlConj A (cnlNeg (cnlNeg A)))).realize v = .vj := by
  simp only [realize_cnlNeg, realize_conj_dneg_eq_v0, val4Neg_v0]

/-- Valid inference $B \models_{\mathrm{CNL}^2_4} A \lor \mathord{\sim}\mathord{\sim} A$. -/
theorem cnlSemEntails_disj_dneg {P : Type*} (A B : cnlLang.Term P) :
    cnlSemEntails {B} (cnlDisj A (cnlNeg (cnlNeg A))) := by
  rw [cnlSemEntails_iff]
  intro v _
  rw [realize_disj_dneg_eq_v1]
  exact v1_mem_cnlDesignated

/-- Valid inference
$B \models_{\mathrm{CNL}^2_4} \mathord{\sim}(A \lor \mathord{\sim}\mathord{\sim} A)$. -/
theorem cnlSemEntails_neg_disj_dneg {P : Type*} (A B : cnlLang.Term P) :
    cnlSemEntails {B} (cnlNeg (cnlDisj A (cnlNeg (cnlNeg A)))) := by
  rw [cnlSemEntails_iff]
  intro v _
  rw [realize_neg_disj_dneg_eq_vi]
  exact vi_mem_cnlDesignated

/-- Valid explosive inference
$A \land \mathord{\sim}\mathord{\sim} A \models_{\mathrm{CNL}^2_4} B$. -/
theorem cnlSemEntails_conj_dneg {P : Type*} (A B : cnlLang.Term P) :
    cnlSemEntails {cnlConj A (cnlNeg (cnlNeg A))} B := by
  rw [cnlSemEntails_iff]
  intro v hv
  have h0 := hv _ (Set.mem_singleton _)
  rw [realize_conj_dneg_eq_v0] at h0
  exact absurd h0 v0_notMem_cnlDesignated

/-- Valid explosive inference
$\mathord{\sim}(A \land \mathord{\sim}\mathord{\sim} A) \models_{\mathrm{CNL}^2_4} B$. -/
theorem cnlSemEntails_neg_conj_dneg {P : Type*} (A B : cnlLang.Term P) :
    cnlSemEntails {cnlNeg (cnlConj A (cnlNeg (cnlNeg A)))} B := by
  rw [cnlSemEntails_iff]
  intro v hv
  have hj := hv _ (Set.mem_singleton _)
  rw [realize_neg_conj_dneg_eq_vj] at hj
  exact absurd hj vj_notMem_cnlDesignated

/-- Failure of the law of excluded middle:
$q \not\models_{\mathrm{CNL}^2_4} p \lor \mathord{\sim} p$ for distinct variables `p ≠ q`. -/
theorem not_cnlSemEntails_disj_neg {P : Type*} {p q : P} (hpq : p ≠ q) :
    ¬ cnlSemEntails {Term.var q} (cnlDisj (Term.var p) (cnlNeg (Term.var p))) := by
  classical
  rw [cnlSemEntails_iff]
  intro h
  let v : P → Val4 := fun x ↦ if x = p then .v0 else .v1
  have hvq : (Term.var q : cnlLang.Term P).realize v ∈ cnlDesignated := by
    simp [v, hpq.symm]
  have hconcl := h v (fun B hB ↦ by
    rw [Set.mem_singleton_iff.mp hB]
    exact hvq)
  simp [v] at hconcl

/-- Failure of explosion for single negation:
$p \land \mathord{\sim} p \not\models_{\mathrm{CNL}^2_4} q$ for distinct variables `p ≠ q`. -/
theorem not_cnlSemEntails_conj_neg {P : Type*} {p q : P} (hpq : p ≠ q) :
    ¬ cnlSemEntails {cnlConj (Term.var p) (cnlNeg (Term.var p))} (Term.var q) := by
  classical
  rw [cnlSemEntails_iff]
  intro h
  let v : P → Val4 := fun x ↦ if x = p then .v1 else .v0
  have hprem : (cnlConj (Term.var p) (cnlNeg (Term.var p))).realize v ∈ cnlDesignated := by
    simp [v]
  have hconcl := h v (fun B hB ↦ by
    rw [Set.mem_singleton_iff.mp hB]
    exact hprem)
  simp [v, hpq.symm] at hconcl

/-- Failure of double negation elimination:
$\mathord{\sim}\mathord{\sim} p \not\models_{\mathrm{CNL}^2_4} p$. -/
theorem not_cnlSemEntails_dneg_elim {P : Type*} (p : P) :
    ¬ cnlSemEntails {cnlNeg (cnlNeg (Term.var p))} (Term.var p) := by
  rw [cnlSemEntails_iff]
  intro h
  let v : P → Val4 := fun _ ↦ .v0
  have hconcl := h v (fun B hB ↦ by
    rw [Set.mem_singleton_iff.mp hB]
    simp [v])
  simp [v] at hconcl

/-- Failure of double negation introduction:
$p \not\models_{\mathrm{CNL}^2_4} \mathord{\sim}\mathord{\sim} p$. -/
theorem not_cnlSemEntails_dneg_intro {P : Type*} (p : P) :
    ¬ cnlSemEntails {Term.var p} (cnlNeg (cnlNeg (Term.var p))) := by
  rw [cnlSemEntails_iff]
  intro h
  let v : P → Val4 := fun _ ↦ .v1
  have hconcl := h v (fun B hB ↦ by
    rw [Set.mem_singleton_iff.mp hB]
    simp [v])
  simp [v] at hconcl

/-- Concrete `ℕ` counterexample to $1 \models_{\mathrm{CNL}^2_4} 0 \lor \mathord{\sim} 0$. -/
theorem not_cnlSemEntails_disj_neg_nat :
    ¬ cnlSemEntails {Term.var (1 : ℕ)} (cnlDisj (Term.var 0) (cnlNeg (Term.var 0))) :=
  not_cnlSemEntails_disj_neg (by decide : (0 : ℕ) ≠ 1)

/-- Concrete `ℕ` counterexample to $0 \land \mathord{\sim} 0 \models_{\mathrm{CNL}^2_4} 1$. -/
theorem not_cnlSemEntails_conj_neg_nat :
    ¬ cnlSemEntails {cnlConj (Term.var (0 : ℕ)) (cnlNeg (Term.var 0))} (Term.var 1) :=
  not_cnlSemEntails_conj_neg (by decide : (0 : ℕ) ≠ 1)

/-- Concrete `ℕ` counterexample to $\mathord{\sim}\mathord{\sim} 0 \models_{\mathrm{CNL}^2_4} 0$. -/
theorem not_cnlSemEntails_dneg_elim_nat :
    ¬ cnlSemEntails {cnlNeg (cnlNeg (Term.var (0 : ℕ)))} (Term.var 0) :=
  not_cnlSemEntails_dneg_elim (0 : ℕ)

/-- Concrete `ℕ` counterexample to $0 \models_{\mathrm{CNL}^2_4} \mathord{\sim}\mathord{\sim} 0$. -/
theorem not_cnlSemEntails_dneg_intro_nat :
    ¬ cnlSemEntails {Term.var (0 : ℕ)} (cnlNeg (cnlNeg (Term.var 0))) :=
  not_cnlSemEntails_dneg_intro (0 : ℕ)

end BasicInferences

end Papers.arxiv_2501_00500
