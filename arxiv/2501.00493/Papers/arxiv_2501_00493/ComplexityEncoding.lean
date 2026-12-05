module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Płaczek, "Complexity of
   Nonassociative Lambek Calculus with classical logic", arXiv:2501.00493,
   https://arxiv.org/abs/2501.00493, DOI: https://doi.org/10.4204/EPTCS.415.15. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00493.ComplexityFilterElim

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# Polish Token Encodings and Reverse-Polish Partial Valuation Evaluation

Under standard Lean axioms, this module formalizes deterministic partial evaluation
`Formula.partialEval`, injective Polish preorder token encodings of BFNL formulas, bunches, and
sequents, the polynomial-time reduction from bunched-sequent consequence to formula-sequent
consequence (`example.tex:548`), and the polynomial-time reverse-Polish partial valuation evaluator
`evalTokensRPN` used in the `EXPTIME` decision procedure of Section 4 (`arXiv:2501.00493`).

## Main definitions

- `Papers.arxiv_2501_00493.Formula.partialEval`, `Papers.arxiv_2501_00493.Formula.vars`:
  deterministic partial evaluation of BFNL formulas from variable assignments.
- `Papers.arxiv_2501_00493.Formula.toTokens`, `Papers.arxiv_2501_00493.Bunch.toTokens`,
  `Papers.arxiv_2501_00493.encFormula`, `Papers.arxiv_2501_00493.encBunch`,
  `Papers.arxiv_2501_00493.encSequent`, `Papers.arxiv_2501_00493.encBFNLInstance`,
  `Papers.arxiv_2501_00493.encBFNLSequentInstance`: Polish preorder token representations and
  Turing-machine encodings.
- `Papers.arxiv_2501_00493.BFNLConsequence`, `Papers.arxiv_2501_00493.BFNLSequentConsequence`:
  decision problems of finitary semantic consequence in BFNL.
- `Papers.arxiv_2501_00493.evalTokensRPN`: polynomial-time reverse-Polish evaluator on
  `EncodedPartialRBA`.

## Main results

- `Papers.arxiv_2501_00493.Formula.partialEval_isPartialValuation`,
  `Papers.arxiv_2501_00493.Formula.partialEval_eq_of_isPartialValuation`: equivalence of general
  partial valuations with `Formula.partialEval`.
- `Papers.arxiv_2501_00493.mem_BFNLConsequence_iff_entails`,
  `Papers.arxiv_2501_00493.mem_BFNLSequentConsequence_iff_entailsSequents`: universe-polymorphic
  characterization of the decision languages.
- `Papers.arxiv_2501_00493.polyTimeReducible_sequent_to_formula`: polynomial-time many-one
  reduction from `BFNLSequentConsequence` to `BFNLConsequence`.
- `Papers.arxiv_2501_00493.evalTokensRPN_eq`,
  `Papers.arxiv_2501_00493.computableInPolyTime_evalTokensRPN`: correctness and polynomial-time
  computability of `evalTokensRPN`.
-/

public section

namespace Papers.arxiv_2501_00493

open PaperLib Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

universe u v

/-! ### Deterministic partial evaluation induced by a partial variable assignment -/

/-- Deterministic bottom-up partial evaluation of a BFNL formula in a `PartialRBA` from a partial
assignment `v : V → Option B.carrier` on propositional variables. -/
@[expose]
def Formula.partialEval (B : PartialRBA.{u}) {V : Type v}
    (v : V → Option B.carrier) : Formula V → Option B.carrier
  | .var x => v x
  | .one => some B.one
  | .top => some B.top
  | .bot => some B.bot
  | .neg D => (Formula.partialEval B v D).bind B.neg
  | .prod D E =>
    (Formula.partialEval B v D).bind fun d => (Formula.partialEval B v E).bind (B.mul d)
  | .ldiv D E =>
    (Formula.partialEval B v D).bind fun d => (Formula.partialEval B v E).bind (B.ldiv d)
  | .rdiv D E =>
    (Formula.partialEval B v D).bind fun d => (Formula.partialEval B v E).bind (B.rdiv d)
  | .inf D E => (Formula.partialEval B v D).bind fun d => (Formula.partialEval B v E).bind (B.inf d)
  | .sup D E => (Formula.partialEval B v D).bind fun d => (Formula.partialEval B v E).bind (B.sup d)

/-- `Formula.partialEval B v` always satisfies `IsPartialValuation B`. -/
theorem Formula.partialEval_isPartialValuation (B : PartialRBA.{u}) {V : Type v}
    (v : V → Option B.carrier) : IsPartialValuation B (Formula.partialEval B v) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try
      intro D E c hc
      rcases Option.bind_eq_some_iff.mp hc with ⟨d, hd, hc'⟩
      rcases Option.bind_eq_some_iff.mp hc' with ⟨e, he, hop⟩
      exact ⟨d, e, hd, he, hop⟩
  intro D c hc
  exact Option.bind_eq_some_iff.mp hc

/-- Every partial valuation `μ` agrees with `Formula.partialEval B (fun x => μ (.var x))` on all
formulas where `μ` is defined. -/
theorem Formula.partialEval_eq_of_isPartialValuation {B : PartialRBA.{u}} {V : Type v}
    {μ : Formula V → Option B.carrier} (hμ : IsPartialValuation B μ) :
    ∀ (D : Formula V) (c : B.carrier),
      μ D = some c → Formula.partialEval B (fun x => μ (.var x)) D = some c := by
  rcases hμ with ⟨htop, hbot, hone, hprod, hldiv, hrdiv, hinf, hsup, hneg⟩
  intro D
  induction D with
  | var _ => exact fun _ hc => hc
  | one =>
    intro c hc; cases Option.some.inj (hc.symm.trans hone); rfl
  | top =>
    intro c hc; cases Option.some.inj (hc.symm.trans htop); rfl
  | bot =>
    intro c hc; cases Option.some.inj (hc.symm.trans hbot); rfl
  | neg D ih =>
    intro c hc
    obtain ⟨d, hd, hnd⟩ := hneg D c hc
    simp [Formula.partialEval, ih d hd, hnd]
  | prod D E ihD ihE =>
    intro c hc; obtain ⟨d, e, hd, he, hop⟩ := hprod D E c hc
    simp [Formula.partialEval, ihD d hd, ihE e he, hop]
  | ldiv D E ihD ihE =>
    intro c hc; obtain ⟨d, e, hd, he, hop⟩ := hldiv D E c hc
    simp [Formula.partialEval, ihD d hd, ihE e he, hop]
  | rdiv D E ihD ihE =>
    intro c hc; obtain ⟨d, e, hd, he, hop⟩ := hrdiv D E c hc
    simp [Formula.partialEval, ihD d hd, ihE e he, hop]
  | inf D E ihD ihE =>
    intro c hc; obtain ⟨d, e, hd, he, hop⟩ := hinf D E c hc
    simp [Formula.partialEval, ihD d hd, ihE e he, hop]
  | sup D E ihD ihE =>
    intro c hc; obtain ⟨d, e, hd, he, hop⟩ := hsup D E c hc
    simp [Formula.partialEval, ihD d hd, ihE e he, hop]

/-- List of variable occurrences in a formula `D`. -/
@[expose]
def Formula.vars {V : Type*} : Formula V → List V
  | .var x => [x]
  | .one | .top | .bot => []
  | .neg a => a.vars
  | .prod a b | .ldiv a b | .rdiv a b | .inf a b | .sup a b => a.vars ++ b.vars

@[simp] theorem Formula.vars_var {V : Type*} (x : V) : (Formula.var x).vars = [x] := rfl
@[simp] theorem Formula.vars_one {V : Type*} : (Formula.one : Formula V).vars = [] := rfl
@[simp] theorem Formula.vars_top {V : Type*} : (Formula.top : Formula V).vars = [] := rfl
@[simp] theorem Formula.vars_bot {V : Type*} : (Formula.bot : Formula V).vars = [] := rfl
@[simp] theorem Formula.vars_neg {V : Type*} (a : Formula V) : (Formula.neg a).vars = a.vars := rfl
@[simp] theorem Formula.vars_prod {V : Type*} (a b : Formula V) :
    (Formula.prod a b).vars = a.vars ++ b.vars := rfl
@[simp] theorem Formula.vars_ldiv {V : Type*} (a b : Formula V) :
    (Formula.ldiv a b).vars = a.vars ++ b.vars := rfl
@[simp] theorem Formula.vars_rdiv {V : Type*} (a b : Formula V) :
    (Formula.rdiv a b).vars = a.vars ++ b.vars := rfl
@[simp] theorem Formula.vars_inf {V : Type*} (a b : Formula V) :
    (Formula.inf a b).vars = a.vars ++ b.vars := rfl
@[simp] theorem Formula.vars_sup {V : Type*} (a b : Formula V) :
    (Formula.sup a b).vars = a.vars ++ b.vars := rfl

/-- `Formula.partialEval` depends only on variables occurring in the formula. -/
theorem Formula.partialEval_congr_vars {B : PartialRBA.{u}} {V : Type v}
    {v₁ v₂ : V → Option B.carrier} (D : Formula V) (h : ∀ x ∈ D.vars, v₁ x = v₂ x) :
    Formula.partialEval B v₁ D = Formula.partialEval B v₂ D := by
  induction D with
  | var x => exact h x (by simp [Formula.vars])
  | one | top | bot => rfl
  | neg _ ih => simp [Formula.partialEval, ih h]
  | prod _ _ iha ihb | ldiv _ _ iha ihb | rdiv _ _ iha ihb
  | inf _ _ iha ihb | sup _ _ iha ihb =>
    have ha := iha fun x hx => h x (by simp [Formula.vars, hx])
    have hb := ihb fun x hx => h x (by simp [Formula.vars, hx])
    simp [Formula.partialEval, ha, hb]

/-! ### Polish preorder token encodings of formulas, bunches, and sequents -/

/-- Binary encoding of a preorder AST token `(tag, varIdx)`, with `tag` in unary and variable
identifier `varIdx` in binary. -/
abbrev encToken : ℕ × ℕ ↪ List Bool := encPair encUnary encNat

/-- Preorder Polish token list of a BFNL formula over `ℕ`. -/
@[expose]
def Formula.toTokens : Formula ℕ → List (ℕ × ℕ)
  | .var v => [(0, v)]
  | .one => [(1, 0)]
  | .top => [(2, 0)]
  | .bot => [(3, 0)]
  | .neg a => (4, 0) :: a.toTokens
  | .prod a b => (5, 0) :: (a.toTokens ++ b.toTokens)
  | .ldiv a b => (6, 0) :: (a.toTokens ++ b.toTokens)
  | .rdiv a b => (7, 0) :: (a.toTokens ++ b.toTokens)
  | .inf a b => (8, 0) :: (a.toTokens ++ b.toTokens)
  | .sup a b => (9, 0) :: (a.toTokens ++ b.toTokens)

@[simp] theorem Formula.toTokens_var (v : ℕ) : (Formula.var v).toTokens = [(0, v)] := rfl
@[simp] theorem Formula.toTokens_one : (Formula.one : Formula ℕ).toTokens = [(1, 0)] := rfl
@[simp] theorem Formula.toTokens_top : (Formula.top : Formula ℕ).toTokens = [(2, 0)] := rfl
@[simp] theorem Formula.toTokens_bot : (Formula.bot : Formula ℕ).toTokens = [(3, 0)] := rfl
@[simp] theorem Formula.toTokens_neg (a : Formula ℕ) :
    (Formula.neg a).toTokens = (4, 0) :: a.toTokens := rfl
@[simp] theorem Formula.toTokens_prod (a b : Formula ℕ) :
    (Formula.prod a b).toTokens = (5, 0) :: (a.toTokens ++ b.toTokens) := rfl
@[simp] theorem Formula.toTokens_ldiv (a b : Formula ℕ) :
    (Formula.ldiv a b).toTokens = (6, 0) :: (a.toTokens ++ b.toTokens) := rfl
@[simp] theorem Formula.toTokens_rdiv (a b : Formula ℕ) :
    (Formula.rdiv a b).toTokens = (7, 0) :: (a.toTokens ++ b.toTokens) := rfl
@[simp] theorem Formula.toTokens_inf (a b : Formula ℕ) :
    (Formula.inf a b).toTokens = (8, 0) :: (a.toTokens ++ b.toTokens) := rfl
@[simp] theorem Formula.toTokens_sup (a b : Formula ℕ) :
    (Formula.sup a b).toTokens = (9, 0) :: (a.toTokens ++ b.toTokens) := rfl

private lemma formula_toTokens_tag_le (a : Formula ℕ) : ∀ t ∈ a.toTokens, t.1 ≤ 9 := by
  induction a with
  | var _ | one | top | bot =>
    intro t ht; simp only [Formula.toTokens, List.mem_singleton] at ht; subst ht; omega
  | neg _ ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · omega
    · exact ih t ht
  | prod _ _ ihd ihe | ldiv _ _ ihd ihe | rdiv _ _ ihd ihe
  | inf _ _ ihd ihe | sup _ _ ihd ihe =>
    intro t ht
    simp only [Formula.toTokens, List.mem_cons, List.mem_append] at ht
    rcases ht with rfl | ht | ht
    · omega
    · exact ihd t ht
    · exact ihe t ht

private lemma formula_toTokens_append_inj :
    ∀ (a₁ a₂ : Formula ℕ) (r₁ r₂ : List (ℕ × ℕ)),
      a₁.toTokens ++ r₁ = a₂.toTokens ++ r₂ → a₁ = a₂ ∧ r₁ = r₂ := by
  intro a₁
  induction a₁ with
  | var v =>
    intro a₂ r₁ r₂ h
    cases a₂ with
    | var v' =>
      obtain ⟨hhead, htail⟩ := List.cons.inj h
      exact ⟨congrArg Formula.var (Prod.mk.inj hhead).2, htail⟩
    | _ => simp [Formula.toTokens] at h
  | one =>
    intro a₂ r₁ r₂ h
    cases a₂ with
    | one => exact ⟨rfl, (List.cons.inj h).2⟩
    | _ => simp [Formula.toTokens] at h
  | top =>
    intro a₂ r₁ r₂ h
    cases a₂ with
    | top => exact ⟨rfl, (List.cons.inj h).2⟩
    | _ => simp [Formula.toTokens] at h
  | bot =>
    intro a₂ r₁ r₂ h
    cases a₂ with
    | bot => exact ⟨rfl, (List.cons.inj h).2⟩
    | _ => simp [Formula.toTokens] at h
  | neg d ih =>
    intro a₂ r₁ r₂ h
    cases a₂ with
    | neg d' =>
      simp only [Formula.toTokens, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := ih d' r₁ r₂ h; exact ⟨rfl, rfl⟩
    | _ => simp [Formula.toTokens] at h
  | prod d e ihd ihe =>
    intro a₂ r₁ r₂ h
    cases a₂ with
    | prod d' e' =>
      simp only [Formula.toTokens, List.cons_append, List.append_assoc, List.cons.injEq,
        true_and] at h
      obtain ⟨rfl, hrest⟩ := ihd d' (e.toTokens ++ r₁) (e'.toTokens ++ r₂) h
      obtain ⟨rfl, rfl⟩ := ihe e' r₁ r₂ hrest; exact ⟨rfl, rfl⟩
    | _ => simp [Formula.toTokens] at h
  | ldiv d e ihd ihe =>
    intro a₂ r₁ r₂ h
    cases a₂ with
    | ldiv d' e' =>
      simp only [Formula.toTokens, List.cons_append, List.append_assoc, List.cons.injEq,
        true_and] at h
      obtain ⟨rfl, hrest⟩ := ihd d' (e.toTokens ++ r₁) (e'.toTokens ++ r₂) h
      obtain ⟨rfl, rfl⟩ := ihe e' r₁ r₂ hrest; exact ⟨rfl, rfl⟩
    | _ => simp [Formula.toTokens] at h
  | rdiv d e ihd ihe =>
    intro a₂ r₁ r₂ h
    cases a₂ with
    | rdiv d' e' =>
      simp only [Formula.toTokens, List.cons_append, List.append_assoc, List.cons.injEq,
        true_and] at h
      obtain ⟨rfl, hrest⟩ := ihd d' (e.toTokens ++ r₁) (e'.toTokens ++ r₂) h
      obtain ⟨rfl, rfl⟩ := ihe e' r₁ r₂ hrest; exact ⟨rfl, rfl⟩
    | _ => simp [Formula.toTokens] at h
  | inf d e ihd ihe =>
    intro a₂ r₁ r₂ h
    cases a₂ with
    | inf d' e' =>
      simp only [Formula.toTokens, List.cons_append, List.append_assoc, List.cons.injEq,
        true_and] at h
      obtain ⟨rfl, hrest⟩ := ihd d' (e.toTokens ++ r₁) (e'.toTokens ++ r₂) h
      obtain ⟨rfl, rfl⟩ := ihe e' r₁ r₂ hrest; exact ⟨rfl, rfl⟩
    | _ => simp [Formula.toTokens] at h
  | sup d e ihd ihe =>
    intro a₂ r₁ r₂ h
    cases a₂ with
    | sup d' e' =>
      simp only [Formula.toTokens, List.cons_append, List.append_assoc, List.cons.injEq,
        true_and] at h
      obtain ⟨rfl, hrest⟩ := ihd d' (e.toTokens ++ r₁) (e'.toTokens ++ r₂) h
      obtain ⟨rfl, rfl⟩ := ihe e' r₁ r₂ hrest; exact ⟨rfl, rfl⟩
    | _ => simp [Formula.toTokens] at h

/-- `Formula.toTokens` is injective. -/
theorem Formula.toTokens_injective : Function.Injective Formula.toTokens := fun a₁ a₂ h =>
  (formula_toTokens_append_inj a₁ a₂ [] [] (by simpa using h)).1

/-- The token length of `a.toTokens` equals the syntactic formula size `a.size`. -/
@[simp]
theorem Formula.length_toTokens (a : Formula ℕ) : a.toTokens.length = a.size := by
  induction a with
  | var _ | one | top | bot => rfl
  | neg _ ih => simp [ih]
  | prod _ _ ih₁ ih₂ | ldiv _ _ ih₁ ih₂ | rdiv _ _ ih₁ ih₂
  | inf _ _ ih₁ ih₂ | sup _ _ ih₁ ih₂ =>
    simp [ih₁, ih₂, Nat.add_assoc]

/-- Injective binary encoding of `Formula ℕ` via its Polish preorder token list. -/
@[expose]
def encFormula : Formula ℕ ↪ List Bool :=
  (⟨Formula.toTokens, Formula.toTokens_injective⟩ : Formula ℕ ↪ List (ℕ × ℕ)).trans
    (encList encToken)

/-- Preorder token list of a `Bunch ℕ`. -/
@[expose]
def Bunch.toTokens : Bunch ℕ → List (ℕ × ℕ)
  | .form a => (10, 0) :: a.toTokens
  | .eps => [(11, 0)]
  | .delta => [(12, 0)]
  | .comma l r => (13, 0) :: (l.toTokens ++ r.toTokens)
  | .semi l r => (14, 0) :: (l.toTokens ++ r.toTokens)

private lemma bunch_toTokens_append_inj :
    ∀ (b₁ b₂ : Bunch ℕ) (r₁ r₂ : List (ℕ × ℕ)),
      b₁.toTokens ++ r₁ = b₂.toTokens ++ r₂ → b₁ = b₂ ∧ r₁ = r₂ := by
  intro b₁
  induction b₁ with
  | form a =>
    intro b₂ r₁ r₂ h
    cases b₂ with
    | form a' =>
      simp only [Bunch.toTokens, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := formula_toTokens_append_inj a a' r₁ r₂ h; exact ⟨rfl, rfl⟩
    | _ => simp [Bunch.toTokens] at h
  | eps =>
    intro b₂ r₁ r₂ h
    cases b₂ with
    | eps => exact ⟨rfl, (List.cons.inj h).2⟩
    | _ => simp [Bunch.toTokens] at h
  | delta =>
    intro b₂ r₁ r₂ h
    cases b₂ with
    | delta => exact ⟨rfl, (List.cons.inj h).2⟩
    | _ => simp [Bunch.toTokens] at h
  | comma l r ihl ihr =>
    intro b₂ r₁ r₂ h
    cases b₂ with
    | comma l' r' =>
      simp only [Bunch.toTokens, List.cons_append, List.append_assoc, List.cons.injEq,
        true_and] at h
      obtain ⟨rfl, hrest⟩ := ihl l' (r.toTokens ++ r₁) (r'.toTokens ++ r₂) h
      obtain ⟨rfl, rfl⟩ := ihr r' r₁ r₂ hrest; exact ⟨rfl, rfl⟩
    | _ => simp [Bunch.toTokens] at h
  | semi l r ihl ihr =>
    intro b₂ r₁ r₂ h
    cases b₂ with
    | semi l' r' =>
      simp only [Bunch.toTokens, List.cons_append, List.append_assoc, List.cons.injEq,
        true_and] at h
      obtain ⟨rfl, hrest⟩ := ihl l' (r.toTokens ++ r₁) (r'.toTokens ++ r₂) h
      obtain ⟨rfl, rfl⟩ := ihr r' r₁ r₂ hrest; exact ⟨rfl, rfl⟩
    | _ => simp [Bunch.toTokens] at h

/-- `Bunch.toTokens` is injective. -/
theorem Bunch.toTokens_injective : Function.Injective Bunch.toTokens := fun b₁ b₂ h =>
  (bunch_toTokens_append_inj b₁ b₂ [] [] (by simpa using h)).1

/-- Injective binary encoding of `Bunch ℕ` via its preorder token list. -/
@[expose]
def encBunch : Bunch ℕ ↪ List Bool :=
  (⟨Bunch.toTokens, Bunch.toTokens_injective⟩ : Bunch ℕ ↪ List (ℕ × ℕ)).trans
    (encList encToken)

/-- Framed binary encoding of `Sequent ℕ`. -/
enc_structure encSequent : Sequent ℕ where
  lhs : encBunch,
  rhs : encFormula

/-- Instance type `(Φ, g, c)` for finitary formula-sequent consequence in BFNL. -/
abbrev BFNLInstance := List (Formula ℕ × Formula ℕ) × Formula ℕ × Formula ℕ

/-- Binary encoding of `BFNLInstance`. -/
abbrev encBFNLInstance : BFNLInstance ↪ List Bool :=
  encPair (encList (encPair encFormula encFormula)) (encPair encFormula encFormula)

/-- Instance type `(Φ, s)` for finitary bunched-sequent consequence in BFNL. -/
abbrev BFNLSequentInstance := List (Sequent ℕ) × Sequent ℕ

/-- Binary encoding of `BFNLSequentInstance`. -/
abbrev encBFNLSequentInstance : BFNLSequentInstance ↪ List Bool :=
  encPair (encList encSequent) encSequent

/-- Decision language of valid BFNL finitary formula-sequent consequences. -/
def BFNLConsequence : Set BFNLInstance :=
  {inst | Entails.{0} inst.1 inst.2.1 inst.2.2}

/-- Decision language of valid BFNL finitary bunched-sequent consequences. -/
def BFNLSequentConsequence : Set BFNLSequentInstance :=
  {inst | EntailsSequents.{0} inst.1 inst.2}

/-- Universe-polymorphic characterization of `BFNLConsequence`. -/
theorem mem_BFNLConsequence_iff_entails (inst : BFNLInstance) :
    inst ∈ BFNLConsequence ↔ Entails.{u} inst.1 inst.2.1 inst.2.2 :=
  (entails_iff_entails_type0.{u} inst.1 inst.2.1 inst.2.2).symm

/-- Universe-polymorphic characterization of `BFNLSequentConsequence`. -/
theorem mem_BFNLSequentConsequence_iff_entailsSequents (inst : BFNLSequentInstance) :
    inst ∈ BFNLSequentConsequence ↔ EntailsSequents.{u} inst.1 inst.2 := by
  change EntailsSequents.{0} inst.1 inst.2 ↔ EntailsSequents.{u} inst.1 inst.2
  rw [entailsSequents_iff_entails.{0}, entailsSequents_iff_entails.{u}]
  exact (entails_iff_entails_type0.{u} _ _ _).symm

/-! ### Polynomial-time reduction from bunched sequents to formula sequents -/

private def translateBunchToken (t : ℕ × ℕ) : List (ℕ × ℕ) :=
  if t.1 == 10 then []
  else if t.1 == 11 then [(1, 0)]
  else if t.1 == 12 then [(2, 0)]
  else if t.1 == 13 then [(5, 0)]
  else if t.1 == 14 then [(8, 0)]
  else [t]

private lemma formula_toTokens_flatMap_translate (a : Formula ℕ) :
    a.toTokens.flatMap translateBunchToken = a.toTokens := by
  have hall : ∀ t ∈ a.toTokens, translateBunchToken t = [t] := by
    intro t ht
    have hle := formula_toTokens_tag_le a t ht
    unfold translateBunchToken
    have h10 : (t.1 == 10) = false := Bool.eq_false_iff.mpr (by simp; omega)
    have h11 : (t.1 == 11) = false := Bool.eq_false_iff.mpr (by simp; omega)
    have h12 : (t.1 == 12) = false := Bool.eq_false_iff.mpr (by simp; omega)
    have h13 : (t.1 == 13) = false := Bool.eq_false_iff.mpr (by simp; omega)
    have h14 : (t.1 == 14) = false := Bool.eq_false_iff.mpr (by simp; omega)
    simp [h10, h11, h12, h13, h14]
  have haux : ∀ (L : List (ℕ × ℕ)),
      (∀ t ∈ L, translateBunchToken t = [t]) → L.flatMap translateBunchToken = L := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons t ts ih =>
      intro hL
      rw [List.flatMap_cons, hL t List.mem_cons_self, List.singleton_append,
        ih fun x hx => hL x (List.mem_cons_of_mem _ hx)]
  exact haux a.toTokens hall

private lemma bunch_toTokens_flatMap_translate (b : Bunch ℕ) :
    b.toTokens.flatMap translateBunchToken = b.toFormula.toTokens := by
  induction b with
  | form a => simp [Bunch.toTokens, translateBunchToken, formula_toTokens_flatMap_translate]
  | eps | delta => rfl
  | comma _ _ ihl ihr | semi _ _ ihl ihr =>
    simp [Bunch.toTokens, translateBunchToken, List.flatMap_append, ihl, ihr]

/-- `Formula.toTokens` is computable in polynomial time under `encFormula`. -/
theorem computableInPolyTime_formulaToTokens :
    ComputableInPolyTime Formula.toTokens encFormula (encList encToken) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- `Bunch.toFormula` is computable in polynomial time with respect to `encBunch` and
`encFormula`. -/
theorem computableInPolyTime_bunchToFormula :
    ComputableInPolyTime (Bunch.toFormula (V := ℕ)) encBunch encFormula := by
  have htoks : ComputableInPolyTime Bunch.toTokens encBunch (encList encToken) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hstep : ComputableInPolyTime
      (fun p : Bunch ℕ × (ℕ × ℕ) => translateBunchToken p.2)
      (encPair encBunch encToken) (encList encToken) := by
    unfold translateBunchToken; fun_prop
  refine (flatMapWithInput (f := fun _ t => translateBunchToken t) htoks hstep).of_enc_eq
    fun b => ?_
  change encList encToken b.toFormula.toTokens =
    encList encToken (b.toTokens.flatMap translateBunchToken)
  rw [bunch_toTokens_flatMap_translate]

/-- `BFNLSequentConsequence` reduces in polynomial time to `BFNLConsequence`
(`example.tex:548`). -/
theorem polyTimeReducible_sequent_to_formula :
    Cslib.Complexity.PolyTimeReducible encBFNLSequentInstance encBFNLInstance
      BFNLSequentConsequence BFNLConsequence := by
  let red : BFNLSequentInstance → BFNLInstance := fun inst =>
    (inst.1.map fun s => (s.lhs.toFormula, s.rhs), (inst.2.lhs.toFormula, inst.2.rhs))
  have hbf : ComputableInPolyTime (fun p : BFNLSequentInstance × Sequent ℕ => p.2.lhs.toFormula)
      (encPair encBFNLSequentInstance encSequent) encFormula :=
    computableInPolyTime_bunchToFormula.comp (by fun_prop)
  have hbf2 : ComputableInPolyTime (fun inst : BFNLSequentInstance => inst.2.lhs.toFormula)
      encBFNLSequentInstance encFormula :=
    computableInPolyTime_bunchToFormula.comp (by fun_prop)
  refine ⟨red, ?_, fun inst => entailsSequents_iff_entails.{0} inst.1 inst.2⟩
  dsimp [red]; fun_prop

/-! ### Reverse-Polish partial valuation evaluator -/

/-- Cap an `Option ℕ` entry at `m`. -/
@[expose]
def capOptNat (m : ℕ) (o : Option ℕ) : Option ℕ :=
  o.elim none fun d => if decide (d < m) then some d else none

theorem capOptNat_eq_map_toOptFin (m : ℕ) (o : Option ℕ) :
    capOptNat m o = (toOptFin m o).map Fin.val := by
  cases o with
  | none => rfl
  | some d =>
    simp only [capOptNat, Option.elim_some, toOptFin_some]
    by_cases hlt : d < m <;> simp [hlt]

theorem toOptFin_map_val {m : ℕ} (v : Option (Fin m)) :
    toOptFin m (v.map Fin.val) = v := by
  cases v with
  | none => rfl
  | some _ => simp

private lemma length_encOption_capOptNat_le (m : ℕ) (o : Option ℕ) :
    (encOption encUnary (capOptNat m o)).length ≤ 2 * m + 5 := by
  cases o with
  | none => simp [capOptNat]
  | some d =>
    simp only [capOptNat, Option.elim_some]
    split_ifs with hd
    · have hlt : d < m := of_decide_eq_true hd
      simp only [encOption_some, encUnary_apply, List.length_cons, List.length_replicate]
      omega
    · simp

/-- Look up a propositional variable `v` in `varMap` (returning the first matching entry, capped
below `m`). -/
@[expose]
def lookupVar (m : ℕ) (varMap : List (ℕ × Option ℕ)) (v : ℕ) : Option ℕ :=
  (varMap.find? fun p => p.1 == v).elim none fun pair => capOptNat m pair.2

theorem lookupVar_of_find?_eq_some {m : ℕ} {varMap : List (ℕ × Option ℕ)} {v : ℕ}
    {pair : ℕ × Option ℕ} (h : varMap.find? (fun p => p.1 == v) = some pair) :
    lookupVar m varMap v = capOptNat m pair.2 := by
  simp [lookupVar, h]

private def unStackOp (m : ℕ) (tbl : List (Option ℕ)) (stack : List (Option ℕ)) :
    List (Option ℕ) :=
  let a := stack.headD none
  let res := a.elim none fun da => capOptNat m (unOpLookup tbl da)
  res :: stack.tail

private def binStackOp (m : ℕ) (tbl : List (Option ℕ)) (stack : List (Option ℕ)) :
    List (Option ℕ) :=
  let a := stack.headD none
  let b := stack.tail.headD none
  let res := a.elim none fun da => b.elim none fun db => capOptNat m (binOpLookup m tbl da db)
  res :: stack.tail.tail

/-- One reverse-Polish evaluation step on a stack of `Option ℕ` values. -/
def rpnEvalStep (B : EncodedPartialRBA) (varMap : List (ℕ × Option ℕ))
    (stack : List (Option ℕ)) (tok : ℕ × ℕ) : List (Option ℕ) :=
  if tok.1 == 0 then lookupVar B.card varMap tok.2 :: stack
  else if tok.1 == 1 then capOptNat B.card (some B.oneIdx) :: stack
  else if tok.1 == 2 then capOptNat B.card (some B.topIdx) :: stack
  else if tok.1 == 3 then capOptNat B.card (some B.botIdx) :: stack
  else if tok.1 == 4 then unStackOp B.card B.negTable stack
  else if tok.1 == 5 then binStackOp B.card B.mulTable stack
  else if tok.1 == 6 then binStackOp B.card B.ldivTable stack
  else if tok.1 == 7 then binStackOp B.card B.rdivTable stack
  else if tok.1 == 8 then binStackOp B.card B.infTable stack
  else if tok.1 == 9 then binStackOp B.card B.supTable stack
  else none :: stack

/-- Evaluate a formula token list in `B` under `varMap` by folding `rpnEvalStep` over
`toks.reverse`. -/
@[expose]
def evalTokensRPN (B : EncodedPartialRBA) (varMap : List (ℕ × Option ℕ))
    (toks : List (ℕ × ℕ)) : Option ℕ :=
  (toks.reverse.foldl (rpnEvalStep B varMap) []).headD none

private lemma length_encList_tail_le {α : Type*} (enc : α ↪ List Bool) (l : List α) :
    (encList enc l.tail).length ≤ (encList enc l).length := by
  cases l with
  | nil => simp
  | cons _ _ => simp [encList_cons]

private lemma rpnEvalStep_growth (B : EncodedPartialRBA) (varMap : List (ℕ × Option ℕ))
    (stack : List (Option ℕ)) (tok : ℕ × ℕ) :
    (encList (encOption encUnary) (rpnEvalStep B varMap stack tok)).length ≤
      (encList (encOption encUnary) stack).length + (4 * B.card + 13) := by
  have hpush : ∀ (val : Option ℕ) (rest : List (Option ℕ)),
      (encOption encUnary val).length ≤ 2 * B.card + 5 →
      (encList (encOption encUnary) rest).length ≤ (encList (encOption encUnary) stack).length →
      (encList (encOption encUnary) (val :: rest)).length ≤
        (encList (encOption encUnary) stack).length + (4 * B.card + 13) := by
    intro val rest _ _; simp only [encList_cons, List.length_append, length_frame]; omega
  have hcap_bound := length_encOption_capOptNat_le B.card
  have hlookup_bound : ∀ v,
      (encOption encUnary (lookupVar B.card varMap v)).length ≤ 2 * B.card + 5 := by
    intro v; unfold lookupVar
    cases varMap.find? fun p => p.1 == v with
    | none => simp
    | some pair => exact hcap_bound pair.2
  have hbin_bound : ∀ tbl,
      (encList (encOption encUnary) (binStackOp B.card tbl stack)).length ≤
        (encList (encOption encUnary) stack).length + (4 * B.card + 13) := by
    intro tbl
    apply hpush _ stack.tail.tail _
      ((length_encList_tail_le _ _).trans (length_encList_tail_le _ _))
    cases stack.headD none with
    | none => simp
    | some _ => cases stack.tail.headD none with | none => simp | some _ => exact hcap_bound _
  unfold rpnEvalStep
  split_ifs
  · exact hpush _ stack (hlookup_bound tok.2) le_rfl
  · exact hpush _ stack (hcap_bound _) le_rfl
  · exact hpush _ stack (hcap_bound _) le_rfl
  · exact hpush _ stack (hcap_bound _) le_rfl
  · unfold unStackOp
    apply hpush _ stack.tail _ (length_encList_tail_le _ _)
    cases stack.headD none with | none => simp | some _ => exact hcap_bound _
  · exact hbin_bound B.mulTable
  · exact hbin_bound B.ldivTable
  · exact hbin_bound B.rdivTable
  · exact hbin_bound B.infTable
  · exact hbin_bound B.supTable
  · exact hpush none stack (by simp) le_rfl

private lemma rpn_foldl_toTokens {B : EncodedPartialRBA} (hwf : checkWellFormedBool B = true)
    (varMap : List (ℕ × Option ℕ)) (D : Formula ℕ) (stack₀ : List (Option ℕ)) :
    D.toTokens.reverse.foldl (rpnEvalStep B varMap) stack₀ =
      ((Formula.partialEval (B.toPartialRBA hwf)
        (fun v => toOptFin B.card (lookupVar B.card varMap v)) D).map Fin.val) :: stack₀ := by
  have hf := wf_facts hwf
  let B₀ := B.toPartialRBA hwf
  let v₀ := fun v => toOptFin B.card (lookupVar B.card varMap v)
  change D.toTokens.reverse.foldl (rpnEvalStep B varMap) stack₀ =
    ((Formula.partialEval B₀ v₀ D).map Fin.val) :: stack₀
  have hlookup_map : ∀ x, lookupVar B.card varMap x = (v₀ x).map Fin.val := by
    intro x
    cases hfind : varMap.find? fun p => p.1 == x with
    | none => simp [v₀, lookupVar, hfind]
    | some pair =>
      simp only [v₀, lookupVar, hfind, Option.elim_some]
      rw [capOptNat_eq_map_toOptFin, toOptFin_map_val]
  have hbin_eq : ∀ (tbl : List (Option ℕ))
      (opB : B₀.carrier → B₀.carrier → Option B₀.carrier)
      (hop : ∀ x y : Fin B.card, opB x y = toOptFin B.card (binOpLookup B.card tbl x.1 y.1))
      (valA valB : Option B₀.carrier) (st : List (Option ℕ)),
      binStackOp B.card tbl ((valA.map Fin.val) :: (valB.map Fin.val) :: st) =
        ((valA.bind fun da => valB.bind (opB da)).map Fin.val) :: st := by
    intro tbl opB hop valA valB st
    cases valA with
    | none => rfl
    | some xA =>
      cases valB with
      | none => rfl
      | some xB => simp [binStackOp, capOptNat_eq_map_toOptFin, hop xA xB]
  induction D generalizing stack₀ with
  | var x => simp [rpnEvalStep, Formula.partialEval, hlookup_map x]
  | one => simp [rpnEvalStep, Formula.partialEval, capOptNat, hf.2.1]; rfl
  | top => simp [rpnEvalStep, Formula.partialEval, capOptNat, hf.2.2.1]; rfl
  | bot => simp [rpnEvalStep, Formula.partialEval, capOptNat, hf.2.2.2.1]; rfl
  | neg D ih =>
    simp only [Formula.toTokens_neg, List.reverse_cons, List.foldl_append, ih, List.foldl_cons,
      List.foldl_nil, Formula.partialEval]
    cases hval : Formula.partialEval B₀ v₀ D with
    | none => rfl
    | some _ => simp [rpnEvalStep, unStackOp, capOptNat_eq_map_toOptFin]; rfl
  | prod _ _ ihD ihE =>
    simp only [Formula.toTokens_prod, List.reverse_cons, List.reverse_append, List.foldl_append,
      ihE, ihD, List.foldl_cons, List.foldl_nil, rpnEvalStep, Formula.partialEval]
    exact hbin_eq B.mulTable B₀.mul (fun _ _ => rfl) _ _ stack₀
  | ldiv _ _ ihD ihE =>
    simp only [Formula.toTokens_ldiv, List.reverse_cons, List.reverse_append, List.foldl_append,
      ihE, ihD, List.foldl_cons, List.foldl_nil, rpnEvalStep, Formula.partialEval]
    exact hbin_eq B.ldivTable B₀.ldiv (fun _ _ => rfl) _ _ stack₀
  | rdiv _ _ ihD ihE =>
    simp only [Formula.toTokens_rdiv, List.reverse_cons, List.reverse_append, List.foldl_append,
      ihE, ihD, List.foldl_cons, List.foldl_nil, rpnEvalStep, Formula.partialEval]
    exact hbin_eq B.rdivTable B₀.rdiv (fun _ _ => rfl) _ _ stack₀
  | inf _ _ ihD ihE =>
    simp only [Formula.toTokens_inf, List.reverse_cons, List.reverse_append, List.foldl_append,
      ihE, ihD, List.foldl_cons, List.foldl_nil, rpnEvalStep, Formula.partialEval]
    exact hbin_eq B.infTable B₀.inf (fun _ _ => rfl) _ _ stack₀
  | sup _ _ ihD ihE =>
    simp only [Formula.toTokens_sup, List.reverse_cons, List.reverse_append, List.foldl_append,
      ihE, ihD, List.foldl_cons, List.foldl_nil, rpnEvalStep, Formula.partialEval]
    exact hbin_eq B.supTable B₀.sup (fun _ _ => rfl) _ _ stack₀

/-- `evalTokensRPN` agrees with `Formula.partialEval` on every well-formed `EncodedPartialRBA`. -/
theorem evalTokensRPN_eq {B : EncodedPartialRBA} (hwf : checkWellFormedBool B = true)
    (varMap : List (ℕ × Option ℕ)) (D : Formula ℕ) :
    evalTokensRPN B varMap D.toTokens =
      (Formula.partialEval (B.toPartialRBA hwf)
        (fun v => toOptFin B.card (lookupVar B.card varMap v)) D).map Fin.val := by
  unfold evalTokensRPN
  rw [rpn_foldl_toTokens hwf varMap D []]
  rfl

@[fun_prop]
private theorem computableInPolyTime_capOptNat {γ : Type} {encIn : γ ↪ List Bool}
    {m : γ → ℕ} {o : γ → Option ℕ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (ho : ComputableInPolyTime o encIn (encOption encUnary)) :
    ComputableInPolyTime (fun x => capOptNat (m x) (o x)) encIn (encOption encUnary) := by
  unfold capOptNat
  refine optionElimWithInput ho (const none) ?_
  fun_prop

@[fun_prop]
private theorem computableInPolyTime_lookupVar {γ : Type} {encIn : γ ↪ List Bool}
    {m : γ → ℕ} {varMap : γ → List (ℕ × Option ℕ)} {v : γ → ℕ}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hmap : ComputableInPolyTime varMap encIn (encList (encPair encNat (encOption encUnary))))
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x => lookupVar (m x) (varMap x) (v x))
      encIn (encOption encUnary) := by
  unfold lookupVar
  refine optionElimWithInput (findWithInput hmap (by fun_prop)) (const none) ?_
  fun_prop

@[fun_prop]
private theorem computableInPolyTime_unStackOp {γ : Type} {encIn : γ ↪ List Bool}
    {m : γ → ℕ} {tbl : γ → List (Option ℕ)} {st : γ → List (Option ℕ)}
    (hm : ComputableInPolyTime m encIn encUnary)
    (htbl : ComputableInPolyTime tbl encIn (encList (encOption encUnary)))
    (hst : ComputableInPolyTime st encIn (encList (encOption encUnary))) :
    ComputableInPolyTime (fun x => unStackOp (m x) (tbl x) (st x))
      encIn (encList (encOption encUnary)) := by
  have ha : ComputableInPolyTime (fun x => (st x).headD none) encIn (encOption encUnary) :=
    listHeadDWithInput hst (const none)
  have hres : ComputableInPolyTime
      (fun x => ((st x).headD none).elim none fun da =>
        capOptNat (m x) (unOpLookup (tbl x) da))
      encIn (encOption encUnary) := by
    refine optionElimWithInput ha (const none) ?_
    fun_prop
  exact (cons (encOption encUnary)).comp (hres.prod ((listTail (encOption encUnary)).comp hst))

@[fun_prop]
private theorem computableInPolyTime_binStackOp {γ : Type} {encIn : γ ↪ List Bool}
    {m : γ → ℕ} {tbl : γ → List (Option ℕ)} {st : γ → List (Option ℕ)}
    (hm : ComputableInPolyTime m encIn encUnary)
    (htbl : ComputableInPolyTime tbl encIn (encList (encOption encUnary)))
    (hst : ComputableInPolyTime st encIn (encList (encOption encUnary))) :
    ComputableInPolyTime (fun x => binStackOp (m x) (tbl x) (st x))
      encIn (encList (encOption encUnary)) := by
  have ha : ComputableInPolyTime (fun x => (st x).headD none) encIn (encOption encUnary) :=
    listHeadDWithInput hst (const none)
  have hb : ComputableInPolyTime (fun x => (st x).tail.headD none) encIn (encOption encUnary) :=
    listHeadDWithInput ((listTail (encOption encUnary)).comp hst) (const none)
  have hres : ComputableInPolyTime
      (fun x => ((st x).headD none).elim none fun da =>
        ((st x).tail.headD none).elim none fun db =>
          capOptNat (m x) (binOpLookup (m x) (tbl x) da db))
      encIn (encOption encUnary) := by
    refine optionElimWithInput ha (const none) ?_
    refine optionElimWithInput (hb.comp (fst encIn encUnary)) (const none) ?_
    fun_prop
  exact (cons (encOption encUnary)).comp
    (hres.prod ((listTail (encOption encUnary)).comp ((listTail (encOption encUnary)).comp hst)))

/-- `evalTokensRPN` is computable in polynomial time. -/
theorem computableInPolyTime_evalTokensRPN :
    ComputableInPolyTime
      (fun q : (EncodedPartialRBA × List (ℕ × Option ℕ)) × List (ℕ × ℕ) =>
        evalTokensRPN q.1.1 q.1.2 q.2)
      (encPair (encPair encPartialRBA (encList (encPair encNat (encOption encUnary))))
        (encList encToken))
      (encOption encUnary) := by
  let encPar := encPair encPartialRBA (encList (encPair encNat (encOption encUnary)))
  let encIn := encPair encPar (encList encToken)
  have hstep' : ComputableInPolyTime
      (fun p : ((EncodedPartialRBA × List (ℕ × Option ℕ)) × List (Option ℕ)) × (ℕ × ℕ) =>
        rpnEvalStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair encPar (encList (encOption encUnary))) encToken)
      (encList (encOption encUnary)) := by
    unfold rpnEvalStep
    fun_prop
  have hcard : ComputableInPolyTime
      (fun q : (EncodedPartialRBA × List (ℕ × Option ℕ)) × List (ℕ × ℕ) =>
        4 * q.1.1.card + 13) encIn encUnary := by fun_prop
  have hfold := foldlWith_of_bounded_growth
    (encIn := encIn) (encA := encToken) (encL := encList encToken)
    (encB := encList (encOption encUnary)) (encP := encPar)
    (par := Prod.fst) (list := fun q => q.2.reverse) (init := fun _ => [])
    (step := fun par st tok => rpnEvalStep par.1 par.2 st tok)
    (fst encPar (encList encToken))
    ((listReverse encToken).comp (snd encPar (encList encToken)))
    (const [])
    hstep'
    hcard.polyBounded
    (fun q st tok _ => rpnEvalStep_growth q.1.1 q.1.2 st tok)
  unfold evalTokensRPN
  exact listHeadDWithInput hfold (const none)

end Papers.arxiv_2501_00493

end
