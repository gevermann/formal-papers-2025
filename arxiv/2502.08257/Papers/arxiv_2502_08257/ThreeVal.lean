module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Carrara, Michele Pra Baldi,
   "The external version of a subclassical logic", arXiv:2502.08257,
   https://arxiv.org/abs/2502.08257v1, DOI: https://doi.org/10.1017/s1755020325100993. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.AlgebraicLogic.Equational
public import PaperLib.Logic.AlgebraicLogic.Reduction

/-!
# Three-Valued Chain and Classical Fragment Operations

Canonical three-element truth-value chain `ThreeVal` (`0 < ½ < 1`) with Boolean embedding
`ThreeVal.ofBool`, Kleene involution `ThreeVal.neg`, and external truth-value indicators
`ThreeVal.deltaOne`, `ThreeVal.deltaZero`, and `ThreeVal.deltaHalf`, together with syntactic and
semantic classical fragment connectives (`fragAnd`, `fragOr`, `fragNeg`, `semAnd`, `semOr`,
`semNeg`) along any interpretation `g : classicalPropLang →ᴸ L`, supporting the formalization of
Massimiliano Carrara and Michele Pra Baldi, *The external version of a subclassical logic*
(`arXiv:2502.08257v1`).

## Main declarations

- `Papers.arxiv_2502_08257.ThreeVal`, `ThreeVal.toFin`, `ThreeVal.instLinearOrder`,
  `ThreeVal.instBoundedOrder`, `ThreeVal.instCompleteLinearOrder`: canonical three-element chain.
- `Papers.arxiv_2502_08257.ThreeVal.ofBool`, `ThreeVal.neg`, `ThreeVal.deltaOne`,
  `ThreeVal.deltaZero`, `ThreeVal.deltaHalf`, `ThreeVal.eq_of_deltaOne_eq_and_deltaOne_neg_eq`:
  Boolean embedding, involutive negation, and external truth-value operators.
- `Papers.arxiv_2502_08257.fragAnd`, `Papers.arxiv_2502_08257.fragOr`,
  `Papers.arxiv_2502_08257.fragNeg`, `Papers.arxiv_2502_08257.semAnd`,
  `Papers.arxiv_2502_08257.semOr`, `Papers.arxiv_2502_08257.semNeg`: syntactic and semantic
  classical fragment operations along `g : classicalPropLang →ᴸ L`.

## Source correspondence

- Paper: Massimiliano Carrara and Michele Pra Baldi, *The external version of a subclassical logic*
  (`arXiv:2502.08257`, `main.tex`).
- `\label{Sec: external version}`: `ThreeVal`, `fragAnd`, `fragOr`, `fragNeg`, `semAnd`, `semOr`,
  `semNeg`, `ThreeVal.deltaOne`, `ThreeVal.deltaZero`, `ThreeVal.deltaHalf`.

## Formalization Notes

None for the definitions in this file.
-/

@[expose] public section

universe u v uV uV' u' v' w w₁ w₂

namespace Papers.arxiv_2502_08257

open FirstOrder Language

/-! ### 1. Canonical Three-Element Truth-Value Chain `ThreeVal` -/

/-- The canonical three-element truth-value domain `{0, ½, 1}` of a subclassical logic. -/
inductive ThreeVal : Type
  /-- Classical false value `0`. -/
  | zero
  /-- Non-classical intermediate value `½`. -/
  | half
  /-- Classical true value `1`. -/
  | one
  deriving DecidableEq

namespace ThreeVal

/-- Order-preserving rank of a truth value in `Fin 3` (`zero ↦ 0`, `half ↦ 1`, `one ↦ 2`). -/
def toFin : ThreeVal → Fin 3
  | .zero => 0
  | .half => 1
  | .one => 2

/-- Definitional unfolding of `ThreeVal.toFin`. -/
theorem toFin_def (x : ThreeVal) :
    x.toFin = match x with | .zero => 0 | .half => 1 | .one => 2 := rfl

@[simp, grind =] theorem toFin_zero : toFin .zero = 0 := rfl
@[simp, grind =] theorem toFin_half : toFin .half = 1 := rfl
@[simp, grind =] theorem toFin_one : toFin .one = 2 := rfl

/-- `ThreeVal.toFin` is injective. -/
theorem toFin_injective : Function.Injective toFin := by
  intro x y h; cases x <;> cases y <;> cases h <;> rfl

/-- Explicit finite enumeration `{zero, half, one}` of `ThreeVal`. -/
instance instFintype : Fintype ThreeVal where
  elems := {.zero, .half, .one}
  complete x := by cases x <;> decide

@[simp, grind =] theorem fintype_card : Fintype.card ThreeVal = 3 := rfl
/-- The cardinal `Nat.card ThreeVal` equals `3`. -/
@[grind =] theorem nat_card : Nat.card ThreeVal = 3 := by
  rw [Nat.card_eq_fintype_card]; rfl

/-- Truth-degree linear order `zero < half < one` on `ThreeVal`. -/
instance instLinearOrder : LinearOrder ThreeVal where
  __ := PartialOrder.lift toFin toFin_injective
  le_total a b := le_total a.toFin b.toFin
  toDecidableLE a b := inferInstanceAs (Decidable (a.toFin ≤ b.toFin))
  toDecidableEq := inferInstance
  toDecidableLT a b := inferInstanceAs (Decidable (a.toFin < b.toFin))

/-- Bounded truth-degree order on `ThreeVal` with `⊥ = .zero` and `⊤ = .one`. -/
instance instBoundedOrder : BoundedOrder ThreeVal where
  bot := .zero
  bot_le a := by cases a <;> decide
  top := .one
  le_top a := by cases a <;> decide

/-- Default inhabitant `.zero` of `ThreeVal`. -/
instance instInhabited : Inhabited ThreeVal := ⟨.zero⟩

/-- Complete linear order on `ThreeVal` (`0 ≼ ½ ≼ 1`). -/
noncomputable instance instCompleteLinearOrder : CompleteLinearOrder ThreeVal :=
  Fintype.toCompleteLinearOrder ThreeVal

@[simp, grind =] theorem bot_eq_zero : (⊥ : ThreeVal) = .zero := rfl
@[simp, grind =] theorem top_eq_one : (⊤ : ThreeVal) = .one := rfl
@[simp, grind ←] theorem zero_le (a : ThreeVal) : .zero ≤ a := bot_le
@[simp, grind ←] theorem le_one (a : ThreeVal) : a ≤ .one := le_top
@[simp, grind =] theorem le_zero_iff {a : ThreeVal} : a ≤ .zero ↔ a = .zero := le_bot_iff
@[simp, grind =] theorem one_le_iff {a : ThreeVal} : .one ≤ a ↔ a = .one := top_le_iff
/-- `.zero < .half` in `ThreeVal`. -/
theorem zero_lt_half : (.zero : ThreeVal) < .half := by decide
@[simp] theorem zero_lt_one : (.zero : ThreeVal) < .one := by decide
/-- `.half < .one` in `ThreeVal`. -/
theorem half_lt_one : (.half : ThreeVal) < .one := by decide
/-- `.half ≤ .one` in `ThreeVal`. -/
theorem half_le_one : (.half : ThreeVal) ≤ .one := by decide
/-- `.half ≤ .zero` does not hold in `ThreeVal`. -/
theorem not_half_le_zero : ¬ ((.half : ThreeVal) ≤ .zero) := by decide
/-- `.one ≤ .zero` does not hold in `ThreeVal`. -/
theorem not_one_le_zero : ¬ ((.one : ThreeVal) ≤ .zero) := by decide
/-- `.one ≤ .half` does not hold in `ThreeVal`. -/
theorem not_one_le_half : ¬ ((.one : ThreeVal) ≤ .half) := by decide
@[simp] theorem not_lt_zero (a : ThreeVal) : ¬ (a < .zero) := not_lt_bot
@[simp] theorem not_one_lt (a : ThreeVal) : ¬ (.one < a) := not_top_lt
@[simp, grind =] theorem lt_half_iff {a : ThreeVal} : a < .half ↔ a = .zero := by
  cases a <;> decide
@[simp, grind =] theorem half_lt_iff {a : ThreeVal} : .half < a ↔ a = .one := by
  cases a <;> decide
@[grind =] theorem le_half_iff {a : ThreeVal} : a ≤ .half ↔ a = .zero ∨ a = .half := by
  cases a <;> decide
@[grind =] theorem half_le_iff {a : ThreeVal} : .half ≤ a ↔ a = .half ∨ a = .one := by
  cases a <;> decide

/-- Canonical embedding of classical Boolean truth values into `ThreeVal`
(`false ↦ .zero`, `true ↦ .one`). -/
def ofBool : Bool → ThreeVal
  | false => .zero
  | true => .one

/-- Definitional unfolding of `ThreeVal.ofBool`. -/
theorem ofBool_def (b : Bool) : ofBool b = match b with | false => .zero | true => .one := rfl

@[simp, grind =] theorem ofBool_false : ofBool false = .zero := rfl
@[simp, grind =] theorem ofBool_true : ofBool true = .one := rfl

/-- `ThreeVal.ofBool` is injective. -/
theorem ofBool_injective : Function.Injective ofBool := by
  intro a b h; cases a <;> cases b <;> cases h <;> rfl

@[simp, grind =] theorem ofBool_inj {a b : Bool} : ofBool a = ofBool b ↔ a = b :=
  ofBool_injective.eq_iff
@[simp] theorem ofBool_ne_half (b : Bool) : ofBool b ≠ .half := by cases b <;> decide
@[simp] theorem half_ne_ofBool (b : Bool) : .half ≠ ofBool b := by cases b <;> decide

/-- `ThreeVal.ofBool` is monotone (`false ≤ true` maps to `zero ≤ one`). -/
theorem ofBool_mono : Monotone ofBool := by
  intro a b hab; cases a <;> cases b <;> revert hab <;> decide

@[simp, grind =] theorem ofBool_le_ofBool_iff {a b : Bool} : ofBool a ≤ ofBool b ↔ a ≤ b := by
  cases a <;> cases b <;> decide

theorem mem_range_ofBool_iff {x : ThreeVal} :
    x ∈ Set.range ofBool ↔ x = .zero ∨ x = .one := by
  cases x <;> simp

/-- Canonical involutive negation on `ThreeVal` (`zero ↦ one`, `half ↦ half`, `one ↦ zero`). -/
def neg : ThreeVal → ThreeVal
  | .zero => .one
  | .half => .half
  | .one => .zero

/-- Definitional unfolding of `ThreeVal.neg`. -/
theorem neg_def (x : ThreeVal) :
    x.neg = match x with | .zero => .one | .half => .half | .one => .zero := rfl

@[simp, grind =] theorem neg_zero : neg .zero = .one := rfl
@[simp, grind =] theorem neg_half : neg .half = .half := rfl
@[simp, grind =] theorem neg_one : neg .one = .zero := rfl
@[simp, grind =] theorem neg_neg (x : ThreeVal) : x.neg.neg = x := by cases x <;> rfl

/-- `ThreeVal.neg` is an involution. -/
theorem neg_involutive : Function.Involutive neg := neg_neg

@[simp, grind =] theorem neg_inj {x y : ThreeVal} : x.neg = y.neg ↔ x = y :=
  neg_involutive.injective.eq_iff
@[simp] theorem neg_eq_self_iff {x : ThreeVal} : x.neg = x ↔ x = .half := by
  cases x <;> decide
@[simp, grind =] theorem neg_ofBool (b : Bool) : (ofBool b).neg = ofBool (!b) := by
  cases b <;> rfl

/-- `ThreeVal.neg` reverses the truth-degree order `0 ≤ ½ ≤ 1`. -/
theorem neg_antitone : Antitone neg := by
  intro x y hxy; cases x <;> cases y <;> revert hxy <;> decide

@[simp, grind =] theorem neg_le_neg_iff {x y : ThreeVal} : x.neg ≤ y.neg ↔ y ≤ x := by
  cases x <;> cases y <;> decide

/-- External truth operator `Δ₁` on `ThreeVal` (`one ↦ one`, `_ ↦ zero`). -/
def deltaOne : ThreeVal → ThreeVal
  | .one => .one
  | _ => .zero

/-- Definitional unfolding of `ThreeVal.deltaOne`. -/
theorem deltaOne_def (x : ThreeVal) :
    x.deltaOne = match x with | .one => .one | _ => .zero := rfl

@[simp, grind =] theorem deltaOne_zero : deltaOne .zero = .zero := rfl
@[simp, grind =] theorem deltaOne_half : deltaOne .half = .zero := rfl
@[simp, grind =] theorem deltaOne_one : deltaOne .one = .one := rfl
@[simp, grind =] theorem deltaOne_idem (x : ThreeVal) : x.deltaOne.deltaOne = x.deltaOne := by
  cases x <;> rfl

/-- `x.deltaOne ≤ x` holds for every `x : ThreeVal`. -/
theorem deltaOne_le (x : ThreeVal) : x.deltaOne ≤ x := by cases x <;> decide

/-- `ThreeVal.deltaOne` is monotone with respect to `0 ≤ ½ ≤ 1`. -/
theorem deltaOne_mono : Monotone deltaOne := by
  intro x y hxy; cases x <;> cases y <;> revert hxy <;> decide

@[simp, grind =] theorem deltaOne_ofBool (b : Bool) : (ofBool b).deltaOne = ofBool b := by
  cases b <;> rfl
@[simp, grind =] theorem deltaOne_eq_one_iff {x : ThreeVal} : x.deltaOne = .one ↔ x = .one := by
  cases x <;> decide
@[simp, grind =] theorem deltaOne_eq_zero_iff {x : ThreeVal} : x.deltaOne = .zero ↔ x ≠ .one := by
  cases x <;> decide

/-- External falsity operator `Δ₀` on `ThreeVal` (`zero ↦ one`, `_ ↦ zero`). -/
def deltaZero : ThreeVal → ThreeVal
  | .zero => .one
  | _ => .zero

/-- Definitional unfolding of `ThreeVal.deltaZero`. -/
theorem deltaZero_def (x : ThreeVal) :
    x.deltaZero = match x with | .zero => .one | _ => .zero := rfl

@[simp, grind =] theorem deltaZero_zero : deltaZero .zero = .one := rfl
@[simp, grind =] theorem deltaZero_half : deltaZero .half = .zero := rfl
@[simp, grind =] theorem deltaZero_one : deltaZero .one = .zero := rfl

/-- `Δ₀ x` agrees with `Δ₁(¬x)` on `ThreeVal`. -/
theorem deltaZero_eq_deltaOne_neg (x : ThreeVal) : x.deltaZero = x.neg.deltaOne := by
  cases x <;> rfl

@[simp, grind =] theorem deltaZero_eq_one_iff {x : ThreeVal} : x.deltaZero = .one ↔ x = .zero := by
  cases x <;> decide
@[simp, grind =] theorem deltaZero_eq_zero_iff {x : ThreeVal} :
    x.deltaZero = .zero ↔ x ≠ .zero := by cases x <;> decide

/-- `ThreeVal.deltaZero` is antitone with respect to `0 ≤ ½ ≤ 1`. -/
theorem deltaZero_antitone : Antitone deltaZero := by
  intro x y hxy; cases x <;> cases y <;> revert hxy <;> decide

/-- External non-classicality operator `Δ_{1/2}` on `ThreeVal` (`half ↦ one`, `_ ↦ zero`). -/
def deltaHalf : ThreeVal → ThreeVal
  | .half => .one
  | _ => .zero

/-- Definitional unfolding of `ThreeVal.deltaHalf`. -/
theorem deltaHalf_def (x : ThreeVal) :
    x.deltaHalf = match x with | .half => .one | _ => .zero := rfl

@[simp, grind =] theorem deltaHalf_zero : deltaHalf .zero = .zero := rfl
@[simp, grind =] theorem deltaHalf_half : deltaHalf .half = .one := rfl
@[simp, grind =] theorem deltaHalf_one : deltaHalf .one = .zero := rfl

/-- `Δ_{1/2} x` equals `¬(Δ₁ x ⊔ Δ₁(¬x))` on `ThreeVal`. -/
theorem deltaHalf_eq_neg_sup (x : ThreeVal) :
    x.deltaHalf = (x.deltaOne ⊔ x.neg.deltaOne).neg := by cases x <;> rfl

@[simp, grind =] theorem deltaHalf_eq_one_iff {x : ThreeVal} : x.deltaHalf = .one ↔ x = .half := by
  cases x <;> decide
@[simp, grind =] theorem deltaHalf_eq_zero_iff {x : ThreeVal} :
    x.deltaHalf = .zero ↔ x ≠ .half := by cases x <;> decide

/-- Joint separation of `ThreeVal` by `deltaOne` and `deltaOne ∘ neg`: if `Δ₁ x = Δ₁ y` and
`Δ₁(¬x) = Δ₁(¬y)`, then `x = y`. -/
theorem eq_of_deltaOne_eq_and_deltaOne_neg_eq {x y : ThreeVal}
    (h₁ : x.deltaOne = y.deltaOne) (h₂ : x.neg.deltaOne = y.neg.deltaOne) : x = y := by
  cases x <;> cases y <;> simp_all

end ThreeVal

/-! ### 2. Classical Fragment Connectives along `g : classicalPropLang →ᴸ L` -/

section ClassicalFragment

variable {L : Language.{u, v}} {L' : Language.{u', v'}} {Var : Type uV} {Var' : Type uV'}

/-- Syntactic conjunction `φ ∧_g ψ` in `L` induced by `g : classicalPropLang →ᴸ L`. -/
def fragAnd (g : classicalPropLang →ᴸ L) (φ ψ : L.Term Var) : L.Term Var :=
  Functions.apply₂ (g.onFunction .andSym) φ ψ
/-- Definitional equality for `fragAnd`. -/
theorem fragAnd_def (g : classicalPropLang →ᴸ L) (φ ψ : L.Term Var) :
    fragAnd g φ ψ = Functions.apply₂ (g.onFunction .andSym) φ ψ := rfl

/-- Syntactic disjunction `φ ∨_g ψ` in `L` induced by `g : classicalPropLang →ᴸ L`. -/
def fragOr (g : classicalPropLang →ᴸ L) (φ ψ : L.Term Var) : L.Term Var :=
  Functions.apply₂ (g.onFunction .orSym) φ ψ
/-- Definitional equality for `fragOr`. -/
theorem fragOr_def (g : classicalPropLang →ᴸ L) (φ ψ : L.Term Var) :
    fragOr g φ ψ = Functions.apply₂ (g.onFunction .orSym) φ ψ := rfl

/-- Syntactic negation `¬_g φ` in `L` induced by `g : classicalPropLang →ᴸ L`. -/
def fragNeg (g : classicalPropLang →ᴸ L) (φ : L.Term Var) : L.Term Var :=
  Functions.apply₁ (g.onFunction .negSym) φ
/-- Definitional equality for `fragNeg`. -/
theorem fragNeg_def (g : classicalPropLang →ᴸ L) (φ : L.Term Var) :
    fragNeg g φ = Functions.apply₁ (g.onFunction .negSym) φ := rfl

@[simp, grind =] theorem subst_fragAnd (g : classicalPropLang →ᴸ L) (φ ψ : L.Term Var)
    (s : Var → L.Term Var') : (fragAnd g φ ψ).subst s = fragAnd g (φ.subst s) (ψ.subst s) := by
  change Term.func _ _ = Term.func _ _; congr 1; funext i
  refine Fin.cases rfl (fun j ↦ ?_) i; rw [Fin.eq_zero j]; rfl

@[simp, grind =] theorem subst_fragOr (g : classicalPropLang →ᴸ L) (φ ψ : L.Term Var)
    (s : Var → L.Term Var') : (fragOr g φ ψ).subst s = fragOr g (φ.subst s) (ψ.subst s) := by
  change Term.func _ _ = Term.func _ _; congr 1; funext i
  refine Fin.cases rfl (fun j ↦ ?_) i; rw [Fin.eq_zero j]; rfl

@[simp, grind =] theorem subst_fragNeg (g : classicalPropLang →ᴸ L) (φ : L.Term Var)
    (s : Var → L.Term Var') : (fragNeg g φ).subst s = fragNeg g (φ.subst s) := by
  change Term.func _ _ = Term.func _ _; congr 1; funext i; rw [Fin.eq_zero i]; rfl

@[simp, grind =] theorem onTerm_classicalAnd (g : classicalPropLang →ᴸ L)
    (φ ψ : classicalPropLang.Term Var) :
    g.onTerm (classicalAnd φ ψ) = fragAnd g (g.onTerm φ) (g.onTerm ψ) := by
  rw [classicalAnd_def, fragAnd_def]; change Term.func _ _ = Term.func _ _
  congr 1; funext i; refine Fin.cases rfl (fun j ↦ ?_) i; rw [Fin.eq_zero j]; rfl

@[simp, grind =] theorem onTerm_classicalOr (g : classicalPropLang →ᴸ L)
    (φ ψ : classicalPropLang.Term Var) :
    g.onTerm (classicalOr φ ψ) = fragOr g (g.onTerm φ) (g.onTerm ψ) := by
  rw [classicalOr_def, fragOr_def]; change Term.func _ _ = Term.func _ _
  congr 1; funext i; refine Fin.cases rfl (fun j ↦ ?_) i; rw [Fin.eq_zero j]; rfl

@[simp, grind =] theorem onTerm_classicalNeg (g : classicalPropLang →ᴸ L)
    (φ : classicalPropLang.Term Var) : g.onTerm (classicalNeg φ) = fragNeg g (g.onTerm φ) := by
  rw [classicalNeg_def, fragNeg_def]; change Term.func _ _ = Term.func _ _
  congr 1; funext i; rw [Fin.eq_zero i]; rfl

@[simp, grind =] theorem onTerm_fragAnd (h : L →ᴸ L') (g : classicalPropLang →ᴸ L)
    (φ ψ : L.Term Var) :
    h.onTerm (fragAnd g φ ψ) = fragAnd (h.comp g) (h.onTerm φ) (h.onTerm ψ) := by
  rw [fragAnd_def, fragAnd_def]; change Term.func _ _ = Term.func _ _
  congr 1; funext i; refine Fin.cases rfl (fun j ↦ ?_) i; rw [Fin.eq_zero j]; rfl

@[simp, grind =] theorem onTerm_fragOr (h : L →ᴸ L') (g : classicalPropLang →ᴸ L)
    (φ ψ : L.Term Var) :
    h.onTerm (fragOr g φ ψ) = fragOr (h.comp g) (h.onTerm φ) (h.onTerm ψ) := by
  rw [fragOr_def, fragOr_def]; change Term.func _ _ = Term.func _ _
  congr 1; funext i; refine Fin.cases rfl (fun j ↦ ?_) i; rw [Fin.eq_zero j]; rfl

@[simp, grind =] theorem onTerm_fragNeg (h : L →ᴸ L') (g : classicalPropLang →ᴸ L)
    (φ : L.Term Var) : h.onTerm (fragNeg g φ) = fragNeg (h.comp g) (h.onTerm φ) := by
  rw [fragNeg_def, fragNeg_def]; change Term.func _ _ = Term.func _ _
  congr 1; funext i; rw [Fin.eq_zero i]; rfl

/-- Semantic conjunction `a ∧_g b` on an `L`-structure `B` along `g : classicalPropLang →ᴸ L`. -/
def semAnd (g : classicalPropLang →ᴸ L) {B : Type w} [L.Structure B] (a b : B) : B :=
  Structure.funMap (g.onFunction .andSym) ![a, b]
/-- Definitional equality for `semAnd`. -/
theorem semAnd_def (g : classicalPropLang →ᴸ L) {B : Type w} [L.Structure B] (a b : B) :
    semAnd g a b = Structure.funMap (g.onFunction .andSym) ![a, b] := rfl

/-- Semantic disjunction `a ∨_g b` on an `L`-structure `B` along `g : classicalPropLang →ᴸ L`. -/
def semOr (g : classicalPropLang →ᴸ L) {B : Type w} [L.Structure B] (a b : B) : B :=
  Structure.funMap (g.onFunction .orSym) ![a, b]
/-- Definitional equality for `semOr`. -/
theorem semOr_def (g : classicalPropLang →ᴸ L) {B : Type w} [L.Structure B] (a b : B) :
    semOr g a b = Structure.funMap (g.onFunction .orSym) ![a, b] := rfl

/-- Semantic negation `¬_g a` on an `L`-structure `B` along `g : classicalPropLang →ᴸ L`. -/
def semNeg (g : classicalPropLang →ᴸ L) {B : Type w} [L.Structure B] (a : B) : B :=
  Structure.funMap (g.onFunction .negSym) ![a]
/-- Definitional equality for `semNeg`. -/
theorem semNeg_def (g : classicalPropLang →ᴸ L) {B : Type w} [L.Structure B] (a : B) :
    semNeg g a = Structure.funMap (g.onFunction .negSym) ![a] := rfl

@[simp, grind =] theorem realize_fragAnd (g : classicalPropLang →ᴸ L) {B : Type w} [L.Structure B]
    (φ ψ : L.Term Var) (v : Var → B) :
    (fragAnd g φ ψ).realize v = semAnd g (φ.realize v) (ψ.realize v) := by
  rw [fragAnd_def, semAnd_def, Term.realize_functions_apply₂]

@[simp, grind =] theorem realize_fragOr (g : classicalPropLang →ᴸ L) {B : Type w} [L.Structure B]
    (φ ψ : L.Term Var) (v : Var → B) :
    (fragOr g φ ψ).realize v = semOr g (φ.realize v) (ψ.realize v) := by
  rw [fragOr_def, semOr_def, Term.realize_functions_apply₂]

@[simp, grind =] theorem realize_fragNeg (g : classicalPropLang →ᴸ L) {B : Type w} [L.Structure B]
    (φ : L.Term Var) (v : Var → B) : (fragNeg g φ).realize v = semNeg g (φ.realize v) := by
  rw [fragNeg_def, semNeg_def, Term.realize_functions_apply₁]

@[simp, grind =] theorem map_semAnd (g : classicalPropLang →ᴸ L) {B : Type w₁} {C : Type w₂}
    [L.Structure B] [L.Structure C] {F : Type*} [FunLike F B C] [HomClass L F B C]
    (f : F) (a b : B) : f (semAnd g a b) = semAnd g (f a) (f b) := by
  rw [semAnd_def, semAnd_def, HomClass.map_fun]; congr 1; funext i
  refine Fin.cases rfl (fun j ↦ ?_) i; rw [Fin.eq_zero j]; rfl

@[simp, grind =] theorem map_semOr (g : classicalPropLang →ᴸ L) {B : Type w₁} {C : Type w₂}
    [L.Structure B] [L.Structure C] {F : Type*} [FunLike F B C] [HomClass L F B C]
    (f : F) (a b : B) : f (semOr g a b) = semOr g (f a) (f b) := by
  rw [semOr_def, semOr_def, HomClass.map_fun]; congr 1; funext i
  refine Fin.cases rfl (fun j ↦ ?_) i; rw [Fin.eq_zero j]; rfl

@[simp, grind =] theorem map_semNeg (g : classicalPropLang →ᴸ L) {B : Type w₁} {C : Type w₂}
    [L.Structure B] [L.Structure C] {F : Type*} [FunLike F B C] [HomClass L F B C]
    (f : F) (a : B) : f (semNeg g a) = semNeg g (f a) := by
  rw [semNeg_def, semNeg_def, HomClass.map_fun]; congr 1; funext i; rw [Fin.eq_zero i]; rfl

@[simp, grind =] theorem pi_semAnd (g : classicalPropLang →ᴸ L) {ι : Type*} {A : ι → Type*}
    [∀ i, L.Structure (A i)] (x y : ∀ i, A i) (i : ι) : semAnd g x y i = semAnd g (x i) (y i) := by
  rw [semAnd_def, semAnd_def, pi_funMap_apply]; congr 1; funext k
  refine Fin.cases rfl (fun j ↦ ?_) k; rw [Fin.eq_zero j]; rfl

@[simp, grind =] theorem pi_semOr (g : classicalPropLang →ᴸ L) {ι : Type*} {A : ι → Type*}
    [∀ i, L.Structure (A i)] (x y : ∀ i, A i) (i : ι) : semOr g x y i = semOr g (x i) (y i) := by
  rw [semOr_def, semOr_def, pi_funMap_apply]; congr 1; funext k
  refine Fin.cases rfl (fun j ↦ ?_) k; rw [Fin.eq_zero j]; rfl

@[simp, grind =] theorem pi_semNeg (g : classicalPropLang →ᴸ L) {ι : Type*} {A : ι → Type*}
    [∀ i, L.Structure (A i)] (x : ∀ i, A i) (i : ι) : semNeg g x i = semNeg g (x i) := by
  rw [semNeg_def, semNeg_def, pi_funMap_apply]; congr 1; funext k; rw [Fin.eq_zero k]; rfl

@[simp, grind =] theorem coe_semAnd (g : classicalPropLang →ᴸ L) {B : Type w} [L.Structure B]
    (S : L.Substructure B) (a b : S) : ((semAnd g a b : S) : B) = semAnd g (a : B) (b : B) :=
  map_semAnd g S.subtype a b

@[simp, grind =] theorem coe_semOr (g : classicalPropLang →ᴸ L) {B : Type w} [L.Structure B]
    (S : L.Substructure B) (a b : S) : ((semOr g a b : S) : B) = semOr g (a : B) (b : B) :=
  map_semOr g S.subtype a b

@[simp, grind =] theorem coe_semNeg (g : classicalPropLang →ᴸ L) {B : Type w} [L.Structure B]
    (S : L.Substructure B) (a : S) : ((semNeg g a : S) : B) = semNeg g (a : B) :=
  map_semNeg g S.subtype a

/-- Semantic conjunction along `h.comp g` agrees with `semAnd g` on `[h.IsExpansionOn B]`. -/
theorem semAnd_comp_of_isExpansionOn (h : L →ᴸ L') (g : classicalPropLang →ᴸ L) {B : Type w}
    [L.Structure B] [Language.Structure L' B] [h.IsExpansionOn B] (a b : B) :
    semAnd (h.comp g) a b = semAnd g a b := by
  rw [semAnd_def, semAnd_def]; exact h.map_onFunction (g.onFunction .andSym) ![a, b]

/-- Semantic disjunction along `h.comp g` agrees with `semOr g` on `[h.IsExpansionOn B]`. -/
theorem semOr_comp_of_isExpansionOn (h : L →ᴸ L') (g : classicalPropLang →ᴸ L) {B : Type w}
    [L.Structure B] [Language.Structure L' B] [h.IsExpansionOn B] (a b : B) :
    semOr (h.comp g) a b = semOr g a b := by
  rw [semOr_def, semOr_def]; exact h.map_onFunction (g.onFunction .orSym) ![a, b]

/-- Semantic negation along `h.comp g` agrees with `semNeg g` on `[h.IsExpansionOn B]`. -/
theorem semNeg_comp_of_isExpansionOn (h : L →ᴸ L') (g : classicalPropLang →ᴸ L) {B : Type w}
    [L.Structure B] [Language.Structure L' B] [h.IsExpansionOn B] (a : B) :
    semNeg (h.comp g) a = semNeg g a := by
  rw [semNeg_def, semNeg_def]; exact h.map_onFunction (g.onFunction .negSym) ![a]

end ClassicalFragment

end Papers.arxiv_2502_08257
