module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kilian Lichtner, Pascal Bergsträßer, Moses
   Ganardi, Anthony W. Lin, Georg Zetzsche, "Fast Ramsey Quantifier Elimination in LIRA (with
   applications to liveness checking)", arXiv:2511.05323, https://arxiv.org/abs/2511.05323.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05323.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.PNat.Defs
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extended SMT-LIB Ramsey Syntax and Linear-Size Mixed LIRA Elimination

This module formalizes the extended SMT-LIB grammar with Ramsey quantifiers (`main.tex:277-297`),
quantifier-free mixed LIRA formulas (including integer equalities, non-strict and strict real
inequalities, and positive-modulus divisibility constraints), and the linear-size in-place Ramsey
quantifier elimination transformation `elimRamseyLIRA` corresponding to REAL
(`main.tex:141-144`, `main.tex:223-249`).

## Main definitions

* `Papers.arxiv_2511_05323.SmtSort`, `SmtSortedVec`, `RamseySmtForm`: Extended SMT-LIB
  grammar (`main.tex:280-297`) supporting both mixed sorted Ramsey quantifiers and homogeneous
  `Int`/`Real` shorthand.
* `Papers.arxiv_2511_05323.QfLiraFormula`: Quantifier-free LIRA formulas over finite integer
  and real variable index sets (`le`, `lt`, `eq`, `dvd`, `notDvd`, Boolean connectives).
* `Papers.arxiv_2511_05323.LiraFormula`, `LiraNNF`: Binary-relation quantifier-free LIRA
  formulas `φ(x, y, z)` and their negation normal form `toNNF`.
* `Papers.arxiv_2511_05323.elimRamseyLIRA`: Linear-size in-place Ramsey quantifier elimination
  for quantifier-free mixed LIRA, handling equalities and non-strict real inequalities directly.

## Main results

* `Papers.arxiv_2511_05323.ramseyShorthand_eval_iff_mixed`: Exact semantic equivalence between
  the homogeneous shorthand and mixed sorted SMT-LIB Ramsey quantifier syntax (`main.tex:280-297`).
* `Papers.arxiv_2511_05323.LiraFormula.toNNF_eval_iff`: NNF conversion preserves semantics.
* `Papers.arxiv_2511_05323.size_elimRamseyLIRA_le`: Explicit linear size bound for
  `elimRamseyLIRA` (no DNF blowup).
-/

public section

namespace Papers.arxiv_2511_05323

/-! ### Extended SMT-LIB Grammar with Ramsey Quantifiers (`main.tex:277-297`) -/

/-- The two arithmetic sorts supported by LIRA in SMT-LIB: `Int` and `Real` (`main.tex:290-297`). -/
inductive SmtSort where
  | int
  | real
  deriving DecidableEq, Repr

/-- Semantic carrier type of an SMT-LIB arithmetic sort (`ℤ` for `Int`, `ℝ` for `Real`). -/
@[expose] def SmtSort.Carrier : SmtSort → Type
  | .int => ℤ
  | .real => ℝ

/-- Heterogeneous tuple of values matching a list of SMT-LIB sorted variables. -/
@[expose] def SmtSortedVec (sorts : List SmtSort) : Type :=
  ∀ i : Fin sorts.length, sorts[i].Carrier

/-- The two syntactic productions for Ramsey quantifiers in the extended SMT-LIB grammar
(`main.tex:280-297`):
- `mixed sorts body`: `(ramsey ((s₁ x₁) ...) ((s₁ y₁) ...) body)`
- `shorthand s n body`: `(ramsey s (x₁ ... xₙ) (y₁ ... yₙ) body)` for homogeneous `Int`/`Real`. -/
inductive RamseySmtForm where
  | mixed (sorts : List SmtSort) (body : SmtSortedVec sorts → SmtSortedVec sorts → Prop)
  | shorthand (s : SmtSort) (n : ℕ) (body : (Fin n → s.Carrier) → (Fin n → s.Carrier) → Prop)

/-- Semantics of an extended SMT-LIB Ramsey quantifier form (`main.tex:297`). -/
def RamseySmtForm.eval : RamseySmtForm → Prop
  | .mixed _ body => RamseyExists body
  | .shorthand _ _ body => RamseyExists body

@[simp] theorem RamseySmtForm.eval_mixed (sorts : List SmtSort)
    (body : SmtSortedVec sorts → SmtSortedVec sorts → Prop) :
    (RamseySmtForm.mixed sorts body).eval ↔ RamseyExists body := by rfl

@[simp] theorem RamseySmtForm.eval_shorthand (s : SmtSort) (n : ℕ)
    (body : (Fin n → s.Carrier) → (Fin n → s.Carrier) → Prop) :
    (RamseySmtForm.shorthand s n body).eval ↔ RamseyExists body := by rfl

private lemma smtCarrier_cast_cast {a b : SmtSort} (h₁ : a = b) (h₂ : b = a) (x : a.Carrier) :
    h₂ ▸ (h₁ ▸ x) = x := by
  subst h₁
  rfl

/-- Equivalence between a homogeneous vector `Fin n → s.Carrier` and a sorted vector over
`List.replicate n s`. -/
@[expose] def homogeneousVecEquiv (s : SmtSort) (n : ℕ) :
    (Fin n → s.Carrier) ≃ SmtSortedVec (List.replicate n s) where
  toFun v i :=
    (List.getElem_replicate (n := n) (a := s) (i := i.1) i.2).symm ▸
      v (i.cast List.length_replicate)
  invFun v i :=
    (List.getElem_replicate (n := n) (a := s) (i := i.1) (by simp)) ▸
      v (i.cast List.length_replicate.symm)
  left_inv v := by
    funext i
    exact smtCarrier_cast_cast _ _ (v i)
  right_inv v := by
    funext i
    exact smtCarrier_cast_cast _ _ (v i)

/-- The homogeneous SMT-LIB shorthand `(ramsey s (x₁ ... xₙ) (y₁ ... yₙ) body)` (`main.tex:289-294`)
is semantically equivalent to the mixed sorted production (`main.tex:282-288`) with repeated sort
`List.replicate n s`. -/
theorem ramseyShorthand_eval_iff_mixed (s : SmtSort) (n : ℕ)
    (body : (Fin n → s.Carrier) → (Fin n → s.Carrier) → Prop) :
    (RamseySmtForm.shorthand s n body).eval ↔
      (RamseySmtForm.mixed (List.replicate n s)
        (fun x y => body ((homogeneousVecEquiv s n).symm x)
          ((homogeneousVecEquiv s n).symm y))).eval := by
  simp only [RamseySmtForm.eval, ramseyExists_iff]
  constructor
  · rintro ⟨a, ha, hcl⟩
    refine ⟨fun i => homogeneousVecEquiv s n (a i),
      (homogeneousVecEquiv s n).injective.comp ha, fun i j hij => ?_⟩
    simpa only [Equiv.symm_apply_apply] using hcl i j hij
  · rintro ⟨a, ha, hcl⟩
    refine ⟨fun i => (homogeneousVecEquiv s n).symm (a i),
      (homogeneousVecEquiv s n).symm.injective.comp ha, hcl⟩

/-! ### Quantifier-Free LIRA Formulas (Target Language of Ramsey Elimination) -/

/-- A linear arithmetic expression `∑ i, cZ i * xZ i + ∑ j, cR j * xR j` vs `rhs` over
integer variables indexed by `ιZ` and real variables indexed by `ιR`. -/
@[ext]
structure QfLinExpr (ιZ ιR : Type) where
  /-- Rational coefficients of integer variables. -/
  cZ : ιZ → ℚ
  /-- Rational coefficients of real variables. -/
  cR : ιR → ℚ
  /-- Rational right-hand side constant. -/
  rhs : ℚ

/-- A divisibility expression `(modulus : ℤ) ∣ (∑ i, cZ i * xZ i + const)` over integer variables
indexed by `ιZ` with positive modulus `modulus : ℕ+`. -/
@[ext]
structure QfModExpr (ιZ : Type) where
  /-- Positive modulus. -/
  modulus : ℕ+
  /-- Integer coefficients of integer variables. -/
  cZ : ιZ → ℤ
  /-- Constant integer offset. -/
  const : ℤ

/-- Evaluate a `QfLinExpr` to `∑ i, cZ i * xZ i + ∑ j, cR j * xR j - rhs` in `ℝ`. -/
def QfLinExpr.evalDiff {ιZ ιR : Type} [Fintype ιZ] [Fintype ιR]
    (e : QfLinExpr ιZ ιR) (vZ : ιZ → ℤ) (vR : ιR → ℝ) : ℝ :=
  (∑ i, (e.cZ i : ℝ) * (vZ i : ℝ)) + (∑ j, (e.cR j : ℝ) * vR j) - (e.rhs : ℝ)

theorem QfLinExpr.evalDiff_eq {ιZ ιR : Type} [Fintype ιZ] [Fintype ιR]
    (e : QfLinExpr ιZ ιR) (vZ : ιZ → ℤ) (vR : ιR → ℝ) :
    e.evalDiff vZ vR =
      (∑ i, (e.cZ i : ℝ) * (vZ i : ℝ)) + (∑ j, (e.cR j : ℝ) * vR j) - (e.rhs : ℝ) := by
  rfl

/-- Evaluate the integer linear expression inside a `QfModExpr`. -/
def QfModExpr.evalSum {ιZ : Type} [Fintype ιZ] (e : QfModExpr ιZ) (vZ : ιZ → ℤ) : ℤ :=
  (∑ i, e.cZ i * vZ i) + e.const

theorem QfModExpr.evalSum_eq {ιZ : Type} [Fintype ιZ] (e : QfModExpr ιZ) (vZ : ιZ → ℤ) :
    e.evalSum vZ = (∑ i, e.cZ i * vZ i) + e.const := by
  rfl

/-- Atomic formulas of quantifier-free LIRA over integer variables `ιZ` and real variables `ιR`. -/
inductive QfLiraAtom (ιZ ιR : Type) where
  | le (e : QfLinExpr ιZ ιR)
  | lt (e : QfLinExpr ιZ ιR)
  | eq (e : QfLinExpr ιZ ιR)
  | dvd (e : QfModExpr ιZ)
  | notDvd (e : QfModExpr ιZ)

/-- Semantics of a quantifier-free LIRA atom. -/
def QfLiraAtom.eval {ιZ ιR : Type} [Fintype ιZ] [Fintype ιR]
    (a : QfLiraAtom ιZ ιR) (vZ : ιZ → ℤ) (vR : ιR → ℝ) : Prop :=
  match a with
  | .le e => e.evalDiff vZ vR ≤ 0
  | .lt e => e.evalDiff vZ vR < 0
  | .eq e => e.evalDiff vZ vR = 0
  | .dvd e => (e.modulus : ℤ) ∣ e.evalSum vZ
  | .notDvd e => ¬ ((e.modulus : ℤ) ∣ e.evalSum vZ)

@[simp] theorem QfLiraAtom.eval_le {ιZ ιR : Type} [Fintype ιZ] [Fintype ιR]
    (e : QfLinExpr ιZ ιR) (vZ : ιZ → ℤ) (vR : ιR → ℝ) :
    (QfLiraAtom.le e).eval vZ vR ↔ e.evalDiff vZ vR ≤ 0 := by rfl

@[simp] theorem QfLiraAtom.eval_lt {ιZ ιR : Type} [Fintype ιZ] [Fintype ιR]
    (e : QfLinExpr ιZ ιR) (vZ : ιZ → ℤ) (vR : ιR → ℝ) :
    (QfLiraAtom.lt e).eval vZ vR ↔ e.evalDiff vZ vR < 0 := by rfl

@[simp] theorem QfLiraAtom.eval_eq {ιZ ιR : Type} [Fintype ιZ] [Fintype ιR]
    (e : QfLinExpr ιZ ιR) (vZ : ιZ → ℤ) (vR : ιR → ℝ) :
    (QfLiraAtom.eq e).eval vZ vR ↔ e.evalDiff vZ vR = 0 := by rfl

@[simp] theorem QfLiraAtom.eval_dvd {ιZ ιR : Type} [Fintype ιZ] [Fintype ιR]
    (e : QfModExpr ιZ) (vZ : ιZ → ℤ) (vR : ιR → ℝ) :
    (QfLiraAtom.dvd (ιR := ιR) e).eval vZ vR ↔ (e.modulus : ℤ) ∣ e.evalSum vZ := by rfl

@[simp] theorem QfLiraAtom.eval_notDvd {ιZ ιR : Type} [Fintype ιZ] [Fintype ιR]
    (e : QfModExpr ιZ) (vZ : ιZ → ℤ) (vR : ιR → ℝ) :
    (QfLiraAtom.notDvd (ιR := ιR) e).eval vZ vR ↔ ¬ ((e.modulus : ℤ) ∣ e.evalSum vZ) := by rfl

/-- Quantifier-free LIRA formulas over integer variables `ιZ` and real variables `ιR`. -/
inductive QfLiraFormula (ιZ ιR : Type) where
  | top
  | bot
  | atom (a : QfLiraAtom ιZ ιR)
  | not (φ : QfLiraFormula ιZ ιR)
  | and (φ ψ : QfLiraFormula ιZ ιR)
  | or (φ ψ : QfLiraFormula ιZ ιR)

/-- Semantics of a quantifier-free LIRA formula. -/
def QfLiraFormula.eval {ιZ ιR : Type} [Fintype ιZ] [Fintype ιR] :
    QfLiraFormula ιZ ιR → (ιZ → ℤ) → (ιR → ℝ) → Prop
  | .top, _, _ => True
  | .bot, _, _ => False
  | .atom a, vZ, vR => a.eval vZ vR
  | .not φ, vZ, vR => ¬ φ.eval vZ vR
  | .and φ ψ, vZ, vR => φ.eval vZ vR ∧ ψ.eval vZ vR
  | .or φ ψ, vZ, vR => φ.eval vZ vR ∨ ψ.eval vZ vR

@[simp] theorem QfLiraFormula.eval_top {ιZ ιR : Type} [Fintype ιZ] [Fintype ιR]
    (vZ : ιZ → ℤ) (vR : ιR → ℝ) :
    (QfLiraFormula.top : QfLiraFormula ιZ ιR).eval vZ vR ↔ True := by rfl

@[simp] theorem QfLiraFormula.eval_bot {ιZ ιR : Type} [Fintype ιZ] [Fintype ιR]
    (vZ : ιZ → ℤ) (vR : ιR → ℝ) :
    (QfLiraFormula.bot : QfLiraFormula ιZ ιR).eval vZ vR ↔ False := by rfl

@[simp] theorem QfLiraFormula.eval_atom {ιZ ιR : Type} [Fintype ιZ] [Fintype ιR]
    (a : QfLiraAtom ιZ ιR) (vZ : ιZ → ℤ) (vR : ιR → ℝ) :
    (QfLiraFormula.atom a).eval vZ vR ↔ a.eval vZ vR := by rfl

@[simp] theorem QfLiraFormula.eval_not {ιZ ιR : Type} [Fintype ιZ] [Fintype ιR]
    (φ : QfLiraFormula ιZ ιR) (vZ : ιZ → ℤ) (vR : ιR → ℝ) :
    (QfLiraFormula.not φ).eval vZ vR ↔ ¬ φ.eval vZ vR := by rfl

@[simp] theorem QfLiraFormula.eval_and {ιZ ιR : Type} [Fintype ιZ] [Fintype ιR]
    (φ ψ : QfLiraFormula ιZ ιR) (vZ : ιZ → ℤ) (vR : ιR → ℝ) :
    (QfLiraFormula.and φ ψ).eval vZ vR ↔ φ.eval vZ vR ∧ ψ.eval vZ vR := by rfl

@[simp] theorem QfLiraFormula.eval_or {ιZ ιR : Type} [Fintype ιZ] [Fintype ιR]
    (φ ψ : QfLiraFormula ιZ ιR) (vZ : ιZ → ℤ) (vR : ιR → ℝ) :
    (QfLiraFormula.or φ ψ).eval vZ vR ↔ φ.eval vZ vR ∨ ψ.eval vZ vR := by rfl

/-- Syntactic AST size (node count) of a `QfLiraFormula`. -/
def QfLiraFormula.size {ιZ ιR : Type} : QfLiraFormula ιZ ιR → ℕ
  | .top => 1
  | .bot => 1
  | .atom _ => 1
  | .not φ => φ.size + 1
  | .and φ ψ => φ.size + ψ.size + 1
  | .or φ ψ => φ.size + ψ.size + 1

/-- Finite conjunction of a list of `QfLiraFormula`s. -/
def QfLiraFormula.bigAnd {ιZ ιR : Type} : List (QfLiraFormula ιZ ιR) → QfLiraFormula ιZ ιR
  | [] => .top
  | φ :: rest => .and φ (bigAnd rest)

/-- Finite disjunction of a list of `QfLiraFormula`s. -/
def QfLiraFormula.bigOr {ιZ ιR : Type} : List (QfLiraFormula ιZ ιR) → QfLiraFormula ιZ ιR
  | [] => .bot
  | φ :: rest => .or φ (bigOr rest)

theorem QfLiraFormula.eval_bigAnd {ιZ ιR : Type} [Fintype ιZ] [Fintype ιR]
    (l : List (QfLiraFormula ιZ ιR)) (vZ : ιZ → ℤ) (vR : ιR → ℝ) :
    (bigAnd l).eval vZ vR ↔ ∀ φ ∈ l, φ.eval vZ vR := by
  induction l with
  | nil => simp [bigAnd]
  | cons φ rest ih => simp [bigAnd, ih]

theorem QfLiraFormula.eval_bigOr {ιZ ιR : Type} [Fintype ιZ] [Fintype ιR]
    (l : List (QfLiraFormula ιZ ιR)) (vZ : ιZ → ℤ) (vR : ιR → ℝ) :
    (bigOr l).eval vZ vR ↔ ∃ φ ∈ l, φ.eval vZ vR := by
  induction l with
  | nil => simp [bigOr]
  | cons φ rest ih => simp [bigOr, ih]

theorem QfLiraFormula.size_bigAnd_le {ιZ ιR : Type} (l : List (QfLiraFormula ιZ ιR)) (B : ℕ)
    (hB : ∀ φ ∈ l, φ.size ≤ B) :
    (bigAnd l).size ≤ l.length * (B + 1) + 1 := by
  induction l with
  | nil => simp [bigAnd, size]
  | cons φ rest ih =>
    have h1 := hB φ (by simp)
    have h2 := ih (fun ψ hψ => hB ψ (by simp [hψ]))
    simp only [bigAnd, size, List.length_cons]
    linarith

theorem QfLiraFormula.size_bigOr_le {ιZ ιR : Type} (l : List (QfLiraFormula ιZ ιR)) (B : ℕ)
    (hB : ∀ φ ∈ l, φ.size ≤ B) :
    (bigOr l).size ≤ l.length * (B + 1) + 1 := by
  induction l with
  | nil => simp [bigOr, size]
  | cons φ rest ih =>
    have h1 := hB φ (by simp)
    have h2 := ih (fun ψ hψ => hB ψ (by simp [hψ]))
    simp only [bigOr, size, List.length_cons]
    linarith

/-! ### Binary-Relation Quantifier-Free LIRA Formulas `φ(x, y, z)` -/

/-- A linear form in Ramsey variables `x = (xZ, xR)`, `y = (yZ, yR)` and parameters
`z = (zZ, zR)`:
`aZ · xZ + bZ · yZ + aR · xR + bR · yR + cZ · zZ + cR · zR - rhs`. -/
@[ext]
structure LiraLinForm (k₁ k₂ p₁ p₂ : ℕ) where
  /-- Rational coefficients of `xZ`. -/
  aZ : Fin k₁ → ℚ
  /-- Rational coefficients of `yZ`. -/
  bZ : Fin k₁ → ℚ
  /-- Rational coefficients of `xR`. -/
  aR : Fin k₂ → ℚ
  /-- Rational coefficients of `yR`. -/
  bR : Fin k₂ → ℚ
  /-- Rational coefficients of `zZ`. -/
  cZ : Fin p₁ → ℚ
  /-- Rational coefficients of `zR`. -/
  cR : Fin p₂ → ℚ
  /-- Rational constant right-hand side. -/
  rhs : ℚ

/-- Negate a `LiraLinForm` (used for NNF conversion `¬(s ≤ d) ↔ -s < -d`). -/
def LiraLinForm.neg {k₁ k₂ p₁ p₂ : ℕ} (f : LiraLinForm k₁ k₂ p₁ p₂) : LiraLinForm k₁ k₂ p₁ p₂ where
  aZ := fun i => -f.aZ i
  bZ := fun i => -f.bZ i
  aR := fun i => -f.aR i
  bR := fun i => -f.bR i
  cZ := fun i => -f.cZ i
  cR := fun i => -f.cR i
  rhs := -f.rhs

@[simp] theorem LiraLinForm.neg_aZ {k₁ k₂ p₁ p₂ : ℕ} (f : LiraLinForm k₁ k₂ p₁ p₂) (i : Fin k₁) :
    f.neg.aZ i = -f.aZ i := by rfl

@[simp] theorem LiraLinForm.neg_bZ {k₁ k₂ p₁ p₂ : ℕ} (f : LiraLinForm k₁ k₂ p₁ p₂) (i : Fin k₁) :
    f.neg.bZ i = -f.bZ i := by rfl

@[simp] theorem LiraLinForm.neg_aR {k₁ k₂ p₁ p₂ : ℕ} (f : LiraLinForm k₁ k₂ p₁ p₂) (j : Fin k₂) :
    f.neg.aR j = -f.aR j := by rfl

@[simp] theorem LiraLinForm.neg_bR {k₁ k₂ p₁ p₂ : ℕ} (f : LiraLinForm k₁ k₂ p₁ p₂) (j : Fin k₂) :
    f.neg.bR j = -f.bR j := by rfl

/-- Evaluate `aZ · xZ + bZ · yZ + aR · xR + bR · yR + cZ · zZ + cR · zR - rhs` in `ℝ`. -/
def LiraLinForm.evalDiff {k₁ k₂ p₁ p₂ : ℕ} (f : LiraLinForm k₁ k₂ p₁ p₂)
    (x : (Fin k₁ → ℤ) × (Fin k₂ → ℝ)) (y : (Fin k₁ → ℤ) × (Fin k₂ → ℝ))
    (z : (Fin p₁ → ℤ) × (Fin p₂ → ℝ)) : ℝ :=
  (∑ i, (f.aZ i : ℝ) * (x.1 i : ℝ)) + (∑ i, (f.bZ i : ℝ) * (y.1 i : ℝ)) +
  (∑ j, (f.aR j : ℝ) * x.2 j) + (∑ j, (f.bR j : ℝ) * y.2 j) +
  (∑ i, (f.cZ i : ℝ) * (z.1 i : ℝ)) + (∑ j, (f.cR j : ℝ) * z.2 j) - (f.rhs : ℝ)

theorem LiraLinForm.evalDiff_eq {k₁ k₂ p₁ p₂ : ℕ} (f : LiraLinForm k₁ k₂ p₁ p₂)
    (x y : (Fin k₁ → ℤ) × (Fin k₂ → ℝ)) (z : (Fin p₁ → ℤ) × (Fin p₂ → ℝ)) :
    f.evalDiff x y z =
      (∑ i, (f.aZ i : ℝ) * (x.1 i : ℝ)) + (∑ i, (f.bZ i : ℝ) * (y.1 i : ℝ)) +
      (∑ j, (f.aR j : ℝ) * x.2 j) + (∑ j, (f.bR j : ℝ) * y.2 j) +
      (∑ i, (f.cZ i : ℝ) * (z.1 i : ℝ)) + (∑ j, (f.cR j : ℝ) * z.2 j) - (f.rhs : ℝ) := by
  rfl

theorem LiraLinForm.evalDiff_neg {k₁ k₂ p₁ p₂ : ℕ} (f : LiraLinForm k₁ k₂ p₁ p₂)
    (x y : (Fin k₁ → ℤ) × (Fin k₂ → ℝ)) (z : (Fin p₁ → ℤ) × (Fin p₂ → ℝ)) :
    f.neg.evalDiff x y z = -f.evalDiff x y z := by
  simp only [evalDiff, neg, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib]
  ring

/-- A binary-relation integer divisibility form `(modulus : ℤ) ∣ (aZ · xZ + bZ · yZ + cZ · zZ +
const)` with positive modulus `modulus : ℕ+`. -/
@[ext]
structure LiaModForm (k₁ p₁ : ℕ) where
  /-- Positive divisibility modulus. -/
  modulus : ℕ+
  /-- Integer coefficients of `xZ`. -/
  aZ : Fin k₁ → ℤ
  /-- Integer coefficients of `yZ`. -/
  bZ : Fin k₁ → ℤ
  /-- Integer coefficients of `zZ`. -/
  cZ : Fin p₁ → ℤ
  /-- Constant integer offset. -/
  const : ℤ

/-- Evaluate the integer sum inside a `LiaModForm`. -/
def LiaModForm.evalSum {k₁ p₁ : ℕ} (f : LiaModForm k₁ p₁)
    (xZ yZ : Fin k₁ → ℤ) (zZ : Fin p₁ → ℤ) : ℤ :=
  (∑ i, f.aZ i * xZ i) + (∑ i, f.bZ i * yZ i) + (∑ i, f.cZ i * zZ i) + f.const

theorem LiaModForm.evalSum_eq {k₁ p₁ : ℕ} (f : LiaModForm k₁ p₁)
    (xZ yZ : Fin k₁ → ℤ) (zZ : Fin p₁ → ℤ) :
    f.evalSum xZ yZ zZ =
      (∑ i, f.aZ i * xZ i) + (∑ i, f.bZ i * yZ i) + (∑ i, f.cZ i * zZ i) + f.const := by
  rfl

/-- Atomic formulas of binary-relation quantifier-free LIRA. -/
inductive LiraAtom (k₁ k₂ p₁ p₂ : ℕ) where
  | le (f : LiraLinForm k₁ k₂ p₁ p₂)
  | lt (f : LiraLinForm k₁ k₂ p₁ p₂)
  | eq (f : LiraLinForm k₁ k₂ p₁ p₂)
  | dvd (f : LiaModForm k₁ p₁)
  | notDvd (f : LiaModForm k₁ p₁)

/-- Semantics of a `LiraAtom` at `(x, y, z)`. -/
def LiraAtom.eval {k₁ k₂ p₁ p₂ : ℕ} (a : LiraAtom k₁ k₂ p₁ p₂)
    (x y : (Fin k₁ → ℤ) × (Fin k₂ → ℝ)) (z : (Fin p₁ → ℤ) × (Fin p₂ → ℝ)) : Prop :=
  match a with
  | .le f => f.evalDiff x y z ≤ 0
  | .lt f => f.evalDiff x y z < 0
  | .eq f => f.evalDiff x y z = 0
  | .dvd f => (f.modulus : ℤ) ∣ f.evalSum x.1 y.1 z.1
  | .notDvd f => ¬ ((f.modulus : ℤ) ∣ f.evalSum x.1 y.1 z.1)

@[simp] theorem LiraAtom.eval_le {k₁ k₂ p₁ p₂ : ℕ} (f : LiraLinForm k₁ k₂ p₁ p₂)
    (x y : (Fin k₁ → ℤ) × (Fin k₂ → ℝ)) (z : (Fin p₁ → ℤ) × (Fin p₂ → ℝ)) :
    (LiraAtom.le f).eval x y z ↔ f.evalDiff x y z ≤ 0 := by rfl

@[simp] theorem LiraAtom.eval_lt {k₁ k₂ p₁ p₂ : ℕ} (f : LiraLinForm k₁ k₂ p₁ p₂)
    (x y : (Fin k₁ → ℤ) × (Fin k₂ → ℝ)) (z : (Fin p₁ → ℤ) × (Fin p₂ → ℝ)) :
    (LiraAtom.lt f).eval x y z ↔ f.evalDiff x y z < 0 := by rfl

@[simp] theorem LiraAtom.eval_eq {k₁ k₂ p₁ p₂ : ℕ} (f : LiraLinForm k₁ k₂ p₁ p₂)
    (x y : (Fin k₁ → ℤ) × (Fin k₂ → ℝ)) (z : (Fin p₁ → ℤ) × (Fin p₂ → ℝ)) :
    (LiraAtom.eq f).eval x y z ↔ f.evalDiff x y z = 0 := by rfl

@[simp] theorem LiraAtom.eval_dvd {k₁ k₂ p₁ p₂ : ℕ} (f : LiaModForm k₁ p₁)
    (x y : (Fin k₁ → ℤ) × (Fin k₂ → ℝ)) (z : (Fin p₁ → ℤ) × (Fin p₂ → ℝ)) :
    (LiraAtom.dvd (k₂ := k₂) (p₂ := p₂) f).eval x y z ↔
      (f.modulus : ℤ) ∣ f.evalSum x.1 y.1 z.1 := by rfl

@[simp] theorem LiraAtom.eval_notDvd {k₁ k₂ p₁ p₂ : ℕ} (f : LiaModForm k₁ p₁)
    (x y : (Fin k₁ → ℤ) × (Fin k₂ → ℝ)) (z : (Fin p₁ → ℤ) × (Fin p₂ → ℝ)) :
    (LiraAtom.notDvd (k₂ := k₂) (p₂ := p₂) f).eval x y z ↔
      ¬ ((f.modulus : ℤ) ∣ f.evalSum x.1 y.1 z.1) := by rfl

/-- Modulus contributed by a single `LiraAtom` (`1` for non-divisibility atoms). -/
def LiraAtom.modulus {k₁ k₂ p₁ p₂ : ℕ} : LiraAtom k₁ k₂ p₁ p₂ → ℕ+
  | .dvd f => f.modulus
  | .notDvd f => f.modulus
  | _ => 1

@[simp] theorem LiraAtom.modulus_dvd {k₁ k₂ p₁ p₂ : ℕ} (f : LiaModForm k₁ p₁) :
    (LiraAtom.dvd (k₂ := k₂) (p₂ := p₂) f).modulus = f.modulus := by rfl

@[simp] theorem LiraAtom.modulus_notDvd {k₁ k₂ p₁ p₂ : ℕ} (f : LiaModForm k₁ p₁) :
    (LiraAtom.notDvd (k₂ := k₂) (p₂ := p₂) f).modulus = f.modulus := by rfl

/-- Quantifier-free LIRA formulas `φ(x, y, z)` in general Boolean form. -/
inductive LiraFormula (k₁ k₂ p₁ p₂ : ℕ) where
  | top
  | bot
  | atom (a : LiraAtom k₁ k₂ p₁ p₂)
  | not (φ : LiraFormula k₁ k₂ p₁ p₂)
  | and (φ ψ : LiraFormula k₁ k₂ p₁ p₂)
  | or (φ ψ : LiraFormula k₁ k₂ p₁ p₂)

/-- Positive Boolean combinations (negation normal form) of `LiraAtom`s. -/
inductive LiraNNF (k₁ k₂ p₁ p₂ : ℕ) where
  | top
  | bot
  | atom (a : LiraAtom k₁ k₂ p₁ p₂)
  | and (φ ψ : LiraNNF k₁ k₂ p₁ p₂)
  | or (φ ψ : LiraNNF k₁ k₂ p₁ p₂)

/-- Semantics of a `LiraFormula`. -/
def LiraFormula.eval {k₁ k₂ p₁ p₂ : ℕ} :
    LiraFormula k₁ k₂ p₁ p₂ →
    (Fin k₁ → ℤ) × (Fin k₂ → ℝ) → (Fin k₁ → ℤ) × (Fin k₂ → ℝ) →
    (Fin p₁ → ℤ) × (Fin p₂ → ℝ) → Prop
  | .top, _, _, _ => True
  | .bot, _, _, _ => False
  | .atom a, x, y, z => a.eval x y z
  | .not φ, x, y, z => ¬ φ.eval x y z
  | .and φ ψ, x, y, z => φ.eval x y z ∧ ψ.eval x y z
  | .or φ ψ, x, y, z => φ.eval x y z ∨ ψ.eval x y z

@[simp] theorem LiraFormula.eval_top {k₁ k₂ p₁ p₂ : ℕ}
    (x y : (Fin k₁ → ℤ) × (Fin k₂ → ℝ)) (z : (Fin p₁ → ℤ) × (Fin p₂ → ℝ)) :
    (LiraFormula.top : LiraFormula k₁ k₂ p₁ p₂).eval x y z ↔ True := by rfl

@[simp] theorem LiraFormula.eval_bot {k₁ k₂ p₁ p₂ : ℕ}
    (x y : (Fin k₁ → ℤ) × (Fin k₂ → ℝ)) (z : (Fin p₁ → ℤ) × (Fin p₂ → ℝ)) :
    (LiraFormula.bot : LiraFormula k₁ k₂ p₁ p₂).eval x y z ↔ False := by rfl

@[simp] theorem LiraFormula.eval_atom {k₁ k₂ p₁ p₂ : ℕ} (a : LiraAtom k₁ k₂ p₁ p₂)
    (x y : (Fin k₁ → ℤ) × (Fin k₂ → ℝ)) (z : (Fin p₁ → ℤ) × (Fin p₂ → ℝ)) :
    (LiraFormula.atom a).eval x y z ↔ a.eval x y z := by rfl

@[simp] theorem LiraFormula.eval_not {k₁ k₂ p₁ p₂ : ℕ} (φ : LiraFormula k₁ k₂ p₁ p₂)
    (x y : (Fin k₁ → ℤ) × (Fin k₂ → ℝ)) (z : (Fin p₁ → ℤ) × (Fin p₂ → ℝ)) :
    (LiraFormula.not φ).eval x y z ↔ ¬ φ.eval x y z := by rfl

@[simp] theorem LiraFormula.eval_and {k₁ k₂ p₁ p₂ : ℕ} (φ ψ : LiraFormula k₁ k₂ p₁ p₂)
    (x y : (Fin k₁ → ℤ) × (Fin k₂ → ℝ)) (z : (Fin p₁ → ℤ) × (Fin p₂ → ℝ)) :
    (LiraFormula.and φ ψ).eval x y z ↔ φ.eval x y z ∧ ψ.eval x y z := by rfl

@[simp] theorem LiraFormula.eval_or {k₁ k₂ p₁ p₂ : ℕ} (φ ψ : LiraFormula k₁ k₂ p₁ p₂)
    (x y : (Fin k₁ → ℤ) × (Fin k₂ → ℝ)) (z : (Fin p₁ → ℤ) × (Fin p₂ → ℝ)) :
    (LiraFormula.or φ ψ).eval x y z ↔ φ.eval x y z ∨ ψ.eval x y z := by rfl

/-- Semantics of a `LiraNNF` formula. -/
def LiraNNF.eval {k₁ k₂ p₁ p₂ : ℕ} :
    LiraNNF k₁ k₂ p₁ p₂ →
    (Fin k₁ → ℤ) × (Fin k₂ → ℝ) → (Fin k₁ → ℤ) × (Fin k₂ → ℝ) →
    (Fin p₁ → ℤ) × (Fin p₂ → ℝ) → Prop
  | .top, _, _, _ => True
  | .bot, _, _, _ => False
  | .atom a, x, y, z => a.eval x y z
  | .and φ ψ, x, y, z => φ.eval x y z ∧ ψ.eval x y z
  | .or φ ψ, x, y, z => φ.eval x y z ∨ ψ.eval x y z

/-- Syntactic size of a `LiraFormula`. -/
def LiraFormula.size {k₁ k₂ p₁ p₂ : ℕ} : LiraFormula k₁ k₂ p₁ p₂ → ℕ
  | .top => 1
  | .bot => 1
  | .atom _ => 1
  | .not φ => φ.size + 1
  | .and φ ψ => φ.size + ψ.size + 1
  | .or φ ψ => φ.size + ψ.size + 1

/-- Syntactic size of a `LiraNNF`. -/
def LiraNNF.size {k₁ k₂ p₁ p₂ : ℕ} : LiraNNF k₁ k₂ p₁ p₂ → ℕ
  | .top => 1
  | .bot => 1
  | .atom _ => 1
  | .and φ ψ => φ.size + ψ.size + 1
  | .or φ ψ => φ.size + ψ.size + 1

/-- Convert a negated `LiraAtom` to an equivalent `LiraNNF`. -/
def LiraAtom.negNNF {k₁ k₂ p₁ p₂ : ℕ} : LiraAtom k₁ k₂ p₁ p₂ → LiraNNF k₁ k₂ p₁ p₂
  | .le f => .atom (.lt f.neg)
  | .lt f => .atom (.le f.neg)
  | .eq f => .or (.atom (.lt f)) (.atom (.lt f.neg))
  | .dvd f => .atom (.notDvd f)
  | .notDvd f => .atom (.dvd f)

theorem LiraAtom.negNNF_eval_iff {k₁ k₂ p₁ p₂ : ℕ} (a : LiraAtom k₁ k₂ p₁ p₂)
    (x y : (Fin k₁ → ℤ) × (Fin k₂ → ℝ)) (z : (Fin p₁ → ℤ) × (Fin p₂ → ℝ)) :
    a.negNNF.eval x y z ↔ ¬ a.eval x y z := by
  cases a with
  | le f =>
    simp only [negNNF, LiraNNF.eval, eval_le, eval_lt, LiraLinForm.evalDiff_neg]
    constructor <;> intro h <;> linarith
  | lt f =>
    simp only [negNNF, LiraNNF.eval, eval_le, eval_lt, LiraLinForm.evalDiff_neg]
    constructor <;> intro h <;> linarith
  | eq f =>
    simp only [negNNF, LiraNNF.eval, eval_eq, eval_lt, LiraLinForm.evalDiff_neg]
    constructor
    · rintro (h | h) heq <;> linarith
    · intro hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
  | dvd f => simp [negNNF, LiraNNF.eval]
  | notDvd f => simp [negNNF, LiraNNF.eval]

/-- Push a polarity flag (`pos = true` for positive, `pos = false` for negated) into a
`LiraFormula`, producing an equivalent `LiraNNF` in linear time and size. -/
def LiraFormula.toNNFAux {k₁ k₂ p₁ p₂ : ℕ} :
    Bool → LiraFormula k₁ k₂ p₁ p₂ → LiraNNF k₁ k₂ p₁ p₂
  | true, .top => .top
  | false, .top => .bot
  | true, .bot => .bot
  | false, .bot => .top
  | true, .atom a => .atom a
  | false, .atom a => a.negNNF
  | pos, .not φ => toNNFAux (!pos) φ
  | true, .and φ ψ => .and (toNNFAux true φ) (toNNFAux true ψ)
  | false, .and φ ψ => .or (toNNFAux false φ) (toNNFAux false ψ)
  | true, .or φ ψ => .or (toNNFAux true φ) (toNNFAux true ψ)
  | false, .or φ ψ => .and (toNNFAux false φ) (toNNFAux false ψ)

/-- Conversion of a quantifier-free LIRA formula to negation normal form. -/
def LiraFormula.toNNF {k₁ k₂ p₁ p₂ : ℕ} (φ : LiraFormula k₁ k₂ p₁ p₂) : LiraNNF k₁ k₂ p₁ p₂ :=
  φ.toNNFAux true

theorem LiraFormula.toNNFAux_eval_iff {k₁ k₂ p₁ p₂ : ℕ} (pos : Bool)
    (φ : LiraFormula k₁ k₂ p₁ p₂)
    (x y : (Fin k₁ → ℤ) × (Fin k₂ → ℝ)) (z : (Fin p₁ → ℤ) × (Fin p₂ → ℝ)) :
    (φ.toNNFAux pos).eval x y z ↔ if pos then φ.eval x y z else ¬ φ.eval x y z := by
  induction φ generalizing pos with
  | top => cases pos <;> simp [toNNFAux, eval, LiraNNF.eval]
  | bot => cases pos <;> simp [toNNFAux, eval, LiraNNF.eval]
  | atom a =>
    cases pos
    · simp only [toNNFAux, Bool.false_eq_true, ↓reduceIte, eval]
      exact a.negNNF_eval_iff x y z
    · simp [toNNFAux, eval, LiraNNF.eval]
  | not φ ih =>
    cases pos <;> simp [toNNFAux, eval, ih]
  | and φ ψ ih₁ ih₂ =>
    cases pos
    · simp only [toNNFAux, LiraNNF.eval, ih₁ false, ih₂ false, Bool.false_eq_true, ↓reduceIte,
        eval, not_and_or]
    · simp [toNNFAux, LiraNNF.eval, ih₁ true, ih₂ true, eval]
  | or φ ψ ih₁ ih₂ =>
    cases pos
    · simp only [toNNFAux, LiraNNF.eval, ih₁ false, ih₂ false, Bool.false_eq_true, ↓reduceIte,
        eval, not_or]
    · simp [toNNFAux, LiraNNF.eval, ih₁ true, ih₂ true, eval]

/-- NNF conversion preserves the exact semantics of every `LiraFormula`. -/
theorem LiraFormula.toNNF_eval_iff {k₁ k₂ p₁ p₂ : ℕ} (φ : LiraFormula k₁ k₂ p₁ p₂)
    (x y : (Fin k₁ → ℤ) × (Fin k₂ → ℝ)) (z : (Fin p₁ → ℤ) × (Fin p₂ → ℝ)) :
    φ.toNNF.eval x y z ↔ φ.eval x y z := by
  simpa [toNNF] using φ.toNNFAux_eval_iff true x y z

theorem LiraFormula.size_toNNFAux_le {k₁ k₂ p₁ p₂ : ℕ} (pos : Bool)
    (φ : LiraFormula k₁ k₂ p₁ p₂) :
    (φ.toNNFAux pos).size ≤ 3 * φ.size := by
  induction φ generalizing pos with
  | top => cases pos <;> simp [toNNFAux, LiraNNF.size, size]
  | bot => cases pos <;> simp [toNNFAux, LiraNNF.size, size]
  | atom a =>
    cases pos
    · cases a <;> simp [toNNFAux, LiraAtom.negNNF, LiraNNF.size, size]
    · simp [toNNFAux, LiraNNF.size, size]
  | not φ ih =>
    have h := ih (!pos)
    simp only [toNNFAux, size]
    omega
  | and φ ψ ih₁ ih₂ =>
    cases pos
    · have h1 := ih₁ false
      have h2 := ih₂ false
      simp only [toNNFAux, LiraNNF.size, size]
      omega
    · have h1 := ih₁ true
      have h2 := ih₂ true
      simp only [toNNFAux, LiraNNF.size, size]
      omega
  | or φ ψ ih₁ ih₂ =>
    cases pos
    · have h1 := ih₁ false
      have h2 := ih₂ false
      simp only [toNNFAux, LiraNNF.size, size]
      omega
    · have h1 := ih₁ true
      have h2 := ih₂ true
      simp only [toNNFAux, LiraNNF.size, size]
      omega

theorem LiraFormula.size_toNNF_le {k₁ k₂ p₁ p₂ : ℕ} (φ : LiraFormula k₁ k₂ p₁ p₂) :
    φ.toNNF.size ≤ 3 * φ.size :=
  φ.size_toNNFAux_le true

/-- Extract the list of all atoms occurring in a `LiraNNF`. -/
def LiraNNF.atoms {k₁ k₂ p₁ p₂ : ℕ} : LiraNNF k₁ k₂ p₁ p₂ → List (LiraAtom k₁ k₂ p₁ p₂)
  | .top => []
  | .bot => []
  | .atom a => [a]
  | .and φ ψ => φ.atoms ++ ψ.atoms
  | .or φ ψ => φ.atoms ++ ψ.atoms

/-- Positive `lcm` of all divisibility moduli occurring in a `LiraNNF` (`1` if none occur). -/
def LiraNNF.lcmModulus {k₁ k₂ p₁ p₂ : ℕ} : LiraNNF k₁ k₂ p₁ p₂ → ℕ+
  | .top => 1
  | .bot => 1
  | .atom a => a.modulus
  | .and φ ψ => ⟨Nat.lcm φ.lcmModulus.1 ψ.lcmModulus.1,
      Nat.lcm_pos φ.lcmModulus.2 ψ.lcmModulus.2⟩
  | .or φ ψ => ⟨Nat.lcm φ.lcmModulus.1 ψ.lcmModulus.1,
      Nat.lcm_pos φ.lcmModulus.2 ψ.lcmModulus.2⟩

theorem LiraNNF.modulus_dvd_lcmModulus {k₁ k₂ p₁ p₂ : ℕ} {φ : LiraNNF k₁ k₂ p₁ p₂}
    {a : LiraAtom k₁ k₂ p₁ p₂} (ha : a ∈ φ.atoms) :
    a.modulus.1 ∣ φ.lcmModulus.1 := by
  induction φ with
  | top => simp [atoms] at ha
  | bot => simp [atoms] at ha
  | atom b =>
    simp only [atoms, List.mem_singleton] at ha
    subst ha
    exact dvd_rfl
  | and φ ψ ih₁ ih₂ =>
    simp only [atoms, List.mem_append] at ha
    rcases ha with h | h
    · exact dvd_trans (ih₁ h) (Nat.dvd_lcm_left _ _)
    · exact dvd_trans (ih₂ h) (Nat.dvd_lcm_right _ _)
  | or φ ψ ih₁ ih₂ =>
    simp only [atoms, List.mem_append] at ha
    rcases ha with h | h
    · exact dvd_trans (ih₁ h) (Nat.dvd_lcm_left _ _)
    · exact dvd_trans (ih₂ h) (Nat.dvd_lcm_right _ _)

theorem LiraNNF.dvd_lcmModulus_of_dvd {k₁ k₂ p₁ p₂ : ℕ} {φ : LiraNNF k₁ k₂ p₁ p₂}
    {f : LiaModForm k₁ p₁} (ha : LiraAtom.dvd (k₂ := k₂) (p₂ := p₂) f ∈ φ.atoms) :
    (f.modulus : ℤ) ∣ (φ.lcmModulus : ℤ) :=
  Int.natCast_dvd_natCast.mpr (φ.modulus_dvd_lcmModulus ha)

theorem LiraNNF.dvd_lcmModulus_of_notDvd {k₁ k₂ p₁ p₂ : ℕ} {φ : LiraNNF k₁ k₂ p₁ p₂}
    {f : LiaModForm k₁ p₁} (ha : LiraAtom.notDvd (k₂ := k₂) (p₂ := p₂) f ∈ φ.atoms) :
    (f.modulus : ℤ) ∣ (φ.lcmModulus : ℤ) :=
  Int.natCast_dvd_natCast.mpr (φ.modulus_dvd_lcmModulus ha)

/-- Evaluate a `LiraNNF` relative to an arbitrary truth assignment on its atoms. -/
def LiraNNF.evalRel {k₁ k₂ p₁ p₂ : ℕ} (P : LiraAtom k₁ k₂ p₁ p₂ → Prop) :
    LiraNNF k₁ k₂ p₁ p₂ → Prop
  | .top => True
  | .bot => False
  | .atom a => P a
  | .and φ ψ => φ.evalRel P ∧ ψ.evalRel P
  | .or φ ψ => φ.evalRel P ∨ ψ.evalRel P

theorem LiraNNF.eval_eq_evalRel {k₁ k₂ p₁ p₂ : ℕ} (φ : LiraNNF k₁ k₂ p₁ p₂)
    (x y : (Fin k₁ → ℤ) × (Fin k₂ → ℝ)) (z : (Fin p₁ → ℤ) × (Fin p₂ → ℝ)) :
    φ.eval x y z ↔ φ.evalRel (fun a => a.eval x y z) := by
  induction φ with
  | top => simp [eval, evalRel]
  | bot => simp [eval, evalRel]
  | atom a => simp [eval, evalRel]
  | and φ ψ ih₁ ih₂ => simp [eval, evalRel, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [eval, evalRel, ih₁, ih₂]

theorem LiraNNF.evalRel_mono {k₁ k₂ p₁ p₂ : ℕ} {P Q : LiraAtom k₁ k₂ p₁ p₂ → Prop}
    (φ : LiraNNF k₁ k₂ p₁ p₂) (himp : ∀ a ∈ φ.atoms, P a → Q a) :
    φ.evalRel P → φ.evalRel Q := by
  induction φ with
  | top => intro _; trivial
  | bot => intro h; exact h
  | atom a => exact himp a (by simp [atoms])
  | and φ ψ ih₁ ih₂ =>
    rintro ⟨h1, h2⟩
    exact ⟨ih₁ (fun a ha => himp a (by simp [atoms, ha])) h1,
      ih₂ (fun a ha => himp a (by simp [atoms, ha])) h2⟩
  | or φ ψ ih₁ ih₂ =>
    rintro (h1 | h2)
    · exact Or.inl (ih₁ (fun a ha => himp a (by simp [atoms, ha])) h1)
    · exact Or.inr (ih₂ (fun a ha => himp a (by simp [atoms, ha])) h2)

/-! ### Linear-Size In-Place Ramsey Quantifier Elimination for Mixed LIRA -/

/-- Integer variable index set for the eliminated LIRA formula: `(uZ, wInfZ)` plus `zZ`. -/
abbrev LiraElimZVars (k₁ p₁ : ℕ) : Type := (Fin k₁ ⊕ Fin k₁) ⊕ Fin p₁

/-- Real variable index set for the eliminated LIRA formula: `(uR, wInfR, w0)` plus `zR`. -/
abbrev LiraElimRVars (k₂ p₂ : ℕ) : Type := ((Fin k₂ ⊕ Fin k₂) ⊕ Fin k₂) ⊕ Fin p₂

/-- Component 1 (`t₁ = bZ · wInfZ + bR · wInfR`) of the 5-tuple elimination of `f`. -/
def LiraLinForm.t1Expr {k₁ k₂ p₁ p₂ : ℕ} (f : LiraLinForm k₁ k₂ p₁ p₂) :
    QfLinExpr (LiraElimZVars k₁ p₁) (LiraElimRVars k₂ p₂) where
  cZ := Sum.elim (Sum.elim (fun _ => 0) f.bZ) (fun _ => 0)
  cR := Sum.elim (Sum.elim (Sum.elim (fun _ => 0) f.bR) (fun _ => 0)) (fun _ => 0)
  rhs := 0

/-- Component 2 (`t₂ = aZ · wInfZ + aR · wInfR`) of the 5-tuple elimination of `f`. -/
def LiraLinForm.t2Expr {k₁ k₂ p₁ p₂ : ℕ} (f : LiraLinForm k₁ k₂ p₁ p₂) :
    QfLinExpr (LiraElimZVars k₁ p₁) (LiraElimRVars k₂ p₂) where
  cZ := Sum.elim (Sum.elim (fun _ => 0) f.aZ) (fun _ => 0)
  cR := Sum.elim (Sum.elim (Sum.elim (fun _ => 0) f.aR) (fun _ => 0)) (fun _ => 0)
  rhs := 0

/-- Component 3 (`t₃ = (aZ + bZ) · uZ + (aR + bR) · uR + cZ · zZ + cR · zR - rhs`) of the
5-tuple elimination of `f`. -/
def LiraLinForm.t3Expr {k₁ k₂ p₁ p₂ : ℕ} (f : LiraLinForm k₁ k₂ p₁ p₂) :
    QfLinExpr (LiraElimZVars k₁ p₁) (LiraElimRVars k₂ p₂) where
  cZ := Sum.elim (Sum.elim (fun i => f.aZ i + f.bZ i) (fun _ => 0)) f.cZ
  cR := Sum.elim (Sum.elim (Sum.elim (fun j => f.aR j + f.bR j) (fun _ => 0)) (fun _ => 0)) f.cR
  rhs := f.rhs

/-- Component 4 (`t₄ = aR · w0`) of the 5-tuple elimination of `f`. -/
def LiraLinForm.t4Expr {k₁ k₂ p₁ p₂ : ℕ} (f : LiraLinForm k₁ k₂ p₁ p₂) :
    QfLinExpr (LiraElimZVars k₁ p₁) (LiraElimRVars k₂ p₂) where
  cZ := fun _ => 0
  cR := Sum.elim (Sum.elim (Sum.elim (fun _ => 0) (fun _ => 0)) f.aR) (fun _ => 0)
  rhs := 0

/-- Component 5 (`t₅ = bR · w0`) of the 5-tuple elimination of `f`. -/
def LiraLinForm.t5Expr {k₁ k₂ p₁ p₂ : ℕ} (f : LiraLinForm k₁ k₂ p₁ p₂) :
    QfLinExpr (LiraElimZVars k₁ p₁) (LiraElimRVars k₂ p₂) where
  cZ := fun _ => 0
  cR := Sum.elim (Sum.elim (Sum.elim (fun _ => 0) (fun _ => 0)) f.bR) (fun _ => 0)
  rhs := 0

theorem LiraLinForm.evalDiff_t1Expr {k₁ k₂ p₁ p₂ : ℕ} (f : LiraLinForm k₁ k₂ p₁ p₂)
    (uZ wInfZ : Fin k₁ → ℤ) (uR wInfR w0 : Fin k₂ → ℝ) (z : (Fin p₁ → ℤ) × (Fin p₂ → ℝ)) :
    f.t1Expr.evalDiff (Sum.elim (Sum.elim uZ wInfZ) z.1)
      (Sum.elim (Sum.elim (Sum.elim uR wInfR) w0) z.2) =
      (∑ i, (f.bZ i : ℝ) * (wInfZ i : ℝ)) + (∑ j, (f.bR j : ℝ) * wInfR j) := by
  simp [t1Expr, QfLinExpr.evalDiff, Fintype.sum_sum_type]

theorem LiraLinForm.evalDiff_t2Expr {k₁ k₂ p₁ p₂ : ℕ} (f : LiraLinForm k₁ k₂ p₁ p₂)
    (uZ wInfZ : Fin k₁ → ℤ) (uR wInfR w0 : Fin k₂ → ℝ) (z : (Fin p₁ → ℤ) × (Fin p₂ → ℝ)) :
    f.t2Expr.evalDiff (Sum.elim (Sum.elim uZ wInfZ) z.1)
      (Sum.elim (Sum.elim (Sum.elim uR wInfR) w0) z.2) =
      (∑ i, (f.aZ i : ℝ) * (wInfZ i : ℝ)) + (∑ j, (f.aR j : ℝ) * wInfR j) := by
  simp [t2Expr, QfLinExpr.evalDiff, Fintype.sum_sum_type]

theorem LiraLinForm.evalDiff_t3Expr {k₁ k₂ p₁ p₂ : ℕ} (f : LiraLinForm k₁ k₂ p₁ p₂)
    (uZ wInfZ : Fin k₁ → ℤ) (uR wInfR w0 : Fin k₂ → ℝ) (z : (Fin p₁ → ℤ) × (Fin p₂ → ℝ)) :
    f.t3Expr.evalDiff (Sum.elim (Sum.elim uZ wInfZ) z.1)
      (Sum.elim (Sum.elim (Sum.elim uR wInfR) w0) z.2) =
      f.evalDiff (uZ, uR) (uZ, uR) z := by
  simp only [t3Expr, QfLinExpr.evalDiff, evalDiff, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, Rat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero, Rat.cast_add,
    add_mul, Finset.sum_add_distrib]
  ring

theorem LiraLinForm.evalDiff_t4Expr {k₁ k₂ p₁ p₂ : ℕ} (f : LiraLinForm k₁ k₂ p₁ p₂)
    (uZ wInfZ : Fin k₁ → ℤ) (uR wInfR w0 : Fin k₂ → ℝ) (z : (Fin p₁ → ℤ) × (Fin p₂ → ℝ)) :
    f.t4Expr.evalDiff (Sum.elim (Sum.elim uZ wInfZ) z.1)
      (Sum.elim (Sum.elim (Sum.elim uR wInfR) w0) z.2) =
      ∑ j, (f.aR j : ℝ) * w0 j := by
  simp [t4Expr, QfLinExpr.evalDiff, Fintype.sum_sum_type]

theorem LiraLinForm.evalDiff_t5Expr {k₁ k₂ p₁ p₂ : ℕ} (f : LiraLinForm k₁ k₂ p₁ p₂)
    (uZ wInfZ : Fin k₁ → ℤ) (uR wInfR w0 : Fin k₂ → ℝ) (z : (Fin p₁ → ℤ) × (Fin p₂ → ℝ)) :
    f.t5Expr.evalDiff (Sum.elim (Sum.elim uZ wInfZ) z.1)
      (Sum.elim (Sum.elim (Sum.elim uR wInfR) w0) z.2) =
      ∑ j, (f.bR j : ℝ) * w0 j := by
  simp [t5Expr, QfLinExpr.evalDiff, Fintype.sum_sum_type]

/-- Syntactic strict 5-tuple lexicographic `< 0` test for five linear expressions. -/
def lex5LtFormula {ιZ ιR : Type} (e1 e2 e3 e4 e5 : QfLinExpr ιZ ιR) :
    QfLiraFormula ιZ ιR :=
  .or (.atom (.lt e1))
    (.and (.atom (.eq e1))
      (.or (.atom (.lt e2))
        (.and (.atom (.eq e2))
          (.or (.atom (.lt e3))
            (.and (.atom (.eq e3))
              (.or (.atom (.lt e4))
                (.and (.atom (.eq e4)) (.atom (.lt e5)))))))))

/-- Syntactic non-strict 5-tuple lexicographic `≤ 0` test (handling non-strict inequalities
directly, `main.tex:247`). -/
def lex5LeFormula {ιZ ιR : Type} (e1 e2 e3 e4 e5 : QfLinExpr ιZ ιR) :
    QfLiraFormula ιZ ιR :=
  .or (.atom (.lt e1))
    (.and (.atom (.eq e1))
      (.or (.atom (.lt e2))
        (.and (.atom (.eq e2))
          (.or (.atom (.lt e3))
            (.and (.atom (.eq e3))
              (.or (.atom (.lt e4))
                (.and (.atom (.eq e4)) (.atom (.le e5)))))))))

/-- Syntactic 5-tuple `= 0` test (handling equalities directly without splitting into `≤ ∧ ≥`,
`main.tex:247`). -/
def lex5EqFormula {ιZ ιR : Type} (e1 e2 e3 e4 e5 : QfLinExpr ιZ ιR) :
    QfLiraFormula ιZ ιR :=
  .and (.atom (.eq e1))
    (.and (.atom (.eq e2))
      (.and (.atom (.eq e3))
        (.and (.atom (.eq e4)) (.atom (.eq e5)))))

theorem eval_lex5LtFormula {ιZ ιR : Type} [Fintype ιZ] [Fintype ιR]
    (e1 e2 e3 e4 e5 : QfLinExpr ιZ ιR) (vZ : ιZ → ℤ) (vR : ιR → ℝ) :
    (lex5LtFormula e1 e2 e3 e4 e5).eval vZ vR ↔
      e1.evalDiff vZ vR < 0 ∨
      (e1.evalDiff vZ vR = 0 ∧ (e2.evalDiff vZ vR < 0 ∨
      (e2.evalDiff vZ vR = 0 ∧ (e3.evalDiff vZ vR < 0 ∨
      (e3.evalDiff vZ vR = 0 ∧ (e4.evalDiff vZ vR < 0 ∨
      (e4.evalDiff vZ vR = 0 ∧ e5.evalDiff vZ vR < 0))))))) := by
  simp [lex5LtFormula]

theorem eval_lex5LeFormula {ιZ ιR : Type} [Fintype ιZ] [Fintype ιR]
    (e1 e2 e3 e4 e5 : QfLinExpr ιZ ιR) (vZ : ιZ → ℤ) (vR : ιR → ℝ) :
    (lex5LeFormula e1 e2 e3 e4 e5).eval vZ vR ↔
      e1.evalDiff vZ vR < 0 ∨
      (e1.evalDiff vZ vR = 0 ∧ (e2.evalDiff vZ vR < 0 ∨
      (e2.evalDiff vZ vR = 0 ∧ (e3.evalDiff vZ vR < 0 ∨
      (e3.evalDiff vZ vR = 0 ∧ (e4.evalDiff vZ vR < 0 ∨
      (e4.evalDiff vZ vR = 0 ∧ e5.evalDiff vZ vR ≤ 0))))))) := by
  simp [lex5LeFormula]

theorem eval_lex5EqFormula {ιZ ιR : Type} [Fintype ιZ] [Fintype ιR]
    (e1 e2 e3 e4 e5 : QfLinExpr ιZ ιR) (vZ : ιZ → ℤ) (vR : ιR → ℝ) :
    (lex5EqFormula e1 e2 e3 e4 e5).eval vZ vR ↔
      e1.evalDiff vZ vR = 0 ∧ e2.evalDiff vZ vR = 0 ∧ e3.evalDiff vZ vR = 0 ∧
      e4.evalDiff vZ vR = 0 ∧ e5.evalDiff vZ vR = 0 := by
  simp [lex5EqFormula]

/-- Divisibility expression `(aZ + bZ) · uZ + cZ · zZ + const` in the eliminated variables. -/
def LiaModForm.elimExpr {k₁ p₁ : ℕ} (f : LiaModForm k₁ p₁) :
    QfModExpr (LiraElimZVars k₁ p₁) where
  modulus := f.modulus
  cZ := Sum.elim (Sum.elim (fun i => f.aZ i + f.bZ i) (fun _ => 0)) f.cZ
  const := f.const

@[simp] theorem LiaModForm.elimExpr_modulus {k₁ p₁ : ℕ} (f : LiaModForm k₁ p₁) :
    f.elimExpr.modulus = f.modulus := by rfl

theorem LiaModForm.evalSum_elimExpr {k₁ p₁ : ℕ} (f : LiaModForm k₁ p₁)
    (uZ wInfZ : Fin k₁ → ℤ) (zZ : Fin p₁ → ℤ) :
    f.elimExpr.evalSum (Sum.elim (Sum.elim uZ wInfZ) zZ) = f.evalSum uZ uZ zZ := by
  simp only [elimExpr, QfModExpr.evalSum, evalSum, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero, add_mul, Finset.sum_add_distrib]

/-- In-place linear-size replacement of a single `LiraAtom` for Ramsey quantifier elimination. -/
def LiraAtom.elim {k₁ k₂ p₁ p₂ : ℕ} :
    LiraAtom k₁ k₂ p₁ p₂ → QfLiraFormula (LiraElimZVars k₁ p₁) (LiraElimRVars k₂ p₂)
  | .lt f => lex5LtFormula f.t1Expr f.t2Expr f.t3Expr f.t4Expr f.t5Expr
  | .le f => lex5LeFormula f.t1Expr f.t2Expr f.t3Expr f.t4Expr f.t5Expr
  | .eq f => lex5EqFormula f.t1Expr f.t2Expr f.t3Expr f.t4Expr f.t5Expr
  | .dvd f => .atom (.dvd f.elimExpr)
  | .notDvd f => .atom (.notDvd f.elimExpr)

@[simp] theorem LiraAtom.elim_lt {k₁ k₂ p₁ p₂ : ℕ} (f : LiraLinForm k₁ k₂ p₁ p₂) :
    (LiraAtom.lt f).elim = lex5LtFormula f.t1Expr f.t2Expr f.t3Expr f.t4Expr f.t5Expr := by rfl

@[simp] theorem LiraAtom.elim_le {k₁ k₂ p₁ p₂ : ℕ} (f : LiraLinForm k₁ k₂ p₁ p₂) :
    (LiraAtom.le f).elim = lex5LeFormula f.t1Expr f.t2Expr f.t3Expr f.t4Expr f.t5Expr := by rfl

@[simp] theorem LiraAtom.elim_eq {k₁ k₂ p₁ p₂ : ℕ} (f : LiraLinForm k₁ k₂ p₁ p₂) :
    (LiraAtom.eq f).elim = lex5EqFormula f.t1Expr f.t2Expr f.t3Expr f.t4Expr f.t5Expr := by rfl

@[simp] theorem LiraAtom.elim_dvd {k₁ k₂ p₁ p₂ : ℕ} (f : LiaModForm k₁ p₁) :
    (LiraAtom.dvd (k₂ := k₂) (p₂ := p₂) f).elim = .atom (.dvd f.elimExpr) := by rfl

@[simp] theorem LiraAtom.elim_notDvd {k₁ k₂ p₁ p₂ : ℕ} (f : LiaModForm k₁ p₁) :
    (LiraAtom.notDvd (k₂ := k₂) (p₂ := p₂) f).elim = .atom (.notDvd f.elimExpr) := by rfl

/-- In-place replacement of all atoms in a `LiraNNF`. -/
def LiraNNF.elimBody {k₁ k₂ p₁ p₂ : ℕ} :
    LiraNNF k₁ k₂ p₁ p₂ → QfLiraFormula (LiraElimZVars k₁ p₁) (LiraElimRVars k₂ p₂)
  | .top => .top
  | .bot => .bot
  | .atom a => a.elim
  | .and φ ψ => .and φ.elimBody ψ.elimBody
  | .or φ ψ => .or φ.elimBody ψ.elimBody

theorem LiraNNF.eval_elimBody_iff_evalRel {k₁ k₂ p₁ p₂ : ℕ} (φ : LiraNNF k₁ k₂ p₁ p₂)
    (vZ : LiraElimZVars k₁ p₁ → ℤ) (vR : LiraElimRVars k₂ p₂ → ℝ) :
    φ.elimBody.eval vZ vR ↔ φ.evalRel (fun a => a.elim.eval vZ vR) := by
  induction φ with
  | top => simp [elimBody, evalRel]
  | bot => simp [elimBody, evalRel]
  | atom a => simp [elimBody, evalRel]
  | and φ ψ ih₁ ih₂ => simp [elimBody, evalRel, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [elimBody, evalRel, ih₁, ih₂]

/-- Coordinate nonzero atom `¬ (v i = 0)` for a single integer variable `i`. -/
def zCoordNeZero {ιZ ιR : Type} [DecidableEq ιZ] (i : ιZ) : QfLiraFormula ιZ ιR :=
  .not (.atom (.eq ⟨fun j => if j = i then 1 else 0, fun _ => 0, 0⟩))

/-- Coordinate nonzero atom `¬ (v j = 0)` for a single real variable `j`. -/
def rCoordNeZero {ιZ ιR : Type} [DecidableEq ιR] (j : ιR) : QfLiraFormula ιZ ιR :=
  .not (.atom (.eq ⟨fun _ => 0, fun r => if r = j then 1 else 0, 0⟩))

/-- Side condition `wInfZ ≠ 0 ∨ wInfR ≠ 0 ∨ w0 ≠ 0` asserting a nontrivial direction. -/
def liraNonzeroDirFormula (k₁ k₂ p₁ p₂ : ℕ) :
    QfLiraFormula (LiraElimZVars k₁ p₁) (LiraElimRVars k₂ p₂) :=
  QfLiraFormula.bigOr
    ((List.finRange k₁).map (fun i => zCoordNeZero (Sum.inl (Sum.inr i))) ++
     (List.finRange k₂).map (fun j => rCoordNeZero (Sum.inl (Sum.inl (Sum.inr j)))) ++
     (List.finRange k₂).map (fun j => rCoordNeZero (Sum.inl (Sum.inr j))))

/-- Side condition `∀ i : Fin k₁, (M : ℤ) ∣ wInfZ i` ensuring residue preservation modulo `M`. -/
def liraModDirFormula (k₁ k₂ p₁ p₂ : ℕ) (M : ℕ+) :
    QfLiraFormula (LiraElimZVars k₁ p₁) (LiraElimRVars k₂ p₂) :=
  QfLiraFormula.bigAnd
    ((List.finRange k₁).map fun i =>
      .atom (.dvd ⟨M, fun v => if v = Sum.inl (Sum.inr i) then 1 else 0, 0⟩))

theorem eval_liraNonzeroDirFormula {k₁ k₂ p₁ p₂ : ℕ}
    (uZ wInfZ : Fin k₁ → ℤ) (uR wInfR w0 : Fin k₂ → ℝ) (z : (Fin p₁ → ℤ) × (Fin p₂ → ℝ)) :
    (liraNonzeroDirFormula k₁ k₂ p₁ p₂).eval
      (Sum.elim (Sum.elim uZ wInfZ) z.1)
      (Sum.elim (Sum.elim (Sum.elim uR wInfR) w0) z.2) ↔
      wInfZ ≠ 0 ∨ wInfR ≠ 0 ∨ w0 ≠ 0 := by
  unfold liraNonzeroDirFormula
  rw [QfLiraFormula.eval_bigOr]
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨ψ, ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩), hψ⟩
    · left
      simp only [zCoordNeZero, QfLiraFormula.eval_not, QfLiraFormula.eval_atom,
        QfLiraAtom.eval_eq, QfLinExpr.evalDiff, apply_ite (Rat.cast (K := ℝ)), Rat.cast_one,
        Rat.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, add_zero, sub_zero,
        Int.cast_eq_zero] at hψ
      exact fun h => hψ (congr_fun h i)
    · right; left
      simp only [rCoordNeZero, QfLiraFormula.eval_not, QfLiraFormula.eval_atom,
        QfLiraAtom.eval_eq, QfLinExpr.evalDiff, apply_ite (Rat.cast (K := ℝ)), Rat.cast_one,
        Rat.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, zero_add, sub_zero] at hψ
      exact fun h => hψ (congr_fun h j)
    · right; right
      simp only [rCoordNeZero, QfLiraFormula.eval_not, QfLiraFormula.eval_atom,
        QfLiraAtom.eval_eq, QfLinExpr.evalDiff, apply_ite (Rat.cast (K := ℝ)), Rat.cast_one,
        Rat.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, zero_add, sub_zero] at hψ
      exact fun h => hψ (congr_fun h j)
  · rintro (h | h | h)
    · obtain ⟨i, hi⟩ : ∃ i, wInfZ i ≠ 0 := Function.ne_iff.mp h
      refine ⟨zCoordNeZero (Sum.inl (Sum.inr i)), Or.inl (Or.inl ⟨i, rfl⟩), ?_⟩
      simpa [zCoordNeZero, QfLinExpr.evalDiff, apply_ite (Rat.cast (K := ℝ))] using hi
    · obtain ⟨j, hj⟩ : ∃ j, wInfR j ≠ 0 := Function.ne_iff.mp h
      refine ⟨rCoordNeZero (Sum.inl (Sum.inl (Sum.inr j))), Or.inl (Or.inr ⟨j, rfl⟩), ?_⟩
      simpa [rCoordNeZero, QfLinExpr.evalDiff, apply_ite (Rat.cast (K := ℝ))] using hj
    · obtain ⟨j, hj⟩ : ∃ j, w0 j ≠ 0 := Function.ne_iff.mp h
      refine ⟨rCoordNeZero (Sum.inl (Sum.inr j)), Or.inr ⟨j, rfl⟩, ?_⟩
      simpa [rCoordNeZero, QfLinExpr.evalDiff, apply_ite (Rat.cast (K := ℝ))] using hj

theorem eval_liraModDirFormula {k₁ k₂ p₁ p₂ : ℕ} (M : ℕ+)
    (uZ wInfZ : Fin k₁ → ℤ) (uR wInfR w0 : Fin k₂ → ℝ) (z : (Fin p₁ → ℤ) × (Fin p₂ → ℝ)) :
    (liraModDirFormula k₁ k₂ p₁ p₂ M).eval
      (Sum.elim (Sum.elim uZ wInfZ) z.1)
      (Sum.elim (Sum.elim (Sum.elim uR wInfR) w0) z.2) ↔
      ∀ i : Fin k₁, (M : ℤ) ∣ wInfZ i := by
  unfold liraModDirFormula
  rw [QfLiraFormula.eval_bigAnd]
  simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]
  refine forall_congr' fun i => ?_
  simp [QfModExpr.evalSum, ite_mul, Finset.sum_ite_eq']

/-- **Linear-size Ramsey quantifier elimination for quantifier-free mixed LIRA**:
produces a quantifier-free LIRA matrix in existential variables `(uZ, wInfZ, uR, wInfR, w0)` and
free parameters `(zZ, zR)`. -/
def elimRamseyLIRA {k₁ k₂ p₁ p₂ : ℕ} (φ : LiraFormula k₁ k₂ p₁ p₂) :
    QfLiraFormula (LiraElimZVars k₁ p₁) (LiraElimRVars k₂ p₂) :=
  let nnf := φ.toNNF
  .and (liraNonzeroDirFormula k₁ k₂ p₁ p₂)
    (.and (liraModDirFormula k₁ k₂ p₁ p₂ nnf.lcmModulus) nnf.elimBody)

/-- Existential evaluation of an eliminated LIRA matrix at parameters `z = (zZ, zR)`. -/
def evalElimRamseyLIRA {k₁ k₂ p₁ p₂ : ℕ} (φ : LiraFormula k₁ k₂ p₁ p₂)
    (z : (Fin p₁ → ℤ) × (Fin p₂ → ℝ)) : Prop :=
  ∃ (uZ wInfZ : Fin k₁ → ℤ) (uR wInfR w0 : Fin k₂ → ℝ),
    (elimRamseyLIRA φ).eval
      (Sum.elim (Sum.elim uZ wInfZ) z.1)
      (Sum.elim (Sum.elim (Sum.elim uR wInfR) w0) z.2)

theorem evalElimRamseyLIRA_iff {k₁ k₂ p₁ p₂ : ℕ} (φ : LiraFormula k₁ k₂ p₁ p₂)
    (z : (Fin p₁ → ℤ) × (Fin p₂ → ℝ)) :
    evalElimRamseyLIRA φ z ↔
      ∃ (uZ wInfZ : Fin k₁ → ℤ) (uR wInfR w0 : Fin k₂ → ℝ),
        (wInfZ ≠ 0 ∨ wInfR ≠ 0 ∨ w0 ≠ 0) ∧
        (∀ i : Fin k₁, (φ.toNNF.lcmModulus : ℤ) ∣ wInfZ i) ∧
        φ.toNNF.elimBody.eval
          (Sum.elim (Sum.elim uZ wInfZ) z.1)
          (Sum.elim (Sum.elim (Sum.elim uR wInfR) w0) z.2) := by
  simp only [evalElimRamseyLIRA, elimRamseyLIRA, QfLiraFormula.eval_and,
    eval_liraNonzeroDirFormula, eval_liraModDirFormula]

theorem LiraAtom.size_elim_le {k₁ k₂ p₁ p₂ : ℕ} (a : LiraAtom k₁ k₂ p₁ p₂) :
    a.elim.size ≤ 17 := by
  cases a <;> simp [elim, lex5LtFormula, lex5LeFormula, lex5EqFormula, QfLiraFormula.size]

theorem LiraNNF.size_elimBody_le {k₁ k₂ p₁ p₂ : ℕ} (φ : LiraNNF k₁ k₂ p₁ p₂) :
    φ.elimBody.size ≤ 17 * φ.size := by
  induction φ with
  | top => simp [elimBody, QfLiraFormula.size, size]
  | bot => simp [elimBody, QfLiraFormula.size, size]
  | atom a =>
    have h := a.size_elim_le
    simp only [elimBody, size]
    omega
  | and φ ψ ih₁ ih₂ =>
    simp only [elimBody, QfLiraFormula.size, size]
    omega
  | or φ ψ ih₁ ih₂ =>
    simp only [elimBody, QfLiraFormula.size, size]
    omega

/-- **Linear size bound for `elimRamseyLIRA`** (`main.tex:141-144`, `main.tex:389`):
the eliminated existential LIRA matrix has size strictly linear in `φ.size` and dimension `k₁ + k₂`
(zero DNF blowup). -/
theorem size_elimRamseyLIRA_le {k₁ k₂ p₁ p₂ : ℕ} (φ : LiraFormula k₁ k₂ p₁ p₂) :
    (elimRamseyLIRA φ).size ≤ 51 * φ.size + 5 * k₁ + 6 * k₂ + 4 := by
  have h1 : (liraNonzeroDirFormula k₁ k₂ p₁ p₂).size ≤ (k₁ + k₂ + k₂) * 3 + 1 := by
    unfold liraNonzeroDirFormula
    let l : List (QfLiraFormula (LiraElimZVars k₁ p₁) (LiraElimRVars k₂ p₂)) :=
      (List.finRange k₁).map (fun i => zCoordNeZero (Sum.inl (Sum.inr i))) ++
      (List.finRange k₂).map (fun j => rCoordNeZero (Sum.inl (Sum.inl (Sum.inr j)))) ++
      (List.finRange k₂).map (fun j => rCoordNeZero (Sum.inl (Sum.inr j)))
    have hlen : l.length = k₁ + k₂ + k₂ := by
      simp [l]
      omega
    have hsz := QfLiraFormula.size_bigOr_le l 2 (by
      intro ψ hψ
      simp only [l, List.mem_append, List.mem_map] at hψ
      rcases hψ with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;>
        simp [zCoordNeZero, rCoordNeZero, QfLiraFormula.size])
    rw [hlen] at hsz
    exact hsz
  have h2 : (liraModDirFormula k₁ k₂ p₁ p₂ φ.toNNF.lcmModulus).size ≤ k₁ * 2 + 1 := by
    unfold liraModDirFormula
    let l : List (QfLiraFormula (LiraElimZVars k₁ p₁) (LiraElimRVars k₂ p₂)) :=
      (List.finRange k₁).map fun i =>
        .atom (.dvd ⟨φ.toNNF.lcmModulus, fun v => if v = Sum.inl (Sum.inr i) then 1 else 0, 0⟩)
    have hsz := QfLiraFormula.size_bigAnd_le l 1 (by
      intro ψ hψ
      simp only [l, List.mem_map] at hψ
      rcases hψ with ⟨_, _, rfl⟩
      simp [QfLiraFormula.size])
    simpa [l] using hsz
  have h3 := φ.toNNF.size_elimBody_le
  have h4 := φ.size_toNNF_le
  simp only [elimRamseyLIRA, QfLiraFormula.size]
  omega

end Papers.arxiv_2511_05323
