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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Existential LRA Syntax and Linear-Size Ramsey Elimination

This module defines existential linear real arithmetic formulas `∃ e ∈ ℝ^m, φ(x, y, e, z)` and
the linear-size in-place Ramsey quantifier elimination function `elimRamseyExLRA` producing a
quantifier-free LRA matrix over `3k + 5m` existential real variables (`main.tex:141-144`,
`main.tex:224-249`).

## Main definitions

* `Papers.arxiv_2511_05323.ExLraFormula`, `ExLraNNF`: Existential LRA formulas with `<`, `≤`,
  `=` atoms and their negation normal form `toNNF`.
* `Papers.arxiv_2511_05323.QfRealFormula`: Real-coefficient quantifier-free LRA formulas.
* `Papers.arxiv_2511_05323.elimRamseyExLRA`: Linear-size in-place Ramsey quantifier elimination
  for existential LRA.

## Main results

* `Papers.arxiv_2511_05323.ExLraFormula.toNNF_eval_iff`: NNF conversion preserves semantics.
* `Papers.arxiv_2511_05323.size_elimRamseyExLRA_le`: Explicit linear size bound (zero DNF and
  zero Fourier–Motzkin blowup).
-/

public section

namespace Papers.arxiv_2511_05323

/-- A linear form in real Ramsey variables `x, y : Fin k → ℝ`, inner existential real variables
`e : Fin m → ℝ`, and real parameters `z : Fin p → ℝ`. -/
@[ext]
structure ExLraLinForm (k m p : ℕ) where
  /-- Real coefficients of `x`. -/
  a : Fin k → ℝ
  /-- Real coefficients of `y`. -/
  b : Fin k → ℝ
  /-- Real coefficients of inner existential variables `e`. -/
  g : Fin m → ℝ
  /-- Real coefficients of free parameters `z`. -/
  c : Fin p → ℝ
  /-- Constant right-hand side. -/
  rhs : ℝ

/-- Negate an `ExLraLinForm`. -/
def ExLraLinForm.neg {k m p : ℕ} (f : ExLraLinForm k m p) : ExLraLinForm k m p where
  a := fun i => -f.a i
  b := fun i => -f.b i
  g := fun i => -f.g i
  c := fun i => -f.c i
  rhs := -f.rhs

@[simp] theorem ExLraLinForm.neg_a {k m p : ℕ} (f : ExLraLinForm k m p) (i : Fin k) :
    f.neg.a i = -f.a i := by rfl

@[simp] theorem ExLraLinForm.neg_b {k m p : ℕ} (f : ExLraLinForm k m p) (i : Fin k) :
    f.neg.b i = -f.b i := by rfl

@[simp] theorem ExLraLinForm.neg_g {k m p : ℕ} (f : ExLraLinForm k m p) (l : Fin m) :
    f.neg.g l = -f.g l := by rfl

/-- Evaluate `a · x + b · y + g · e + c · z - rhs`. -/
def ExLraLinForm.evalDiff {k m p : ℕ} (f : ExLraLinForm k m p)
    (x y : Fin k → ℝ) (e : Fin m → ℝ) (z : Fin p → ℝ) : ℝ :=
  (∑ i, f.a i * x i) + (∑ i, f.b i * y i) + (∑ l, f.g l * e l) + (∑ r, f.c r * z r) - f.rhs

theorem ExLraLinForm.evalDiff_eq {k m p : ℕ} (f : ExLraLinForm k m p)
    (x y : Fin k → ℝ) (e : Fin m → ℝ) (z : Fin p → ℝ) :
    f.evalDiff x y e z =
      (∑ i, f.a i * x i) + (∑ i, f.b i * y i) +
      (∑ l, f.g l * e l) + (∑ r, f.c r * z r) - f.rhs := by
  rfl

theorem ExLraLinForm.evalDiff_neg {k m p : ℕ} (f : ExLraLinForm k m p)
    (x y : Fin k → ℝ) (e : Fin m → ℝ) (z : Fin p → ℝ) :
    f.neg.evalDiff x y e z = -f.evalDiff x y e z := by
  simp only [evalDiff, neg, neg_mul, Finset.sum_neg_distrib]
  ring

/-- Atomic LRA constraints (`le`, `lt`, `eq`) with inner existential variables. -/
inductive ExLraAtom (k m p : ℕ) where
  | le (f : ExLraLinForm k m p)
  | lt (f : ExLraLinForm k m p)
  | eq (f : ExLraLinForm k m p)

/-- Semantics of an `ExLraAtom`. -/
def ExLraAtom.eval {k m p : ℕ} (a : ExLraAtom k m p)
    (x y : Fin k → ℝ) (e : Fin m → ℝ) (z : Fin p → ℝ) : Prop :=
  match a with
  | .le f => f.evalDiff x y e z ≤ 0
  | .lt f => f.evalDiff x y e z < 0
  | .eq f => f.evalDiff x y e z = 0

@[simp] theorem ExLraAtom.eval_le {k m p : ℕ} (f : ExLraLinForm k m p)
    (x y : Fin k → ℝ) (e : Fin m → ℝ) (z : Fin p → ℝ) :
    (ExLraAtom.le f).eval x y e z ↔ f.evalDiff x y e z ≤ 0 := by rfl

@[simp] theorem ExLraAtom.eval_lt {k m p : ℕ} (f : ExLraLinForm k m p)
    (x y : Fin k → ℝ) (e : Fin m → ℝ) (z : Fin p → ℝ) :
    (ExLraAtom.lt f).eval x y e z ↔ f.evalDiff x y e z < 0 := by rfl

@[simp] theorem ExLraAtom.eval_eq {k m p : ℕ} (f : ExLraLinForm k m p)
    (x y : Fin k → ℝ) (e : Fin m → ℝ) (z : Fin p → ℝ) :
    (ExLraAtom.eq f).eval x y e z ↔ f.evalDiff x y e z = 0 := by rfl

/-- Quantifier-free LRA matrix inside an existential LRA formula `∃ e ∈ ℝ^m, φ(x, y, e, z)`. -/
inductive ExLraFormula (k m p : ℕ) where
  | top
  | bot
  | atom (a : ExLraAtom k m p)
  | not (φ : ExLraFormula k m p)
  | and (φ ψ : ExLraFormula k m p)
  | or (φ ψ : ExLraFormula k m p)

/-- Positive Boolean form (NNF) of an `ExLraFormula`. -/
inductive ExLraNNF (k m p : ℕ) where
  | top
  | bot
  | atom (a : ExLraAtom k m p)
  | and (φ ψ : ExLraNNF k m p)
  | or (φ ψ : ExLraNNF k m p)

/-- Semantics of the matrix of an `ExLraFormula`. -/
def ExLraFormula.evalMatrix {k m p : ℕ} :
    ExLraFormula k m p → (Fin k → ℝ) → (Fin k → ℝ) → (Fin m → ℝ) → (Fin p → ℝ) → Prop
  | .top, _, _, _, _ => True
  | .bot, _, _, _, _ => False
  | .atom a, x, y, e, z => a.eval x y e z
  | .not φ, x, y, e, z => ¬ φ.evalMatrix x y e z
  | .and φ ψ, x, y, e, z => φ.evalMatrix x y e z ∧ ψ.evalMatrix x y e z
  | .or φ ψ, x, y, e, z => φ.evalMatrix x y e z ∨ ψ.evalMatrix x y e z

@[simp] theorem ExLraFormula.evalMatrix_top {k m p : ℕ}
    (x y : Fin k → ℝ) (e : Fin m → ℝ) (z : Fin p → ℝ) :
    (ExLraFormula.top : ExLraFormula k m p).evalMatrix x y e z ↔ True := by rfl

@[simp] theorem ExLraFormula.evalMatrix_bot {k m p : ℕ}
    (x y : Fin k → ℝ) (e : Fin m → ℝ) (z : Fin p → ℝ) :
    (ExLraFormula.bot : ExLraFormula k m p).evalMatrix x y e z ↔ False := by rfl

@[simp] theorem ExLraFormula.evalMatrix_atom {k m p : ℕ} (a : ExLraAtom k m p)
    (x y : Fin k → ℝ) (e : Fin m → ℝ) (z : Fin p → ℝ) :
    (ExLraFormula.atom a).evalMatrix x y e z ↔ a.eval x y e z := by rfl

@[simp] theorem ExLraFormula.evalMatrix_not {k m p : ℕ} (φ : ExLraFormula k m p)
    (x y : Fin k → ℝ) (e : Fin m → ℝ) (z : Fin p → ℝ) :
    (ExLraFormula.not φ).evalMatrix x y e z ↔ ¬ φ.evalMatrix x y e z := by rfl

@[simp] theorem ExLraFormula.evalMatrix_and {k m p : ℕ} (φ ψ : ExLraFormula k m p)
    (x y : Fin k → ℝ) (e : Fin m → ℝ) (z : Fin p → ℝ) :
    (ExLraFormula.and φ ψ).evalMatrix x y e z ↔
      φ.evalMatrix x y e z ∧ ψ.evalMatrix x y e z := by rfl

@[simp] theorem ExLraFormula.evalMatrix_or {k m p : ℕ} (φ ψ : ExLraFormula k m p)
    (x y : Fin k → ℝ) (e : Fin m → ℝ) (z : Fin p → ℝ) :
    (ExLraFormula.or φ ψ).evalMatrix x y e z ↔
      φ.evalMatrix x y e z ∨ ψ.evalMatrix x y e z := by rfl

/-- Semantics of an existential LRA formula `∃ e : Fin m → ℝ, φ.evalMatrix x y e z`. -/
def ExLraFormula.evalExists {k m p : ℕ} (φ : ExLraFormula k m p)
    (x y : Fin k → ℝ) (z : Fin p → ℝ) : Prop :=
  ∃ e : Fin m → ℝ, φ.evalMatrix x y e z

theorem ExLraFormula.evalExists_iff {k m p : ℕ} (φ : ExLraFormula k m p)
    (x y : Fin k → ℝ) (z : Fin p → ℝ) :
    φ.evalExists x y z ↔ ∃ e : Fin m → ℝ, φ.evalMatrix x y e z := by rfl

/-- Semantics of the matrix of an `ExLraNNF`. -/
def ExLraNNF.evalMatrix {k m p : ℕ} :
    ExLraNNF k m p → (Fin k → ℝ) → (Fin k → ℝ) → (Fin m → ℝ) → (Fin p → ℝ) → Prop
  | .top, _, _, _, _ => True
  | .bot, _, _, _, _ => False
  | .atom a, x, y, e, z => a.eval x y e z
  | .and φ ψ, x, y, e, z => φ.evalMatrix x y e z ∧ ψ.evalMatrix x y e z
  | .or φ ψ, x, y, e, z => φ.evalMatrix x y e z ∨ ψ.evalMatrix x y e z

/-- Syntactic size of an `ExLraFormula`. -/
def ExLraFormula.size {k m p : ℕ} : ExLraFormula k m p → ℕ
  | .top => 1
  | .bot => 1
  | .atom _ => 1
  | .not φ => φ.size + 1
  | .and φ ψ => φ.size + ψ.size + 1
  | .or φ ψ => φ.size + ψ.size + 1

/-- Syntactic size of an `ExLraNNF`. -/
def ExLraNNF.size {k m p : ℕ} : ExLraNNF k m p → ℕ
  | .top => 1
  | .bot => 1
  | .atom _ => 1
  | .and φ ψ => φ.size + ψ.size + 1
  | .or φ ψ => φ.size + ψ.size + 1

/-- Negate an `ExLraAtom` into an `ExLraNNF`. -/
def ExLraAtom.negNNF {k m p : ℕ} : ExLraAtom k m p → ExLraNNF k m p
  | .le f => .atom (.lt f.neg)
  | .lt f => .atom (.le f.neg)
  | .eq f => .or (.atom (.lt f)) (.atom (.lt f.neg))

theorem ExLraAtom.negNNF_eval_iff {k m p : ℕ} (a : ExLraAtom k m p)
    (x y : Fin k → ℝ) (e : Fin m → ℝ) (z : Fin p → ℝ) :
    a.negNNF.evalMatrix x y e z ↔ ¬ a.eval x y e z := by
  cases a with
  | le f =>
    simp only [negNNF, ExLraNNF.evalMatrix, eval_le, eval_lt, ExLraLinForm.evalDiff_neg]
    constructor <;> intro h <;> linarith
  | lt f =>
    simp only [negNNF, ExLraNNF.evalMatrix, eval_le, eval_lt, ExLraLinForm.evalDiff_neg]
    constructor <;> intro h <;> linarith
  | eq f =>
    simp only [negNNF, ExLraNNF.evalMatrix, eval_eq, eval_lt, ExLraLinForm.evalDiff_neg]
    constructor
    · rintro (h | h) heq <;> linarith
    · intro hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)

/-- Polarity-driven NNF conversion for `ExLraFormula`. -/
def ExLraFormula.toNNFAux {k m p : ℕ} : Bool → ExLraFormula k m p → ExLraNNF k m p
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

/-- Convert an `ExLraFormula` to negation normal form. -/
def ExLraFormula.toNNF {k m p : ℕ} (φ : ExLraFormula k m p) : ExLraNNF k m p :=
  φ.toNNFAux true

theorem ExLraFormula.toNNFAux_eval_iff {k m p : ℕ} (pos : Bool) (φ : ExLraFormula k m p)
    (x y : Fin k → ℝ) (e : Fin m → ℝ) (z : Fin p → ℝ) :
    (φ.toNNFAux pos).evalMatrix x y e z ↔
      if pos then φ.evalMatrix x y e z else ¬ φ.evalMatrix x y e z := by
  induction φ generalizing pos with
  | top => cases pos <;> simp [toNNFAux, evalMatrix, ExLraNNF.evalMatrix]
  | bot => cases pos <;> simp [toNNFAux, evalMatrix, ExLraNNF.evalMatrix]
  | atom a =>
    cases pos
    · simp only [toNNFAux, Bool.false_eq_true, ↓reduceIte, evalMatrix]
      exact a.negNNF_eval_iff x y e z
    · simp [toNNFAux, evalMatrix, ExLraNNF.evalMatrix]
  | not φ ih => cases pos <;> simp [toNNFAux, evalMatrix, ih]
  | and φ ψ ih₁ ih₂ =>
    cases pos
    · simp only [toNNFAux, ExLraNNF.evalMatrix, ih₁ false, ih₂ false, Bool.false_eq_true,
        ↓reduceIte, evalMatrix, not_and_or]
    · simp [toNNFAux, ExLraNNF.evalMatrix, ih₁ true, ih₂ true, evalMatrix]
  | or φ ψ ih₁ ih₂ =>
    cases pos
    · simp only [toNNFAux, ExLraNNF.evalMatrix, ih₁ false, ih₂ false, Bool.false_eq_true,
        ↓reduceIte, evalMatrix, not_or]
    · simp [toNNFAux, ExLraNNF.evalMatrix, ih₁ true, ih₂ true, evalMatrix]

theorem ExLraFormula.toNNF_eval_iff {k m p : ℕ} (φ : ExLraFormula k m p)
    (x y : Fin k → ℝ) (e : Fin m → ℝ) (z : Fin p → ℝ) :
    φ.toNNF.evalMatrix x y e z ↔ φ.evalMatrix x y e z := by
  simpa [toNNF] using φ.toNNFAux_eval_iff true x y e z

theorem ExLraFormula.size_toNNFAux_le {k m p : ℕ} (pos : Bool) (φ : ExLraFormula k m p) :
    (φ.toNNFAux pos).size ≤ 3 * φ.size := by
  induction φ generalizing pos with
  | top => cases pos <;> simp [toNNFAux, ExLraNNF.size, size]
  | bot => cases pos <;> simp [toNNFAux, ExLraNNF.size, size]
  | atom a =>
    cases pos
    · cases a <;> simp [toNNFAux, ExLraAtom.negNNF, ExLraNNF.size, size]
    · simp [toNNFAux, ExLraNNF.size, size]
  | not φ ih =>
    have h := ih (!pos)
    simp only [toNNFAux, size]
    omega
  | and φ ψ ih₁ ih₂ =>
    cases pos
    · have h1 := ih₁ false
      have h2 := ih₂ false
      simp only [toNNFAux, ExLraNNF.size, size]
      omega
    · have h1 := ih₁ true
      have h2 := ih₂ true
      simp only [toNNFAux, ExLraNNF.size, size]
      omega
  | or φ ψ ih₁ ih₂ =>
    cases pos
    · have h1 := ih₁ false
      have h2 := ih₂ false
      simp only [toNNFAux, ExLraNNF.size, size]
      omega
    · have h1 := ih₁ true
      have h2 := ih₂ true
      simp only [toNNFAux, ExLraNNF.size, size]
      omega

/-- Extract the list of atoms from an `ExLraNNF`. -/
def ExLraNNF.atoms {k m p : ℕ} : ExLraNNF k m p → List (ExLraAtom k m p)
  | .top => []
  | .bot => []
  | .atom a => [a]
  | .and φ ψ => φ.atoms ++ ψ.atoms
  | .or φ ψ => φ.atoms ++ ψ.atoms

/-- Evaluate an `ExLraNNF` relative to an atom truth assignment. -/
def ExLraNNF.evalRel {k m p : ℕ} (P : ExLraAtom k m p → Prop) : ExLraNNF k m p → Prop
  | .top => True
  | .bot => False
  | .atom a => P a
  | .and φ ψ => φ.evalRel P ∧ ψ.evalRel P
  | .or φ ψ => φ.evalRel P ∨ ψ.evalRel P

theorem ExLraNNF.evalMatrix_eq_evalRel {k m p : ℕ} (φ : ExLraNNF k m p)
    (x y : Fin k → ℝ) (e : Fin m → ℝ) (z : Fin p → ℝ) :
    φ.evalMatrix x y e z ↔ φ.evalRel (fun a => a.eval x y e z) := by
  induction φ with
  | top => simp [evalMatrix, evalRel]
  | bot => simp [evalMatrix, evalRel]
  | atom a => simp [evalMatrix, evalRel]
  | and φ ψ ih₁ ih₂ => simp [evalMatrix, evalRel, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [evalMatrix, evalRel, ih₁, ih₂]

theorem ExLraNNF.evalRel_mono {k m p : ℕ} {P Q : ExLraAtom k m p → Prop}
    (φ : ExLraNNF k m p) (himp : ∀ a ∈ φ.atoms, P a → Q a) :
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

/-- Real-coefficient quantifier-free LRA formula over a finite variable index set `ι`. -/
inductive QfRealFormula (ι : Type) where
  | top
  | bot
  | le (c : ι → ℝ) (rhs : ℝ)
  | lt (c : ι → ℝ) (rhs : ℝ)
  | eq (c : ι → ℝ) (rhs : ℝ)
  | not (φ : QfRealFormula ι)
  | and (φ ψ : QfRealFormula ι)
  | or (φ ψ : QfRealFormula ι)

/-- Semantics of a `QfRealFormula`. -/
def QfRealFormula.eval {ι : Type} [Fintype ι] : QfRealFormula ι → (ι → ℝ) → Prop
  | .top, _ => True
  | .bot, _ => False
  | .le c rhs, v => (∑ i, c i * v i) - rhs ≤ 0
  | .lt c rhs, v => (∑ i, c i * v i) - rhs < 0
  | .eq c rhs, v => (∑ i, c i * v i) - rhs = 0
  | .not φ, v => ¬ φ.eval v
  | .and φ ψ, v => φ.eval v ∧ ψ.eval v
  | .or φ ψ, v => φ.eval v ∨ ψ.eval v

@[simp] theorem QfRealFormula.eval_top {ι : Type} [Fintype ι] (v : ι → ℝ) :
    (QfRealFormula.top : QfRealFormula ι).eval v ↔ True := by rfl

@[simp] theorem QfRealFormula.eval_bot {ι : Type} [Fintype ι] (v : ι → ℝ) :
    (QfRealFormula.bot : QfRealFormula ι).eval v ↔ False := by rfl

@[simp] theorem QfRealFormula.eval_le {ι : Type} [Fintype ι] (c : ι → ℝ) (rhs : ℝ) (v : ι → ℝ) :
    (QfRealFormula.le c rhs).eval v ↔ (∑ i, c i * v i) - rhs ≤ 0 := by rfl

@[simp] theorem QfRealFormula.eval_lt {ι : Type} [Fintype ι] (c : ι → ℝ) (rhs : ℝ) (v : ι → ℝ) :
    (QfRealFormula.lt c rhs).eval v ↔ (∑ i, c i * v i) - rhs < 0 := by rfl

@[simp] theorem QfRealFormula.eval_eq {ι : Type} [Fintype ι] (c : ι → ℝ) (rhs : ℝ) (v : ι → ℝ) :
    (QfRealFormula.eq c rhs).eval v ↔ (∑ i, c i * v i) - rhs = 0 := by rfl

@[simp] theorem QfRealFormula.eval_not {ι : Type} [Fintype ι]
    (φ : QfRealFormula ι) (v : ι → ℝ) :
    (QfRealFormula.not φ).eval v ↔ ¬ φ.eval v := by rfl

@[simp] theorem QfRealFormula.eval_and {ι : Type} [Fintype ι]
    (φ ψ : QfRealFormula ι) (v : ι → ℝ) :
    (QfRealFormula.and φ ψ).eval v ↔ φ.eval v ∧ ψ.eval v := by rfl

@[simp] theorem QfRealFormula.eval_or {ι : Type} [Fintype ι]
    (φ ψ : QfRealFormula ι) (v : ι → ℝ) :
    (QfRealFormula.or φ ψ).eval v ↔ φ.eval v ∨ ψ.eval v := by rfl

/-- Syntactic AST size of a `QfRealFormula`. -/
def QfRealFormula.size {ι : Type} : QfRealFormula ι → ℕ
  | .top => 1
  | .bot => 1
  | .le _ _ => 1
  | .lt _ _ => 1
  | .eq _ _ => 1
  | .not φ => φ.size + 1
  | .and φ ψ => φ.size + ψ.size + 1
  | .or φ ψ => φ.size + ψ.size + 1

/-- Finite disjunction of `QfRealFormula`s. -/
def QfRealFormula.bigOr {ι : Type} : List (QfRealFormula ι) → QfRealFormula ι
  | [] => .bot
  | φ :: rest => .or φ (bigOr rest)

theorem QfRealFormula.eval_bigOr {ι : Type} [Fintype ι] (l : List (QfRealFormula ι)) (v : ι → ℝ) :
    (bigOr l).eval v ↔ ∃ φ ∈ l, φ.eval v := by
  induction l with
  | nil => simp [bigOr]
  | cons φ rest ih => simp [bigOr, ih]

theorem QfRealFormula.size_bigOr_le {ι : Type} (l : List (QfRealFormula ι)) (B : ℕ)
    (hB : ∀ φ ∈ l, φ.size ≤ B) :
    (bigOr l).size ≤ l.length * (B + 1) + 1 := by
  induction l with
  | nil => simp [bigOr, size]
  | cons φ rest ih =>
    have h1 := hB φ (by simp)
    have h2 := ih (fun ψ hψ => hB ψ (by simp [hψ]))
    simp only [bigOr, size, List.length_cons]
    linarith

/-- Existential real variables for `elimRamseyExLRA`:
`u, wInf, w0 : Fin k → ℝ` plus the 5-term existential witness decomposition
`eInf2, eInf1, eU, e01, e02 : Fin m → ℝ`, together with parameters `z : Fin p → ℝ`. -/
abbrev ExLraElimVars (k m p : ℕ) : Type :=
  (((Fin k ⊕ Fin k) ⊕ Fin k) ⊕ (((Fin m ⊕ Fin m) ⊕ Fin m) ⊕ (Fin m ⊕ Fin m))) ⊕ Fin p

/-- Pack `(u, wInf, w0, eInf2, eInf1, eU, e01, e02, z)` into an assignment on `ExLraElimVars`. -/
@[expose] def packExLraElim {k m p : ℕ}
    (u wInf w0 : Fin k → ℝ) (eInf2 eInf1 eU e01 e02 : Fin m → ℝ) (z : Fin p → ℝ) :
    ExLraElimVars k m p → ℝ :=
  Sum.elim
    (Sum.elim (Sum.elim (Sum.elim u wInf) w0)
      (Sum.elim (Sum.elim (Sum.elim eInf2 eInf1) eU) (Sum.elim e01 e02)))
    z

/-- 5-tuple strict lexicographic `< 0` in `QfRealFormula`. -/
def realLex5Lt {ι : Type} (c1 c2 c3 c4 c5 : ι → ℝ) (r3 : ℝ) : QfRealFormula ι :=
  .or (.lt c1 0)
    (.and (.eq c1 0)
      (.or (.lt c2 0)
        (.and (.eq c2 0)
          (.or (.lt c3 r3)
            (.and (.eq c3 r3)
              (.or (.lt c4 0)
                (.and (.eq c4 0) (.lt c5 0))))))))

/-- 5-tuple non-strict lexicographic `≤ 0` in `QfRealFormula`. -/
def realLex5Le {ι : Type} (c1 c2 c3 c4 c5 : ι → ℝ) (r3 : ℝ) : QfRealFormula ι :=
  .or (.lt c1 0)
    (.and (.eq c1 0)
      (.or (.lt c2 0)
        (.and (.eq c2 0)
          (.or (.lt c3 r3)
            (.and (.eq c3 r3)
              (.or (.lt c4 0)
                (.and (.eq c4 0) (.le c5 0))))))))

/-- 5-tuple equality `= 0` in `QfRealFormula`. -/
def realLex5Eq {ι : Type} (c1 c2 c3 c4 c5 : ι → ℝ) (r3 : ℝ) : QfRealFormula ι :=
  .and (.eq c1 0)
    (.and (.eq c2 0)
      (.and (.eq c3 r3)
        (.and (.eq c4 0) (.eq c5 0))))

theorem eval_realLex5Lt {ι : Type} [Fintype ι] (c1 c2 c3 c4 c5 : ι → ℝ) (r3 : ℝ) (v : ι → ℝ) :
    (realLex5Lt c1 c2 c3 c4 c5 r3).eval v ↔
      (∑ i, c1 i * v i) < 0 ∨
      ((∑ i, c1 i * v i) = 0 ∧ ((∑ i, c2 i * v i) < 0 ∨
      ((∑ i, c2 i * v i) = 0 ∧ ((∑ i, c3 i * v i) - r3 < 0 ∨
      ((∑ i, c3 i * v i) - r3 = 0 ∧ ((∑ i, c4 i * v i) < 0 ∨
      ((∑ i, c4 i * v i) = 0 ∧ (∑ i, c5 i * v i) < 0))))))) := by
  simp [realLex5Lt]

theorem eval_realLex5Le {ι : Type} [Fintype ι] (c1 c2 c3 c4 c5 : ι → ℝ) (r3 : ℝ) (v : ι → ℝ) :
    (realLex5Le c1 c2 c3 c4 c5 r3).eval v ↔
      (∑ i, c1 i * v i) < 0 ∨
      ((∑ i, c1 i * v i) = 0 ∧ ((∑ i, c2 i * v i) < 0 ∨
      ((∑ i, c2 i * v i) = 0 ∧ ((∑ i, c3 i * v i) - r3 < 0 ∨
      ((∑ i, c3 i * v i) - r3 = 0 ∧ ((∑ i, c4 i * v i) < 0 ∨
      ((∑ i, c4 i * v i) = 0 ∧ (∑ i, c5 i * v i) ≤ 0))))))) := by
  simp [realLex5Le]

theorem eval_realLex5Eq {ι : Type} [Fintype ι] (c1 c2 c3 c4 c5 : ι → ℝ) (r3 : ℝ) (v : ι → ℝ) :
    (realLex5Eq c1 c2 c3 c4 c5 r3).eval v ↔
      (∑ i, c1 i * v i) = 0 ∧ (∑ i, c2 i * v i) = 0 ∧ (∑ i, c3 i * v i) - r3 = 0 ∧
      (∑ i, c4 i * v i) = 0 ∧ (∑ i, c5 i * v i) = 0 := by
  simp [realLex5Eq]

/-- Coefficient vector for component 1: `b · wInf + g · eInf2`. -/
def ExLraLinForm.c1 {k m p : ℕ} (f : ExLraLinForm k m p) : ExLraElimVars k m p → ℝ :=
  packExLraElim 0 f.b 0 f.g 0 0 0 0 0

/-- Coefficient vector for component 2: `a · wInf + g · eInf1`. -/
def ExLraLinForm.c2 {k m p : ℕ} (f : ExLraLinForm k m p) : ExLraElimVars k m p → ℝ :=
  packExLraElim 0 f.a 0 0 f.g 0 0 0 0

/-- Coefficient vector for component 3: `(a + b) · u + g · eU + c · z`. -/
def ExLraLinForm.c3 {k m p : ℕ} (f : ExLraLinForm k m p) : ExLraElimVars k m p → ℝ :=
  packExLraElim (fun i => f.a i + f.b i) 0 0 0 0 f.g 0 0 f.c

/-- Coefficient vector for component 4: `a · w0 + g · e01`. -/
def ExLraLinForm.c4 {k m p : ℕ} (f : ExLraLinForm k m p) : ExLraElimVars k m p → ℝ :=
  packExLraElim 0 0 f.a 0 0 0 f.g 0 0

/-- Coefficient vector for component 5: `b · w0 + g · e02`. -/
def ExLraLinForm.c5 {k m p : ℕ} (f : ExLraLinForm k m p) : ExLraElimVars k m p → ℝ :=
  packExLraElim 0 0 f.b 0 0 0 0 f.g 0

theorem ExLraLinForm.sum_c1 {k m p : ℕ} (f : ExLraLinForm k m p)
    (u wInf w0 : Fin k → ℝ) (eInf2 eInf1 eU e01 e02 : Fin m → ℝ) (z : Fin p → ℝ) :
    (∑ i, f.c1 i * packExLraElim u wInf w0 eInf2 eInf1 eU e01 e02 z i) =
      (∑ i, f.b i * wInf i) + (∑ l, f.g l * eInf2 l) := by
  simp [c1, packExLraElim, Fintype.sum_sum_type]

theorem ExLraLinForm.sum_c2 {k m p : ℕ} (f : ExLraLinForm k m p)
    (u wInf w0 : Fin k → ℝ) (eInf2 eInf1 eU e01 e02 : Fin m → ℝ) (z : Fin p → ℝ) :
    (∑ i, f.c2 i * packExLraElim u wInf w0 eInf2 eInf1 eU e01 e02 z i) =
      (∑ i, f.a i * wInf i) + (∑ l, f.g l * eInf1 l) := by
  simp [c2, packExLraElim, Fintype.sum_sum_type]

theorem ExLraLinForm.sum_c3 {k m p : ℕ} (f : ExLraLinForm k m p)
    (u wInf w0 : Fin k → ℝ) (eInf2 eInf1 eU e01 e02 : Fin m → ℝ) (z : Fin p → ℝ) :
    (∑ i, f.c3 i * packExLraElim u wInf w0 eInf2 eInf1 eU e01 e02 z i) - f.rhs =
      f.evalDiff u u eU z := by
  simp only [c3, packExLraElim, evalDiff, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add, add_mul,
    Finset.sum_add_distrib]

theorem ExLraLinForm.sum_c4 {k m p : ℕ} (f : ExLraLinForm k m p)
    (u wInf w0 : Fin k → ℝ) (eInf2 eInf1 eU e01 e02 : Fin m → ℝ) (z : Fin p → ℝ) :
    (∑ i, f.c4 i * packExLraElim u wInf w0 eInf2 eInf1 eU e01 e02 z i) =
      (∑ i, f.a i * w0 i) + (∑ l, f.g l * e01 l) := by
  simp [c4, packExLraElim, Fintype.sum_sum_type]

theorem ExLraLinForm.sum_c5 {k m p : ℕ} (f : ExLraLinForm k m p)
    (u wInf w0 : Fin k → ℝ) (eInf2 eInf1 eU e01 e02 : Fin m → ℝ) (z : Fin p → ℝ) :
    (∑ i, f.c5 i * packExLraElim u wInf w0 eInf2 eInf1 eU e01 e02 z i) =
      (∑ i, f.b i * w0 i) + (∑ l, f.g l * e02 l) := by
  simp [c5, packExLraElim, Fintype.sum_sum_type]

/-- In-place elimination of an `ExLraAtom`. -/
def ExLraAtom.elim {k m p : ℕ} : ExLraAtom k m p → QfRealFormula (ExLraElimVars k m p)
  | .lt f => realLex5Lt f.c1 f.c2 f.c3 f.c4 f.c5 f.rhs
  | .le f => realLex5Le f.c1 f.c2 f.c3 f.c4 f.c5 f.rhs
  | .eq f => realLex5Eq f.c1 f.c2 f.c3 f.c4 f.c5 f.rhs

@[simp] theorem ExLraAtom.elim_lt {k m p : ℕ} (f : ExLraLinForm k m p) :
    (ExLraAtom.lt f).elim = realLex5Lt f.c1 f.c2 f.c3 f.c4 f.c5 f.rhs := by rfl

@[simp] theorem ExLraAtom.elim_le {k m p : ℕ} (f : ExLraLinForm k m p) :
    (ExLraAtom.le f).elim = realLex5Le f.c1 f.c2 f.c3 f.c4 f.c5 f.rhs := by rfl

@[simp] theorem ExLraAtom.elim_eq {k m p : ℕ} (f : ExLraLinForm k m p) :
    (ExLraAtom.eq f).elim = realLex5Eq f.c1 f.c2 f.c3 f.c4 f.c5 f.rhs := by rfl

/-- In-place elimination of an `ExLraNNF` body. -/
def ExLraNNF.elimBody {k m p : ℕ} : ExLraNNF k m p → QfRealFormula (ExLraElimVars k m p)
  | .top => .top
  | .bot => .bot
  | .atom a => a.elim
  | .and φ ψ => .and φ.elimBody ψ.elimBody
  | .or φ ψ => .or φ.elimBody ψ.elimBody

theorem ExLraNNF.eval_elimBody_iff_evalRel {k m p : ℕ} (φ : ExLraNNF k m p)
    (v : ExLraElimVars k m p → ℝ) :
    φ.elimBody.eval v ↔ φ.evalRel (fun a => a.elim.eval v) := by
  induction φ with
  | top => simp [elimBody, evalRel]
  | bot => simp [elimBody, evalRel]
  | atom a => simp [elimBody, evalRel]
  | and φ ψ ih₁ ih₂ => simp [elimBody, evalRel, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [elimBody, evalRel, ih₁, ih₂]

/-- Nontrivial direction side condition `wInf ≠ 0 ∨ w0 ≠ 0` for existential LRA elimination. -/
def exLraNonzeroDir (k m p : ℕ) : QfRealFormula (ExLraElimVars k m p) :=
  QfRealFormula.bigOr
    ((List.finRange k).map (fun i =>
        .not (.eq (fun v => if v = Sum.inl (Sum.inl (Sum.inl (Sum.inr i))) then 1 else 0) 0)) ++
     (List.finRange k).map (fun i =>
        .not (.eq (fun v => if v = Sum.inl (Sum.inl (Sum.inr i)) then 1 else 0) 0)))

theorem eval_exLraNonzeroDir {k m p : ℕ}
    (u wInf w0 : Fin k → ℝ) (eInf2 eInf1 eU e01 e02 : Fin m → ℝ) (z : Fin p → ℝ) :
    (exLraNonzeroDir k m p).eval (packExLraElim u wInf w0 eInf2 eInf1 eU e01 e02 z) ↔
      wInf ≠ 0 ∨ w0 ≠ 0 := by
  unfold exLraNonzeroDir
  rw [QfRealFormula.eval_bigOr]
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨ψ, (⟨i, rfl⟩ | ⟨i, rfl⟩), hψ⟩
    · left
      simp only [QfRealFormula.eval_not, QfRealFormula.eval_eq, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_zero, packExLraElim, Sum.elim_inl,
        Sum.elim_inr] at hψ
      exact fun h => hψ (congr_fun h i)
    · right
      simp only [QfRealFormula.eval_not, QfRealFormula.eval_eq, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_zero, packExLraElim, Sum.elim_inl,
        Sum.elim_inr] at hψ
      exact fun h => hψ (congr_fun h i)
  · rintro (h | h)
    · obtain ⟨i, hi⟩ : ∃ i, wInf i ≠ 0 := Function.ne_iff.mp h
      refine ⟨.not (.eq (fun v =>
          if v = Sum.inl (Sum.inl (Sum.inl (Sum.inr i))) then 1 else 0) 0),
        Or.inl ⟨i, rfl⟩, ?_⟩
      simpa [packExLraElim, ite_mul, Finset.sum_ite_eq'] using hi
    · obtain ⟨i, hi⟩ : ∃ i, w0 i ≠ 0 := Function.ne_iff.mp h
      refine ⟨.not (.eq (fun v =>
          if v = Sum.inl (Sum.inl (Sum.inr i)) then 1 else 0) 0),
        Or.inr ⟨i, rfl⟩, ?_⟩
      simpa [packExLraElim, ite_mul, Finset.sum_ite_eq'] using hi

/-- **Linear-size Ramsey quantifier elimination for existential LRA**:
given `∃ e ∈ ℝ^m, φ(x, y, e, z)`, produces a quantifier-free LRA matrix over the `3k + 5m`
existential variables `(u, wInf, w0, eInf2, eInf1, eU, e01, e02)` and parameters `z`. -/
def elimRamseyExLRA {k m p : ℕ} (φ : ExLraFormula k m p) :
    QfRealFormula (ExLraElimVars k m p) :=
  .and (exLraNonzeroDir k m p) φ.toNNF.elimBody

/-- Existential evaluation of `elimRamseyExLRA φ` at parameters `z`. -/
def evalElimRamseyExLRA {k m p : ℕ} (φ : ExLraFormula k m p) (z : Fin p → ℝ) : Prop :=
  ∃ (u wInf w0 : Fin k → ℝ) (eInf2 eInf1 eU e01 e02 : Fin m → ℝ),
    (elimRamseyExLRA φ).eval (packExLraElim u wInf w0 eInf2 eInf1 eU e01 e02 z)

theorem evalElimRamseyExLRA_iff {k m p : ℕ} (φ : ExLraFormula k m p) (z : Fin p → ℝ) :
    evalElimRamseyExLRA φ z ↔
      ∃ (u wInf w0 : Fin k → ℝ) (eInf2 eInf1 eU e01 e02 : Fin m → ℝ),
        (wInf ≠ 0 ∨ w0 ≠ 0) ∧
        φ.toNNF.elimBody.eval (packExLraElim u wInf w0 eInf2 eInf1 eU e01 e02 z) := by
  simp only [evalElimRamseyExLRA, elimRamseyExLRA, QfRealFormula.eval_and, eval_exLraNonzeroDir]

/-- **Linear size bound for `elimRamseyExLRA`**: zero DNF and zero Fourier–Motzkin blowup. -/
theorem size_elimRamseyExLRA_le {k m p : ℕ} (φ : ExLraFormula k m p) :
    (elimRamseyExLRA φ).size ≤ 51 * φ.size + 6 * k + 2 := by
  have hAtom : ∀ a : ExLraAtom k m p, a.elim.size ≤ 17 := fun a => by
    cases a <;> simp [ExLraAtom.elim, realLex5Lt, realLex5Le, realLex5Eq, QfRealFormula.size]
  have hBody : ∀ ψ : ExLraNNF k m p, ψ.elimBody.size ≤ 17 * ψ.size := by
    intro ψ
    induction ψ with
    | top => simp [ExLraNNF.elimBody, QfRealFormula.size, ExLraNNF.size]
    | bot => simp [ExLraNNF.elimBody, QfRealFormula.size, ExLraNNF.size]
    | atom a =>
      have := hAtom a
      simp only [ExLraNNF.elimBody, ExLraNNF.size]
      omega
    | and ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [ExLraNNF.elimBody, QfRealFormula.size, ExLraNNF.size]
      omega
    | or ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [ExLraNNF.elimBody, QfRealFormula.size, ExLraNNF.size]
      omega
  have hDir : (exLraNonzeroDir k m p).size ≤ (k + k) * 3 + 1 := by
    unfold exLraNonzeroDir
    let l : List (QfRealFormula (ExLraElimVars k m p)) :=
      (List.finRange k).map (fun i =>
        QfRealFormula.not (.eq (fun v =>
          if v = Sum.inl (Sum.inl (Sum.inl (Sum.inr i))) then 1 else 0) 0)) ++
      (List.finRange k).map (fun i =>
        QfRealFormula.not (.eq (fun v =>
          if v = Sum.inl (Sum.inl (Sum.inr i)) then 1 else 0) 0))
    have hsz := QfRealFormula.size_bigOr_le l 2 (by
      intro ψ hψ
      simp only [l, List.mem_append, List.mem_map] at hψ
      rcases hψ with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [QfRealFormula.size])
    simpa [l] using hsz
  have h1 := hBody φ.toNNF
  have h2 := φ.size_toNNFAux_le true
  simp only [elimRamseyExLRA, ExLraFormula.toNNF, QfRealFormula.size] at h1 ⊢
  omega

end Papers.arxiv_2511_05323
