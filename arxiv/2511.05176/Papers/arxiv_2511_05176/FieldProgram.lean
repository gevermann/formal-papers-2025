module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soham Chatterjee, Prahladh Harsha, Mrinal
   Kumar, "Deterministic list decoding of Reed-Solomon codes", arXiv:2511.05176 (v2),
   https://arxiv.org/abs/2511.05176v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Algebraic-RAM Model and Polynomial Arithmetic Primitives

This module formalizes the deterministic field-operation computation model (`FieldProg`), binary
exponentiation over fields, finite-field bit-complexity accounting, and basic univariate polynomial
evaluation, addition, subtraction, scalar multiplication, and convolution multiplication over `F[X]`
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_05176.FieldProg`: deterministic computation tree recording elementary field
  operations (`+`, `-`, `*`, `⁻¹`, zero test `= 0`), pure evaluation `FieldProg.eval`, and exact
  operation count `FieldProg.cost`.
* `Papers.arxiv_2511_05176.fieldPowProg`: deterministic binary exponentiation `x ^ e` in at most
  `4 * (Nat.log 2 e + 1)` field operations (`eval_fieldPowProg`, `cost_fieldPowProg`).
* `Papers.arxiv_2511_05176.fieldBitLen`, `Papers.arxiv_2511_05176.FieldProg.bitCost`:
  finite-field element bit-length and bit-operation cost bound.
* `Papers.arxiv_2511_05176.polyEvalProg`, `Papers.arxiv_2511_05176.polyAddProg`,
  `Papers.arxiv_2511_05176.polySubProg`, `Papers.arxiv_2511_05176.polySmulProg`,
  `Papers.arxiv_2511_05176.polyMulProg`: deterministic univariate polynomial arithmetic over
  `F[X]` with explicit operation-count bounds.

## Source correspondence

* Soham Chatterjee, Prahladh Harsha, Mrinal Kumar, *Deterministic list decoding of Reed-Solomon
  codes*, `arXiv:2511.05176v2` (`deterministicGS.tex`):
  - Section 3, Preliminaries ("Computing with polynomials"): `FieldProg`, `FieldProg.eval`,
    `FieldProg.cost`, `FieldProg.bitCost`, `fieldPowProg`, `polyEvalProg`, `polyAddProg`,
    `polySubProg`, `polySmulProg`, `polyMulProg`.
-/

public section

namespace Papers.arxiv_2511_05176

open Polynomial

universe u v w

/-! ### Deterministic Field-Operation Computation Tree -/

/-- A deterministic algebraic computation over a field `F` returning a value of type `α`,
explicitly recording every elementary field operation (`+`, `-`, `*`, `⁻¹`, zero test `= 0`)
and control step so that both the mathematical output `eval` and the exact deterministic
operation count `cost` are determined by the program itself. -/
inductive FieldProg (F : Type u) (α : Type v) : Type (max u v)
  | pure (a : α) : FieldProg F α
  | add (x y : F) (k : F → FieldProg F α) : FieldProg F α
  | sub (x y : F) (k : F → FieldProg F α) : FieldProg F α
  | mul (x y : F) (k : F → FieldProg F α) : FieldProg F α
  | inv (x : F) (k : F → FieldProg F α) : FieldProg F α
  | isZero (x : F) (k : Bool → FieldProg F α) : FieldProg F α
  | step (k : FieldProg F α) : FieldProg F α

/-- Deterministic evaluation of a `FieldProg F α` over a field `F`. -/
def FieldProg.eval {F : Type u} [Field F] [DecidableEq F] {α : Type v} : FieldProg F α → α
  | .pure a => a
  | .add x y k => (k (x + y)).eval
  | .sub x y k => (k (x - y)).eval
  | .mul x y k => (k (x * y)).eval
  | .inv x k => (k x⁻¹).eval
  | .isZero x k => (k (decide (x = 0))).eval
  | .step k => k.eval

@[simp] theorem FieldProg.eval_pure {F : Type u} [Field F] [DecidableEq F] {α : Type v} (a : α) :
    (FieldProg.pure a : FieldProg F α).eval = a := by rfl
@[simp] theorem FieldProg.eval_add {F : Type u} [Field F] [DecidableEq F] {α : Type v} (x y : F)
    (k : F → FieldProg F α) : (FieldProg.add x y k).eval = (k (x + y)).eval := by rfl
@[simp] theorem FieldProg.eval_sub {F : Type u} [Field F] [DecidableEq F] {α : Type v} (x y : F)
    (k : F → FieldProg F α) : (FieldProg.sub x y k).eval = (k (x - y)).eval := by rfl
@[simp] theorem FieldProg.eval_mul {F : Type u} [Field F] [DecidableEq F] {α : Type v} (x y : F)
    (k : F → FieldProg F α) : (FieldProg.mul x y k).eval = (k (x * y)).eval := by rfl
@[simp] theorem FieldProg.eval_inv {F : Type u} [Field F] [DecidableEq F] {α : Type v} (x : F)
    (k : F → FieldProg F α) : (FieldProg.inv x k).eval = (k x⁻¹).eval := by rfl
@[simp] theorem FieldProg.eval_isZero {F : Type u} [Field F] [DecidableEq F] {α : Type v} (x : F)
    (k : Bool → FieldProg F α) : (FieldProg.isZero x k).eval = (k (decide (x = 0))).eval := by rfl
@[simp] theorem FieldProg.eval_step {F : Type u} [Field F] [DecidableEq F] {α : Type v}
    (k : FieldProg F α) : (FieldProg.step k).eval = k.eval := by rfl

/-- Exact count of elementary field operations and steps executed by a `FieldProg F α`. -/
def FieldProg.cost {F : Type u} [Field F] [DecidableEq F] {α : Type v} : FieldProg F α → ℕ
  | .pure _ => 0
  | .add x y k => 1 + (k (x + y)).cost
  | .sub x y k => 1 + (k (x - y)).cost
  | .mul x y k => 1 + (k (x * y)).cost
  | .inv x k => 1 + (k x⁻¹).cost
  | .isZero x k => 1 + (k (decide (x = 0))).cost
  | .step k => 1 + k.cost

@[simp] theorem FieldProg.cost_pure {F : Type u} [Field F] [DecidableEq F] {α : Type v} (a : α) :
    (FieldProg.pure a : FieldProg F α).cost = 0 := by rfl
@[simp] theorem FieldProg.cost_add {F : Type u} [Field F] [DecidableEq F] {α : Type v} (x y : F)
    (k : F → FieldProg F α) : (FieldProg.add x y k).cost = 1 + (k (x + y)).cost := by rfl
@[simp] theorem FieldProg.cost_sub {F : Type u} [Field F] [DecidableEq F] {α : Type v} (x y : F)
    (k : F → FieldProg F α) : (FieldProg.sub x y k).cost = 1 + (k (x - y)).cost := by rfl
@[simp] theorem FieldProg.cost_mul {F : Type u} [Field F] [DecidableEq F] {α : Type v} (x y : F)
    (k : F → FieldProg F α) : (FieldProg.mul x y k).cost = 1 + (k (x * y)).cost := by rfl
@[simp] theorem FieldProg.cost_inv {F : Type u} [Field F] [DecidableEq F] {α : Type v} (x : F)
    (k : F → FieldProg F α) : (FieldProg.inv x k).cost = 1 + (k x⁻¹).cost := by rfl
@[simp] theorem FieldProg.cost_isZero {F : Type u} [Field F] [DecidableEq F] {α : Type v} (x : F)
    (k : Bool → FieldProg F α) :
    (FieldProg.isZero x k).cost = 1 + (k (decide (x = 0))).cost := by rfl
@[simp] theorem FieldProg.cost_step {F : Type u} [Field F] [DecidableEq F] {α : Type v}
    (k : FieldProg F α) : (FieldProg.step k).cost = 1 + k.cost := by rfl

/-- Sequential composition of deterministic field programs across arbitrary result universes. -/
def FieldProg.bind {F : Type u} {α : Type v} {β : Type w} :
    FieldProg F α → (α → FieldProg F β) → FieldProg F β
  | .pure a, f => f a
  | .add x y k, f => .add x y fun z ↦ (k z).bind f
  | .sub x y k, f => .sub x y fun z ↦ (k z).bind f
  | .mul x y k, f => .mul x y fun z ↦ (k z).bind f
  | .inv x k, f => .inv x fun z ↦ (k z).bind f
  | .isZero x k, f => .isZero x fun b ↦ (k b).bind f
  | .step k, f => .step (k.bind f)

@[simp] theorem FieldProg.bind_pure_left {F : Type u} {α : Type v} {β : Type w} (a : α)
    (f : α → FieldProg F β) : (FieldProg.pure a).bind f = f a := by rfl

@[simp] theorem FieldProg.eval_bind {F : Type u} [Field F] [DecidableEq F] {α : Type v}
    {β : Type w} (p : FieldProg F α) (f : α → FieldProg F β) :
    (p.bind f).eval = (f p.eval).eval := by
  induction p with
  | pure _ => rfl
  | add x y _ ih => exact ih (x + y)
  | sub x y _ ih => exact ih (x - y)
  | mul x y _ ih => exact ih (x * y)
  | inv x _ ih => exact ih x⁻¹
  | isZero x _ ih => exact ih (decide (x = 0))
  | step _ ih => exact ih

@[simp] theorem FieldProg.cost_bind {F : Type u} [Field F] [DecidableEq F] {α : Type v}
    {β : Type w} (p : FieldProg F α) (f : α → FieldProg F β) :
    (p.bind f).cost = p.cost + (f p.eval).cost := by
  induction p with
  | pure _ => simp [FieldProg.bind]
  | add x y _ ih => simp [FieldProg.bind, ih (x + y), add_assoc]
  | sub x y _ ih => simp [FieldProg.bind, ih (x - y), add_assoc]
  | mul x y _ ih => simp [FieldProg.bind, ih (x * y), add_assoc]
  | inv x _ ih => simp [FieldProg.bind, ih x⁻¹, add_assoc]
  | isZero x _ ih => simp [FieldProg.bind, ih (decide (x = 0)), add_assoc]
  | step _ ih => simp [FieldProg.bind, ih, add_assoc]

/-- Monotonicity bound for the operation cost of sequential composition `p.bind f`. -/
theorem FieldProg.cost_bind_le {F : Type u} [Field F] [DecidableEq F] {α : Type v} {β : Type w}
    (p : FieldProg F α) (f : α → FieldProg F β) {B₁ B₂ : ℕ}
    (h₁ : p.cost ≤ B₁) (h₂ : (f p.eval).cost ≤ B₂) :
    (p.bind f).cost ≤ B₁ + B₂ := by
  rw [FieldProg.cost_bind]
  exact Nat.add_le_add h₁ h₂

/-- Post-composition of a deterministic field program with a pure function. -/
def FieldProg.map {F : Type u} {α : Type v} {β : Type w} (f : α → β) (p : FieldProg F α) :
    FieldProg F β := p.bind fun a ↦ .pure (f a)

theorem FieldProg.map_def {F : Type u} {α : Type v} {β : Type w} (f : α → β)
    (p : FieldProg F α) : p.map f = p.bind fun a ↦ .pure (f a) := by rfl
@[simp] theorem FieldProg.eval_map {F : Type u} [Field F] [DecidableEq F] {α : Type v}
    {β : Type w} (f : α → β) (p : FieldProg F α) : (p.map f).eval = f p.eval := by
  simp [FieldProg.map_def]
@[simp] theorem FieldProg.cost_map {F : Type u} [Field F] [DecidableEq F] {α : Type v}
    {β : Type w} (f : α → β) (p : FieldProg F α) : (p.map f).cost = p.cost := by
  simp [FieldProg.map_def]

/-! ### Elementary Field Operations, Binary Exponentiation, and Loop Combinators -/

/-- Single field addition operation `x + y` of cost `1`. -/
def FieldProg.addOp {F : Type u} (x y : F) : FieldProg F F := .add x y .pure
/-- Single field subtraction operation `x - y` of cost `1`. -/
def FieldProg.subOp {F : Type u} (x y : F) : FieldProg F F := .sub x y .pure
/-- Single field multiplication operation `x * y` of cost `1`. -/
def FieldProg.mulOp {F : Type u} (x y : F) : FieldProg F F := .mul x y .pure
/-- Single field inversion operation `x⁻¹` of cost `1`. -/
def FieldProg.invOp {F : Type u} (x : F) : FieldProg F F := .inv x .pure
/-- Single field negation operation `-x` (`0 - x`) of cost `1`. -/
def FieldProg.negOp {F : Type u} [Zero F] (x : F) : FieldProg F F := .sub 0 x .pure
/-- Field division `x / y` (`x * y⁻¹`) of cost `2`. -/
def FieldProg.divOp {F : Type u} (x y : F) : FieldProg F F :=
  (FieldProg.invOp y).bind (FieldProg.mulOp x)
/-- Single field zero-test operation `decide (x = 0)` of cost `1`. -/
def FieldProg.isZeroOp {F : Type u} (x : F) : FieldProg F Bool := .isZero x .pure
/-- Field equality test `decide (x = y)` via `isZeroOp (x - y)` of cost `2`. -/
def FieldProg.eqOp {F : Type u} (x y : F) : FieldProg F Bool :=
  (FieldProg.subOp x y).bind FieldProg.isZeroOp

@[simp] theorem FieldProg.eval_addOp {F : Type u} [Field F] [DecidableEq F] (x y : F) :
    (FieldProg.addOp x y).eval = x + y := by rfl
@[simp] theorem FieldProg.cost_addOp {F : Type u} [Field F] [DecidableEq F] (x y : F) :
    (FieldProg.addOp x y).cost = 1 := by rfl
@[simp] theorem FieldProg.eval_subOp {F : Type u} [Field F] [DecidableEq F] (x y : F) :
    (FieldProg.subOp x y).eval = x - y := by rfl
@[simp] theorem FieldProg.cost_subOp {F : Type u} [Field F] [DecidableEq F] (x y : F) :
    (FieldProg.subOp x y).cost = 1 := by rfl
@[simp] theorem FieldProg.eval_mulOp {F : Type u} [Field F] [DecidableEq F] (x y : F) :
    (FieldProg.mulOp x y).eval = x * y := by rfl
@[simp] theorem FieldProg.cost_mulOp {F : Type u} [Field F] [DecidableEq F] (x y : F) :
    (FieldProg.mulOp x y).cost = 1 := by rfl
@[simp] theorem FieldProg.eval_invOp {F : Type u} [Field F] [DecidableEq F] (x : F) :
    (FieldProg.invOp x).eval = x⁻¹ := by rfl
@[simp] theorem FieldProg.cost_invOp {F : Type u} [Field F] [DecidableEq F] (x : F) :
    (FieldProg.invOp x).cost = 1 := by rfl
@[simp] theorem FieldProg.eval_negOp {F : Type u} [Field F] [DecidableEq F] (x : F) :
    (FieldProg.eval (FieldProg.negOp x)) = -x := by simp [FieldProg.negOp]
@[simp] theorem FieldProg.cost_negOp {F : Type u} [Field F] [DecidableEq F] (x : F) :
    (FieldProg.negOp x).cost = 1 := by rfl
@[simp] theorem FieldProg.eval_divOp {F : Type u} [Field F] [DecidableEq F] (x y : F) :
    (FieldProg.divOp x y).eval = x / y := by simp [FieldProg.divOp, div_eq_mul_inv]
@[simp] theorem FieldProg.cost_divOp {F : Type u} [Field F] [DecidableEq F] (x y : F) :
    (FieldProg.divOp x y).cost = 2 := by rfl
@[simp] theorem FieldProg.eval_isZeroOp {F : Type u} [Field F] [DecidableEq F] (x : F) :
    (FieldProg.isZeroOp x).eval = decide (x = 0) := by rfl
@[simp] theorem FieldProg.cost_isZeroOp {F : Type u} [Field F] [DecidableEq F] (x : F) :
    (FieldProg.isZeroOp x).cost = 1 := by rfl
@[simp] theorem FieldProg.eval_eqOp {F : Type u} [Field F] [DecidableEq F] (x y : F) :
    (FieldProg.eqOp x y).eval = decide (x = y) := by simp [FieldProg.eqOp, sub_eq_zero]
@[simp] theorem FieldProg.cost_eqOp {F : Type u} [Field F] [DecidableEq F] (x y : F) :
    (FieldProg.eqOp x y).cost = 2 := by rfl

private def fieldPowAux {F : Type u} [Field F] : ℕ → F → ℕ → FieldProg F F
  | 0, _, _ => .pure 1
  | k + 1, x, e =>
      if e = 0 then
        .pure 1
      else
        (fieldPowAux k x (e / 2)).bind fun half ↦
          (FieldProg.mulOp half half).bind fun sq ↦
            if e % 2 = 1 then FieldProg.mulOp sq x else .pure sq

private theorem eval_fieldPowAux {F : Type u} [Field F] [DecidableEq F] (k : ℕ) (x : F) (e : ℕ)
    (he : e < 2 ^ k) : (fieldPowAux k x e).eval = x ^ e := by
  induction k generalizing e with
  | zero =>
    have he0 : e = 0 := by simpa using he
    simp [fieldPowAux, he0]
  | succ k ih =>
    by_cases he0 : e = 0
    · simp [fieldPowAux, he0]
    · have he2 : e / 2 < 2 ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2), ← pow_succ]
        exact he
      simp only [fieldPowAux, he0, ↓reduceIte, FieldProg.eval_bind, ih (e / 2) he2,
        FieldProg.eval_mulOp]
      by_cases hmod : e % 2 = 1
      · simp only [hmod, ↓reduceIte, FieldProg.eval_mulOp, ← pow_add, ← pow_succ]
        congr 1
        omega
      · simp only [hmod, ↓reduceIte, FieldProg.eval_pure, ← pow_add]
        congr 1
        omega

private theorem cost_fieldPowAux {F : Type u} [Field F] [DecidableEq F] (k : ℕ) (x : F) (e : ℕ) :
    (fieldPowAux k x e).cost ≤ 2 * k := by
  induction k generalizing e with
  | zero => simp [fieldPowAux]
  | succ k ih =>
    by_cases he0 : e = 0
    · simp [fieldPowAux, he0]
    · have hrec := ih (e / 2)
      simp only [fieldPowAux, he0, ↓reduceIte, FieldProg.cost_bind, FieldProg.cost_mulOp,
        FieldProg.eval_mulOp]
      by_cases hmod : e % 2 = 1
      · simp only [hmod, ↓reduceIte, FieldProg.cost_mulOp]
        omega
      · simp only [hmod, ↓reduceIte, FieldProg.cost_pure]
        omega

/-- Deterministic binary exponentiation computing `x ^ e` over a field `F` by repeated squaring. -/
def fieldPowProg {F : Type u} [Field F] (x : F) (e : ℕ) : FieldProg F F :=
  fieldPowAux (Nat.log 2 e + 1) x e

@[simp]
theorem eval_fieldPowProg {F : Type u} [Field F] [DecidableEq F] (x : F) (e : ℕ) :
    (fieldPowProg x e).eval = x ^ e :=
  eval_fieldPowAux (Nat.log 2 e + 1) x e (Nat.lt_pow_succ_log_self (by decide) e)

/-- Binary exponentiation `fieldPowProg x e` executes at most `4 * (Nat.log 2 e + 1)` field
operations. -/
theorem cost_fieldPowProg {F : Type u} [Field F] [DecidableEq F] (x : F) (e : ℕ) :
    (fieldPowProg x e).cost ≤ 4 * (Nat.log 2 e + 1) := by
  have h := cost_fieldPowAux (Nat.log 2 e + 1) x e
  rw [fieldPowProg]
  omega

/-- Deterministic left fold over a list inside `FieldProg F`. -/
def FieldProg.listFoldlProg {F : Type u} {α : Type v} {β : Type w}
    (f : α → β → FieldProg F α) (init : α) : List β → FieldProg F α
  | [] => .pure init
  | b :: bs => (f init b).bind fun a' ↦ FieldProg.listFoldlProg f a' bs

@[simp]
theorem FieldProg.listFoldlProg_nil {F : Type u} {α : Type v} {β : Type w}
    (f : α → β → FieldProg F α) (init : α) :
    FieldProg.listFoldlProg f init [] = .pure init := by
  rfl

@[simp]
theorem FieldProg.listFoldlProg_cons {F : Type u} {α : Type v} {β : Type w}
    (f : α → β → FieldProg F α) (init : α) (b : β) (bs : List β) :
    FieldProg.listFoldlProg f init (b :: bs) =
      (f init b).bind fun a' ↦ FieldProg.listFoldlProg f a' bs := by
  rfl

@[simp]
theorem FieldProg.eval_listFoldlProg {F : Type u} [Field F] [DecidableEq F] {α : Type v}
    {β : Type w} (f : α → β → FieldProg F α) (init : α) (bs : List β) :
    (FieldProg.listFoldlProg f init bs).eval =
      bs.foldl (fun a b ↦ (f a b).eval) init := by
  induction bs generalizing init with
  | nil => rfl
  | cons b bs ih => simp [ih]

/-- Invariant-preserving cost bound for `FieldProg.listFoldlProg`. -/
theorem FieldProg.cost_listFoldlProg_le_of_inv {F : Type u} [Field F] [DecidableEq F]
    {α : Type v} {β : Type w} (P : α → Prop) (f : α → β → FieldProg F α) (init : α)
    (bs : List β) (B : ℕ) (hinit : P init)
    (hstep : ∀ a b, b ∈ bs → P a → P (f a b).eval ∧ (f a b).cost ≤ B) :
    P (FieldProg.listFoldlProg f init bs).eval ∧
      (FieldProg.listFoldlProg f init bs).cost ≤ bs.length * B := by
  induction bs generalizing init with
  | nil => simp [hinit]
  | cons b bs ih =>
    obtain ⟨hP', hcost⟩ := hstep init b List.mem_cons_self hinit
    obtain ⟨hPend, hcostRest⟩ := ih (f init b).eval hP'
      (fun a b' hb' hPa ↦ hstep a b' (List.mem_cons_of_mem b hb') hPa)
    refine ⟨by simpa using hPend, ?_⟩
    simp only [FieldProg.listFoldlProg_cons, FieldProg.cost_bind, List.length_cons]
    calc (f init b).cost + (FieldProg.listFoldlProg f (f init b).eval bs).cost
        ≤ B + bs.length * B := Nat.add_le_add hcost hcostRest
      _ = (bs.length + 1) * B := by ring

/-- Uniform step-cost bound for `FieldProg.listFoldlProg`. -/
theorem FieldProg.cost_listFoldlProg_le {F : Type u} [Field F] [DecidableEq F] {α : Type v}
    {β : Type w} (f : α → β → FieldProg F α) (init : α) (bs : List β) (B : ℕ)
    (hB : ∀ a b, b ∈ bs → (f a b).cost ≤ B) :
    (FieldProg.listFoldlProg f init bs).cost ≤ bs.length * B :=
  (FieldProg.cost_listFoldlProg_le_of_inv (fun _ ↦ True) f init bs B trivial
    fun a b hb _ ↦ ⟨trivial, hB a b hb⟩).2

/-- Deterministic fold over `Fin n` inside `FieldProg F`. -/
def FieldProg.finFoldProg {F : Type u} {α : Type v} (n : ℕ)
    (f : Fin n → α → FieldProg F α) (init : α) : FieldProg F α :=
  FieldProg.listFoldlProg (fun a i ↦ f i a) init (List.finRange n)

theorem FieldProg.finFoldProg_def {F : Type u} {α : Type v} (n : ℕ)
    (f : Fin n → α → FieldProg F α) (init : α) :
    FieldProg.finFoldProg n f init =
      FieldProg.listFoldlProg (fun a i ↦ f i a) init (List.finRange n) := by
  rfl

@[simp]
theorem FieldProg.eval_finFoldProg {F : Type u} [Field F] [DecidableEq F] {α : Type v} (n : ℕ)
    (f : Fin n → α → FieldProg F α) (init : α) :
    (FieldProg.finFoldProg n f init).eval =
      (List.finRange n).foldl (fun a i ↦ (f i a).eval) init := by
  simp [FieldProg.finFoldProg_def]

/-- Uniform step-cost bound for `FieldProg.finFoldProg`. -/
theorem FieldProg.cost_finFoldProg_le {F : Type u} [Field F] [DecidableEq F] {α : Type v}
    (n : ℕ) (f : Fin n → α → FieldProg F α) (init : α) (B : ℕ)
    (hB : ∀ i a, (f i a).cost ≤ B) :
    (FieldProg.finFoldProg n f init).cost ≤ n * B := by
  simpa [FieldProg.finFoldProg_def] using
    FieldProg.cost_listFoldlProg_le (fun a i ↦ f i a) init (List.finRange n) B
      (fun a i _ ↦ hB i a)

/-- Deterministic map over a list inside `FieldProg F`. -/
def FieldProg.listMapProg {F : Type u} {α : Type v} {β : Type w}
    (f : α → FieldProg F β) : List α → FieldProg F (List β)
  | [] => .pure []
  | a :: as => (f a).bind fun b ↦ (FieldProg.listMapProg f as).map (b :: ·)

@[simp]
theorem FieldProg.listMapProg_nil {F : Type u} {α : Type v} {β : Type w}
    (f : α → FieldProg F β) : FieldProg.listMapProg f [] = .pure [] := by
  rfl

@[simp]
theorem FieldProg.listMapProg_cons {F : Type u} {α : Type v} {β : Type w}
    (f : α → FieldProg F β) (a : α) (as : List α) :
    FieldProg.listMapProg f (a :: as) =
      (f a).bind fun b ↦ (FieldProg.listMapProg f as).map (b :: ·) := by
  rfl

@[simp]
theorem FieldProg.eval_listMapProg {F : Type u} [Field F] [DecidableEq F] {α : Type v}
    {β : Type w} (f : α → FieldProg F β) (as : List α) :
    (FieldProg.listMapProg f as).eval = as.map fun a ↦ (f a).eval := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [ih]

/-- Uniform elementwise cost bound for `FieldProg.listMapProg`. -/
theorem FieldProg.cost_listMapProg_le {F : Type u} [Field F] [DecidableEq F] {α : Type v}
    {β : Type w} (f : α → FieldProg F β) (as : List α) (B : ℕ)
    (hB : ∀ a ∈ as, (f a).cost ≤ B) :
    (FieldProg.listMapProg f as).cost ≤ as.length * B := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [FieldProg.listMapProg_cons, FieldProg.cost_bind, FieldProg.cost_map,
      List.length_cons]
    calc (f a).cost + (FieldProg.listMapProg f as).cost
        ≤ B + as.length * B :=
          Nat.add_le_add (hB a List.mem_cons_self)
            (ih fun x hx ↦ hB x (List.mem_cons_of_mem a hx))
      _ = (as.length + 1) * B := by ring

/-! ### Bit-Complexity Bridge over Finite Fields -/

/-- Bit-length `(⌈log₂ |F|⌉ + 1)` of elements of a finite field `F`. -/
def fieldBitLen (F : Type u) [Fintype F] : ℕ :=
  Nat.clog 2 (Fintype.card F) + 1

theorem fieldBitLen_def (F : Type u) [Fintype F] :
    fieldBitLen F = Nat.clog 2 (Fintype.card F) + 1 := by
  rfl

/-- Positivity of `fieldBitLen F`. -/
theorem fieldBitLen_pos (F : Type u) [Fintype F] : 0 < fieldBitLen F :=
  Nat.succ_pos _

/-- Bit-operation cost bound of a deterministic field program `p` over a finite field `F`,
accounting `(fieldBitLen F) ^ 2` bit operations per elementary field operation. -/
def FieldProg.bitCost {F : Type u} [Field F] [Fintype F] [DecidableEq F] {α : Type v}
    (p : FieldProg F α) : ℕ :=
  (p.cost + 1) * (fieldBitLen F) ^ 2

theorem FieldProg.bitCost_def {F : Type u} [Field F] [Fintype F] [DecidableEq F] {α : Type v}
    (p : FieldProg F α) : p.bitCost = (p.cost + 1) * (fieldBitLen F) ^ 2 := by
  rfl

/-- Bounding `FieldProg.bitCost` from an upper bound on `FieldProg.cost`. -/
theorem FieldProg.bitCost_le_of_cost_le {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    {α : Type v} (p : FieldProg F α) {B : ℕ} (hB : p.cost ≤ B) :
    p.bitCost ≤ (B + 1) * (fieldBitLen F) ^ 2 :=
  Nat.mul_le_mul_right _ (Nat.add_le_add_right hB 1)

/-- Deterministic fold over `0, 1, ..., n - 1` inside `FieldProg F`. -/
def FieldProg.rangeFoldProg {F : Type u} {α : Type v} :
    ℕ → (ℕ → α → FieldProg F α) → α → FieldProg F α
  | 0, _, init => .pure init
  | k + 1, f, init => (FieldProg.rangeFoldProg k f init).bind (f k)

@[simp]
theorem FieldProg.rangeFoldProg_zero {F : Type u} {α : Type v}
    (f : ℕ → α → FieldProg F α) (init : α) :
    FieldProg.rangeFoldProg 0 f init = .pure init := by
  rfl

@[simp]
theorem FieldProg.rangeFoldProg_succ {F : Type u} {α : Type v} (k : ℕ)
    (f : ℕ → α → FieldProg F α) (init : α) :
    FieldProg.rangeFoldProg (k + 1) f init =
      (FieldProg.rangeFoldProg k f init).bind (f k) := by
  rfl

/-- Invariant-preserving cost bound for `FieldProg.rangeFoldProg`. -/
theorem FieldProg.cost_rangeFoldProg_le_of_inv {F : Type u} [Field F] [DecidableEq F]
    {α : Type v} (P : α → Prop) (n : ℕ) (f : ℕ → α → FieldProg F α) (init : α) (B : ℕ)
    (hinit : P init)
    (hstep : ∀ k < n, ∀ a, P a → P (f k a).eval ∧ (f k a).cost ≤ B) :
    P (FieldProg.rangeFoldProg n f init).eval ∧
      (FieldProg.rangeFoldProg n f init).cost ≤ n * B := by
  induction n with
  | zero => simp [hinit]
  | succ k ih =>
    obtain ⟨hPk, hck⟩ := ih fun j hj a ha ↦ hstep j (Nat.lt_succ_of_lt hj) a ha
    obtain ⟨hPnext, hcnext⟩ := hstep k (Nat.lt_succ_self k) _ hPk
    refine ⟨by simpa using hPnext, ?_⟩
    simp only [FieldProg.rangeFoldProg_succ, FieldProg.cost_bind]
    calc (FieldProg.rangeFoldProg k f init).cost +
          (f k (FieldProg.rangeFoldProg k f init).eval).cost
        ≤ k * B + B := Nat.add_le_add hck hcnext
      _ = (k + 1) * B := by ring

/-! ### Dense Coefficient Assembly Helpers -/

/-- Assembles a univariate polynomial over `R` from its ascending list of coefficients
`[c₀, c₁, ...]`. -/
noncomputable def polyOfList {R : Type*} [Semiring R] : List R → R[X]
  | [] => 0
  | c :: cs => Polynomial.C c + Polynomial.X * polyOfList cs

@[simp]
theorem polyOfList_nil {R : Type*} [Semiring R] : polyOfList ([] : List R) = 0 := by
  rfl

@[simp]
theorem polyOfList_cons {R : Type*} [Semiring R] (c : R) (cs : List R) :
    polyOfList (c :: cs) = Polynomial.C c + Polynomial.X * polyOfList cs := by
  rfl

/-- The `i`-th coefficient of `polyOfList cs` equals `cs.getD i 0`. -/
theorem coeff_polyOfList {R : Type*} [Semiring R] (cs : List R) (i : ℕ) :
    (polyOfList cs).coeff i = cs.getD i 0 := by
  induction cs generalizing i with
  | nil => simp
  | cons c cs ih =>
    cases i with
    | zero => simp
    | succ j => simp [coeff_X_mul, ih j]

/-- Degree bound for `polyOfList cs` from `cs.length ≤ d + 1`. -/
theorem natDegree_polyOfList_le {R : Type*} [Semiring R] (cs : List R) {d : ℕ}
    (hlen : cs.length ≤ d + 1) : (polyOfList cs).natDegree ≤ d := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
  rw [coeff_polyOfList, List.getD_eq_getElem?_getD,
    List.getElem?_eq_none (by omega), Option.getD_none]

/-- A list of `n` zeros assembles to the zero polynomial. -/
theorem polyOfList_replicate_zero {R : Type*} [Semiring R] (n : ℕ) :
    polyOfList (List.replicate n (0 : R)) = 0 := by
  ext i
  rw [coeff_polyOfList, coeff_zero, List.getD_eq_getElem?_getD]
  by_cases hi : i < n
  · simp [hi]
  · rw [List.getElem?_eq_none (by simp; omega), Option.getD_none]

/-- Incrementing entry `k` of `cs` by `δ` adds `monomial k δ` to `polyOfList cs`. -/
theorem polyOfList_set_add {R : Type*} [Semiring R] (cs : List R) (k : ℕ) (δ : R)
    (hk : k < cs.length) :
    polyOfList (cs.set k (cs.getD k 0 + δ)) = polyOfList cs + Polynomial.monomial k δ := by
  ext m
  rw [coeff_polyOfList, coeff_add, coeff_polyOfList, coeff_monomial]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hkm : k = m
  · subst hkm
    simp [hk]
  · simp [hkm]

/-- Assembling the first `d + 1` coefficients of `p` recovers `p` when `p.natDegree ≤ d`. -/
theorem polyOfList_map_coeff {R : Type*} [Semiring R] (p : R[X]) (d : ℕ)
    (hp : p.natDegree ≤ d) :
    polyOfList ((List.range (d + 1)).map p.coeff) = p := by
  ext i
  rw [coeff_polyOfList, List.getD_eq_getElem?_getD]
  by_cases hi : i < d + 1
  · simp [hi]
  · rw [List.getElem?_eq_none (by simp; omega), Option.getD_none,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

/-! ### Deterministic Univariate Polynomial Arithmetic over `F[X]` -/

private def hornerAux {F : Type u} (f : ℕ → F) (x : F) : ℕ → F → FieldProg F F
  | 0, acc => .pure acc
  | k + 1, acc =>
      (FieldProg.mulOp acc x).bind fun prod ↦
        (FieldProg.addOp prod (f k)).bind fun acc' ↦ hornerAux f x k acc'

private theorem eval_hornerAux {F : Type u} [Field F] [DecidableEq F] (f : ℕ → F) (x : F)
    (k : ℕ) (acc : F) :
    (hornerAux f x k acc).eval = acc * x ^ k + ∑ i ∈ Finset.range k, f i * x ^ i := by
  induction k generalizing acc with
  | zero => simp [hornerAux]
  | succ k ih =>
    simp only [hornerAux, FieldProg.eval_bind, FieldProg.eval_mulOp, FieldProg.eval_addOp, ih,
      Finset.sum_range_succ, pow_succ]
    ring

private theorem cost_hornerAux {F : Type u} [Field F] [DecidableEq F] (f : ℕ → F) (x : F)
    (k : ℕ) (acc : F) : (hornerAux f x k acc).cost = 2 * k := by
  induction k generalizing acc with
  | zero => simp [hornerAux]
  | succ k ih =>
    simp only [hornerAux, FieldProg.cost_bind, FieldProg.cost_mulOp, FieldProg.eval_mulOp,
      FieldProg.cost_addOp, FieldProg.eval_addOp, ih]
    ring

/-- Deterministic univariate polynomial evaluation `p.eval x` via Horner's method for
`p.natDegree ≤ d`. -/
noncomputable def polyEvalProg {F : Type u} [Field F] (p : F[X]) (x : F) (d : ℕ) :
    FieldProg F F :=
  hornerAux p.coeff x d (p.coeff d)

/-- Correctness of `polyEvalProg` when `p.natDegree ≤ d`. -/
theorem eval_polyEvalProg {F : Type u} [Field F] [DecidableEq F] (p : F[X]) (x : F) (d : ℕ)
    (hd : p.natDegree ≤ d) : (polyEvalProg p x d).eval = p.eval x := by
  rw [polyEvalProg, eval_hornerAux, add_comm, ← Finset.sum_range_succ,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd)]

/-- Horner evaluation `polyEvalProg p x d` uses at most `2 * (d + 1)` field operations. -/
theorem cost_polyEvalProg {F : Type u} [Field F] [DecidableEq F] (p : F[X]) (x : F) (d : ℕ) :
    (polyEvalProg p x d).cost ≤ 2 * (d + 1) := by
  rw [polyEvalProg, cost_hornerAux]
  omega

/-- Deterministic univariate polynomial addition `p + q` for `p.natDegree ≤ d`,
`q.natDegree ≤ d`. -/
noncomputable def polyAddProg {F : Type u} [Field F] (p q : F[X]) (d : ℕ) :
    FieldProg F F[X] :=
  (FieldProg.listMapProg (fun i ↦ FieldProg.addOp (p.coeff i) (q.coeff i))
    (List.range (d + 1))).map polyOfList

/-- Correctness of `polyAddProg` when `p.natDegree ≤ d` and `q.natDegree ≤ d`. -/
theorem eval_polyAddProg {F : Type u} [Field F] [DecidableEq F] (p q : F[X]) (d : ℕ)
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    (polyAddProg p q d).eval = p + q := by
  simp only [polyAddProg, FieldProg.eval_map, FieldProg.eval_listMapProg, FieldProg.eval_addOp]
  ext i
  rw [coeff_polyOfList, coeff_add, List.getD_eq_getElem?_getD]
  by_cases hi : i < d + 1
  · simp [hi]
  · rw [List.getElem?_eq_none (by simp; omega), Option.getD_none,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), add_zero]

/-- Coefficientwise addition `polyAddProg p q d` uses at most `d + 1` field operations. -/
theorem cost_polyAddProg {F : Type u} [Field F] [DecidableEq F] (p q : F[X]) (d : ℕ) :
    (polyAddProg p q d).cost ≤ d + 1 := by
  simpa [polyAddProg] using
    FieldProg.cost_listMapProg_le
      (fun i ↦ FieldProg.addOp (p.coeff i) (q.coeff i)) (List.range (d + 1)) 1
      (fun _ _ ↦ le_rfl)

/-- Deterministic univariate polynomial subtraction `p - q` for `p.natDegree ≤ d`,
`q.natDegree ≤ d`. -/
noncomputable def polySubProg {F : Type u} [Field F] (p q : F[X]) (d : ℕ) :
    FieldProg F F[X] :=
  (FieldProg.listMapProg (fun i ↦ FieldProg.subOp (p.coeff i) (q.coeff i))
    (List.range (d + 1))).map polyOfList

/-- Correctness of `polySubProg` when `p.natDegree ≤ d` and `q.natDegree ≤ d`. -/
theorem eval_polySubProg {F : Type u} [Field F] [DecidableEq F] (p q : F[X]) (d : ℕ)
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    (polySubProg p q d).eval = p - q := by
  simp only [polySubProg, FieldProg.eval_map, FieldProg.eval_listMapProg, FieldProg.eval_subOp]
  ext i
  rw [coeff_polyOfList, coeff_sub, List.getD_eq_getElem?_getD]
  by_cases hi : i < d + 1
  · simp [hi]
  · rw [List.getElem?_eq_none (by simp; omega), Option.getD_none,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]

/-- Coefficientwise subtraction `polySubProg p q d` uses at most `d + 1` field operations. -/
theorem cost_polySubProg {F : Type u} [Field F] [DecidableEq F] (p q : F[X]) (d : ℕ) :
    (polySubProg p q d).cost ≤ d + 1 := by
  simpa [polySubProg] using
    FieldProg.cost_listMapProg_le
      (fun i ↦ FieldProg.subOp (p.coeff i) (q.coeff i)) (List.range (d + 1)) 1
      (fun _ _ ↦ le_rfl)

/-- Deterministic scalar multiplication `C c * p` on `F[X]` for `p.natDegree ≤ d`. -/
noncomputable def polySmulProg {F : Type u} [Field F] (c : F) (p : F[X]) (d : ℕ) :
    FieldProg F F[X] :=
  (FieldProg.listMapProg (fun i ↦ FieldProg.mulOp c (p.coeff i))
    (List.range (d + 1))).map polyOfList

/-- Correctness of `polySmulProg` when `p.natDegree ≤ d`. -/
theorem eval_polySmulProg {F : Type u} [Field F] [DecidableEq F] (c : F) (p : F[X]) (d : ℕ)
    (hp : p.natDegree ≤ d) :
    (polySmulProg c p d).eval = Polynomial.C c * p := by
  simp only [polySmulProg, FieldProg.eval_map, FieldProg.eval_listMapProg, FieldProg.eval_mulOp]
  ext i
  rw [coeff_polyOfList, coeff_C_mul, List.getD_eq_getElem?_getD]
  by_cases hi : i < d + 1
  · simp [hi]
  · rw [List.getElem?_eq_none (by simp; omega), Option.getD_none,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

/-- Scalar multiplication `polySmulProg c p d` uses at most `d + 1` field operations. -/
theorem cost_polySmulProg {F : Type u} [Field F] [DecidableEq F] (c : F) (p : F[X]) (d : ℕ) :
    (polySmulProg c p d).cost ≤ d + 1 := by
  simpa [polySmulProg] using
    FieldProg.cost_listMapProg_le
      (fun i ↦ FieldProg.mulOp c (p.coeff i)) (List.range (d + 1)) 1
      (fun _ _ ↦ le_rfl)

private noncomputable def polyMulInnerStep {F : Type u} [Field F] (p q : F[X]) (i j : ℕ)
    (cs : List F) : FieldProg F (List F) :=
  (FieldProg.mulOp (p.coeff i) (q.coeff j)).bind fun prod ↦
    (FieldProg.addOp (cs.getD (i + j) 0) prod).map fun upd ↦ cs.set (i + j) upd

private noncomputable def polyMulInner {F : Type u} [Field F] (p q : F[X]) (d₂ i : ℕ)
    (cs : List F) : FieldProg F (List F) :=
  FieldProg.rangeFoldProg (d₂ + 1) (polyMulInnerStep p q i) cs

private theorem polyMulInner_spec {F : Type u} [Field F] [DecidableEq F] (p q : F[X])
    (d₁ d₂ i : ℕ) (hi : i ≤ d₁) (cs : List F) (hlen : cs.length = d₁ + d₂ + 1) :
    (polyMulInner p q d₂ i cs).eval.length = d₁ + d₂ + 1 ∧
      polyOfList (polyMulInner p q d₂ i cs).eval =
        polyOfList cs +
          ∑ j ∈ Finset.range (d₂ + 1),
            Polynomial.monomial (i + j) (p.coeff i * q.coeff j) ∧
      (polyMulInner p q d₂ i cs).cost ≤ 2 * (d₂ + 1) := by
  suffices ∀ m ≤ d₂ + 1,
      (FieldProg.rangeFoldProg m (polyMulInnerStep p q i) cs).eval.length = d₁ + d₂ + 1 ∧
        polyOfList (FieldProg.rangeFoldProg m (polyMulInnerStep p q i) cs).eval =
          polyOfList cs +
            ∑ j ∈ Finset.range m, Polynomial.monomial (i + j) (p.coeff i * q.coeff j) ∧
        (FieldProg.rangeFoldProg m (polyMulInnerStep p q i) cs).cost ≤ 2 * m by
    exact this (d₂ + 1) le_rfl
  intro m hm
  induction m with
  | zero => simp [hlen]
  | succ k ih =>
    obtain ⟨hlenk, hpolyk, hcostk⟩ := ih (Nat.le_of_succ_le hm)
    set csk := (FieldProg.rangeFoldProg k (polyMulInnerStep p q i) cs).eval
    have hik : i + k < csk.length := by omega
    refine ⟨?_, ?_, ?_⟩
    · simp only [FieldProg.rangeFoldProg_succ, FieldProg.eval_bind, polyMulInnerStep,
        FieldProg.eval_mulOp, FieldProg.eval_map, FieldProg.eval_addOp, List.length_set]
      exact hlenk
    · simp only [FieldProg.rangeFoldProg_succ, polyMulInnerStep, FieldProg.eval_bind,
        FieldProg.eval_mulOp, FieldProg.eval_map, FieldProg.eval_addOp]
      rw [polyOfList_set_add csk (i + k) _ hik, hpolyk, Finset.sum_range_succ, add_assoc]
    · simp only [FieldProg.rangeFoldProg_succ, FieldProg.cost_bind, polyMulInnerStep,
        FieldProg.cost_mulOp, FieldProg.eval_mulOp, FieldProg.cost_map, FieldProg.cost_addOp]
      omega

/-- Deterministic univariate polynomial multiplication `p * q` via convolution for
`p.natDegree ≤ d₁`, `q.natDegree ≤ d₂`. -/
noncomputable def polyMulProg {F : Type u} [Field F] (p q : F[X]) (d₁ d₂ : ℕ) :
    FieldProg F F[X] :=
  (FieldProg.rangeFoldProg (d₁ + 1) (polyMulInner p q d₂)
    (List.replicate (d₁ + d₂ + 1) 0)).map polyOfList

/-- Correctness of `polyMulProg` when `p.natDegree ≤ d₁` and `q.natDegree ≤ d₂`. -/
theorem eval_polyMulProg {F : Type u} [Field F] [DecidableEq F] (p q : F[X]) (d₁ d₂ : ℕ)
    (hp : p.natDegree ≤ d₁) (hq : q.natDegree ≤ d₂) :
    (polyMulProg p q d₁ d₂).eval = p * q := by
  have houter : ∀ m ≤ d₁ + 1,
      (FieldProg.rangeFoldProg m (polyMulInner p q d₂)
          (List.replicate (d₁ + d₂ + 1) 0)).eval.length = d₁ + d₂ + 1 ∧
        polyOfList (FieldProg.rangeFoldProg m (polyMulInner p q d₂)
            (List.replicate (d₁ + d₂ + 1) 0)).eval =
          ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range (d₂ + 1),
            Polynomial.monomial (i + j) (p.coeff i * q.coeff j) := by
    intro m hm
    induction m with
    | zero => simp [polyOfList_replicate_zero]
    | succ i ih =>
      obtain ⟨hleni, hpolyi⟩ := ih (Nat.le_of_succ_le hm)
      obtain ⟨hlen', hpoly', _⟩ :=
        polyMulInner_spec p q d₁ d₂ i (by omega) _ hleni
      refine ⟨by simpa using hlen', ?_⟩
      simp only [FieldProg.rangeFoldProg_succ, FieldProg.eval_bind]
      rw [hpoly', hpolyi, ← Finset.sum_range_succ]
  simp only [polyMulProg, FieldProg.eval_map, (houter (d₁ + 1) le_rfl).2]
  conv_rhs =>
    rw [Polynomial.as_sum_range' p (d₁ + 1) (Nat.lt_succ_of_le hp),
      Polynomial.as_sum_range' q (d₂ + 1) (Nat.lt_succ_of_le hq), Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.monomial_mul_monomial]

/-- Convolution multiplication `polyMulProg p q d₁ d₂` uses at most `2 * (d₁ + 1) * (d₂ + 1)`
field operations. -/
theorem cost_polyMulProg {F : Type u} [Field F] [DecidableEq F] (p q : F[X]) (d₁ d₂ : ℕ) :
    (polyMulProg p q d₁ d₂).cost ≤ 2 * (d₁ + 1) * (d₂ + 1) := by
  simp only [polyMulProg, FieldProg.cost_map]
  have h := FieldProg.cost_rangeFoldProg_le_of_inv
    (fun cs : List F ↦ cs.length = d₁ + d₂ + 1) (d₁ + 1) (polyMulInner p q d₂)
    (List.replicate (d₁ + d₂ + 1) 0) (2 * (d₂ + 1)) (by simp)
    (fun i hi cs hlen ↦ by
      obtain ⟨h1, _, h3⟩ := polyMulInner_spec p q d₁ d₂ i (by omega) cs hlen
      exact ⟨h1, h3⟩)
  linarith [h.2]

end Papers.arxiv_2511_05176
