module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Umans, Siki Wang, "A number-theoretic
   conjecture implying faster algorithms for polynomial factorization and integer
   factorization", arXiv:2511.10851, https://arxiv.org/abs/2511.10851. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Structured Algebraic and Arithmetic Computation Model for `arXiv:2511.10851`

This module develops the universe-polymorphic parametric higher-order abstract syntax (PHOAS) model
of structured deterministic and randomized algebraic and arithmetic computation programs over an
ambient field `R : Type u` used throughout `Papers.arxiv_2511_10851`, together with dynamic
bit-operation cost semantics, quasi-linear and Kedlaya–Umans modular-composition cost schedules,
zero-cost soundness metatheorems, and fair-coin acceptance probability interfaces under standard
Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2511_10851.Computability

open Polynomial
open scoped BigOperators

universe u v w

/-! ### Value types, semantic carriers, and host equivalences -/

/-- Value types for structured algebraic and arithmetic computation programs. -/
inductive ValTy : Type where
  /-- The unit value type. -/ | unit : ValTy
  /-- The Boolean value type. -/ | bool : ValTy
  /-- The natural-number value type. -/ | nat : ValTy
  /-- The integer value type. -/ | int : ValTy
  /-- Univariate polynomials over the base ring. -/ | poly : ValTy
  /-- Binary Cartesian product of value types. -/ | prod : ValTy → ValTy → ValTy
  /-- Finite lists and arrays over a value type. -/ | list : ValTy → ValTy
  deriving DecidableEq, Repr

/-- Universe-uniform semantic carrier in `Type u` associated to a `ValTy` over `R : Type u`. -/
@[reducible]
def ValTy.Sem (R : Type u) [Semiring R] : ValTy → Type u
  | .unit => PUnit.{u + 1}
  | .bool => ULift.{u} Bool
  | .nat => ULift.{u} ℕ
  | .int => ULift.{u} ℤ
  | .poly => R[X]
  | .prod a b => ValTy.Sem R a × ValTy.Sem R b
  | .list a => List (ValTy.Sem R a)

/-- Typeclass associating a `ValTy` over `R` to its canonical idiomatic host Lean type `α`. -/
class AlgType (R : Type u) [Semiring R] (t : ValTy) (α : outParam (Type v)) where
  /-- Canonical equivalence between the host type `α` and the semantic carrier `ValTy.Sem R t`. -/
  toSem : α ≃ ValTy.Sem R t

/-- Equivalence between `Unit` and `PUnit.{u + 1}` with `@[simp]` projections. -/
def unitSemEquiv : Unit ≃ PUnit.{u + 1} :=
  ⟨fun _ ↦ PUnit.unit, fun _ ↦ (), fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp] theorem unitSemEquiv_apply (x : Unit) : unitSemEquiv.{u} x = PUnit.unit := rfl
@[simp] theorem unitSemEquiv_symm_apply (x : PUnit.{u + 1}) : unitSemEquiv.{u}.symm x = () := rfl

/-- Equivalence induced on `List` by an elementwise equivalence `α ≃ β`. -/
def listMapEquiv {α : Type u} {β : Type v} (e : α ≃ β) : List α ≃ List β :=
  ⟨List.map e, List.map e.symm, fun xs ↦ by simp [Function.comp_def],
    fun ys ↦ by simp [Function.comp_def]⟩

@[simp] theorem listMapEquiv_apply {α : Type u} {β : Type v} (e : α ≃ β) (xs : List α) :
    listMapEquiv e xs = xs.map e := rfl
@[simp] theorem listMapEquiv_symm_apply {α : Type u} {β : Type v} (e : α ≃ β) (ys : List β) :
    (listMapEquiv e).symm ys = ys.map e.symm := rfl

/-- Host equivalence between `Unit` and `ValTy.Sem R .unit`. -/
instance instAlgTypeUnit (R : Type u) [Semiring R] : AlgType R .unit Unit := ⟨unitSemEquiv.{u}⟩
/-- Host equivalence between `Bool` and `ValTy.Sem R .bool`. -/
instance instAlgTypeBool (R : Type u) [Semiring R] : AlgType R .bool Bool := ⟨Equiv.ulift.symm⟩
/-- Host equivalence between `ℕ` and `ValTy.Sem R .nat`. -/
instance instAlgTypeNat (R : Type u) [Semiring R] : AlgType R .nat ℕ := ⟨Equiv.ulift.symm⟩
/-- Host equivalence between `ℤ` and `ValTy.Sem R .int`. -/
instance instAlgTypeInt (R : Type u) [Semiring R] : AlgType R .int ℤ := ⟨Equiv.ulift.symm⟩
/-- Host equivalence between `R[X]` and `ValTy.Sem R .poly`. -/
instance instAlgTypePoly (R : Type u) [Semiring R] : AlgType R .poly R[X] := ⟨Equiv.refl R[X]⟩

/-- Host equivalence for binary product types `α × β`. -/
instance instAlgTypeProd (R : Type u) [Semiring R] {a b : ValTy} {α : Type v} {β : Type w}
    [AlgType R a α] [AlgType R b β] : AlgType R (.prod a b) (α × β) :=
  ⟨Equiv.prodCongr (AlgType.toSem (R := R) (t := a)) (AlgType.toSem (R := R) (t := b))⟩

/-- Host equivalence for list types `List α`. -/
instance instAlgTypeList (R : Type u) [Semiring R] {a : ValTy} {α : Type v} [AlgType R a α] :
    AlgType R (.list a) (List α) :=
  ⟨listMapEquiv (AlgType.toSem (R := R) (t := a))⟩

@[simp] theorem AlgType.toSem_unit (R : Type u) [Semiring R] :
    AlgType.toSem (R := R) (t := .unit) (α := Unit) = unitSemEquiv.{u} := rfl
@[simp] theorem AlgType.toSem_bool (R : Type u) [Semiring R] :
    AlgType.toSem (R := R) (t := .bool) (α := Bool) = Equiv.ulift.symm := rfl
@[simp] theorem AlgType.toSem_nat (R : Type u) [Semiring R] :
    AlgType.toSem (R := R) (t := .nat) (α := ℕ) = Equiv.ulift.symm := rfl
@[simp] theorem AlgType.toSem_int (R : Type u) [Semiring R] :
    AlgType.toSem (R := R) (t := .int) (α := ℤ) = Equiv.ulift.symm := rfl
@[simp] theorem AlgType.toSem_poly (R : Type u) [Semiring R] :
    AlgType.toSem (R := R) (t := .poly) (α := R[X]) = Equiv.refl R[X] := rfl
@[simp] theorem AlgType.toSem_prod (R : Type u) [Semiring R] {a b : ValTy} {α : Type v}
    {β : Type w} [AlgType R a α] [AlgType R b β] :
    AlgType.toSem (R := R) (t := .prod a b) (α := α × β) =
      Equiv.prodCongr (AlgType.toSem (R := R) (t := a)) (AlgType.toSem (R := R) (t := b)) := rfl
@[simp] theorem AlgType.toSem_list (R : Type u) [Semiring R] {a : ValTy} {α : Type v}
    [AlgType R a α] :
    AlgType.toSem (R := R) (t := .list a) (α := List α) =
      listMapEquiv (AlgType.toSem (R := R) (t := a)) := rfl

/-! ### Bit-length, primitive cost schedules, and normalized monic polynomial GCD -/

/-- Binary bit-length `⌊log₂ n⌋ + 1` of a natural number `n` (with `bitLen 0 = 1`). -/
def bitLen (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- Unfolding identity for `bitLen`. -/
theorem bitLen_def (n : ℕ) : bitLen n = Nat.log 2 n + 1 := rfl
@[simp] theorem bitLen_zero : bitLen 0 = 1 := by simp [bitLen]
@[simp] theorem bitLen_one : bitLen 1 = 1 := by simp [bitLen]

/-- Every natural number has strictly positive binary bit-length. -/
@[simp] theorem bitLen_pos (n : ℕ) : 0 < bitLen n := Nat.succ_pos _

/-- Monotonicity of `bitLen`. -/
theorem bitLen_mono {m n : ℕ} (h : m ≤ n) : bitLen m ≤ bitLen n :=
  Nat.add_le_add_right (Nat.log_mono_right h) 1

/-- Quasi-linear bit-operation cost `L · (bitLen L)²` for fast integer operations. -/
def fastIntOpCost (a b : ℕ) : ℕ :=
  let L := max (bitLen a) (bitLen b)
  L * (bitLen L) ^ 2

/-- Unfolding identity for `fastIntOpCost`. -/
theorem fastIntOpCost_def (a b : ℕ) :
    fastIntOpCost a b = max (bitLen a) (bitLen b) * (bitLen (max (bitLen a) (bitLen b))) ^ 2 := rfl

/-- Fast integer operation cost is strictly positive on all inputs. -/
@[simp] theorem fastIntOpCost_pos (a b : ℕ) : 0 < fastIntOpCost a b :=
  Nat.mul_pos (lt_of_lt_of_le (bitLen_pos a) (le_max_left _ _)) (pow_pos (bitLen_pos _) 2)

/-- Coefficient-count degree size `p.natDegree + 1` of a univariate polynomial `p`. -/
def degSize {R : Type u} [Semiring R] (p : R[X]) : ℕ := p.natDegree + 1

/-- Unfolding identity for `degSize`. -/
theorem degSize_def {R : Type u} [Semiring R] (p : R[X]) : degSize p = p.natDegree + 1 := rfl
@[simp] theorem degSize_zero {R : Type u} [Semiring R] : degSize (0 : R[X]) = 1 := by simp [degSize]

/-- Polynomial degree size is strictly positive for every polynomial. -/
@[simp] theorem degSize_pos {R : Type u} [Semiring R] (p : R[X]) : 0 < degSize p := Nat.succ_pos _

/-- Quasi-linear bit-operation cost `D · (bitLen D)² · qBits²` for univariate polynomial ops. -/
def fastPolyOpCost (D qBits : ℕ) : ℕ := D * (bitLen D) ^ 2 * qBits ^ 2

/-- Unfolding identity for `fastPolyOpCost`. -/
theorem fastPolyOpCost_def (D qBits : ℕ) :
    fastPolyOpCost D qBits = D * (bitLen D) ^ 2 * qBits ^ 2 := rfl

/-- Monotonicity of `fastPolyOpCost` in both arguments. -/
theorem fastPolyOpCost_mono {D₁ D₂ q₁ q₂ : ℕ} (hD : D₁ ≤ D₂) (hq : q₁ ≤ q₂) :
    fastPolyOpCost D₁ q₁ ≤ fastPolyOpCost D₂ q₂ :=
  Nat.mul_le_mul (Nat.mul_le_mul hD (Nat.pow_le_pow_left (bitLen_mono hD) 2))
    (Nat.pow_le_pow_left hq 2)

/-- `fastPolyOpCost D qBits` is strictly positive whenever `0 < D` and `0 < qBits`. -/
theorem fastPolyOpCost_pos {D qBits : ℕ} (hD : 0 < D) (hq : 0 < qBits) :
    0 < fastPolyOpCost D qBits :=
  Nat.mul_pos (Nat.mul_pos hD (pow_pos (bitLen_pos D) 2)) (pow_pos hq 2)

/-- Quasi-linear modular-composition cost schedule `D · (bitLen D)² · qBits²`. -/
def quasiLinearMcCost (D qBits : ℕ) : ℕ := D * (bitLen D) ^ 2 * qBits ^ 2

/-- Unfolding identity for `quasiLinearMcCost`. -/
theorem quasiLinearMcCost_def (D qBits : ℕ) :
    quasiLinearMcCost D qBits = D * (bitLen D) ^ 2 * qBits ^ 2 := rfl

/-- Positivity of `quasiLinearMcCost` on positive degree and field bit-size parameters. -/
theorem quasiLinearMcCost_pos {D qBits : ℕ} (hD : 0 < D) (hq : 0 < qBits) :
    0 < quasiLinearMcCost D qBits :=
  fastPolyOpCost_pos hD hq

/-- Kedlaya–Umans modular-composition cost schedule `max 1 ⌈D^(1 + ε)⌉₊ · qBits²`. -/
noncomputable def kuMcCost (ε : ℝ) (D qBits : ℕ) : ℕ := max 1 ⌈(D : ℝ) ^ (1 + ε)⌉₊ * qBits ^ 2

/-- Unfolding identity for `kuMcCost`. -/
theorem kuMcCost_def (ε : ℝ) (D qBits : ℕ) :
    kuMcCost ε D qBits = max 1 ⌈(D : ℝ) ^ (1 + ε)⌉₊ * qBits ^ 2 := rfl

/-- Positivity of `kuMcCost` whenever `0 < qBits`. -/
theorem kuMcCost_pos (ε : ℝ) (D : ℕ) {qBits : ℕ} (hq : 0 < qBits) : 0 < kuMcCost ε D qBits :=
  Nat.mul_pos (lt_of_lt_of_le Nat.one_pos (le_max_left 1 _)) (pow_pos hq 2)

/-- Normalized monic greatest common divisor of two polynomials over `R` (`0` when `p = q = 0`). -/
noncomputable def monicGcd {R : Type u} [Field R] (p q : R[X]) : R[X] :=
  let _ : DecidableEq R[X] := Classical.typeDecidableEq R[X]
  let g := EuclideanDomain.gcd p q
  g * C g.leadingCoeff⁻¹

@[simp] theorem monicGcd_zero_zero {R : Type u} [Field R] : monicGcd (0 : R[X]) 0 = 0 := by
  simp [monicGcd]

/-- `monicGcd p q` is associated to `EuclideanDomain.gcd p q` for all `p, q ∈ R[X]`. -/
theorem associated_monicGcd_gcd {R : Type u} [Field R] [inst : DecidableEq R[X]] (p q : R[X]) :
    Associated (monicGcd p q) (EuclideanDomain.gcd p q) := by
  have hinst : inst = Classical.typeDecidableEq R[X] := Subsingleton.elim _ _
  subst hinst
  dsimp only [monicGcd]
  set g := @EuclideanDomain.gcd R[X] _ (Classical.typeDecidableEq R[X]) p q
  by_cases hg : g = 0
  · simp [hg]
  · have hlc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg
    refine ⟨⟨C g.leadingCoeff, C g.leadingCoeff⁻¹,
      by rw [← C_mul, mul_inv_cancel₀ hlc, C_1],
      by rw [← C_mul, inv_mul_cancel₀ hlc, C_1]⟩, ?_⟩
    simp [mul_assoc, ← C_mul, inv_mul_cancel₀ hlc]

/-- `monicGcd p q` divides `p`. -/
theorem monicGcd_dvd_left {R : Type u} [Field R] (p q : R[X]) : monicGcd p q ∣ p := by
  classical
  exact (associated_monicGcd_gcd p q).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_left p q)

/-- `monicGcd p q` divides `q`. -/
theorem monicGcd_dvd_right {R : Type u} [Field R] (p q : R[X]) : monicGcd p q ∣ q := by
  classical
  exact (associated_monicGcd_gcd p q).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_right p q)

/-- Any common divisor of `p` and `q` divides `monicGcd p q`. -/
theorem dvd_monicGcd {R : Type u} [Field R] {r p q : R[X]} (hp : r ∣ p) (hq : r ∣ q) :
    r ∣ monicGcd p q := by
  classical
  exact (associated_monicGcd_gcd p q).dvd_iff_dvd_right.mpr (EuclideanDomain.dvd_gcd hp hq)

/-- Universal divisibility equivalence for `monicGcd`. -/
theorem dvd_monicGcd_iff {R : Type u} [Field R] {r p q : R[X]} :
    r ∣ monicGcd p q ↔ r ∣ p ∧ r ∣ q :=
  ⟨fun h ↦ ⟨h.trans (monicGcd_dvd_left p q), h.trans (monicGcd_dvd_right p q)⟩,
    fun ⟨hp, hq⟩ ↦ dvd_monicGcd hp hq⟩

/-- `monicGcd p q = 0` holds if and only if both `p = 0` and `q = 0`. -/
theorem monicGcd_eq_zero_iff {R : Type u} [Field R] {p q : R[X]} :
    monicGcd p q = 0 ↔ p = 0 ∧ q = 0 := by
  refine ⟨fun h0 ↦ ⟨zero_dvd_iff.mp (h0 ▸ monicGcd_dvd_left p q),
    zero_dvd_iff.mp (h0 ▸ monicGcd_dvd_right p q)⟩, ?_⟩
  rintro ⟨rfl, rfl⟩; exact monicGcd_zero_zero

/-- Whenever `p ≠ 0` or `q ≠ 0`, `monicGcd p q` is monic. -/
theorem monic_monicGcd {R : Type u} [Field R] {p q : R[X]} (h : p ≠ 0 ∨ q ≠ 0) :
    (monicGcd p q).Monic := by
  let _ : DecidableEq R[X] := Classical.typeDecidableEq R[X]
  have hnot : ¬ (p = 0 ∧ q = 0) := fun ⟨hp, hq⟩ ↦ h.elim (fun f ↦ f hp) (fun f ↦ f hq)
  have hgcd : @EuclideanDomain.gcd R[X] _ (Classical.typeDecidableEq R[X]) p q ≠ 0 :=
    fun hg ↦ hnot (EuclideanDomain.gcd_eq_zero_iff.mp hg)
  exact Polynomial.monic_mul_leadingCoeff_inv hgcd

/-! ### PHOAS structured algebraic expressions, evaluation, and dynamic bit-cost -/

/-- Parametric higher-order abstract syntax of structured algebraic and arithmetic expressions. -/
inductive AlgExpr (V : ValTy → Type u) : ValTy → Type u where
  /-- Bound variable reference. -/ | var {t : ValTy} : V t → AlgExpr V t
  /-- Sequential binding. -/
  | letBind {a b : ValTy} : AlgExpr V a → (V a → AlgExpr V b) → AlgExpr V b
  /-- Unit literal. -/ | unitLit : AlgExpr V .unit
  /-- Boolean literal. -/ | boolLit : Bool → AlgExpr V .bool
  /-- Boolean negation. -/ | boolNot : V .bool → AlgExpr V .bool
  /-- Boolean conjunction. -/ | boolAnd : V .bool → V .bool → AlgExpr V .bool
  /-- Boolean disjunction. -/ | boolOr : V .bool → V .bool → AlgExpr V .bool
  /-- Conditional branch. -/ | ite {t : ValTy} : V .bool → AlgExpr V t → AlgExpr V t → AlgExpr V t
  /-- Pair constructor. -/ | pair {a b : ValTy} : V a → V b → AlgExpr V (.prod a b)
  /-- First projection. -/ | fst {a b : ValTy} : V (.prod a b) → AlgExpr V a
  /-- Second projection. -/ | snd {a b : ValTy} : V (.prod a b) → AlgExpr V b
  /-- Empty list. -/ | nil {a : ValTy} : AlgExpr V (.list a)
  /-- List prepend. -/ | cons {a : ValTy} : V a → V (.list a) → AlgExpr V (.list a)
  /-- List length. -/ | listLength {a : ValTy} : V (.list a) → AlgExpr V .nat
  /-- Array read. -/ | listGetD {a : ValTy} : V (.list a) → V .nat → V a → AlgExpr V a
  /-- Array write. -/ | listSet {a : ValTy} : V (.list a) → V .nat → V a → AlgExpr V (.list a)
  /-- List replication. -/ | listReplicate {a : ValTy} : V .nat → V a → AlgExpr V (.list a)
  /-- Concatenation. -/ | listAppend {a : ValTy} : V (.list a) → V (.list a) → AlgExpr V (.list a)
  /-- List reversal. -/ | listReverse {a : ValTy} : V (.list a) → AlgExpr V (.list a)
  /-- List prefix `take`. -/ | listTake {a : ValTy} : V .nat → V (.list a) → AlgExpr V (.list a)
  /-- List suffix `drop`. -/ | listDrop {a : ValTy} : V .nat → V (.list a) → AlgExpr V (.list a)
  /-- Erase at index. -/ | listEraseIdx {a : ValTy} : V (.list a) → V .nat → AlgExpr V (.list a)
  /-- Bounded natural loop `0 .. n - 1`. -/
  | natIter {s : ValTy} : V .nat → V s → (V .nat → V s → AlgExpr V s) → AlgExpr V s
  /-- Left fold over a list. -/
  | listFoldl {a s : ValTy} : V (.list a) → V s → (V s → V a → AlgExpr V s) → AlgExpr V s
  /-- Natural literal. -/ | natLit : ℕ → AlgExpr V .nat
  /-- Natural addition. -/ | natAdd : V .nat → V .nat → AlgExpr V .nat
  /-- Truncated natural subtraction. -/ | natSub : V .nat → V .nat → AlgExpr V .nat
  /-- Natural equality test. -/ | natEq : V .nat → V .nat → AlgExpr V .bool
  /-- Natural strict inequality. -/ | natLt : V .nat → V .nat → AlgExpr V .bool
  /-- Natural non-strict inequality. -/ | natLe : V .nat → V .nat → AlgExpr V .bool
  /-- Natural multiplication. -/ | natMul : V .nat → V .nat → AlgExpr V .nat
  /-- Natural quotient. -/ | natDiv : V .nat → V .nat → AlgExpr V .nat
  /-- Natural remainder. -/ | natMod : V .nat → V .nat → AlgExpr V .nat
  /-- Natural GCD. -/ | natGcd : V .nat → V .nat → AlgExpr V .nat
  /-- Floor base-2 logarithm. -/ | natLog2 : V .nat → AlgExpr V .nat
  /-- Ceiling base-2 logarithm. -/ | natClog2 : V .nat → AlgExpr V .nat
  /-- Integer square root. -/ | natSqrt : V .nat → AlgExpr V .nat
  /-- Coercion `ℕ → ℤ`. -/ | intOfNat : V .nat → AlgExpr V .int
  /-- Absolute value `ℤ → ℕ`. -/ | intNatAbs : V .int → AlgExpr V .nat
  /-- Integer addition. -/ | intAdd : V .int → V .int → AlgExpr V .int
  /-- Integer subtraction. -/ | intSub : V .int → V .int → AlgExpr V .int
  /-- Integer equality test. -/ | intEq : V .int → V .int → AlgExpr V .bool
  /-- Integer strict inequality. -/ | intLt : V .int → V .int → AlgExpr V .bool
  /-- Integer non-strict inequality. -/ | intLe : V .int → V .int → AlgExpr V .bool
  /-- Integer multiplication. -/ | intMul : V .int → V .int → AlgExpr V .int
  /-- Nonnegative residue `z mod d`. -/ | intModNat : V .int → V .nat → AlgExpr V .nat
  /-- Bivariate difference product modulo `d`. -/
  | zmodBivariateDiffProd : V .nat → V (.list .nat) → V (.list .nat) → AlgExpr V .nat
  /-- Base ring cardinality `Nat.card R`. -/ | ringCard : AlgExpr V .nat
  /-- Zero polynomial `0`. -/ | polyZero : AlgExpr V .poly
  /-- Unit polynomial `1`. -/ | polyOne : AlgExpr V .poly
  /-- Indeterminate `X`. -/ | polyX : AlgExpr V .poly
  /-- Polynomial `natDegree`. -/ | polyDeg : V .poly → AlgExpr V .nat
  /-- Polynomial equality test. -/ | polyEq : V .poly → V .poly → AlgExpr V .bool
  /-- Polynomial addition. -/ | polyAdd : V .poly → V .poly → AlgExpr V .poly
  /-- Polynomial subtraction. -/ | polySub : V .poly → V .poly → AlgExpr V .poly
  /-- Polynomial multiplication. -/ | polyMul : V .poly → V .poly → AlgExpr V .poly
  /-- Quotient by monic polynomial. -/ | polyDivByMonic : V .poly → V .poly → AlgExpr V .poly
  /-- Remainder by monic polynomial. -/ | polyModByMonic : V .poly → V .poly → AlgExpr V .poly
  /-- Monic polynomial GCD. -/ | polyMonicGcd : V .poly → V .poly → AlgExpr V .poly
  /-- Modular composition `(f.comp g) %ₘ h`. -/
  | polyModComp : V .poly → V .poly → V .poly → AlgExpr V .poly
  /-- Bivariate difference product modulo `h` in `R[X]`. -/
  | polyQuotBivariateDiffProd : V .poly → V (.list .poly) → V (.list .poly) → AlgExpr V .poly

/-- Classical Boolean truth value of a proposition `P` without `Decidable` binders. -/
noncomputable def propBool (P : Prop) : Bool := by classical exact decide P

@[simp] theorem propBool_eq_true_iff (P : Prop) : propBool P = true ↔ P := by
  classical simp [propBool]
@[simp] theorem propBool_eq_false_iff (P : Prop) : propBool P = false ↔ ¬ P := by
  classical simp [propBool]
@[simp] theorem propBool_true : propBool True = true := by simp
@[simp] theorem propBool_false : propBool False = false := by simp

/-- Iterates `step 0`, `step 1`, ..., `step (n - 1)` starting from `init`. -/
@[simp] def natIterVal {α : Type u} : ℕ → α → (ℕ → α → α) → α
  | 0, init, _ => init
  | n + 1, init, f => f n (natIterVal n init f)

/-- Accumulates `1 + ∑_{i < n} (1 + c i acc_i)` along `natIterVal`. -/
@[simp] def natIterCost {α : Type u} : ℕ → α → (ℕ → α → α) → (ℕ → α → ℕ) → ℕ
  | 0, _, _, _ => 1
  | n + 1, init, f, c => natIterCost n init f c + (1 + c n (natIterVal n init f))

/-- Accumulates `1 + ∑_{x ∈ xs} (1 + c acc x)` along `List.foldl`. -/
@[simp] def listFoldlCost {α : Type u} {β : Type v} :
    List α → β → (β → α → β) → (β → α → ℕ) → ℕ
  | [], _, _, _ => 1
  | x :: xs, init, f, c => (1 + c init x) + listFoldlCost xs (f init x) f c

/-- Bivariate difference product `∏_{s ∈ sPts} ∏_{t ∈ tPts} (s - t)` in `ZMod d`. -/
def zmodBivDiffProd (d : ℕ) (sPts tPts : List ℕ) : ℕ :=
  if d = 0 then 0
  else ((sPts.map fun s ↦ (tPts.map fun t ↦ (s : ZMod d) - (t : ZMod d)).prod).prod).val

/-- Bivariate difference product modulo `h` in `R[X]`. -/
noncomputable def polyQuotBivDiffProd {R : Type u} [CommRing R] (h : R[X])
    (sPolys tPolys : List R[X]) : R[X] :=
  ((sPolys.map fun u ↦ ((tPolys.map fun v ↦ (u - v) %ₘ h).prod) %ₘ h).prod) %ₘ h

/-- Explicit product-modulo-`h` expansion of `polyQuotBivDiffProd`. -/
theorem polyQuotBivDiffProd_eq {R : Type u} [CommRing R] (h : R[X])
    (sPolys tPolys : List R[X]) :
    polyQuotBivDiffProd h sPolys tPolys =
      ((sPolys.map fun u ↦ ((tPolys.map fun v ↦ (u - v) %ₘ h).prod) %ₘ h).prod) %ₘ h := rfl

/-- Denotational semantics of a structured expression `AlgExpr (ValTy.Sem R) t` over `[Field R]`. -/
@[simp] noncomputable def evalExpr (R : Type u) [Field R] :
    ∀ {t : ValTy}, AlgExpr (ValTy.Sem R) t → ValTy.Sem R t
  | _, .var v => v
  | _, .letBind e1 k => evalExpr R (k (evalExpr R e1))
  | _, .unitLit => PUnit.unit
  | _, .boolLit b => ULift.up b
  | _, .boolNot b => ULift.up (!b.down)
  | _, .boolAnd a b => ULift.up (a.down && b.down)
  | _, .boolOr a b => ULift.up (a.down || b.down)
  | _, .ite c eT eF => if c.down then evalExpr R eT else evalExpr R eF
  | _, .pair a b => (a, b)
  | _, .fst p => p.1
  | _, .snd p => p.2
  | _, .nil => []
  | _, .cons x xs => x :: xs
  | _, .listLength xs => ULift.up xs.length
  | _, .listGetD xs i d => xs.getD i.down d
  | _, .listSet xs i v => xs.set i.down v
  | _, .listReplicate n v => List.replicate n.down v
  | _, .listAppend xs ys => xs ++ ys
  | _, .listReverse xs => xs.reverse
  | _, .listTake k xs => xs.take k.down
  | _, .listDrop k xs => xs.drop k.down
  | _, .listEraseIdx xs i => xs.eraseIdx i.down
  | _, .natIter n init step =>
      natIterVal n.down init (fun i acc ↦ evalExpr R (step (ULift.up i) acc))
  | _, .listFoldl xs init step => xs.foldl (fun acc x ↦ evalExpr R (step acc x)) init
  | _, .natLit n => ULift.up n
  | _, .natAdd a b => ULift.up (a.down + b.down)
  | _, .natSub a b => ULift.up (a.down - b.down)
  | _, .natEq a b => ULift.up (decide (a.down = b.down))
  | _, .natLt a b => ULift.up (decide (a.down < b.down))
  | _, .natLe a b => ULift.up (decide (a.down ≤ b.down))
  | _, .natMul a b => ULift.up (a.down * b.down)
  | _, .natDiv a b => ULift.up (a.down / b.down)
  | _, .natMod a b => ULift.up (a.down % b.down)
  | _, .natGcd a b => ULift.up (Nat.gcd a.down b.down)
  | _, .natLog2 a => ULift.up (Nat.log 2 a.down)
  | _, .natClog2 a => ULift.up (Nat.clog 2 a.down)
  | _, .natSqrt a => ULift.up (Nat.sqrt a.down)
  | _, .intOfNat a => ULift.up (a.down : ℤ)
  | _, .intNatAbs z => ULift.up z.down.natAbs
  | _, .intAdd x y => ULift.up (x.down + y.down)
  | _, .intSub x y => ULift.up (x.down - y.down)
  | _, .intEq x y => ULift.up (decide (x.down = y.down))
  | _, .intLt x y => ULift.up (decide (x.down < y.down))
  | _, .intLe x y => ULift.up (decide (x.down ≤ y.down))
  | _, .intMul x y => ULift.up (x.down * y.down)
  | _, .intModNat z d => ULift.up (if d.down = 0 then 0 else (z.down % (d.down : ℤ)).toNat)
  | _, .zmodBivariateDiffProd d sPts tPts =>
      ULift.up (zmodBivDiffProd d.down (sPts.map ULift.down) (tPts.map ULift.down))
  | _, .ringCard => ULift.up (Nat.card R)
  | _, .polyZero => 0
  | _, .polyOne => 1
  | _, .polyX => X
  | _, .polyDeg p => ULift.up p.natDegree
  | _, .polyEq p q => ULift.up (propBool (p = q))
  | _, .polyAdd p q => p + q
  | _, .polySub p q => p - q
  | _, .polyMul p q => p * q
  | _, .polyDivByMonic p q => p /ₘ q
  | _, .polyModByMonic p q => p %ₘ q
  | _, .polyMonicGcd p q => monicGcd p q
  | _, .polyModComp f g h => (f.comp g) %ₘ h
  | _, .polyQuotBivariateDiffProd h sPolys tPolys => polyQuotBivDiffProd h sPolys tPolys

/-- Dynamic bit-operation cost of evaluating `AlgExpr (ValTy.Sem R) t` under `mcCost`. -/
@[simp] noncomputable def bitCostExpr (R : Type u) [Field R] (mcCost : ℕ → ℕ → ℕ) :
    ∀ {t : ValTy}, AlgExpr (ValTy.Sem R) t → ℕ
  | _, .var _ => 0
  | _, .letBind e1 k => bitCostExpr R mcCost e1 + bitCostExpr R mcCost (k (evalExpr R e1))
  | _, .unitLit | _, .boolLit _ | _, .boolNot _ | _, .boolAnd _ _ | _, .boolOr _ _
  | _, .pair _ _ | _, .fst _ | _, .snd _ | _, .nil | _, .cons _ _ | _, .listLength _
  | _, .listGetD _ _ _ | _, .listSet _ _ _ => 1
  | _, .ite c eT eF => 1 + if c.down then bitCostExpr R mcCost eT else bitCostExpr R mcCost eF
  | _, .listReplicate n _ => n.down + 1
  | _, .listAppend xs ys => xs.length + ys.length + 1
  | _, .listReverse xs | _, .listEraseIdx xs _ => xs.length + 1
  | _, .listTake k xs | _, .listDrop k xs => min k.down xs.length + 1
  | _, .natIter n init step =>
      natIterCost n.down init (fun i acc ↦ evalExpr R (step (ULift.up i) acc))
        (fun i acc ↦ bitCostExpr R mcCost (step (ULift.up i) acc))
  | _, .listFoldl xs init step =>
      listFoldlCost xs init (fun acc x ↦ evalExpr R (step acc x))
        (fun acc x ↦ bitCostExpr R mcCost (step acc x))
  | _, .natLit n => bitLen n
  | _, .natAdd a b | _, .natSub a b | _, .natEq a b | _, .natLt a b | _, .natLe a b =>
      max (bitLen a.down) (bitLen b.down)
  | _, .natMul a b | _, .natDiv a b | _, .natMod a b | _, .natGcd a b =>
      fastIntOpCost a.down b.down
  | _, .natLog2 a | _, .natClog2 a | _, .natSqrt a => fastIntOpCost a.down a.down
  | _, .intOfNat a => bitLen a.down
  | _, .intNatAbs z => bitLen z.down.natAbs
  | _, .intAdd x y | _, .intSub x y | _, .intEq x y | _, .intLt x y | _, .intLe x y =>
      max (bitLen x.down.natAbs) (bitLen y.down.natAbs)
  | _, .intMul x y => fastIntOpCost x.down.natAbs y.down.natAbs
  | _, .intModNat z d => fastIntOpCost z.down.natAbs d.down
  | _, .zmodBivariateDiffProd d sPts tPts =>
      let m := sPts.length + tPts.length + 1
      m * (bitLen m) ^ 3 * (bitLen d.down) ^ 2
  | _, .ringCard | _, .polyZero | _, .polyOne | _, .polyX => bitLen (Nat.card R)
  | _, .polyDeg p => degSize p * bitLen (Nat.card R)
  | _, .polyEq p q | _, .polyAdd p q | _, .polySub p q =>
      max (degSize p) (degSize q) * bitLen (Nat.card R)
  | _, .polyMul p q | _, .polyDivByMonic p q | _, .polyModByMonic p q | _, .polyMonicGcd p q =>
      fastPolyOpCost (max (degSize p) (degSize q)) (bitLen (Nat.card R))
  | _, .polyModComp f g h =>
      mcCost (max (degSize f) (max (degSize g) (degSize h))) (bitLen (Nat.card R))
  | _, .polyQuotBivariateDiffProd h sPolys tPolys =>
      let m := sPolys.length + tPolys.length + 1
      let D := ((h :: (sPolys ++ tPolys)).map degSize).foldl max 1
      m * (bitLen m) ^ 3 * fastPolyOpCost D (bitLen (Nat.card R))

/-- `natIterVal` coincides with left-folding over `List.range n`. -/
theorem natIterVal_eq_foldl_range {α : Type u} (n : ℕ) (init : α) (f : ℕ → α → α) :
    natIterVal n init f = (List.range n).foldl (fun acc i ↦ f i acc) init := by
  induction n with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]; rfl

/-- Exact finite-sum expansion of the dynamic bit cost of `AlgExpr.natIter`. -/
theorem bitCostExpr_natIter_eq_sum (R : Type u) [Field R] (mc : ℕ → ℕ → ℕ) {s : ValTy} (n : ℕ)
    (init : ValTy.Sem R s) (step : ValTy.Sem R .nat → ValTy.Sem R s → AlgExpr (ValTy.Sem R) s) :
    bitCostExpr R mc (.natIter (ULift.up n) init step) =
      1 + ∑ i ∈ Finset.range n,
        (1 + bitCostExpr R mc (step (ULift.up i)
          (evalExpr R (.natIter (ULift.up i) init step)))) := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp only [evalExpr, bitCostExpr, natIterCost] at ih ⊢
    rw [Finset.sum_range_succ, ih]; omega

/-- Inductive invariant and uniform step-cost bound for `AlgExpr.natIter`. -/
theorem natIter_invariant_and_bitCost_le (R : Type u) [Field R] (mc : ℕ → ℕ → ℕ) {s : ValTy}
    (n B : ℕ) (init : ValTy.Sem R s)
    (step : ValTy.Sem R .nat → ValTy.Sem R s → AlgExpr (ValTy.Sem R) s)
    (Inv : ℕ → ValTy.Sem R s → Prop) (h0 : Inv 0 init)
    (hstep : ∀ i < n, ∀ acc, Inv i acc →
      Inv (i + 1) (evalExpr R (step (ULift.up i) acc)) ∧
        bitCostExpr R mc (step (ULift.up i) acc) ≤ B) :
    Inv n (evalExpr R (.natIter (ULift.up n) init step)) ∧
      bitCostExpr R mc (.natIter (ULift.up n) init step) ≤ 1 + n * (1 + B) := by
  induction n with
  | zero => exact ⟨h0, by simp⟩
  | succ k ih =>
    obtain ⟨hInv, hCost⟩ := ih (fun i hi acc ha ↦ hstep i (Nat.lt_succ_of_lt hi) acc ha)
    obtain ⟨hNext, hStepCost⟩ := hstep k (Nat.lt_succ_self k) _ hInv
    refine ⟨hNext, ?_⟩
    simp only [bitCostExpr, natIterCost] at hCost ⊢
    calc
      natIterCost k init _ _ + (1 + bitCostExpr R mc (step (ULift.up k) _))
          ≤ (1 + k * (1 + B)) + (1 + B) := Nat.add_le_add hCost (Nat.add_le_add_left hStepCost 1)
      _ = 1 + (k + 1) * (1 + B) := by ring

/-- Inductive invariant and uniform step-cost bound for `AlgExpr.listFoldl`. -/
theorem listFoldl_invariant_and_bitCost_le (R : Type u) [Field R] (mc : ℕ → ℕ → ℕ) {a s : ValTy}
    (xs : List (ValTy.Sem R a)) (B : ℕ) (init : ValTy.Sem R s)
    (step : ValTy.Sem R s → ValTy.Sem R a → AlgExpr (ValTy.Sem R) s)
    (Inv : ValTy.Sem R s → Prop) (h0 : Inv init)
    (hstep : ∀ acc, Inv acc → ∀ x ∈ xs,
      Inv (evalExpr R (step acc x)) ∧ bitCostExpr R mc (step acc x) ≤ B) :
    Inv (evalExpr R (.listFoldl xs init step)) ∧
      bitCostExpr R mc (.listFoldl xs init step) ≤ 1 + xs.length * (1 + B) := by
  induction xs generalizing init with
  | nil => exact ⟨h0, by simp⟩
  | cons x tl ih =>
    obtain ⟨h1, hc1⟩ := hstep init h0 x List.mem_cons_self
    obtain ⟨hTl, hcTl⟩ := ih (evalExpr R (step init x)) h1
      (fun acc ha y hy ↦ hstep acc ha y (List.mem_cons_of_mem x hy))
    refine ⟨hTl, ?_⟩
    simp only [bitCostExpr, listFoldlCost, List.length_cons] at hcTl ⊢
    calc
      (1 + bitCostExpr R mc (step init x)) + listFoldlCost tl (evalExpr R (step init x)) _ _
          ≤ (1 + B) + (1 + tl.length * (1 + B)) :=
        Nat.add_le_add (Nat.add_le_add_left hc1 1) hcTl
      _ = 1 + (tl.length + 1) * (1 + B) := by ring

/-! ### Deterministic structured programs, composition, and zero-cost soundness -/

/-- Universe-polymorphic structured algebraic computation program from `s` to `t`. -/
structure AlgProg.{u'} (s t : ValTy) : Type (u' + 1) where
  /-- Parametric higher-order syntax tree taking an input variable of type `s`. -/
  expr : ∀ {V : ValTy → Type u'}, V s → AlgExpr V t

/-- Evaluates `P : AlgProg s t` over a field `R` on canonical host types `α` and `β`. -/
noncomputable def AlgProg.eval (R : Type u) [Field R] {s t : ValTy} (P : AlgProg.{u} s t)
    {α : Type v} {β : Type w} [AlgType R s α] [AlgType R t β] (x : α) : β :=
  (AlgType.toSem (R := R) (t := t)).symm
    (evalExpr R (P.expr (AlgType.toSem (R := R) (t := s) x)))

/-- Dynamic bit-operation cost of running `P : AlgProg s t` on host input `x : α` over `R`. -/
noncomputable def AlgProg.bitCost (R : Type u) [Field R] (mcCost : ℕ → ℕ → ℕ) {s t : ValTy}
    (P : AlgProg.{u} s t) {α : Type v} [AlgType R s α] (x : α) : ℕ :=
  bitCostExpr R mcCost (P.expr (AlgType.toSem (R := R) (t := s) x))

/-- Identity structured computation program. -/
def AlgProg.id {t : ValTy} : AlgProg.{u} t t := ⟨fun v ↦ .var v⟩

/-- Sequential composition `Q.comp P` (executing `P`, then `Q`) of structured programs. -/
def AlgProg.comp {a b c : ValTy} (Q : AlgProg.{u} b c) (P : AlgProg.{u} a b) : AlgProg.{u} a c :=
  ⟨fun v ↦ .letBind (P.expr v) (fun w ↦ Q.expr w)⟩

/-- Evaluating `AlgProg.id` returns the input unchanged. -/
@[simp] theorem AlgProg.id_eval (R : Type u) [Field R] {t : ValTy} {α : Type v} [AlgType R t α]
    (x : α) : (AlgProg.id (t := t)).eval R x = x := by simp [AlgProg.id, AlgProg.eval]

/-- `AlgProg.id` has zero bit-operation cost on every input. -/
@[simp] theorem AlgProg.id_bitCost (R : Type u) [Field R] (mc : ℕ → ℕ → ℕ) {t : ValTy}
    {α : Type v} [AlgType R t α] (x : α) : (AlgProg.id (t := t)).bitCost R mc x = 0 := by
  simp [AlgProg.id, AlgProg.bitCost]

/-- Sequential composition of structured programs commutes with host evaluation. -/
@[simp] theorem AlgProg.comp_eval (R : Type u) [Field R] {a b c : ValTy} (Q : AlgProg.{u} b c)
    (P : AlgProg.{u} a b) {α : Type v} {β : Type w} {γ : Type*} [AlgType R a α] [AlgType R b β]
    [AlgType R c γ] (x : α) :
    (Q.comp P).eval R x = (Q.eval R (P.eval R x : β) : γ) := by simp [AlgProg.comp, AlgProg.eval]

/-- Dynamic bit cost of `Q.comp P` equals the cost of `P` plus the cost of `Q` on `P`'s output. -/
@[simp] theorem AlgProg.comp_bitCost (R : Type u) [Field R] (mc : ℕ → ℕ → ℕ) {a b c : ValTy}
    (Q : AlgProg.{u} b c) (P : AlgProg.{u} a b) {α : Type v} {β : Type w} [AlgType R a α]
    [AlgType R b β] (x : α) :
    (Q.comp P).bitCost R mc x = P.bitCost R mc x + Q.bitCost R mc (P.eval R x : β) := by
  simp [AlgProg.comp, AlgProg.bitCost, AlgProg.eval]

/-- Pure-integer structured computation program (`AlgProg.{0}` specialized to `R = ℚ`). -/
abbrev IntAlgProg (s t : ValTy) : Type 1 := AlgProg.{0} s t

/-- Evaluates a pure-integer structured program without mentioning a field parameter. -/
noncomputable def IntAlgProg.evalInt {s t : ValTy} (P : IntAlgProg s t) {α : Type v} {β : Type w}
    [AlgType ℚ s α] [AlgType ℚ t β] (x : α) : β := P.eval ℚ x

/-- Quasi-linear bit-operation cost of a pure-integer structured program. -/
noncomputable def IntAlgProg.bitCostInt {s t : ValTy} (P : IntAlgProg s t) {α : Type v}
    [AlgType ℚ s α] (x : α) : ℕ := P.bitCost ℚ quasiLinearMcCost x

/-- Sequential evaluation law for pure-integer structured programs. -/
@[simp] theorem IntAlgProg.comp_evalInt {a b c : ValTy} (Q : IntAlgProg b c) (P : IntAlgProg a b)
    {α : Type v} {β : Type w} {γ : Type*} [AlgType ℚ a α] [AlgType ℚ b β] [AlgType ℚ c γ] (x : α) :
    IntAlgProg.evalInt (Q.comp P) x =
      (IntAlgProg.evalInt Q (IntAlgProg.evalInt P x : β) : γ) :=
  AlgProg.comp_eval ℚ Q P x

/-- Sequential bit-cost additivity for pure-integer structured programs. -/
@[simp] theorem IntAlgProg.comp_bitCostInt {a b c : ValTy} (Q : IntAlgProg b c)
    (P : IntAlgProg a b) {α : Type v} {β : Type w} [AlgType ℚ a α] [AlgType ℚ b β] (x : α) :
    IntAlgProg.bitCostInt (Q.comp P) x =
      IntAlgProg.bitCostInt P x + IntAlgProg.bitCostInt Q (IntAlgProg.evalInt P x : β) :=
  AlgProg.comp_bitCost ℚ quasiLinearMcCost Q P x

/-- Evaluates an expression built solely from `.var` and `.letBind` without invoking primitives. -/
@[simp] def AlgExpr.evalPureVar {V : ValTy → Type u} : ∀ {t : ValTy}, AlgExpr V t → Option (V t)
  | _, .var v => some v
  | _, .letBind e1 k => (AlgExpr.evalPureVar e1).bind (fun v1 ↦ AlgExpr.evalPureVar (k v1))
  | _, _ => none

/-- Boolean test equal to `true` iff `e` evaluates purely via `.var` and `.letBind`. -/
def AlgExpr.isPureVar {V : ValTy → Type u} {t : ValTy} (e : AlgExpr V t) : Bool :=
  e.evalPureVar.isSome

@[simp] theorem AlgExpr.isPureVar_var {V : ValTy → Type u} {t : ValTy} (v : V t) :
    (AlgExpr.var v).isPureVar = true := rfl

private lemma foldl_max_ge (n : ℕ) (xs : List ℕ) : n ≤ xs.foldl max n := by
  induction xs generalizing n with
  | nil => exact le_rfl
  | cons x tl ih => exact le_trans (le_max_left n x) (ih (max n x))

private lemma natIterCost_pos {α : Type u} (n : ℕ) (init : α) (f : ℕ → α → α) (c : ℕ → α → ℕ) :
    0 < natIterCost n init f c := by cases n <;> simp [natIterCost]

private lemma listFoldlCost_pos {α : Type u} {β : Type v} (xs : List α) (init : β)
    (f : β → α → β) (c : β → α → ℕ) : 0 < listFoldlCost xs init f c := by
  cases xs <;> simp [listFoldlCost]

/-- Any pure-variable spine evaluation agrees with `evalExpr` and incurs zero dynamic bit cost. -/
theorem evalExpr_eq_and_bitCostExpr_eq_zero_of_evalPureVar (R : Type u) [Field R]
    (mcCost : ℕ → ℕ → ℕ) {t : ValTy} {e : AlgExpr (ValTy.Sem R) t} {v : ValTy.Sem R t}
    (h : e.evalPureVar = some v) : evalExpr R e = v ∧ bitCostExpr R mcCost e = 0 := by
  induction e with
  | var w => simp only [AlgExpr.evalPureVar, Option.some.injEq] at h; exact ⟨h ▸ rfl, rfl⟩
  | letBind e1 k ih1 ihk =>
    simp only [AlgExpr.evalPureVar, Option.bind_eq_some_iff] at h
    rcases h with ⟨v1, hv1, hkv1⟩
    obtain ⟨he1, hc1⟩ := ih1 hv1
    obtain ⟨hek, hck⟩ := ihk v1 hkv1
    simp [he1, hc1, hek, hck]
  | _ => simp [AlgExpr.evalPureVar] at h

/-- Every non-pure-variable expression incurs strictly positive dynamic bit cost under any
positive modular-composition cost schedule. -/
theorem bitCostExpr_pos_of_isPureVar_eq_false (R : Type u) [Field R] {mcCost : ℕ → ℕ → ℕ}
    (hmc : ∀ D B, 0 < D → 0 < B → 0 < mcCost D B) {t : ValTy} {e : AlgExpr (ValTy.Sem R) t}
    (hpure : e.isPureVar = false) : 0 < bitCostExpr R mcCost e := by
  induction e with
  | var _ => simp [AlgExpr.isPureVar] at hpure
  | letBind e1 k ih1 ihk =>
    cases h1 : e1.evalPureVar with
    | none => exact Nat.add_pos_left (ih1 (by simp [AlgExpr.isPureVar, h1])) _
    | some v1 =>
      obtain ⟨he1, _⟩ := evalExpr_eq_and_bitCostExpr_eq_zero_of_evalPureVar R mcCost h1
      simpa [he1] using Nat.add_pos_right (bitCostExpr R mcCost e1)
        (ihk v1 (by simpa [AlgExpr.isPureVar, h1] using hpure))
  | natIter _ _ _ => exact natIterCost_pos _ _ _ _
  | listFoldl _ _ _ => exact listFoldlCost_pos _ _ _ _
  | natAdd a _ | natSub a _ | natEq a _ | natLt a _ | natLe a _ =>
    exact lt_of_lt_of_le (bitLen_pos a.down) (le_max_left _ _)
  | intAdd x _ | intSub x _ | intEq x _ | intLt x _ | intLe x _ =>
    exact lt_of_lt_of_le (bitLen_pos x.down.natAbs) (le_max_left _ _)
  | zmodBivariateDiffProd d _ _ =>
    exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (pow_pos (bitLen_pos _) 3))
      (pow_pos (bitLen_pos d.down) 2)
  | polyDeg p => exact Nat.mul_pos (degSize_pos p) (bitLen_pos _)
  | polyEq p _ | polyAdd p _ | polySub p _ =>
    exact Nat.mul_pos (lt_of_lt_of_le (degSize_pos p) (le_max_left _ _)) (bitLen_pos _)
  | polyMul p _ | polyDivByMonic p _ | polyModByMonic p _ | polyMonicGcd p _ =>
    exact fastPolyOpCost_pos (lt_of_lt_of_le (degSize_pos p) (le_max_left _ _)) (bitLen_pos _)
  | polyModComp f _ _ =>
    exact hmc _ _ (lt_of_lt_of_le (degSize_pos f) (le_max_left _ _)) (bitLen_pos _)
  | polyQuotBivariateDiffProd h sPolys tPolys =>
    have hD : 0 < ((h :: (sPolys ++ tPolys)).map degSize).foldl max 1 :=
      lt_of_lt_of_le Nat.one_pos (foldl_max_ge 1 _)
    exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (pow_pos (bitLen_pos _) 3))
      (fastPolyOpCost_pos hD (bitLen_pos _))
  | _ => simp

/-- Under a positive modular-composition schedule, `bitCostExpr R mcCost e = 0` iff `isPureVar`. -/
theorem bitCostExpr_eq_zero_iff_isPureVar (R : Type u) [Field R] {mcCost : ℕ → ℕ → ℕ}
    (hmc : ∀ D B, 0 < D → 0 < B → 0 < mcCost D B) {t : ValTy} (e : AlgExpr (ValTy.Sem R) t) :
    bitCostExpr R mcCost e = 0 ↔ e.isPureVar = true :=
  ⟨fun h0 ↦ (Bool.eq_false_or_eq_true e.isPureVar).elim id fun hf ↦
    absurd h0 (ne_of_gt (bitCostExpr_pos_of_isPureVar_eq_false R hmc hf)),
   fun hp ↦ let ⟨_, hv⟩ := Option.isSome_iff_exists.mp hp
    (evalExpr_eq_and_bitCostExpr_eq_zero_of_evalPureVar R mcCost hv).2⟩

/-- If `P.bitCost R quasiLinearMcCost x = 0`, then `P` executes zero primitive operations on `x`. -/
theorem bitCost_eq_zero_imp_isPureVar (R : Type u) [Field R] {s t : ValTy} (P : AlgProg.{u} s t)
    {α : Type v} [AlgType R s α] {x : α} (h0 : P.bitCost R quasiLinearMcCost x = 0) :
    (P.expr (AlgType.toSem (R := R) (t := s) x)).isPureVar = true :=
  (bitCostExpr_eq_zero_iff_isPureVar R (fun _ _ hD hB ↦ quasiLinearMcCost_pos hD hB) _).mp h0

/-- A structured program `P` acts naturally on pure-variable evaluations if variable homomorphisms
commute with `AlgExpr.evalPureVar` (satisfied definitionally by all syntactic PHOAS programs). -/
def AlgProg.PureNatural {s t : ValTy} (P : AlgProg.{u} s t) : Prop :=
  ∀ {V₁ V₂ : ValTy → Type u} (f : ∀ a, V₁ a → V₂ a) (v : V₁ s),
    (P.expr (f s v)).evalPureVar = Option.map (f t) (P.expr v).evalPureVar

/-- The identity structured program is `PureNatural`. -/
theorem AlgProg.id_pureNatural {t : ValTy} : (AlgProg.id (t := t) : AlgProg.{u} t t).PureNatural :=
  fun _ _ ↦ rfl

/-- Sequential composition preserves `PureNatural`. -/
theorem AlgProg.PureNatural.comp {a b c : ValTy} {Q : AlgProg.{u} b c} {P : AlgProg.{u} a b}
    (hQ : Q.PureNatural) (hP : P.PureNatural) : (Q.comp P).PureNatural := by
  intro V₁ V₂ f v
  simp only [AlgProg.comp, AlgExpr.evalPureVar]; rw [hP f v]
  cases (P.expr v).evalPureVar with | none => rfl | some w => exact hQ f w

/-- **Zero-cost pointwise identity theorem**: if a `PureNatural` endoprogram `P : AlgProg t t` has
zero bit cost on `x`, subtype parametricity forces `P.eval R x = x`. -/
theorem eval_eq_self_of_bitCost_eq_zero (R : Type u) [Field R] {mcCost : ℕ → ℕ → ℕ}
    (hmc : ∀ D B, 0 < D → 0 < B → 0 < mcCost D B) {t : ValTy} {P : AlgProg.{u} t t}
    (hNat : P.PureNatural) {α : Type v} [AlgType R t α] {x : α}
    (h0 : P.bitCost R mcCost x = 0) : P.eval R x = x := by
  let target : ValTy.Sem R t := AlgType.toSem (R := R) (t := t) x
  have hpure := (bitCostExpr_eq_zero_iff_isPureVar R hmc (P.expr target)).mp h0
  obtain ⟨res, hres⟩ := Option.isSome_iff_exists.mp hpure
  obtain ⟨heval, _⟩ := evalExpr_eq_and_bitCostExpr_eq_zero_of_evalPureVar R mcCost hres
  let V : ValTy → Type u := fun a ↦ { w : ValTy.Sem R a // HEq w target }
  let f : ∀ a, V a → ValTy.Sem R a := fun _ w ↦ w.1
  have hmap : Option.map (f t) (P.expr (⟨target, HEq.rfl⟩ : V t)).evalPureVar = some res :=
    (hNat f ⟨target, HEq.rfl⟩).symm.trans hres
  rcases Option.map_eq_some_iff.mp hmap with ⟨⟨w, hw⟩, _, rfl⟩
  have hwt : w = target := eq_of_heq hw
  dsimp [AlgProg.eval, f, target] at heval hwt ⊢
  rw [heval, hwt]
  exact (AlgType.toSem (R := R) (t := t)).symm_apply_apply x

/-- **Zero-cost global identity theorem**: any `PureNatural` endoprogram `P : AlgProg t t` with
`P.bitCost R quasiLinearMcCost x = 0` for all `x : α` satisfies `P.eval R = id` on `α`. -/
theorem eval_eq_id_of_forall_bitCost_eq_zero (R : Type u) [Field R] {t : ValTy}
    {P : AlgProg.{u} t t} (hNat : P.PureNatural) {α : Type v} [AlgType R t α]
    (h0 : ∀ x : α, P.bitCost R quasiLinearMcCost x = 0) : (P.eval R : α → α) = _root_.id :=
  funext fun x ↦ eval_eq_self_of_bitCost_eq_zero R
    (fun _ _ hD hB ↦ quasiLinearMcCost_pos hD hB) hNat (h0 x)

/-- **Classical sharpness of `PureNatural`**: in classical higher-order logic, choice over `V .bool`
constructs a non-natural `AlgProg .bool .bool` with zero bit cost everywhere that negates `true`. -/
theorem exists_nonPureNatural_bitCost_zero_ne_id :
    ∃ P : IntAlgProg .bool .bool,
      (∀ b : Bool, IntAlgProg.bitCostInt P b = 0) ∧ IntAlgProg.evalInt P true = false := by
  classical
  refine ⟨⟨fun {V} v ↦ if h : ∃ w : V .bool, w ≠ v then .var (Classical.choose h) else .var v⟩,
    fun b ↦ by simp only [IntAlgProg.bitCostInt, AlgProg.bitCost]; split_ifs <;> rfl, ?_⟩
  have hex : ∃ w : ValTy.Sem ℚ .bool, w ≠ AlgType.toSem (R := ℚ) (t := .bool) true :=
    ⟨ULift.up false, fun h ↦ Bool.false_ne_true (congrArg ULift.down h)⟩
  dsimp only [IntAlgProg.evalInt, AlgProg.eval]
  split_ifs with h
  · have hspec : Classical.choose h ≠ ULift.up true := Classical.choose_spec h
    simp only [AlgType.toSem_bool, Equiv.symm_symm, Equiv.ulift_apply, evalExpr]
    cases hc : (Classical.choose h).down
    · rfl
    · exact absurd (ULift.ext hc) hspec
  · exact absurd hex h

/-! ### Randomized structured programs and deterministic lifting -/

/-- Randomized structured algebraic computation program tossing a computed number of fair coins. -/
structure RandAlgProg.{u'} (s t : ValTy) : Type (u' + 1) where
  /-- Deterministic subprogram computing the number of random bits required on input `s`. -/
  numCoins : AlgProg.{u'} s .nat
  /-- Deterministic body taking `(input, coinList)` and producing an output of type `t`. -/
  body : AlgProg.{u'} (.prod s (.list .bool)) t

/-- Evaluates `P : RandAlgProg s t` on input `x` and explicit coin vector `coins`. -/
noncomputable def RandAlgProg.evalWithCoins (R : Type u) [Field R] {s t : ValTy}
    (P : RandAlgProg.{u} s t) {α : Type v} {β : Type w} [AlgType R s α] [AlgType R t β] (x : α)
    (coins : Fin (P.numCoins.eval R x) → Bool) : β := P.body.eval R (x, List.ofFn coins)

/-- Dynamic bit cost of `P : RandAlgProg s t` on input `x` and explicit coin vector `coins`. -/
noncomputable def RandAlgProg.bitCostWithCoins (R : Type u) [Field R] (mcCost : ℕ → ℕ → ℕ)
    {s t : ValTy} (P : RandAlgProg.{u} s t) {α : Type v} [AlgType R s α] (x : α)
    (coins : Fin (P.numCoins.eval R x) → Bool) : ℕ :=
  P.numCoins.bitCost R mcCost x + P.body.bitCost R mcCost (x, List.ofFn coins)

/-- Number of coin vectors in `Fin (P.numCoins.eval R x) → Bool` satisfying `good`. -/
noncomputable def RandAlgProg.successCount (R : Type u) [Field R] {s t : ValTy}
    (P : RandAlgProg.{u} s t) {α : Type v} {β : Type w} [AlgType R s α] [AlgType R t β] (x : α)
    (good : β → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter fun coins : Fin (P.numCoins.eval R x) → Bool ↦
    good (P.evalWithCoins R x coins)).card

/-- `P` succeeds on `x` with probability at least `p` relative to `good` if
`p · 2^(numCoins(x)) ≤ successCount(x)`. -/
def RandAlgProg.succeedsWithProb (R : Type u) [Field R] {s t : ValTy}
    (P : RandAlgProg.{u} s t) {α : Type v} {β : Type w} [AlgType R s α] [AlgType R t β] (x : α)
    (good : β → Prop) (p : ℝ) : Prop :=
  p * (2 : ℝ) ^ (P.numCoins.eval R x : ℕ) ≤ (P.successCount R x good : ℝ)

/-- The favorable-coin count never exceeds `2 ^ (P.numCoins.eval R x)`. -/
theorem RandAlgProg.successCount_le_two_pow (R : Type u) [Field R] {s t : ValTy}
    (P : RandAlgProg.{u} s t) {α : Type v} {β : Type w} [AlgType R s α] [AlgType R t β] (x : α)
    (good : β → Prop) : P.successCount R x good ≤ 2 ^ (P.numCoins.eval R x : ℕ) := by
  classical
  simpa [RandAlgProg.successCount] using Finset.card_le_univ
    (Finset.univ.filter fun coins : Fin (P.numCoins.eval R x) → Bool ↦
      good (P.evalWithCoins R x coins))

/-- Every randomized program succeeds with probability at least `0`. -/
@[simp] theorem RandAlgProg.succeedsWithProb_zero (R : Type u) [Field R] {s t : ValTy}
    (P : RandAlgProg.{u} s t) {α : Type v} {β : Type w} [AlgType R s α] [AlgType R t β] (x : α)
    (good : β → Prop) : P.succeedsWithProb R x good 0 := by simp [RandAlgProg.succeedsWithProb]

/-- Monotonicity of `RandAlgProg.succeedsWithProb` in threshold `p` and predicate `good`. -/
theorem RandAlgProg.succeedsWithProb_mono (R : Type u) [Field R] {s t : ValTy}
    (P : RandAlgProg.{u} s t) {α : Type v} {β : Type w} [AlgType R s α] [AlgType R t β] (x : α)
    {good good' : β → Prop} {p q : ℝ} (hP : P.succeedsWithProb R x good p) (hqp : q ≤ p)
    (hgood : ∀ y, good y → good' y) : P.succeedsWithProb R x good' q := by
  classical
  have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ (P.numCoins.eval R x : ℕ) := by positivity
  have hcnt : P.successCount R x good ≤ P.successCount R x good' := by
    simp only [RandAlgProg.successCount]
    exact Finset.card_le_card fun c hc ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; exact hgood _ hc
  exact le_trans (mul_le_mul_of_nonneg_right hqp hpow) (le_trans hP (Nat.cast_le.mpr hcnt))

/-- Canonical embedding of a deterministic `AlgProg` into `RandAlgProg` tossing `0` coins. -/
def AlgProg.toRand {s t : ValTy} (P : AlgProg.{u} s t) : RandAlgProg.{u} s t :=
  ⟨⟨fun _ ↦ .natLit 0⟩, ⟨fun p ↦ .letBind (.fst p) (fun x ↦ P.expr x)⟩⟩

@[simp] theorem AlgProg.toRand_numCoins_eval (R : Type u) [Field R] {s t : ValTy}
    (P : AlgProg.{u} s t) {α : Type v} [AlgType R s α] (x : α) :
    P.toRand.numCoins.eval R x = 0 := by simp [AlgProg.toRand, AlgProg.eval]

@[simp] theorem AlgProg.toRand_evalWithCoins (R : Type u) [Field R] {s t : ValTy}
    (P : AlgProg.{u} s t) {α : Type v} {β : Type w} [AlgType R s α] [AlgType R t β] (x : α)
    (coins : Fin (P.toRand.numCoins.eval R x) → Bool) :
    P.toRand.evalWithCoins R x coins = P.eval R x := by
  simp [RandAlgProg.evalWithCoins, AlgProg.toRand, AlgProg.eval]

@[simp] theorem AlgProg.toRand_bitCostWithCoins (R : Type u) [Field R] (mc : ℕ → ℕ → ℕ)
    {s t : ValTy} (P : AlgProg.{u} s t) {α : Type v} [AlgType R s α] (x : α)
    (coins : Fin (P.toRand.numCoins.eval R x) → Bool) :
    P.toRand.bitCostWithCoins R mc x coins = 2 + P.bitCost R mc x := by
  simp [RandAlgProg.bitCostWithCoins, AlgProg.toRand, AlgProg.bitCost]; omega

/-- A deterministic lift `P.toRand` succeeds with probability `1` iff `good (P.eval R x)` holds. -/
theorem AlgProg.toRand_succeedsWithProb_one_iff (R : Type u) [Field R] {s t : ValTy}
    (P : AlgProg.{u} s t) {α : Type v} {β : Type w} [AlgType R s α] [AlgType R t β] (x : α)
    (good : β → Prop) : P.toRand.succeedsWithProb R x good 1 ↔ good (P.eval R x) := by
  classical
  have hm : P.toRand.numCoins.eval R x = 0 := AlgProg.toRand_numCoins_eval R P x
  have huniv : (Finset.univ : Finset (Fin (P.toRand.numCoins.eval R x) → Bool)).card = 1 := by
    simp [hm]
  constructor
  · intro hprob
    rw [RandAlgProg.succeedsWithProb, hm, pow_zero, mul_one] at hprob
    have hpos : 0 < P.toRand.successCount R x good := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one hprob
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rwa [RandAlgProg.successCount] at hpos)
    simpa using (Finset.mem_filter.mp hc).2
  · intro hg
    rw [RandAlgProg.succeedsWithProb, hm, pow_zero, mul_one, RandAlgProg.successCount]
    have hfilt : (Finset.univ.filter fun c : Fin (P.toRand.numCoins.eval R x) → Bool ↦
        good (P.toRand.evalWithCoins R x c)) = Finset.univ := by ext c; simp [hg]
    rw [hfilt, huniv, Nat.cast_one]

/-- Soundness of deterministic lifting: if `good (P.eval R x)`, then `P.toRand` succeeds with
probability `1`. -/
theorem AlgProg.toRand_succeedsWithProb_one (R : Type u) [Field R] {s t : ValTy}
    (P : AlgProg.{u} s t) {α : Type v} {β : Type w} [AlgType R s α] [AlgType R t β] (x : α)
    {good : β → Prop} (hg : good (P.eval R x)) : P.toRand.succeedsWithProb R x good 1 :=
  (AlgProg.toRand_succeedsWithProb_one_iff R P x good).mpr hg

/-- Concrete non-vacuity witness: a structured polynomial program over `ℚ[X]` computing the monic
GCD of `(X ^ 2 - 1, X - 1)` as `X - 1` with positive dynamic bit cost and probability-`1` lift. -/
theorem exists_algProg_poly_gcd_witness :
    ∃ P : AlgProg.{0} (.prod .poly .poly) .poly,
      P.eval ℚ ((X ^ 2 - 1 : ℚ[X]), (X - 1 : ℚ[X])) = (X - 1 : ℚ[X]) ∧
      0 < P.bitCost ℚ quasiLinearMcCost ((X ^ 2 - 1 : ℚ[X]), (X - 1 : ℚ[X])) ∧
      P.toRand.succeedsWithProb ℚ ((X ^ 2 - 1 : ℚ[X]), (X - 1 : ℚ[X]))
        (fun g : ℚ[X] ↦ g.Monic ∧ g = X - 1) 1 := by
  let P : AlgProg.{0} (.prod .poly .poly) .poly :=
    ⟨fun p ↦ .letBind (.fst p) fun f ↦ .letBind (.snd p) fun g ↦ .polyMonicGcd f g⟩
  have hmonic_sub : (X - 1 : ℚ[X]).Monic := Polynomial.monic_X_sub_C 1
  have hg_eq : monicGcd (X ^ 2 - 1 : ℚ[X]) (X - 1) = X - 1 :=
    Polynomial.eq_of_monic_of_associated (monic_monicGcd (Or.inr hmonic_sub.ne_zero)) hmonic_sub
      (associated_of_dvd_dvd (monicGcd_dvd_right _ _) (dvd_monicGcd ⟨X + 1, by ring⟩ dvd_rfl))
  have heval : P.eval ℚ ((X ^ 2 - 1 : ℚ[X]), (X - 1 : ℚ[X])) = X - 1 := by
    simp [P, AlgProg.eval, hg_eq]
  refine ⟨P, heval, by simp [P, AlgProg.bitCost], AlgProg.toRand_succeedsWithProb_one ℚ P _ ?_⟩
  rw [heval]; exact ⟨hmonic_sub, rfl⟩

end Papers.arxiv_2511_10851.Computability
