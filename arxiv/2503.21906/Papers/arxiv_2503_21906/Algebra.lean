module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Balakrishnan, Sheryl Paul, Simone
   Silvetti, Laura Nenzi, Jyotirmoy V. Deshmukh, "Monitoring Spatially Distributed
   Cyber-Physical Systems with Alternating Finite Automata", arXiv:2503.21906,
   https://arxiv.org/abs/2503.21906, DOI: https://doi.org/10.1145/3716863.3718033. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.ENat.Monoid
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.BooleanAlgebra.Defs
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Lattice

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.ENat.Lattice

/-!
# Algebraic Preliminaries for STREL Monitoring

This module formalizes Section 2 of Balakrishnan et al.,
"Monitoring Spatially Distributed Cyber-Physical Systems with Alternating Finite Automata"
(`arXiv:2503.21906`, `main.tex:575-639`):

- Constraint semirings (`CSemiring`) and the correspondence between multiplicatively idempotent
  constraint semirings and bounded distributive lattices (`LatticeSemiring`,
  `CSemiring.toDistribLattice`, `CSemiring.toBoundedOrder`).
- De Morgan algebras (`DeMorganAlgebra`), their lattice-theoretic properties (De Morgan laws for
  finite `Finset.sup` and `Finset.inf`, involution, antitonicity), and the two motivating examples
  from the paper: the Boolean algebra `Bool` and the extended-real min-max algebra `EReal`.
- Distance domains (`DistanceDomain`) and the two motivating examples from the paper: the counting
  domain `ENat` and the tropical domain `ENNReal`.
-/

public section

namespace Papers.arxiv_2503_21906

/-! ### Constraint Semirings and Bounded Distributive Lattices -/

/-- A *constraint semiring* (c-semiring), matching `main.tex:577-596`: a commutative semiring
that is additively idempotent (`a + a = a`) and simple (`a + 1 = 1`). -/
class CSemiring (K : Type*) extends CommSemiring K where
  /-- Additive idempotency: `a ⊕ a = a`. -/
  add_idemp : ∀ a : K, a + a = a
  /-- Simplicity: `a ⊕ ⊤ = ⊤` (where `1` denotes the multiplicative identity `⊤`). -/
  add_one : ∀ a : K, a + 1 = 1

/-- A semiring is multiplicatively idempotent if `a * a = a` for all `a`. -/
class IsMulIdempotent (K : Type*) [Mul K] : Prop where
  /-- Multiplicative idempotency: `a ⊗ a = a`. -/
  mul_idemp : ∀ a : K, a * a = a

/-- Every multiplicatively idempotent constraint semiring induces a canonical partial order
`a ≤ b ↔ a + b = b` forming a bounded distributive lattice (`main.tex:594-596`). -/
@[expose, instance_reducible]
def CSemiring.toDistribLattice (K : Type*) [CSemiring K] [IsMulIdempotent K] :
    DistribLattice K where
  le a b := a + b = b
  lt a b := a + b = b ∧ ¬ b + a = a
  le_refl a := CSemiring.add_idemp a
  le_trans a b c hab hbc := by
    calc a + c = a + (b + c) := by rw [hbc]
      _ = (a + b) + c := by rw [add_assoc]
      _ = b + c := by rw [hab]
      _ = c := hbc
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm a b hab hba := by
    calc a = b + a := hba.symm
      _ = a + b := add_comm b a
      _ = b := hab
  sup a b := a + b
  le_sup_left a b := by
    calc a + (a + b) = (a + a) + b := by rw [add_assoc]
      _ = a + b := by rw [CSemiring.add_idemp]
  le_sup_right a b := by
    calc b + (a + b) = a + (b + b) := by rw [add_left_comm]
      _ = a + b := by rw [CSemiring.add_idemp]
  sup_le a b c hac hbc := by
    calc (a + b) + c = a + (b + c) := by rw [add_assoc]
      _ = a + c := by rw [hbc]
      _ = c := hac
  inf a b := a * b
  inf_le_left a b := by
    calc a * b + a = a * b + a * 1 := by rw [mul_one]
      _ = a * (b + 1) := by rw [← mul_add]
      _ = a * 1 := by rw [CSemiring.add_one]
      _ = a := mul_one a
  inf_le_right a b := by
    calc a * b + b = a * b + 1 * b := by rw [one_mul]
      _ = (a + 1) * b := by rw [← add_mul]
      _ = 1 * b := by rw [CSemiring.add_one]
      _ = b := one_mul b
  le_inf a b c hab hac := by
    have h1 : a + a * c = a * c := by
      calc a + a * c = a * a + a * c := by rw [IsMulIdempotent.mul_idemp]
        _ = a * (a + c) := by rw [← mul_add]
        _ = a * c := by rw [hac]
    have h2 : a * c + b * c = b * c := by
      calc a * c + b * c = (a + b) * c := by rw [← add_mul]
        _ = b * c := by rw [hab]
    calc a + b * c = a + (a * c + b * c) := by rw [h2]
      _ = (a + a * c) + b * c := by rw [add_assoc]
      _ = a * c + b * c := by rw [h1]
      _ = b * c := h2
  le_sup_inf a b c := by
    change (a + b) * (a + c) + (a + b * c) = a + b * c
    have h : (a + b) * (a + c) = a + b * c := by
      calc (a + b) * (a + c)
          = a * a + a * c + (b * a + b * c) := by
            rw [add_mul, mul_add, mul_add]
        _ = a + a * c + (a * b + b * c) := by
            rw [IsMulIdempotent.mul_idemp, mul_comm b a]
        _ = (a + a * c + a * b) + b * c := by
            simp only [add_assoc]
        _ = a * (1 + c + b) + b * c := by
            rw [mul_add, mul_add, mul_one]
        _ = a * 1 + b * c := by
            rw [add_comm 1 c, CSemiring.add_one, add_comm 1 b, CSemiring.add_one]
        _ = a + b * c := by rw [mul_one]
    rw [h]
    exact CSemiring.add_idemp (a + b * c)

/-- Every multiplicatively idempotent constraint semiring has `0` as bottom and `1` as top
under the induced lattice order (`main.tex:594-596`). -/
@[expose, instance_reducible]
def CSemiring.toBoundedOrder (K : Type*) [CSemiring K] [IsMulIdempotent K] :
    @BoundedOrder K (CSemiring.toDistribLattice K).toLE :=
  @BoundedOrder.mk K (CSemiring.toDistribLattice K).toLE
    (@OrderTop.mk K (CSemiring.toDistribLattice K).toLE ⟨1⟩ (fun a ↦ CSemiring.add_one a))
    (@OrderBot.mk K (CSemiring.toDistribLattice K).toLE ⟨0⟩ (fun a ↦ zero_add a))

/-- Type synonym endowing a bounded distributive lattice `K` with its canonical constraint
semiring structure `(K, ⊔, ⊓, ⊥, ⊤)`, avoiding typeclass diamonds with existing numeric or
Boolean semiring structures. -/
@[ext]
structure LatticeSemiring (K : Type*) where
  /-- The underlying lattice element. -/
  val : K
  deriving DecidableEq

namespace LatticeSemiring

variable {K : Type*}

/-- Canonical equivalence between `K` and `LatticeSemiring K`. -/
@[expose, simps]
def equiv (K : Type*) : K ≃ LatticeSemiring K where
  toFun := LatticeSemiring.mk
  invFun := LatticeSemiring.val
  left_inv _ := rfl
  right_inv _ := rfl

section BoundedDistrib

variable [DistribLattice K] [BoundedOrder K]

instance : CommSemiring (LatticeSemiring K) where
  add a b := ⟨a.val ⊔ b.val⟩
  add_assoc a b c := by ext; exact sup_assoc a.val b.val c.val
  zero := ⟨⊥⟩
  zero_add a := by ext; exact bot_sup_eq a.val
  add_zero a := by ext; exact sup_bot_eq a.val
  nsmul n a := if n = 0 then ⟨⊥⟩ else a
  nsmul_zero _ := rfl
  nsmul_succ n a := by
    cases n with
    | zero =>
      ext
      exact (bot_sup_eq a.val).symm
    | succ k =>
      ext
      exact (sup_idem a.val).symm
  add_comm a b := by ext; exact sup_comm a.val b.val
  mul a b := ⟨a.val ⊓ b.val⟩
  left_distrib a b c := by ext; exact inf_sup_left a.val b.val c.val
  right_distrib a b c := by ext; exact inf_sup_right a.val b.val c.val
  zero_mul a := by ext; exact bot_inf_eq a.val
  mul_zero a := by ext; exact inf_bot_eq a.val
  mul_assoc a b c := by ext; exact inf_assoc a.val b.val c.val
  one := ⟨⊤⟩
  one_mul a := by ext; exact top_inf_eq a.val
  mul_one a := by ext; exact inf_top_eq a.val
  mul_comm a b := by ext; exact inf_comm a.val b.val

instance : CSemiring (LatticeSemiring K) where
  add_idemp a := by ext; exact sup_idem a.val
  add_one a := by ext; exact sup_top_eq a.val

instance : IsMulIdempotent (LatticeSemiring K) where
  mul_idemp a := by ext; exact inf_idem a.val

/-- Underlying lattice value of `0 : LatticeSemiring K`. -/
@[simp] theorem val_zero : (0 : LatticeSemiring K).val = ⊥ := rfl
/-- Underlying lattice value of `1 : LatticeSemiring K`. -/
@[simp] theorem val_one : (1 : LatticeSemiring K).val = ⊤ := rfl
/-- Underlying lattice value of `a + b` in `LatticeSemiring K`. -/
@[simp] theorem val_add (a b : LatticeSemiring K) : (a + b).val = a.val ⊔ b.val := rfl
/-- Underlying lattice value of `a * b` in `LatticeSemiring K`. -/
@[simp] theorem val_mul (a b : LatticeSemiring K) : (a * b).val = a.val ⊓ b.val := rfl

/-- Positive powers in `LatticeSemiring K` collapse by multiplicative idempotency. -/
theorem pow_eq_self (a : LatticeSemiring K) {n : ℕ} (hn : n ≠ 0) : a ^ n = a := by
  cases n with
  | zero => exact (hn rfl).elim
  | succ k =>
    induction k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih (Nat.succ_ne_zero m)]
      exact IsMulIdempotent.mul_idemp a

/-- Finite sums in `LatticeSemiring K` match lattice suprema in `K`. -/
theorem val_finset_sum {ι : Type*} (s : Finset ι) (f : ι → LatticeSemiring K) :
    (∑ i ∈ s, f i).val = s.sup (fun i ↦ (f i).val) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert, val_add, ih]

/-- Finite products in `LatticeSemiring K` match lattice infima in `K`. -/
theorem val_finset_prod {ι : Type*} (s : Finset ι) (f : ι → LatticeSemiring K) :
    (∏ i ∈ s, f i).val = s.inf (fun i ↦ (f i).val) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.inf_insert, val_mul, ih]

end BoundedDistrib

end LatticeSemiring

/-! ### De Morgan Algebras -/

/-- A *De Morgan algebra* (`main.tex:598-612`): a bounded distributive lattice
`(K, ⊔, ⊓, ⊥, ⊤)` equipped with an involution `dmNeg` (`⊖`) satisfying De Morgan's laws. -/
class DeMorganAlgebra (K : Type*) extends DistribLattice K, BoundedOrder K where
  /-- De Morgan negation `⊖`. -/
  dmNeg : K → K
  /-- First De Morgan law: `⊖(a ⊔ b) = ⊖a ⊓ ⊖b`. -/
  dmNeg_sup : ∀ a b : K, dmNeg (a ⊔ b) = dmNeg a ⊓ dmNeg b
  /-- Second De Morgan law: `⊖(a ⊓ b) = ⊖a ⊔ ⊖b`. -/
  dmNeg_inf : ∀ a b : K, dmNeg (a ⊓ b) = dmNeg a ⊔ dmNeg b
  /-- Involution law: `⊖(⊖a) = a`. -/
  dmNeg_dmNeg : ∀ a : K, dmNeg (dmNeg a) = a

namespace DeMorganAlgebra

variable {K : Type*} [DeMorganAlgebra K]

attribute [simp] dmNeg_sup dmNeg_inf dmNeg_dmNeg

/-- De Morgan negation is order-reversing. -/
theorem dmNeg_antitone : Antitone (dmNeg : K → K) := by
  intro a b hab
  have h : a ⊔ b = b := sup_eq_right.mpr hab
  have h2 : dmNeg b = dmNeg a ⊓ dmNeg b := by
    conv_lhs => rw [← h]
    exact dmNeg_sup a b
  exact (le_inf_iff.mp h2.le).1

/-- Monotonicity form of De Morgan negation reversal. -/
theorem dmNeg_le_dmNeg {a b : K} (h : a ≤ b) : dmNeg b ≤ dmNeg a :=
  dmNeg_antitone h

/-- De Morgan negation reverses order equivalences. -/
theorem dmNeg_le_dmNeg_iff {a b : K} : dmNeg b ≤ dmNeg a ↔ a ≤ b := by
  constructor
  · intro h
    simpa [dmNeg_dmNeg] using dmNeg_le_dmNeg h
  · exact dmNeg_le_dmNeg

/-- `⊖⊤ = ⊥` follows from the De Morgan algebra axioms. -/
@[simp] theorem dmNeg_top : dmNeg (⊤ : K) = ⊥ := by
  apply le_bot_iff.mp
  calc dmNeg (⊤ : K) ≤ dmNeg (dmNeg (⊥ : K)) := dmNeg_le_dmNeg le_top
    _ = ⊥ := dmNeg_dmNeg ⊥

/-- `⊖⊥ = ⊤` follows from the De Morgan algebra axioms. -/
@[simp] theorem dmNeg_bot : dmNeg (⊥ : K) = ⊤ := by
  calc dmNeg (⊥ : K) = dmNeg (dmNeg (⊤ : K)) := by rw [dmNeg_top]
    _ = ⊤ := dmNeg_dmNeg ⊤

/-- De Morgan negation is injective. -/
theorem dmNeg_injective : Function.Injective (dmNeg : K → K) :=
  Function.Involutive.injective dmNeg_dmNeg

/-- De Morgan law for finite suprema (`Finset.sup`). -/
theorem dmNeg_finset_sup {ι : Type*} (s : Finset ι) (f : ι → K) :
    dmNeg (s.sup f) = s.inf (fun i ↦ dmNeg (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.inf_insert, dmNeg_sup, ih]

/-- De Morgan law for finite infima (`Finset.inf`). -/
theorem dmNeg_finset_inf {ι : Type*} (s : Finset ι) (f : ι → K) :
    dmNeg (s.inf f) = s.sup (fun i ↦ dmNeg (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.inf_insert, Finset.sup_insert, dmNeg_inf, ih]

end DeMorganAlgebra

/-- The Boolean algebra `(Bool, ∨, ∧, !, false, true)` is a De Morgan algebra
(`main.tex:616-618`). -/
instance instDeMorganAlgebraBool : DeMorganAlgebra Bool where
  dmNeg := not
  dmNeg_sup a b := by cases a <;> cases b <;> rfl
  dmNeg_inf a b := by cases a <;> cases b <;> rfl
  dmNeg_dmNeg a := by cases a <;> rfl

/-- The min-max algebra over the extended reals `(EReal, max, min, -, ⊥, ⊤)` is a De Morgan
algebra (`main.tex:619-621`). -/
noncomputable instance instDeMorganAlgebraEReal : DeMorganAlgebra EReal where
  dmNeg := Neg.neg
  dmNeg_sup a b := by
    rcases le_total a b with h | h
    · rw [sup_eq_right.mpr h, inf_eq_right.mpr (EReal.neg_le_neg_iff.mpr h)]
    · rw [sup_eq_left.mpr h, inf_eq_left.mpr (EReal.neg_le_neg_iff.mpr h)]
  dmNeg_inf a b := by
    rcases le_total a b with h | h
    · rw [inf_eq_left.mpr h, sup_eq_left.mpr (EReal.neg_le_neg_iff.mpr h)]
    · rw [inf_eq_right.mpr h, sup_eq_right.mpr (EReal.neg_le_neg_iff.mpr h)]
  dmNeg_dmNeg := neg_neg

/-- De Morgan negation on `Bool` is Boolean negation `!`. -/
@[simp] theorem dmNeg_bool (b : Bool) : DeMorganAlgebra.dmNeg b = !b := rfl

/-- De Morgan negation on `EReal` is unary negation `-`. -/
@[simp] theorem dmNeg_ereal (x : EReal) : DeMorganAlgebra.dmNeg x = -x := rfl

/-! ### Distance Domains -/

/-- A *distance domain* (`main.tex:623-627`): a bounded linear order `(D, ⊥, ⊤, ≤)` carrying
an ordered additive commutative monoid structure whose identity `0` coincides with `⊥`. -/
class DistanceDomain (D : Type*) extends LinearOrder D, BoundedOrder D, AddCommMonoid D,
    IsOrderedAddMonoid D where
  /-- The additive identity coincides with the bottom element `⊥`. -/
  zero_eq_bot : (0 : D) = ⊥

namespace DistanceDomain

variable {D : Type*} [DistanceDomain D]

/-- Every element of a distance domain is nonnegative (`0 ≤ d`). -/
theorem zero_le (d : D) : (0 : D) ≤ d := by
  rw [zero_eq_bot]
  exact bot_le

/-- Adding any distance does not decrease a value. -/
theorem le_add_right (a b : D) : a ≤ a + b := by
  simpa using add_le_add_right (zero_le b) a

/-- Adding any distance on the left does not decrease a value. -/
theorem le_add_left (a b : D) : b ≤ a + b := by
  simpa using add_le_add_left (zero_le a) b

/-- Scalar multiplication by `ℕ` in a distance domain is monotone in the element. -/
@[gcongr]
theorem nsmul_le_nsmul_right {a b : D} (h : a ≤ b) (n : ℕ) : n • a ≤ n • b := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, succ_nsmul]
    exact add_le_add ih h

/-- Scalar multiplication by `ℕ` in a distance domain is monotone in the multiplier. -/
@[gcongr]
theorem nsmul_le_nsmul_left (a : D) {m n : ℕ} (h : m ≤ n) : m • a ≤ n • a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_nsmul]
  exact le_add_right (m • a) (k • a)

end DistanceDomain

/-- The counting distance domain `(ENat, 0, ⊤, +, ≤)` (`main.tex:630-634`). -/
instance instDistanceDomainENat : DistanceDomain ENat where
  zero_eq_bot := rfl

/-- The tropical distance domain `(ENNReal, 0, ⊤, +, ≤)` (`main.tex:635-638`). -/
noncomputable instance instDistanceDomainENNReal : DistanceDomain ENNReal where
  zero_eq_bot := rfl

end Papers.arxiv_2503_21906

end
