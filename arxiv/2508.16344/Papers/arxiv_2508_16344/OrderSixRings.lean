module

/- Source paper attribution (adapted work):
Title: Symplectic Quasi Self-dual, Self-dual, and LCD Codes over Non-unital Rings of Order Six
Authors: Altaf Alshuhail
Source: arXiv:2508.16344 (v1), https://arxiv.org/abs/2508.16344
Copyright: Copyright (c) 2025 Altaf Alshuhail
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Order.Atoms
public import Mathlib.RingTheory.TwoSidedIdeal.Instances
public import Mathlib.RingTheory.TwoSidedIdeal.Lattice

import Mathlib.Tactic.FinCases

/-!
# Semi-Local Non-Unital Commutative Rings `H₂₃` and `H₃₂` of Order Six

This module formalizes the two semi-local non-unital commutative rings of order six, `H₂₃` and
`H₃₂`, their complete addition and multiplication tables, non-unitality, maximal two-sided ideals
`J_a` and `J_b`, and the direct-sum decomposition `H_z = J_a ⊕ J_b` with `J_a ≅ 𝔽₂` and
`J_b ≅ 𝔽₃`.

## Main declarations

- **Rings `H₂₃` and `H₃₂`**: `Papers.arxiv_2508_16344.OrderSixKind`,
  `Papers.arxiv_2508_16344.OrderSixRing`, `Papers.arxiv_2508_16344.H23`,
  `Papers.arxiv_2508_16344.H32`, `Papers.arxiv_2508_16344.card_orderSixRing`,
  `Papers.arxiv_2508_16344.natCard_orderSixRing`, distinguished elements `a`, `b`, `c`, `d`, `e`,
  `Papers.arxiv_2508_16344.orderSixRing_eq_cases`,
  `Papers.arxiv_2508_16344.orderSixRing_add_table`,
  `Papers.arxiv_2508_16344.orderSixRing_mul_table_h23`,
  `Papers.arxiv_2508_16344.orderSixRing_mul_table_h32`,
  `Papers.arxiv_2508_16344.not_exists_left_one`, and
  `Papers.arxiv_2508_16344.not_exists_right_one`.
- **Maximal ideals and direct sum decomposition**: `Papers.arxiv_2508_16344.idealA`,
  `Papers.arxiv_2508_16344.idealB`, `Papers.arxiv_2508_16344.isCoatom_idealA`,
  `Papers.arxiv_2508_16344.isCoatom_idealB`,
  `Papers.arxiv_2508_16344.twoSidedIdeal_eq_cases`,
  `Papers.arxiv_2508_16344.isCompl_idealA_idealB`,
  `Papers.arxiv_2508_16344.existsUnique_add_idealA_idealB`,
  `Papers.arxiv_2508_16344.idealALinearEquiv`,
  `Papers.arxiv_2508_16344.idealBLinearEquiv`,
  `Papers.arxiv_2508_16344.idealARingEquiv`, and
  `Papers.arxiv_2508_16344.idealBRingEquiv`.

## Source correspondence

- `codes_of_order_6.tex` (`arXiv:2508.16344v1`),
  `\label{sec:rings}` (lines 181–266): definitions and tables of `H₂₃` and `H₃₂`, maximal
  two-sided ideals `J_a, J_b`, direct sum `H_z = J_a ⊕ J_b`, and `F_2`/`F_3`-module structures.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_16344

/-! ### Part 1: Non-unital Commutative Rings `H₂₃` and `H₃₂` -/

/-- Index distinguishing the two semi-local non-unital commutative rings of order six:
`h23` (`H₂₃`, where `a * a = a` and `b * b = 0`) and `h32` (`H₃₂`, where `a * a = 0` and
`b * b = b`). -/
inductive OrderSixKind
  | h23
  | h32
  deriving DecidableEq, Repr

/-- Finite enumeration of the two ring kinds `OrderSixKind`. -/
instance instFintypeOrderSixKind : Fintype OrderSixKind where
  elems := {.h23, .h32}
  complete x := by cases x <;> simp

/-- Underlying carrier of the two semi-local non-unital commutative rings of order six,
parameterized by `z : OrderSixKind` on `ZMod 2 × ZMod 3`. -/
@[ext]
structure OrderSixRing (z : OrderSixKind) where
  /-- The binary (`ZMod 2`) coordinate, corresponding to the `J_a` component. -/
  fst : ZMod 2
  /-- The ternary (`ZMod 3`) coordinate, corresponding to the `J_b` component. -/
  snd : ZMod 3
  deriving DecidableEq, Repr

/-- The non-unital commutative ring `H₂₃` of order six (`a² = a`, `b² = 0`, `ab = ba = 0`). -/
abbrev H23 := OrderSixRing .h23

/-- The non-unital commutative ring `H₃₂` of order six (`a² = 0`, `b² = b`, `ab = ba = 0`). -/
abbrev H32 := OrderSixRing .h32

/-- `OrderSixRing z` is finite via its bijection with `ZMod 2 × ZMod 3`. -/
instance instFintypeOrderSixRing (z : OrderSixKind) : Fintype (OrderSixRing z) :=
  Fintype.ofEquiv (ZMod 2 × ZMod 3)
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun x ↦ (x.fst, x.snd), fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `OrderSixRing z` is nontrivial. -/
instance instNontrivialOrderSixRing (z : OrderSixKind) : Nontrivial (OrderSixRing z) :=
  ⟨⟨⟨0, 0⟩, ⟨1, 0⟩, by intro h; exact one_ne_zero (congrArg OrderSixRing.fst h).symm⟩⟩

/-- The non-unital commutative ring structure on `OrderSixRing z` (`H₂₃` and `H₃₂`). -/
instance instNonUnitalCommRingOrderSixRing (z : OrderSixKind) :
    NonUnitalCommRing (OrderSixRing z) where
  zero := ⟨0, 0⟩
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  neg x := ⟨-x.fst, -x.snd⟩
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  zsmul k x := ⟨k • x.fst, k • x.snd⟩
  mul x y := match z with
    | .h23 => ⟨x.fst * y.fst, 0⟩
    | .h32 => ⟨0, x.snd * y.snd⟩
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul_zero _ := by ext <;> exact zero_nsmul _
  nsmul_succ _ _ := by ext <;> exact succ_nsmul _ _
  add_comm _ _ := by ext <;> exact add_comm _ _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  zsmul_zero' _ := by ext <;> exact zero_zsmul _
  zsmul_succ' n _ := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  left_distrib x y w := by
    cases z <;>
      [exact OrderSixRing.ext (mul_add _ _ _) rfl; exact OrderSixRing.ext rfl (mul_add _ _ _)]
  right_distrib x y w := by
    cases z <;>
      [exact OrderSixRing.ext (add_mul _ _ _) rfl; exact OrderSixRing.ext rfl (add_mul _ _ _)]
  zero_mul x := by
    cases z <;> [exact OrderSixRing.ext (zero_mul _) rfl; exact OrderSixRing.ext rfl (zero_mul _)]
  mul_zero x := by
    cases z <;> [exact OrderSixRing.ext (mul_zero _) rfl; exact OrderSixRing.ext rfl (mul_zero _)]
  mul_assoc x y w := by
    cases z <;>
      [exact OrderSixRing.ext (mul_assoc _ _ _) rfl; exact OrderSixRing.ext rfl (mul_assoc _ _ _)]
  mul_comm x y := by
    cases z <;>
      [exact OrderSixRing.ext (mul_comm _ _) rfl; exact OrderSixRing.ext rfl (mul_comm _ _)]

@[simp] lemma fst_zero {z : OrderSixKind} : (0 : OrderSixRing z).fst = 0 := rfl
@[simp] lemma snd_zero {z : OrderSixKind} : (0 : OrderSixRing z).snd = 0 := rfl
@[simp] lemma fst_add {z : OrderSixKind} (x y : OrderSixRing z) :
    (x + y).fst = x.fst + y.fst := rfl
@[simp] lemma snd_add {z : OrderSixKind} (x y : OrderSixRing z) :
    (x + y).snd = x.snd + y.snd := rfl
@[simp] lemma fst_neg {z : OrderSixKind} (x : OrderSixRing z) : (-x).fst = -x.fst := rfl
@[simp] lemma snd_neg {z : OrderSixKind} (x : OrderSixRing z) : (-x).snd = -x.snd := rfl
@[simp] lemma fst_sub {z : OrderSixKind} (x y : OrderSixRing z) :
    (x - y).fst = x.fst - y.fst := rfl
@[simp] lemma snd_sub {z : OrderSixKind} (x y : OrderSixRing z) :
    (x - y).snd = x.snd - y.snd := rfl
@[simp] lemma fst_nsmul {z : OrderSixKind} (n : ℕ) (x : OrderSixRing z) :
    (n • x).fst = n • x.fst := rfl
@[simp] lemma snd_nsmul {z : OrderSixKind} (n : ℕ) (x : OrderSixRing z) :
    (n • x).snd = n • x.snd := rfl
@[simp] lemma fst_zsmul {z : OrderSixKind} (k : ℤ) (x : OrderSixRing z) :
    (k • x).fst = k • x.fst := rfl
@[simp] lemma snd_zsmul {z : OrderSixKind} (k : ℤ) (x : OrderSixRing z) :
    (k • x).snd = k • x.snd := rfl
@[simp] lemma fst_mul {z : OrderSixKind} (x y : OrderSixRing z) :
    (x * y).fst = if z = .h23 then x.fst * y.fst else 0 := by cases z <;> rfl
@[simp] lemma snd_mul {z : OrderSixKind} (x y : OrderSixRing z) :
    (x * y).snd = if z = .h32 then x.snd * y.snd else 0 := by cases z <;> rfl

/-- First coordinate of a product in `H23`. -/
lemma fst_mul_h23 (x y : H23) : (x * y).fst = x.fst * y.fst := rfl

/-- Second coordinate of a product in `H23`. -/
lemma snd_mul_h23 (x y : H23) : (x * y).snd = 0 := rfl

/-- First coordinate of a product in `H32`. -/
lemma fst_mul_h32 (x y : H32) : (x * y).fst = 0 := rfl

/-- Second coordinate of a product in `H32`. -/
lemma snd_mul_h32 (x y : H32) : (x * y).snd = x.snd * y.snd := rfl

/-- `OrderSixRing z` has `6` elements. -/
theorem card_orderSixRing (z : OrderSixKind) : Fintype.card (OrderSixRing z) = 6 := by
  let e : OrderSixRing z ≃ ZMod 2 × ZMod 3 :=
    ⟨fun x ↦ (x.fst, x.snd), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_prod, ZMod.card, ZMod.card]

/-- `OrderSixRing z` has `Nat.card` equal to `6`. -/
theorem natCard_orderSixRing (z : OrderSixKind) : Nat.card (OrderSixRing z) = 6 := by
  rw [Nat.card_eq_fintype_card, card_orderSixRing]

section Elements

/-- Generator `a = (1, 0)` of `OrderSixRing z`. -/
def a {z : OrderSixKind} : OrderSixRing z := ⟨1, 0⟩
/-- Generator `b = (0, 1)` of `OrderSixRing z`. -/
def b {z : OrderSixKind} : OrderSixRing z := ⟨0, 1⟩
/-- Element `c = a + b = (1, 1)` of `OrderSixRing z`. -/
def c {z : OrderSixKind} : OrderSixRing z := a + b
/-- Element `d = 2 • b = (0, 2)` of `OrderSixRing z`. -/
def d {z : OrderSixKind} : OrderSixRing z := (2 : ℕ) • b
/-- Element `e = a + 2 • b = (1, 2)` of `OrderSixRing z`. -/
def e {z : OrderSixKind} : OrderSixRing z := a + (2 : ℕ) • b

/-- Definitional unfolding of `c`. -/
lemma c_def {z : OrderSixKind} : (c : OrderSixRing z) = a + b := rfl

/-- Definitional unfolding of `d`. -/
lemma d_def {z : OrderSixKind} : (d : OrderSixRing z) = (2 : ℕ) • b := rfl

/-- Definitional unfolding of `e`. -/
lemma e_def {z : OrderSixKind} : (e : OrderSixRing z) = a + (2 : ℕ) • b := rfl

@[simp] lemma fst_a {z : OrderSixKind} : (a : OrderSixRing z).fst = 1 := rfl
@[simp] lemma snd_a {z : OrderSixKind} : (a : OrderSixRing z).snd = 0 := rfl
@[simp] lemma fst_b {z : OrderSixKind} : (b : OrderSixRing z).fst = 0 := rfl
@[simp] lemma snd_b {z : OrderSixKind} : (b : OrderSixRing z).snd = 1 := rfl
@[simp] lemma fst_c {z : OrderSixKind} : (c : OrderSixRing z).fst = 1 := by cases z <;> decide
@[simp] lemma snd_c {z : OrderSixKind} : (c : OrderSixRing z).snd = 1 := by cases z <;> decide
@[simp] lemma fst_d {z : OrderSixKind} : (d : OrderSixRing z).fst = 0 := by cases z <;> decide
@[simp] lemma snd_d {z : OrderSixKind} : (d : OrderSixRing z).snd = 2 := by cases z <;> decide
@[simp] lemma fst_e {z : OrderSixKind} : (e : OrderSixRing z).fst = 1 := by cases z <;> decide
@[simp] lemma snd_e {z : OrderSixKind} : (e : OrderSixRing z).snd = 2 := by cases z <;> decide

@[simp] lemma two_nsmul_a {z : OrderSixKind} : (2 : ℕ) • (a : OrderSixRing z) = 0 := by
  cases z <;> decide
@[simp] lemma three_nsmul_b {z : OrderSixKind} : (3 : ℕ) • (b : OrderSixRing z) = 0 := by
  cases z <;> decide
@[simp] lemma a_mul_b {z : OrderSixKind} : (a : OrderSixRing z) * b = 0 := by
  cases z <;> ext <;> simp
@[simp] lemma b_mul_a {z : OrderSixKind} : (b : OrderSixRing z) * a = 0 := by
  cases z <;> ext <;> simp
@[simp] lemma a_mul_a_h23 : (a : H23) * a = a := by ext <;> simp
@[simp] lemma b_mul_b_h23 : (b : H23) * b = 0 := by ext <;> simp
@[simp] lemma a_mul_a_h32 : (a : H32) * a = 0 := by ext <;> simp
@[simp] lemma b_mul_b_h32 : (b : H32) * b = b := by ext <;> simp

private lemma zmodTwo_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide
private lemma zmodThree_one_ne_zero : (1 : ZMod 3) ≠ 0 := by decide
private lemma zmodThree_two_ne_zero : (2 : ZMod 3) ≠ 0 := by decide
private lemma zmodTwo_eq_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]
private lemma zmodThree_eq_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]

/-- Every element of `OrderSixRing z` is one of `0, a, b, c, d, e`. -/
theorem orderSixRing_eq_cases {z : OrderSixKind} (x : OrderSixRing z) :
    x = 0 ∨ x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e := by
  rcases x with ⟨x₁, x₂⟩
  rcases zmodTwo_eq_cases x₁ with rfl | rfl <;> rcases zmodThree_eq_cases x₂ with rfl | rfl | rfl
  · exact Or.inl (by cases z <;> decide)
  · exact Or.inr (Or.inr (Or.inl (by cases z <;> decide)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by cases z <;> decide)))))
  · exact Or.inr (Or.inl (by cases z <;> decide))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by cases z <;> decide))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by cases z <;> decide)))))

/-- `0 ≠ a` in `OrderSixRing z`. -/
lemma zero_ne_a {z : OrderSixKind} : (0 : OrderSixRing z) ≠ a := by cases z <;> decide
/-- `0 ≠ b` in `OrderSixRing z`. -/
lemma zero_ne_b {z : OrderSixKind} : (0 : OrderSixRing z) ≠ b := by cases z <;> decide
/-- `0 ≠ c` in `OrderSixRing z`. -/
lemma zero_ne_c {z : OrderSixKind} : (0 : OrderSixRing z) ≠ c := by cases z <;> decide
/-- `0 ≠ d` in `OrderSixRing z`. -/
lemma zero_ne_d {z : OrderSixKind} : (0 : OrderSixRing z) ≠ d := by cases z <;> decide
/-- `0 ≠ e` in `OrderSixRing z`. -/
lemma zero_ne_e {z : OrderSixKind} : (0 : OrderSixRing z) ≠ e := by cases z <;> decide
/-- `a ≠ b` in `OrderSixRing z`. -/
lemma a_ne_b {z : OrderSixKind} : (a : OrderSixRing z) ≠ b := by cases z <;> decide
/-- `a ≠ c` in `OrderSixRing z`. -/
lemma a_ne_c {z : OrderSixKind} : (a : OrderSixRing z) ≠ c := by cases z <;> decide
/-- `a ≠ d` in `OrderSixRing z`. -/
lemma a_ne_d {z : OrderSixKind} : (a : OrderSixRing z) ≠ d := by cases z <;> decide
/-- `a ≠ e` in `OrderSixRing z`. -/
lemma a_ne_e {z : OrderSixKind} : (a : OrderSixRing z) ≠ e := by cases z <;> decide
/-- `b ≠ c` in `OrderSixRing z`. -/
lemma b_ne_c {z : OrderSixKind} : (b : OrderSixRing z) ≠ c := by cases z <;> decide
/-- `b ≠ d` in `OrderSixRing z`. -/
lemma b_ne_d {z : OrderSixKind} : (b : OrderSixRing z) ≠ d := by cases z <;> decide
/-- `b ≠ e` in `OrderSixRing z`. -/
lemma b_ne_e {z : OrderSixKind} : (b : OrderSixRing z) ≠ e := by cases z <;> decide
/-- `c ≠ d` in `OrderSixRing z`. -/
lemma c_ne_d {z : OrderSixKind} : (c : OrderSixRing z) ≠ d := by cases z <;> decide
/-- `c ≠ e` in `OrderSixRing z`. -/
lemma c_ne_e {z : OrderSixKind} : (c : OrderSixRing z) ≠ e := by cases z <;> decide
/-- `d ≠ e` in `OrderSixRing z`. -/
lemma d_ne_e {z : OrderSixKind} : (d : OrderSixRing z) ≠ e := by cases z <;> decide

/-- The six distinguished elements `0, a, b, c, d, e` of `OrderSixRing z` are pairwise
distinct. -/
theorem orderSixRing_pairwise_ne (z : OrderSixKind) :
    ([(0 : OrderSixRing z), a, b, c, d, e]).Pairwise (· ≠ ·) := by cases z <;> decide

/-- Complete addition table for `OrderSixRing z` (`H₂₃` and `H₃₂`) on `{0, a, b, c, d, e}`. -/
theorem orderSixRing_add_table (z : OrderSixKind) :
    ((a : OrderSixRing z) + a = 0 ∧ (a : OrderSixRing z) + b = c ∧ (a : OrderSixRing z) + c = b ∧
      (a : OrderSixRing z) + d = e ∧ (a : OrderSixRing z) + e = d) ∧
    ((b : OrderSixRing z) + a = c ∧ (b : OrderSixRing z) + b = d ∧ (b : OrderSixRing z) + c = e ∧
      (b : OrderSixRing z) + d = 0 ∧ (b : OrderSixRing z) + e = a) ∧
    ((c : OrderSixRing z) + a = b ∧ (c : OrderSixRing z) + b = e ∧ (c : OrderSixRing z) + c = d ∧
      (c : OrderSixRing z) + d = a ∧ (c : OrderSixRing z) + e = 0) ∧
    ((d : OrderSixRing z) + a = e ∧ (d : OrderSixRing z) + b = 0 ∧ (d : OrderSixRing z) + c = a ∧
      (d : OrderSixRing z) + d = b ∧ (d : OrderSixRing z) + e = c) ∧
    ((e : OrderSixRing z) + a = d ∧ (e : OrderSixRing z) + b = a ∧ (e : OrderSixRing z) + c = 0 ∧
      (e : OrderSixRing z) + d = c ∧ (e : OrderSixRing z) + e = b) := by cases z <;> decide

/-- Complete multiplication table for `H₂₃` on `{0, a, b, c, d, e}`. -/
theorem orderSixRing_mul_table_h23 :
    ((a : H23) * a = a ∧ (a : H23) * b = 0 ∧ (a : H23) * c = a ∧ (a : H23) * d = 0 ∧
      (a : H23) * e = a) ∧
    ((b : H23) * a = 0 ∧ (b : H23) * b = 0 ∧ (b : H23) * c = 0 ∧ (b : H23) * d = 0 ∧
      (b : H23) * e = 0) ∧
    ((c : H23) * a = a ∧ (c : H23) * b = 0 ∧ (c : H23) * c = a ∧ (c : H23) * d = 0 ∧
      (c : H23) * e = a) ∧
    ((d : H23) * a = 0 ∧ (d : H23) * b = 0 ∧ (d : H23) * c = 0 ∧ (d : H23) * d = 0 ∧
      (d : H23) * e = 0) ∧
    ((e : H23) * a = a ∧ (e : H23) * b = 0 ∧ (e : H23) * c = a ∧ (e : H23) * d = 0 ∧
      (e : H23) * e = a) := by decide

/-- Complete multiplication table for `H₃₂` on `{0, a, b, c, d, e}`. -/
theorem orderSixRing_mul_table_h32 :
    ((a : H32) * a = 0 ∧ (a : H32) * b = 0 ∧ (a : H32) * c = 0 ∧ (a : H32) * d = 0 ∧
      (a : H32) * e = 0) ∧
    ((b : H32) * a = 0 ∧ (b : H32) * b = b ∧ (b : H32) * c = b ∧ (b : H32) * d = d ∧
      (b : H32) * e = d) ∧
    ((c : H32) * a = 0 ∧ (c : H32) * b = b ∧ (c : H32) * c = b ∧ (c : H32) * d = d ∧
      (c : H32) * e = d) ∧
    ((d : H32) * a = 0 ∧ (d : H32) * b = d ∧ (d : H32) * c = d ∧ (d : H32) * d = b ∧
      (d : H32) * e = b) ∧
    ((e : H32) * a = 0 ∧ (e : H32) * b = d ∧ (e : H32) * c = d ∧ (e : H32) * d = b ∧
      (e : H32) * e = b) := by decide

/-- `OrderSixRing z` has no left multiplicative identity. -/
theorem not_exists_left_one (z : OrderSixKind) :
    ¬ ∃ u : OrderSixRing z, ∀ x, u * x = x := by
  rintro ⟨u, hu⟩
  cases z
  · have hb := congrArg OrderSixRing.snd (hu b); simp at hb
  · have ha := congrArg OrderSixRing.fst (hu a); simp at ha

/-- `OrderSixRing z` has no right multiplicative identity. -/
theorem not_exists_right_one (z : OrderSixKind) :
    ¬ ∃ u : OrderSixRing z, ∀ x, x * u = x := by
  rintro ⟨u, hu⟩; exact not_exists_left_one z ⟨u, fun x ↦ (mul_comm u x).trans (hu x)⟩

end Elements

/-! ### Part 2: Maximal Two-Sided Ideals `J_a, J_b` and Direct Sum Decomposition -/

section Ideals

/-- The two-sided ideal `J_a = {0, a} = {x | x.snd = 0}` of `OrderSixRing z`. -/
def idealA (z : OrderSixKind) : TwoSidedIdeal (OrderSixRing z) :=
  TwoSidedIdeal.mk' {x : OrderSixRing z | x.snd = 0} rfl
    (fun hx hy ↦ by simp only [Set.mem_ofPred_eq, snd_add] at hx hy ⊢; simp [hx, hy])
    (fun hx ↦ by simp only [Set.mem_ofPred_eq, snd_neg] at hx ⊢; simp [hx])
    (fun {x y} hy ↦ by cases z <;> simp_all)
    (fun {x y} hx ↦ by cases z <;> simp_all)

/-- The two-sided ideal `J_b = {0, b, d} = {x | x.fst = 0}` of `OrderSixRing z`. -/
def idealB (z : OrderSixKind) : TwoSidedIdeal (OrderSixRing z) :=
  TwoSidedIdeal.mk' {x : OrderSixRing z | x.fst = 0} rfl
    (fun hx hy ↦ by simp only [Set.mem_ofPred_eq, fst_add] at hx hy ⊢; simp [hx, hy])
    (fun hx ↦ by simp only [Set.mem_ofPred_eq, fst_neg] at hx ⊢; simp [hx])
    (fun {x y} hy ↦ by cases z <;> simp_all)
    (fun {x y} hx ↦ by cases z <;> simp_all)

@[simp] lemma mem_idealA_iff {z : OrderSixKind} {x : OrderSixRing z} :
    x ∈ idealA z ↔ x.snd = 0 := by simp [idealA]
@[simp] lemma mem_idealB_iff {z : OrderSixKind} {x : OrderSixRing z} :
    x ∈ idealB z ↔ x.fst = 0 := by simp [idealB]

/-- `idealA z` is a proper ideal. -/
lemma idealA_ne_top (z : OrderSixKind) : idealA z ≠ ⊤ := fun h ↦ by
  have hb : (b : OrderSixRing z) ∈ idealA z := h.symm ▸ TwoSidedIdeal.mem_top (R := OrderSixRing z)
  simp at hb

/-- `idealB z` is a proper ideal. -/
lemma idealB_ne_top (z : OrderSixKind) : idealB z ≠ ⊤ := fun h ↦ by
  have ha : (a : OrderSixRing z) ∈ idealB z := h.symm ▸ TwoSidedIdeal.mem_top (R := OrderSixRing z)
  simp at ha

/-- `idealA z` and `idealB z` are distinct ideals. -/
lemma idealA_ne_idealB (z : OrderSixKind) : idealA z ≠ idealB z := fun h ↦ by
  have ha : (a : OrderSixRing z) ∈ idealB z := h ▸ (mem_idealA_iff.mpr rfl)
  simp at ha

private lemma a_eq_three_nsmul_c {z : OrderSixKind} : (a : OrderSixRing z) = (3 : ℕ) • c := by
  cases z <;> decide
private lemma b_eq_four_nsmul_c {z : OrderSixKind} : (b : OrderSixRing z) = (4 : ℕ) • c := by
  cases z <;> decide
private lemma b_eq_two_nsmul_d {z : OrderSixKind} : (b : OrderSixRing z) = (2 : ℕ) • d := by
  cases z <;> decide
private lemma a_eq_three_nsmul_e {z : OrderSixKind} : (a : OrderSixRing z) = (3 : ℕ) • e := by
  cases z <;> decide
private lemma b_eq_two_nsmul_e {z : OrderSixKind} : (b : OrderSixRing z) = (2 : ℕ) • e := by
  cases z <;> decide

/-- Classification of all two-sided ideals of `OrderSixRing z`: the only two-sided ideals are
`⊥`, `idealA z`, `idealB z`, and `⊤`. -/
theorem twoSidedIdeal_eq_cases {z : OrderSixKind} (I : TwoSidedIdeal (OrderSixRing z)) :
    I = ⊥ ∨ I = idealA z ∨ I = idealB z ∨ I = ⊤ := by
  have hac : (a : OrderSixRing z) + b = c := rfl
  have h2b : (2 : ℕ) • (b : OrderSixRing z) = d := rfl
  have ha2b : (a : OrderSixRing z) + (2 : ℕ) • b = e := rfl
  by_cases ha : (a : OrderSixRing z) ∈ I <;> by_cases hb : (b : OrderSixRing z) ∈ I
  · refine Or.inr (Or.inr (Or.inr (eq_top_iff.mpr fun x _ ↦ ?_)))
    rcases orderSixRing_eq_cases x with rfl | rfl | rfl | rfl | rfl | rfl
    · exact I.zero_mem
    · exact ha
    · exact hb
    · exact hac ▸ I.add_mem ha hb
    · exact h2b ▸ I.nsmul_mem 2 hb
    · exact ha2b ▸ I.add_mem ha (I.nsmul_mem 2 hb)
  · refine Or.inr (Or.inl (TwoSidedIdeal.ext fun x ↦ ?_))
    rw [mem_idealA_iff]; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rcases orderSixRing_eq_cases x with rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · rfl
      · exact absurd hx hb
      · exact absurd (b_eq_four_nsmul_c ▸ I.nsmul_mem 4 hx) hb
      · exact absurd (b_eq_two_nsmul_d ▸ I.nsmul_mem 2 hx) hb
      · exact absurd (b_eq_two_nsmul_e ▸ I.nsmul_mem 2 hx) hb
    · rcases orderSixRing_eq_cases x with rfl | rfl | rfl | rfl | rfl | rfl
      · exact I.zero_mem
      · exact ha
      all_goals
        first | exact absurd hx zmodThree_one_ne_zero | exact absurd hx zmodThree_two_ne_zero
  · refine Or.inr (Or.inr (Or.inl (TwoSidedIdeal.ext fun x ↦ ?_)))
    rw [mem_idealB_iff]; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rcases orderSixRing_eq_cases x with rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · exact absurd hx ha
      · rfl
      · exact absurd (a_eq_three_nsmul_c ▸ I.nsmul_mem 3 hx) ha
      · rfl
      · exact absurd (a_eq_three_nsmul_e ▸ I.nsmul_mem 3 hx) ha
    · rcases orderSixRing_eq_cases x with rfl | rfl | rfl | rfl | rfl | rfl
      · exact I.zero_mem
      · exact absurd hx zmodTwo_one_ne_zero
      · exact hb
      · exact absurd hx zmodTwo_one_ne_zero
      · exact h2b ▸ I.nsmul_mem 2 hb
      · exact absurd hx zmodTwo_one_ne_zero
  · refine Or.inl (TwoSidedIdeal.ext fun x ↦ ?_)
    rw [TwoSidedIdeal.mem_bot]; refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ I.zero_mem⟩
    rcases orderSixRing_eq_cases x with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact absurd hx ha
    · exact absurd hx hb
    · exact absurd (a_eq_three_nsmul_c ▸ I.nsmul_mem 3 hx) ha
    · exact absurd (b_eq_two_nsmul_d ▸ I.nsmul_mem 2 hx) hb
    · exact absurd (a_eq_three_nsmul_e ▸ I.nsmul_mem 3 hx) ha

/-- `idealA z` is a maximal (coatom) two-sided ideal of `OrderSixRing z`. -/
theorem isCoatom_idealA (z : OrderSixKind) : IsCoatom (idealA z) := by
  refine ⟨idealA_ne_top z, fun J hJ ↦ ?_⟩
  rcases twoSidedIdeal_eq_cases J with rfl | rfl | rfl | rfl
  · have ha : (a : OrderSixRing z) ∈ (⊥ : TwoSidedIdeal _) := hJ.le (mem_idealA_iff.mpr rfl)
    rw [TwoSidedIdeal.mem_bot] at ha; exact absurd ha.symm zero_ne_a
  · exact absurd hJ (lt_irrefl _)
  · have ha : (a : OrderSixRing z) ∈ idealB z := hJ.le (mem_idealA_iff.mpr rfl)
    exact absurd (mem_idealB_iff.mp ha) zmodTwo_one_ne_zero
  · rfl

/-- `idealB z` is a maximal (coatom) two-sided ideal of `OrderSixRing z`. -/
theorem isCoatom_idealB (z : OrderSixKind) : IsCoatom (idealB z) := by
  refine ⟨idealB_ne_top z, fun J hJ ↦ ?_⟩
  rcases twoSidedIdeal_eq_cases J with rfl | rfl | rfl | rfl
  · have hb : (b : OrderSixRing z) ∈ (⊥ : TwoSidedIdeal _) := hJ.le (mem_idealB_iff.mpr rfl)
    rw [TwoSidedIdeal.mem_bot] at hb; exact absurd hb.symm zero_ne_b
  · have hb : (b : OrderSixRing z) ∈ idealA z := hJ.le (mem_idealB_iff.mpr rfl)
    exact absurd (mem_idealA_iff.mp hb) zmodThree_one_ne_zero
  · exact absurd hJ (lt_irrefl _)
  · rfl

/-- The intersection of `idealA z` and `idealB z` is `⊥`. -/
theorem idealA_inf_idealB (z : OrderSixKind) : idealA z ⊓ idealB z = ⊥ := by
  ext x; simp [TwoSidedIdeal.mem_inf, OrderSixRing.ext_iff, and_comm]

/-- The join of `idealA z` and `idealB z` is `⊤`. -/
theorem idealA_sup_idealB (z : OrderSixKind) : idealA z ⊔ idealB z = ⊤ := by
  ext x
  simp only [TwoSidedIdeal.mem_sup, mem_idealA_iff, mem_idealB_iff, TwoSidedIdeal.mem_top,
    iff_true]
  exact ⟨⟨x.fst, 0⟩, rfl, ⟨0, x.snd⟩, rfl, by ext <;> simp⟩

/-- `idealA z` and `idealB z` form a complementary pair in the lattice of two-sided ideals,
giving the direct sum decomposition `H_z = J_a ⊕ J_b`. -/
theorem isCompl_idealA_idealB (z : OrderSixKind) : IsCompl (idealA z) (idealB z) :=
  IsCompl.of_eq (idealA_inf_idealB z) (idealA_sup_idealB z)

/-- Every element of `OrderSixRing z` decomposes uniquely as a sum of an element of `idealA z`
and an element of `idealB z`. -/
theorem existsUnique_add_idealA_idealB {z : OrderSixKind} (x : OrderSixRing z) :
    ∃! p : idealA z × idealB z, (p.1 : OrderSixRing z) + p.2 = x := by
  refine ⟨(⟨⟨x.fst, 0⟩, mem_idealA_iff.mpr rfl⟩, ⟨⟨0, x.snd⟩, mem_idealB_iff.mpr rfl⟩),
    by ext <;> simp, ?_⟩
  rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ h
  have hu_snd : u.snd = 0 := mem_idealA_iff.mp hu
  have hv_fst : v.fst = 0 := mem_idealB_iff.mp hv
  have h1 := congrArg OrderSixRing.fst h; have h2 := congrArg OrderSixRing.snd h
  simp only [fst_add, hv_fst, add_zero, snd_add, hu_snd, zero_add] at h1 h2
  ext <;> simp [h1, h2, hu_snd, hv_fst]

/-- Natural `ZMod 2` scalar action on `idealA z`. -/
instance instSMulZModTwoIdealA (z : OrderSixKind) : SMul (ZMod 2) (idealA z) where
  smul k r := ⟨⟨k * r.1.fst, 0⟩, mem_idealA_iff.mpr rfl⟩

@[simp] lemma coe_smul_idealA {z : OrderSixKind} (k : ZMod 2) (r : idealA z) :
    ((k • r : idealA z) : OrderSixRing z) = ⟨k * r.1.fst, 0⟩ := rfl

/-- Natural `ZMod 2`-module structure on `idealA z`. -/
instance instModuleZModTwoIdealA (z : OrderSixKind) : Module (ZMod 2) (idealA z) where
  one_smul r := Subtype.ext (OrderSixRing.ext (one_mul _) (mem_idealA_iff.mp r.2).symm)
  mul_smul _ _ _ := Subtype.ext (OrderSixRing.ext (mul_assoc _ _ _) rfl)
  smul_zero _ := Subtype.ext (OrderSixRing.ext (mul_zero _) rfl)
  smul_add _ _ _ := Subtype.ext (OrderSixRing.ext (mul_add _ _ _) rfl)
  add_smul _ _ _ := Subtype.ext (OrderSixRing.ext (add_mul _ _ _) rfl)
  zero_smul _ := Subtype.ext (OrderSixRing.ext (zero_mul _) rfl)

/-- Natural `ZMod 3` scalar action on `idealB z`. -/
instance instSMulZModThreeIdealB (z : OrderSixKind) : SMul (ZMod 3) (idealB z) where
  smul k r := ⟨⟨0, k * r.1.snd⟩, mem_idealB_iff.mpr rfl⟩

@[simp] lemma coe_smul_idealB {z : OrderSixKind} (k : ZMod 3) (r : idealB z) :
    ((k • r : idealB z) : OrderSixRing z) = ⟨0, k * r.1.snd⟩ := rfl

/-- Natural `ZMod 3`-module structure on `idealB z`. -/
instance instModuleZModThreeIdealB (z : OrderSixKind) : Module (ZMod 3) (idealB z) where
  one_smul r := Subtype.ext (OrderSixRing.ext (mem_idealB_iff.mp r.2).symm (one_mul _))
  mul_smul _ _ _ := Subtype.ext (OrderSixRing.ext rfl (mul_assoc _ _ _))
  smul_zero _ := Subtype.ext (OrderSixRing.ext rfl (mul_zero _))
  smul_add _ _ _ := Subtype.ext (OrderSixRing.ext rfl (mul_add _ _ _))
  add_smul _ _ _ := Subtype.ext (OrderSixRing.ext rfl (add_mul _ _ _))
  zero_smul _ := Subtype.ext (OrderSixRing.ext rfl (zero_mul _))

/-- Natural `ZMod 2`-linear isomorphism `idealA z ≃ₗ[ZMod 2] ZMod 2`. -/
def idealALinearEquiv (z : OrderSixKind) : idealA z ≃ₗ[ZMod 2] ZMod 2 where
  toFun r := r.1.fst; invFun u := ⟨⟨u, 0⟩, mem_idealA_iff.mpr rfl⟩
  left_inv r := Subtype.ext (OrderSixRing.ext rfl (mem_idealA_iff.mp r.2).symm)
  right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp] lemma idealALinearEquiv_apply (z : OrderSixKind) (r : idealA z) :
    idealALinearEquiv z r = r.1.fst := rfl
@[simp] lemma idealALinearEquiv_symm_apply (z : OrderSixKind) (u : ZMod 2) :
    ((idealALinearEquiv z).symm u : OrderSixRing z) = ⟨u, 0⟩ := rfl

/-- Natural `ZMod 3`-linear isomorphism `idealB z ≃ₗ[ZMod 3] ZMod 3`. -/
def idealBLinearEquiv (z : OrderSixKind) : idealB z ≃ₗ[ZMod 3] ZMod 3 where
  toFun r := r.1.snd; invFun v := ⟨⟨0, v⟩, mem_idealB_iff.mpr rfl⟩
  left_inv r := Subtype.ext (OrderSixRing.ext (mem_idealB_iff.mp r.2).symm rfl)
  right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp] lemma idealBLinearEquiv_apply (z : OrderSixKind) (r : idealB z) :
    idealBLinearEquiv z r = r.1.snd := rfl
@[simp] lemma idealBLinearEquiv_symm_apply (z : OrderSixKind) (v : ZMod 3) :
    ((idealBLinearEquiv z).symm v : OrderSixRing z) = ⟨0, v⟩ := rfl

/-- In `H₂₃`, `idealA .h23` is isomorphic as a ring to `ZMod 2`. -/
def idealARingEquiv : idealA .h23 ≃+* ZMod 2 where
  toFun r := r.1.fst; invFun u := ⟨⟨u, 0⟩, mem_idealA_iff.mpr rfl⟩
  left_inv r := Subtype.ext (OrderSixRing.ext rfl (mem_idealA_iff.mp r.2).symm)
  right_inv _ := rfl; map_mul' _ _ := rfl; map_add' _ _ := rfl

@[simp] lemma idealARingEquiv_apply (r : idealA .h23) : idealARingEquiv r = r.1.fst := rfl
@[simp] lemma idealARingEquiv_symm_apply (u : ZMod 2) :
    (idealARingEquiv.symm u : H23) = ⟨u, 0⟩ := rfl

/-- In `H₃₂`, `idealB .h32` is isomorphic as a ring to `ZMod 3`. -/
def idealBRingEquiv : idealB .h32 ≃+* ZMod 3 where
  toFun r := r.1.snd; invFun v := ⟨⟨0, v⟩, mem_idealB_iff.mpr rfl⟩
  left_inv r := Subtype.ext (OrderSixRing.ext (mem_idealB_iff.mp r.2).symm rfl)
  right_inv _ := rfl; map_mul' _ _ := rfl; map_add' _ _ := rfl

@[simp] lemma idealBRingEquiv_apply (r : idealB .h32) : idealBRingEquiv r = r.1.snd := rfl
@[simp] lemma idealBRingEquiv_symm_apply (v : ZMod 3) :
    (idealBRingEquiv.symm v : H32) = ⟨0, v⟩ := rfl

end Ideals

end Papers.arxiv_2508_16344
