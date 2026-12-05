module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanat Abdukhalikov, Duy Ho, San Ling,
   Gyanendra K. Verma, "Linear Complementary Pairs of Quasi-Cyclic and Quasi-Twisted Codes",
   arXiv:2504.15231 (v2), https://arxiv.org/abs/2504.15231v2, DOI:
   https://doi.org/10.3934/amc.2026036. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.Basic

import TauCeti.FieldTheory.Finite.Four

/-!
# Concrete Finite-Field Arithmetic Tables for Section 6 (`arXiv:2504.15231v2`)

Concrete kernel-decidable finite-field models for $\mathbb{F}_2$, $\mathbb{F}_3$, $\mathbb{F}_4$,
$\mathbb{F}_5$, and $\mathbb{F}_9$ with injective/surjective ring homomorphisms into `ZMod 2`,
`ZMod 3`, arbitrary four-element fields $F$ with $w^2 + w + 1 = 0$, `ZMod 5`, and arbitrary
nine-element fields $F$ with $w^2 + 2w + 2 = 0$, used purely as computational proof helpers in
Section 6.

## Main declarations

* `Papers.arxiv_2504_15231.F2`, `Papers.arxiv_2504_15231.F3`,
  `Papers.arxiv_2504_15231.F4`, `Papers.arxiv_2504_15231.F5`,
  `Papers.arxiv_2504_15231.F9`: concrete finite-field carrier enums and table operations for fast
  kernel reduction.
* `Papers.arxiv_2504_15231.F2_props`, `Papers.arxiv_2504_15231.F3_props`,
  `Papers.arxiv_2504_15231.F4_props`, `Papers.arxiv_2504_15231.F5_props`,
  `Papers.arxiv_2504_15231.F9_props`: bijection and ring-homomorphism certificates to canonical
  finite-field carriers.
-/

public section

namespace Papers.arxiv_2504_15231

/-- Local primality witness equipping `ZMod 2` with its field structure. -/
local instance instFactPrimeTwoFF : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- Local primality witness equipping `ZMod 3` with its field structure. -/
local instance instFactPrimeThreeFF : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Local primality witness equipping `ZMod 5` with its field structure. -/
local instance instFactPrimeFiveFF : Fact (Nat.Prime 5) := ⟨by decide⟩

/-! ### Concrete representation of $\mathbb{F}_2$ -/

/-- Concrete two-element enumeration for kernel-checked $\mathbb{F}_2$ arithmetic. -/
inductive F2 : Type
  | v0 | v1
  deriving DecidableEq

/-- Nonzero test on `F2`. -/
@[expose] def F2.isNz : F2 → Bool | .v0 => false | .v1 => true

/-- Addition table on `F2` (XOR). -/
@[expose] def F2.add : F2 → F2 → F2
  | .v0, b => b | .v1, .v0 => .v1 | .v1, .v1 => .v0

/-- Multiplication table on `F2` (AND). -/
@[expose] def F2.mul : F2 → F2 → F2
  | .v0, _ => .v0 | _, .v0 => .v0 | .v1, .v1 => .v1

/-- Conversion from natural numbers to `F2` (`n % 2 = 0 ↦ v0`, `_ ↦ v1`). -/
@[expose] def F2.fromNat (n : ℕ) : F2 := if n % 2 = 0 then .v0 else .v1

/-- Decoding `F2` into `ZMod 2`. -/
@[expose] def F2.dec : F2 → ZMod 2 | .v0 => 0 | .v1 => 1

/-- Simp equation for `F2.dec .v0`. -/
@[simp] theorem F2.dec_v0 : F2.dec .v0 = 0 := rfl

/-- Simp equation for `F2.dec .v1`. -/
@[simp] theorem F2.dec_v1 : F2.dec .v1 = 1 := rfl

/-- Complete list of elements of `F2`. -/
@[expose] def allF2 : List F2 := [.v0, .v1]

/-- List of nonzero elements of `F2`. -/
@[expose] def nzF2 : List F2 := [.v1]

/-- Every element of `F2` belongs to `allF2`. -/
theorem mem_allF2 (a : F2) : a ∈ allF2 := by cases a <;> simp [allF2]

/-- Bijection and ring-homomorphism properties of `F2.dec : F2 → ZMod 2`. -/
theorem F2_props :
    Function.Injective F2.dec ∧ Function.Surjective F2.dec ∧
      (∀ a : F2, a.isNz = true ↔ a ≠ .v0) ∧
      (∀ a b, F2.dec (F2.add a b) = F2.dec a + F2.dec b) ∧
      (∀ a b, F2.dec (F2.mul a b) = F2.dec a * F2.dec b) ∧
      (∀ a : F2, a ≠ .v0 → a ∈ nzF2) := by
  refine ⟨fun a b h ↦ by cases a <;> cases b <;> first | rfl | exact absurd h (by decide),
    fun c ↦ ⟨F2.fromNat c.val, by fin_cases c <;> rfl⟩,
    fun a ↦ by cases a <;> simp [F2.isNz], fun a b ↦ by cases a <;> cases b <;> decide,
    fun a b ↦ by cases a <;> cases b <;> decide, fun a ha ↦ by cases a <;> simp_all [nzF2]⟩

/-! ### Concrete representation of $\mathbb{F}_3$ -/

/-- Concrete three-element enumeration for kernel-checked $\mathbb{F}_3$ arithmetic. -/
inductive F3 : Type
  | v0 | v1 | v2
  deriving DecidableEq

/-- Nonzero test on `F3`. -/
@[expose] def F3.isNz : F3 → Bool | .v0 => false | _ => true

/-- Addition table on `F3`. -/
@[expose] def F3.add : F3 → F3 → F3
  | .v0, b => b
  | .v1, .v0 => .v1 | .v1, .v1 => .v2 | .v1, .v2 => .v0
  | .v2, .v0 => .v2 | .v2, .v1 => .v0 | .v2, .v2 => .v1

/-- Multiplication table on `F3`. -/
@[expose] def F3.mul : F3 → F3 → F3
  | .v0, _ => .v0 | _, .v0 => .v0 | .v1, b => b | b, .v1 => b | .v2, .v2 => .v1

/-- Conversion from natural numbers to `F3` (`0 ↦ v0`, `1 ↦ v1`, `_ ↦ v2`). -/
@[expose] def F3.fromNat (n : ℕ) : F3 :=
  match n with | 0 => .v0 | 1 => .v1 | _ => .v2

/-- Decoding `F3` into `ZMod 3`. -/
@[expose] def F3.dec : F3 → ZMod 3 | .v0 => 0 | .v1 => 1 | .v2 => 2

/-- Simp equation for `F3.dec .v0`. -/
@[simp] theorem F3.dec_v0 : F3.dec .v0 = 0 := rfl

/-- Simp equation for `F3.dec .v1`. -/
@[simp] theorem F3.dec_v1 : F3.dec .v1 = 1 := rfl

/-- Simp equation for `F3.dec .v2`. -/
@[simp] theorem F3.dec_v2 : F3.dec .v2 = 2 := rfl

/-- Complete list of elements of `F3`. -/
@[expose] def allF3 : List F3 := [.v0, .v1, .v2]

/-- Bijection and ring-homomorphism properties of `F3.dec : F3 → ZMod 3`. -/
theorem F3_props :
    Function.Injective F3.dec ∧ Function.Surjective F3.dec ∧
      (∀ a : F3, a.isNz = true ↔ a ≠ .v0) ∧
      (∀ a b, (F3.add a b).dec = a.dec + b.dec) ∧
      (∀ a b, (F3.mul a b).dec = a.dec * b.dec) ∧
      (∀ a : F3, a ∈ allF3) := by
  refine ⟨fun a b h ↦ by cases a <;> cases b <;> first | rfl | exact absurd h (by decide),
    fun c ↦ ⟨F3.fromNat c.val, by fin_cases c <;> rfl⟩,
    fun a ↦ by cases a <;> simp [F3.isNz], fun a b ↦ by cases a <;> cases b <;> decide,
    fun a b ↦ by cases a <;> cases b <;> decide, fun a ↦ by cases a <;> simp [allF3]⟩

/-! ### Concrete representation of $\mathbb{F}_4$ -/

/-- Concrete four-element enumeration for kernel-checked $\mathbb{F}_4$ arithmetic
(`0`, `1`, `w`, `1 + w` with `w^2 + w + 1 = 0`). -/
inductive F4 : Type
  | v0 | v1 | v2 | v3
  deriving DecidableEq

/-- Nonzero test on `F4`. -/
@[expose] def F4.isNz : F4 → Bool | .v0 => false | _ => true

/-- Addition table on `F4`. -/
@[expose] def F4.add : F4 → F4 → F4
  | .v0, b => b | a, .v0 => a
  | .v1, .v1 => .v0 | .v1, .v2 => .v3 | .v1, .v3 => .v2
  | .v2, .v1 => .v3 | .v2, .v2 => .v0 | .v2, .v3 => .v1
  | .v3, .v1 => .v2 | .v3, .v2 => .v1 | .v3, .v3 => .v0

/-- Multiplication table on `F4`. -/
@[expose] def F4.mul : F4 → F4 → F4
  | .v0, _ => .v0 | _, .v0 => .v0 | .v1, b => b | a, .v1 => a
  | .v2, .v2 => .v3 | .v2, .v3 => .v1 | .v3, .v2 => .v1 | .v3, .v3 => .v2

/-- Conversion from natural numbers to `F4` (`0 ↦ 0`, `1 ↦ 1`, `2 ↦ w`, `_ ↦ 1 + w`). -/
@[expose] def F4.fromNat (n : ℕ) : F4 :=
  match n with | 0 => .v0 | 1 => .v1 | 2 => .v2 | _ => .v3

/-- Decoding `F4` into any ring containing `w`. -/
@[expose] def F4.dec {F : Type*} [Semiring F] (w : F) : F4 → F
  | .v0 => 0 | .v1 => 1 | .v2 => w | .v3 => 1 + w

/-- Simp equation for `F4.dec w .v0`. -/
@[simp] theorem F4.dec_v0 {F : Type*} [Semiring F] (w : F) : F4.dec w .v0 = 0 := rfl

/-- Simp equation for `F4.dec w .v1`. -/
@[simp] theorem F4.dec_v1 {F : Type*} [Semiring F] (w : F) : F4.dec w .v1 = 1 := rfl

/-- Simp equation for `F4.dec w .v2`. -/
@[simp] theorem F4.dec_v2 {F : Type*} [Semiring F] (w : F) : F4.dec w .v2 = w := rfl

/-- Simp equation for `F4.dec w .v3`. -/
@[simp] theorem F4.dec_v3 {F : Type*} [Semiring F] (w : F) : F4.dec w .v3 = 1 + w := rfl

/-- Complete list of elements of `F4`. -/
@[expose] def allF4 : List F4 := [.v0, .v1, .v2, .v3]

/-- List of nonzero elements of `F4`. -/
@[expose] def nzF4 : List F4 := [.v1, .v2, .v3]

/-- Bijection and ring-homomorphism properties of `F4.dec w` over any four-element field `F` with
`w ^ 2 + w + 1 = 0`. -/
theorem F4_props {F : Type*} [Field F] [Fintype F] (hcard : Fintype.card F = 4)
    {w : F} (hw : w ^ 2 + w + 1 = 0) :
    (2 : F) = 0 ∧ Function.Injective (F4.dec w) ∧ Function.Surjective (F4.dec w) ∧
      (∀ a : F4, a.isNz = true ↔ a ≠ .v0) ∧
      (∀ a b, F4.dec w (F4.add a b) = F4.dec w a + F4.dec w b) ∧
      (∀ a b, F4.dec w (F4.mul a b) = F4.dec w a * F4.dec w b) ∧
      (∀ a : F4, a ∈ allF4) ∧ (∀ a : F4, a ≠ .v0 → a ∈ nzF4) := by
  have hnat : Nat.card F = 4 := by rw [Nat.card_eq_fintype_card, hcard]
  have h2 : (2 : F) = 0 := TauCeti.two_eq_zero_of_natCard_eq_four hnat
  have heq : ∀ a : F4, F4.dec w a = TauCeti.finFourEquiv hnat hw
      (match a with | .v0 => 0 | .v1 => 1 | .v2 => 2 | .v3 => 3) := fun a ↦ by
    cases a <;> rw [TauCeti.finFourEquiv_apply] <;> simp [F4.dec]
    linear_combination -hw + (1 + w) * h2
  have hinj : Function.Injective (F4.dec w) := fun a b hab ↦ by
    have h0 := (TauCeti.finFourEquiv hnat hw).injective ((heq a).symm.trans (hab.trans (heq b)))
    cases a <;> cases b <;> first | rfl | exact absurd h0 (by decide)
  have hsurj : Function.Surjective (F4.dec w) := fun y ↦ by
    obtain ⟨i, hi⟩ := (TauCeti.finFourEquiv hnat hw).surjective y
    fin_cases i
    · exact ⟨.v0, (heq .v0).trans hi⟩
    · exact ⟨.v1, (heq .v1).trans hi⟩
    · exact ⟨.v2, (heq .v2).trans hi⟩
    · exact ⟨.v3, (heq .v3).trans hi⟩
  have hpow : w ^ 2 = w + 1 := by linear_combination hw - w * h2 - h2
  refine ⟨h2, hinj, hsurj, fun a ↦ by cases a <;> simp [F4.isNz], fun a b ↦ ?_, fun a b ↦ ?_,
    fun a ↦ by cases a <;> simp [allF4], fun a ha ↦ by cases a <;> simp_all [nzF4]⟩
  · cases a <;> cases b <;> dsimp [F4.dec, F4.add] <;> ring_nf <;> simp [h2]
  · cases a <;> cases b <;> dsimp [F4.dec, F4.mul] <;>
      ring_nf <;> simp only [hpow, h2, mul_zero, add_zero] <;> ring_nf <;> simp [h2]

/-! ### Concrete representation of $\mathbb{F}_5$ -/

/-- Concrete five-element enumeration for kernel-checked $\mathbb{F}_5$ arithmetic. -/
inductive F5 : Type
  | v0 | v1 | v2 | v3 | v4
  deriving DecidableEq

/-- Nonzero test on `F5`. -/
@[expose] def F5.isNz : F5 → Bool | .v0 => false | _ => true

/-- Addition table on `F5`. -/
@[expose] def F5.add : F5 → F5 → F5
  | .v0, b => b
  | .v1, .v0 => .v1 | .v1, .v1 => .v2 | .v1, .v2 => .v3 | .v1, .v3 => .v4 | .v1, .v4 => .v0
  | .v2, .v0 => .v2 | .v2, .v1 => .v3 | .v2, .v2 => .v4 | .v2, .v3 => .v0 | .v2, .v4 => .v1
  | .v3, .v0 => .v3 | .v3, .v1 => .v4 | .v3, .v2 => .v0 | .v3, .v3 => .v1 | .v3, .v4 => .v2
  | .v4, .v0 => .v4 | .v4, .v1 => .v0 | .v4, .v2 => .v1 | .v4, .v3 => .v2 | .v4, .v4 => .v3

/-- Multiplication table on `F5`. -/
@[expose] def F5.mul : F5 → F5 → F5
  | .v0, _ => .v0 | _, .v0 => .v0 | .v1, b => b | a, .v1 => a
  | .v2, .v2 => .v4 | .v2, .v3 => .v1 | .v2, .v4 => .v3
  | .v3, .v2 => .v1 | .v3, .v3 => .v4 | .v3, .v4 => .v2
  | .v4, .v2 => .v3 | .v4, .v3 => .v2 | .v4, .v4 => .v1

/-- Conversion from natural numbers to `F5`. -/
@[expose] def F5.fromNat (n : ℕ) : F5 :=
  match n with | 0 => .v0 | 1 => .v1 | 2 => .v2 | 3 => .v3 | _ => .v4

/-- Decoding `F5` into `ZMod 5`. -/
@[expose] def F5.dec : F5 → ZMod 5 | .v0 => 0 | .v1 => 1 | .v2 => 2 | .v3 => 3 | .v4 => 4

/-- Simp equation for `F5.dec .v0`. -/
@[simp] theorem F5.dec_v0 : F5.dec .v0 = 0 := rfl

/-- Simp equation for `F5.dec .v1`. -/
@[simp] theorem F5.dec_v1 : F5.dec .v1 = 1 := rfl

/-- Simp equation for `F5.dec .v2`. -/
@[simp] theorem F5.dec_v2 : F5.dec .v2 = 2 := rfl

/-- Simp equation for `F5.dec .v3`. -/
@[simp] theorem F5.dec_v3 : F5.dec .v3 = 3 := rfl

/-- Simp equation for `F5.dec .v4`. -/
@[simp] theorem F5.dec_v4 : F5.dec .v4 = 4 := rfl

/-- List of nonzero elements of `F5`. -/
@[expose] def nzF5 : List F5 := [.v1, .v2, .v3, .v4]

/-- Bijection and ring-homomorphism properties of `F5.dec : F5 → ZMod 5`. -/
theorem F5_props :
    Function.Injective F5.dec ∧ Function.Surjective F5.dec ∧
      (∀ a : F5, a.isNz = true ↔ a ≠ .v0) ∧
      (∀ a b, (F5.add a b).dec = a.dec + b.dec) ∧
      (∀ a b, (F5.mul a b).dec = a.dec * b.dec) ∧
      (∀ a : F5, a ≠ .v0 → a ∈ nzF5) := by
  refine ⟨fun a b h ↦ by cases a <;> cases b <;> first | rfl | exact absurd h (by decide),
    fun c ↦ ⟨F5.fromNat c.val, by fin_cases c <;> rfl⟩,
    fun a ↦ by cases a <;> simp [F5.isNz], fun a b ↦ by cases a <;> cases b <;> decide,
    fun a b ↦ by cases a <;> cases b <;> decide, fun a ha ↦ by cases a <;> simp_all [nzF5]⟩

/-! ### Concrete representation of $\mathbb{F}_9$ -/

/-- Concrete nine-element enumeration for kernel-checked $\mathbb{F}_9 = \mathbb{F}_3[w]$
arithmetic (`c + d * w` with `w^2 + 2w + 2 = 0`, coded as `c + 3 * d`). -/
inductive F9 : Type
  | v0 | v1 | v2 | v3 | v4 | v5 | v6 | v7 | v8
  deriving DecidableEq

/-- Nonzero test on `F9`. -/
@[expose] def F9.isNz : F9 → Bool | .v0 => false | _ => true

/-- Addition table on `F9`. -/
@[expose] def F9.add : F9 → F9 → F9
  | .v0, b => b | a, .v0 => a
  | .v1, .v1 => .v2 | .v1, .v2 => .v0 | .v1, .v3 => .v4 | .v1, .v4 => .v5
  | .v1, .v5 => .v3 | .v1, .v6 => .v7 | .v1, .v7 => .v8 | .v1, .v8 => .v6
  | .v2, .v1 => .v0 | .v2, .v2 => .v1 | .v2, .v3 => .v5 | .v2, .v4 => .v3
  | .v2, .v5 => .v4 | .v2, .v6 => .v8 | .v2, .v7 => .v6 | .v2, .v8 => .v7
  | .v3, .v1 => .v4 | .v3, .v2 => .v5 | .v3, .v3 => .v6 | .v3, .v4 => .v7
  | .v3, .v5 => .v8 | .v3, .v6 => .v0 | .v3, .v7 => .v1 | .v3, .v8 => .v2
  | .v4, .v1 => .v5 | .v4, .v2 => .v3 | .v4, .v3 => .v7 | .v4, .v4 => .v8
  | .v4, .v5 => .v6 | .v4, .v6 => .v1 | .v4, .v7 => .v2 | .v4, .v8 => .v0
  | .v5, .v1 => .v3 | .v5, .v2 => .v4 | .v5, .v3 => .v8 | .v5, .v4 => .v6
  | .v5, .v5 => .v7 | .v5, .v6 => .v2 | .v5, .v7 => .v0 | .v5, .v8 => .v1
  | .v6, .v1 => .v7 | .v6, .v2 => .v8 | .v6, .v3 => .v0 | .v6, .v4 => .v1
  | .v6, .v5 => .v2 | .v6, .v6 => .v3 | .v6, .v7 => .v4 | .v6, .v8 => .v5
  | .v7, .v1 => .v8 | .v7, .v2 => .v6 | .v7, .v3 => .v1 | .v7, .v4 => .v2
  | .v7, .v5 => .v0 | .v7, .v6 => .v4 | .v7, .v7 => .v5 | .v7, .v8 => .v3
  | .v8, .v1 => .v6 | .v8, .v2 => .v7 | .v8, .v3 => .v2 | .v8, .v4 => .v0
  | .v8, .v5 => .v1 | .v8, .v6 => .v5 | .v8, .v7 => .v3 | .v8, .v8 => .v4

/-- Multiplication table on `F9`. -/
@[expose] def F9.mul : F9 → F9 → F9
  | .v0, _ => .v0 | _, .v0 => .v0 | .v1, b => b | a, .v1 => a
  | .v2, .v2 => .v1 | .v2, .v3 => .v6 | .v2, .v4 => .v8 | .v2, .v5 => .v7
  | .v2, .v6 => .v3 | .v2, .v7 => .v5 | .v2, .v8 => .v4
  | .v3, .v2 => .v6 | .v3, .v3 => .v4 | .v3, .v4 => .v7 | .v3, .v5 => .v1
  | .v3, .v6 => .v8 | .v3, .v7 => .v2 | .v3, .v8 => .v5
  | .v4, .v2 => .v8 | .v4, .v3 => .v7 | .v4, .v4 => .v2 | .v4, .v5 => .v3
  | .v4, .v6 => .v5 | .v4, .v7 => .v6 | .v4, .v8 => .v1
  | .v5, .v2 => .v7 | .v5, .v3 => .v1 | .v5, .v4 => .v3 | .v5, .v5 => .v8
  | .v5, .v6 => .v2 | .v5, .v7 => .v4 | .v5, .v8 => .v6
  | .v6, .v2 => .v3 | .v6, .v3 => .v8 | .v6, .v4 => .v5 | .v6, .v5 => .v2
  | .v6, .v6 => .v4 | .v6, .v7 => .v1 | .v6, .v8 => .v7
  | .v7, .v2 => .v5 | .v7, .v3 => .v2 | .v7, .v4 => .v6 | .v7, .v5 => .v4
  | .v7, .v6 => .v1 | .v7, .v7 => .v8 | .v7, .v8 => .v3
  | .v8, .v2 => .v4 | .v8, .v3 => .v5 | .v8, .v4 => .v1 | .v8, .v5 => .v6
  | .v8, .v6 => .v7 | .v8, .v7 => .v3 | .v8, .v8 => .v2

/-- Conversion from natural numbers to `F9`. -/
@[expose] def F9.fromNat (n : ℕ) : F9 :=
  match n with
  | 0 => .v0 | 1 => .v1 | 2 => .v2 | 3 => .v3 | 4 => .v4
  | 5 => .v5 | 6 => .v6 | 7 => .v7 | _ => .v8

/-- Decoding `F9` into any ring containing `w`. -/
@[expose] def F9.dec {F : Type*} [Semiring F] (w : F) : F9 → F
  | .v0 => 0 | .v1 => 1 | .v2 => 2 | .v3 => w | .v4 => 1 + w
  | .v5 => 2 + w | .v6 => 2 * w | .v7 => 1 + 2 * w | .v8 => 2 + 2 * w

/-- Simp equation for `F9.dec w .v0`. -/
@[simp] theorem F9.dec_v0 {F : Type*} [Semiring F] (w : F) : F9.dec w .v0 = 0 := rfl

/-- Simp equation for `F9.dec w .v1`. -/
@[simp] theorem F9.dec_v1 {F : Type*} [Semiring F] (w : F) : F9.dec w .v1 = 1 := rfl

/-- Simp equation for `F9.dec w .v2`. -/
@[simp] theorem F9.dec_v2 {F : Type*} [Semiring F] (w : F) : F9.dec w .v2 = 2 := rfl

/-- Simp equation for `F9.dec w .v3`. -/
@[simp] theorem F9.dec_v3 {F : Type*} [Semiring F] (w : F) : F9.dec w .v3 = w := rfl

/-- Simp equation for `F9.dec w .v4`. -/
@[simp] theorem F9.dec_v4 {F : Type*} [Semiring F] (w : F) : F9.dec w .v4 = 1 + w := rfl

/-- Simp equation for `F9.dec w .v5`. -/
@[simp] theorem F9.dec_v5 {F : Type*} [Semiring F] (w : F) : F9.dec w .v5 = 2 + w := rfl

/-- Simp equation for `F9.dec w .v6`. -/
@[simp] theorem F9.dec_v6 {F : Type*} [Semiring F] (w : F) : F9.dec w .v6 = 2 * w := rfl

/-- Simp equation for `F9.dec w .v7`. -/
@[simp] theorem F9.dec_v7 {F : Type*} [Semiring F] (w : F) : F9.dec w .v7 = 1 + 2 * w := rfl

/-- Simp equation for `F9.dec w .v8`. -/
@[simp] theorem F9.dec_v8 {F : Type*} [Semiring F] (w : F) : F9.dec w .v8 = 2 + 2 * w := rfl

/-- Complete list of elements of `F9`. -/
@[expose] def allF9 : List F9 := [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8]

/-- List of nonzero elements of `F9`. -/
@[expose] def nzF9 : List F9 := [.v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8]

private def F9.neg : F9 → F9
  | .v0 => .v0 | .v1 => .v2 | .v2 => .v1 | .v3 => .v6 | .v4 => .v8
  | .v5 => .v7 | .v6 => .v3 | .v7 => .v5 | .v8 => .v4

private def F9.cVal : F9 → ℕ
  | .v0 => 0 | .v1 => 1 | .v2 => 2 | .v3 => 0 | .v4 => 1
  | .v5 => 2 | .v6 => 0 | .v7 => 1 | .v8 => 2

private def F9.dVal : F9 → ℕ
  | .v0 => 0 | .v1 => 0 | .v2 => 0 | .v3 => 1 | .v4 => 1
  | .v5 => 1 | .v6 => 2 | .v7 => 2 | .v8 => 2

/-- Any finite field of cardinality `9` has characteristic `3`, so `(3 : F) = 0`. -/
theorem three_cast_eq_zero_of_card_nine {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 9) : (3 : F) = 0 := by
  obtain ⟨p, hchar, n, hp, hq⟩ := FiniteField.card' F
  have hpdvd : p ∣ 3 ^ 2 := by
    rw [← show 9 = 3 ^ 2 by decide, ← hcard, hq]; exact dvd_pow_self p n.ne_zero
  have hp3 : p = 3 :=
    ((Nat.dvd_prime (by decide)).mp (hp.dvd_of_dvd_pow hpdvd)).resolve_left hp.ne_one
  rw [hp3] at hchar; exact @CharP.cast_eq_zero F _ 3 hchar

/-- Any root `w` of `w ^ 2 + 2 * w + 2 = 0` in a field of cardinality `9` is nonzero. -/
theorem ne_zero_of_sq_add_two_mul_add_two {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 9) {w : F} (hw : w ^ 2 + 2 * w + 2 = 0) : w ≠ 0 := by
  have h3 : (3 : F) = 0 := three_cast_eq_zero_of_card_nine hcard
  intro hz; rw [hz, zero_pow (by decide), mul_zero, zero_add, zero_add] at hw
  exact one_ne_zero (by linear_combination -hw + h3 : (1 : F) = 0)

private lemma nat_mod_three_cast {F : Type*} [Semiring F] (h3 : (3 : F) = 0) (n : ℕ) :
    ((n % 3 : ℕ) : F) = (n : F) := by
  have h := congrArg (Nat.cast (R := F)) (Nat.div_add_mod n 3)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h3, zero_mul, zero_add] at h
  exact h

private lemma F9_add_check :
    allF9.all (fun a ↦ allF9.all fun b ↦
      (F9.add a b).cVal == (a.cVal + b.cVal) % 3 &&
        (F9.add a b).dVal == (a.dVal + b.dVal) % 3) = true := by
  decide

private lemma F9_mul_check :
    allF9.all (fun a ↦ allF9.all fun b ↦
      (F9.mul a b).cVal == (a.cVal * b.cVal + a.dVal * b.dVal) % 3 &&
        (F9.mul a b).dVal == (a.cVal * b.dVal + a.dVal * b.cVal + a.dVal * b.dVal) % 3) = true := by
  decide

private lemma F9_sub_check :
    allF9.all (fun a ↦ allF9.all fun b ↦
      !(F9.add a (F9.neg b) == .v0) || (a == b)) = true := by
  decide

private lemma F9_neg_check :
    allF9.all (fun b ↦
      ((F9.neg b).cVal + b.cVal) % 3 == 0 && ((F9.neg b).dVal + b.dVal) % 3 == 0) = true := by
  decide

private lemma F9_dec_cd {F : Type*} [CommRing F] (w : F) (x : F9) :
    F9.dec w x = (x.cVal : F) + (x.dVal : F) * w := by
  cases x <;> simp [F9.dec, F9.cVal, F9.dVal]

private lemma F9_dec_add {F : Type*} [CommRing F] (h3 : (3 : F) = 0) (w : F) (a b : F9) :
    F9.dec w (F9.add a b) = F9.dec w a + F9.dec w b := by
  have hall : ∀ x : F9, x ∈ allF9 := fun x ↦ by cases x <;> simp [allF9]
  have h := List.all_eq_true.mp (List.all_eq_true.mp F9_add_check a (hall a)) b (hall b)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rw [F9_dec_cd, h.1, h.2, nat_mod_three_cast h3, nat_mod_three_cast h3, F9_dec_cd, F9_dec_cd]
  push_cast; ring

private lemma F9_dec_mul {F : Type*} [CommRing F] (h3 : (3 : F) = 0) {w : F}
    (hw : w ^ 2 + 2 * w + 2 = 0) (a b : F9) :
    F9.dec w (F9.mul a b) = F9.dec w a * F9.dec w b := by
  have hall : ∀ x : F9, x ∈ allF9 := fun x ↦ by cases x <;> simp [allF9]
  have h := List.all_eq_true.mp (List.all_eq_true.mp F9_mul_check a (hall a)) b (hall b)
  have hpow : w ^ 2 = w + 1 := by linear_combination hw - w * h3 - h3
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rw [F9_dec_cd, h.1, h.2, nat_mod_three_cast h3, nat_mod_three_cast h3, F9_dec_cd, F9_dec_cd]
  push_cast; linear_combination -(a.dVal : F) * (b.dVal : F) * hpow

private lemma F9_dec_inj {F : Type*} [Field F] [Fintype F] (hcard : Fintype.card F = 9)
    {w : F} (hw : w ^ 2 + 2 * w + 2 = 0) : Function.Injective (F9.dec w) := by
  have h3 : (3 : F) = 0 := three_cast_eq_zero_of_card_nine hcard
  have hw0 : w ≠ 0 := ne_zero_of_sq_add_two_mul_add_two hcard hw
  have hall : ∀ x : F9, x ∈ allF9 := fun x ↦ by cases x <;> simp [allF9]
  have htwo : (2 : F) ≠ 0 := fun h2 ↦ one_ne_zero (by linear_combination -h2 + h3 : (1 : F) = 0)
  have h1not : ∀ (c d : F), c ∈ ({0, 1, 2} : Set F) → d ∈ ({0, 1, 2} : Set F) →
      c + d * w = 0 → c = 0 ∧ d = 0 := by
    intro c d hc hd hcd
    rcases hd with rfl | rfl | rfl
    · rw [zero_mul, add_zero] at hcd; exact ⟨hcd, rfl⟩
    · rw [one_mul] at hcd
      rcases hc with rfl | rfl | rfl
      · exact absurd (by simpa using hcd) hw0
      · exact absurd (by linear_combination -(w + 1) * hcd + hw : (1 : F) = 0) one_ne_zero
      · exact absurd (by linear_combination w * hcd - hw + h3 : (1 : F) = 0) one_ne_zero
    · rcases hc with rfl | rfl | rfl
      · exact absurd (by linear_combination -hcd + w * h3 : w = 0) hw0
      · exact absurd (by linear_combination -w * hcd + 2 * hw - (w + 1) * h3 : (1 : F) = 0)
          one_ne_zero
      · exact absurd (by linear_combination (w + 1) * hcd - 2 * hw + h3 : (1 : F) = 0)
          one_ne_zero
  have hnz : ∀ x : F9, F9.dec w x = 0 → x = .v0 := fun x hx ↦ by
    rw [F9_dec_cd] at hx
    have hc : (x.cVal : F) ∈ ({0, 1, 2} : Set F) := by cases x <;> simp [F9.cVal]
    have hd : (x.dVal : F) ∈ ({0, 1, 2} : Set F) := by cases x <;> simp [F9.dVal]
    obtain ⟨hc0, hd0⟩ := h1not _ _ hc hd hx
    cases x <;> simp only [F9.cVal, F9.dVal, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat] at hc0 hd0
    · rfl
    · exact absurd hc0 one_ne_zero
    · exact absurd hc0 htwo
    · exact absurd hd0 one_ne_zero
    · exact absurd hc0 one_ne_zero
    · exact absurd hc0 htwo
    · exact absurd hd0 htwo
    · exact absurd hc0 one_ne_zero
    · exact absurd hc0 htwo
  intro a b hab
  have hneg_dec : F9.dec w (F9.neg b) = -F9.dec w b := by
    have hn := List.all_eq_true.mp F9_neg_check b (hall b)
    simp only [Bool.and_eq_true, beq_iff_eq] at hn
    apply eq_neg_of_add_eq_zero_left
    rw [F9_dec_cd, F9_dec_cd]
    have hc0 : ((F9.neg b).cVal : F) + (b.cVal : F) = 0 := by
      simpa [nat_mod_three_cast h3] using congrArg (Nat.cast (R := F)) hn.1
    have hd0 : ((F9.neg b).dVal : F) + (b.dVal : F) = 0 := by
      simpa [nat_mod_three_cast h3] using congrArg (Nat.cast (R := F)) hn.2
    linear_combination hc0 + w * hd0
  have hdiff : F9.dec w (F9.add a (F9.neg b)) = 0 := by
    rw [F9_dec_add h3, hneg_dec]; exact (sub_eq_add_neg _ _).symm.trans (sub_eq_zero.mpr hab)
  have h := List.all_eq_true.mp (List.all_eq_true.mp F9_sub_check a (hall a)) b (hall b)
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, beq_iff_eq] at h
  exact h.resolve_left (not_not.mpr (hnz _ hdiff))

/-- Bijection and ring-homomorphism properties of `F9.dec w` over any nine-element field `F` with
`w ^ 2 + 2 * w + 2 = 0`. -/
theorem F9_props {F : Type*} [Field F] [Fintype F] (hcard : Fintype.card F = 9)
    {w : F} (hw : w ^ 2 + 2 * w + 2 = 0) :
    (3 : F) = 0 ∧ Function.Injective (F9.dec w) ∧ Function.Surjective (F9.dec w) ∧
      (∀ a : F9, a.isNz = true ↔ a ≠ .v0) ∧
      (∀ a b, F9.dec w (F9.add a b) = F9.dec w a + F9.dec w b) ∧
      (∀ a b, F9.dec w (F9.mul a b) = F9.dec w a * F9.dec w b) ∧
      (∀ a : F9, a ≠ .v0 → a ∈ nzF9) := by
  have h3 : (3 : F) = 0 := three_cast_eq_zero_of_card_nine hcard
  have hinj : Function.Injective (F9.dec w) := F9_dec_inj hcard hw
  have hsurj : Function.Surjective (F9.dec w) := by
    classical
    let s := allF9.toFinset.image (F9.dec w)
    have hcard9 : allF9.toFinset.card = 9 := by
      rw [List.toFinset_card_of_nodup (by decide)]; rfl
    have hs : s.card = 9 := by rw [Finset.card_image_of_injective _ hinj, hcard9]
    have huniv : s = Finset.univ := Finset.eq_univ_of_card s (by rw [hs, hcard])
    intro y; obtain ⟨x, -, hx⟩ := Finset.mem_image.mp (huniv ▸ Finset.mem_univ y)
    exact ⟨x, hx⟩
  exact ⟨h3, hinj, hsurj, fun a ↦ by cases a <;> simp [F9.isNz], F9_dec_add h3 w,
    F9_dec_mul h3 hw, fun a ha ↦ by cases a <;> simp_all [nzF9]⟩

end Papers.arxiv_2504_15231
