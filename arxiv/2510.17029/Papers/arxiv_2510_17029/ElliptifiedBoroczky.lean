module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Kettinger, Shahriyar Roshan-Zamir, "On
   the algebraic properties of the Böröczky configuration", arXiv:2510.17029,
   https://arxiv.org/abs/2510.17029. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2510.17029/README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Projectivization.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Arithmetic and $6$-Torsion Group Law for the Elliptified Böröczky Configuration

This module formalizes the number-field arithmetic, projective distinctness certificates, and
$6$-torsion points $E[6] \subset \mathbb{P}^2_K$ on the Fermat elliptic curve
$x^3 + y^3 + z^3 = 0$ from Section 5 of `arXiv:2510.17029`:

* The exact algebraic integer ring `E6Int` representing
  $\mathbb{Z}[s, t]/(s^3 + 2, t^2 + t + 1)$ together with its mod-31 reduction `e6Mod31`,
  its injective embedding `e6Lift` into any characteristic-zero field $K$ containing roots $s, t$
  of $s^3 + 2 = 0$ and $t^2 + t + 1 = 0$, and the concrete subfield
  `E6Subfield = ℚ(s, t) ⊆ ℂ`.
* Exact `E6Int` projective geometry (`liftVec`, `e6LinearForm`, `e6Cross`, `e6Dot`, `e6Det`) and
  fast pure-integer mod-31 normalized projective codes (`projCode31`) certifying pairwise
  distinctness of finite families of projective points (`proj_injective_of_sorted_code31`).
* The $36$ torsion points `e6Point` of $E[6] \cong \mathbb{Z}/6\mathbb{Z} \times
  \mathbb{Z}/6\mathbb{Z}$ on the Fermat elliptic curve $x^3 + y^3 + z^3 = 0$, their pairwise
  distinctness (`e6Point_injective`), and their chord-tangent group law (`e6Point_groupLaw`).

All results are proved under standard Lean axioms.

## Main declarations

* `E6Int`, `sInt`, `tInt`, `tInt_rel`, `sInt_rel`, `e6Mod31`, `e6Lift`, `e6Lift_injective`,
  `sComplex`, `tComplex`, `E6Subfield`, `sSub`, `tSub`.
* `e6Cross`, `e6Dot`, `e6Det`, `liftVec`, `e6LinearForm`, `mk_liftVec_eq_iff_e6Cross`,
  `dot_eq_zero_of_cross_eq_zero`, `projCode31`, `proj_injective_of_sorted_code31`.
* `e6PointRaw`, `e6Point`, `e6Point_on_fermatCubic`, `e6Point_injective`, `e6Point_groupLaw`.

## Source correspondence

Corresponds to Section 5 (`\label{sec: elliptified Boroczky}`, `\label{tab: Mult Table}`,
`main.tex:694–725`) and Appendix A (`main.tex:786–795`) of
`main.tex` (`arXiv:2510.17029`).
-/

public section

namespace Papers.arxiv_2510_17029

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. The algebraic integer ring `E6Int` and embeddings into `ZMod 31`, `K`, and `ℂ` -/

/-- Exact representation of $\mathbb{Z}[s, t]/(s^3 + 2, t^2 + t + 1)$ as integer coordinates
$(c_0, c_1, c_2, c_3, c_4, c_5)$ for $c_0 + c_1 t + c_2 s + c_3 st + c_4 s^2 + c_5 s^2 t$. -/
@[ext]
structure E6Int where
  /-- Constant coefficient ($1$). -/
  c0 : ℤ
  /-- Coefficient of $t$. -/
  c1 : ℤ
  /-- Coefficient of $s$. -/
  c2 : ℤ
  /-- Coefficient of $st$. -/
  c3 : ℤ
  /-- Coefficient of $s^2$. -/
  c4 : ℤ
  /-- Coefficient of $s^2 t$. -/
  c5 : ℤ
  deriving Repr

/-- Decidable equality on `E6Int`, explicitly exposed for cross-module kernel reduction. -/
instance instDecidableEqE6Int : DecidableEq E6Int := fun a b ↦
  if h : a.c0 = b.c0 ∧ a.c1 = b.c1 ∧ a.c2 = b.c2 ∧ a.c3 = b.c3 ∧ a.c4 = b.c4 ∧ a.c5 = b.c5 then
    isTrue (by rcases a; rcases b; simp_all)
  else
    isFalse (by intro heq; subst heq; exact h ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)

/-- Addition in `E6Int`. -/
@[expose] def E6Int.add (a b : E6Int) : E6Int :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4, a.c5 + b.c5⟩

/-- Negation in `E6Int`. -/
@[expose] def E6Int.neg (a : E6Int) : E6Int :=
  ⟨-a.c0, -a.c1, -a.c2, -a.c3, -a.c4, -a.c5⟩

/-- Subtraction in `E6Int`. -/
@[expose] def E6Int.sub (a b : E6Int) : E6Int :=
  ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3, a.c4 - b.c4, a.c5 - b.c5⟩

/-- Multiplication in `E6Int` modulo $s^3 + 2 = 0$ and $t^2 + t + 1 = 0$. -/
@[expose] def E6Int.mul (a b : E6Int) : E6Int :=
  ⟨(a.c0 * b.c0 - a.c1 * b.c1) -
     2 * ((a.c2 * b.c4 - a.c3 * b.c5) + (a.c4 * b.c2 - a.c5 * b.c3)),
   (a.c0 * b.c1 + a.c1 * b.c0 - a.c1 * b.c1) -
     2 * ((a.c2 * b.c5 + a.c3 * b.c4 - a.c3 * b.c5) +
       (a.c4 * b.c3 + a.c5 * b.c2 - a.c5 * b.c3)),
   (a.c0 * b.c2 - a.c1 * b.c3) + (a.c2 * b.c0 - a.c3 * b.c1) - 2 * (a.c4 * b.c4 - a.c5 * b.c5),
   (a.c0 * b.c3 + a.c1 * b.c2 - a.c1 * b.c3) + (a.c2 * b.c1 + a.c3 * b.c0 - a.c3 * b.c1) -
     2 * (a.c4 * b.c5 + a.c5 * b.c4 - a.c5 * b.c5),
   (a.c0 * b.c4 - a.c1 * b.c5) + (a.c2 * b.c2 - a.c3 * b.c3) + (a.c4 * b.c0 - a.c5 * b.c1),
   (a.c0 * b.c5 + a.c1 * b.c4 - a.c1 * b.c5) + (a.c2 * b.c3 + a.c3 * b.c2 - a.c3 * b.c3) +
     (a.c4 * b.c1 + a.c5 * b.c0 - a.c5 * b.c1)⟩

/-- Integer scalar multiplication in `E6Int`. -/
@[expose] def E6Int.zsmul (k : ℤ) (a : E6Int) : E6Int :=
  ⟨k * a.c0, k * a.c1, k * a.c2, k * a.c3, k * a.c4, k * a.c5⟩

/-- Zero element of `E6Int`. -/
@[expose] def E6Int.zero : E6Int := ⟨0, 0, 0, 0, 0, 0⟩

/-- Multiplicative identity of `E6Int`. -/
@[expose] def E6Int.one : E6Int := ⟨1, 0, 0, 0, 0, 0⟩

/-- Embedding of $\mathbb{Z}$ into `E6Int`. -/
@[expose] def E6Int.ofInt (n : ℤ) : E6Int := ⟨n, 0, 0, 0, 0, 0⟩

/-- Commutative ring structure on `E6Int`. -/
instance instCommRingE6Int : CommRing E6Int where
  zero := E6Int.zero
  one := E6Int.one
  add := E6Int.add
  neg := E6Int.neg
  sub := E6Int.sub
  mul := E6Int.mul
  nsmul n a := E6Int.zsmul (n : ℤ) a
  zsmul := E6Int.zsmul
  natCast n := E6Int.ofInt (n : ℤ)
  intCast := E6Int.ofInt
  add_assoc a b c := by
    change E6Int.add (E6Int.add a b) c = E6Int.add a (E6Int.add b c)
    ext <;> dsimp [E6Int.add] <;> ring
  zero_add a := by change E6Int.add E6Int.zero a = a; ext <;> dsimp [E6Int.add, E6Int.zero] <;> ring
  add_zero a := by change E6Int.add a E6Int.zero = a; ext <;> dsimp [E6Int.add, E6Int.zero] <;> ring
  nsmul_zero a := by
    change E6Int.zsmul ((0 : ℕ) : ℤ) a = E6Int.zero
    ext <;> dsimp [E6Int.zsmul, E6Int.zero] <;> ring
  nsmul_succ n a := by
    change E6Int.zsmul ((n + 1 : ℕ) : ℤ) a = E6Int.add (E6Int.zsmul (n : ℤ) a) a
    ext <;> dsimp [E6Int.zsmul, E6Int.add] <;> ring
  zsmul_zero' a := by
    change E6Int.zsmul 0 a = E6Int.zero; ext <;> dsimp [E6Int.zsmul, E6Int.zero] <;> ring
  zsmul_succ' n a := by
    change E6Int.zsmul ((n.succ : ℕ) : ℤ) a = E6Int.add (E6Int.zsmul (n : ℤ) a) a
    ext <;> dsimp [E6Int.zsmul, E6Int.add] <;> ring
  zsmul_neg' n a := by
    change E6Int.zsmul (Int.negSucc n) a = E6Int.neg (E6Int.zsmul ((n.succ : ℕ) : ℤ) a)
    ext <;> dsimp [E6Int.zsmul, E6Int.neg] <;> simp only [Int.negSucc_eq] <;> ring
  sub_eq_add_neg a b := by
    change E6Int.sub a b = E6Int.add a (E6Int.neg b)
    ext <;> dsimp [E6Int.sub, E6Int.add, E6Int.neg] <;> ring
  neg_add_cancel a := by
    change E6Int.add (E6Int.neg a) a = E6Int.zero
    ext <;> dsimp [E6Int.add, E6Int.neg, E6Int.zero] <;> ring
  add_comm a b := by change E6Int.add a b = E6Int.add b a; ext <;> dsimp [E6Int.add] <;> ring
  mul_assoc a b c := by
    change E6Int.mul (E6Int.mul a b) c = E6Int.mul a (E6Int.mul b c)
    ext <;> dsimp [E6Int.mul] <;> ring
  one_mul a := by change E6Int.mul E6Int.one a = a; ext <;> dsimp [E6Int.mul, E6Int.one] <;> ring
  mul_one a := by change E6Int.mul a E6Int.one = a; ext <;> dsimp [E6Int.mul, E6Int.one] <;> ring
  left_distrib a b c := by
    change E6Int.mul a (E6Int.add b c) = E6Int.add (E6Int.mul a b) (E6Int.mul a c)
    ext <;> dsimp [E6Int.mul, E6Int.add] <;> ring
  right_distrib a b c := by
    change E6Int.mul (E6Int.add a b) c = E6Int.add (E6Int.mul a c) (E6Int.mul b c)
    ext <;> dsimp [E6Int.mul, E6Int.add] <;> ring
  zero_mul a := by
    change E6Int.mul E6Int.zero a = E6Int.zero; ext <;> dsimp [E6Int.mul, E6Int.zero] <;> ring
  mul_zero a := by
    change E6Int.mul a E6Int.zero = E6Int.zero; ext <;> dsimp [E6Int.mul, E6Int.zero] <;> ring
  mul_comm a b := by change E6Int.mul a b = E6Int.mul b a; ext <;> dsimp [E6Int.mul] <;> ring
  natCast_zero := rfl
  natCast_succ n := by
    change E6Int.ofInt ((n + 1 : ℕ) : ℤ) = E6Int.add (E6Int.ofInt (n : ℤ)) E6Int.one; ext <;> rfl
  intCast_ofNat n := rfl
  intCast_negSucc n := by
    change E6Int.ofInt (Int.negSucc n) = E6Int.neg (E6Int.ofInt ((n + 1 : ℕ) : ℤ)); ext <;> rfl

/-- The generator $s = -\sqrt[3]{2}$ in `E6Int`. -/
@[expose] def sInt : E6Int := ⟨0, 0, 1, 0, 0, 0⟩

/-- The primitive cube root of unity $t$ in `E6Int`. -/
@[expose] def tInt : E6Int := ⟨0, 1, 0, 0, 0, 0⟩

/-- Defining relation $t^2 + t + 1 = 0$ in `E6Int`. -/
theorem tInt_rel : tInt ^ 2 + tInt + 1 = 0 := by decide

/-- Defining relation $s^3 + 2 = 0$ in `E6Int`. -/
theorem sInt_rel : sInt ^ 3 + 2 = 0 := by decide

private theorem tInt_cube : tInt ^ 3 = 1 := by decide

/-- Pure coordinate evaluation for the mod-31 reduction $s \mapsto 27$, $t \mapsto 5$. -/
@[expose] def e6Mod31Val (a : E6Int) : ZMod 31 :=
  (a.c0 : ZMod 31) + (a.c1 : ZMod 31) * 5 + (a.c2 : ZMod 31) * 27 +
    (a.c3 : ZMod 31) * 11 + (a.c4 : ZMod 31) * 16 + (a.c5 : ZMod 31) * 18

/-- Pure natural-number representative in $\{0, \dots, 30\}$ of the mod-31 reduction
$s \mapsto 27$, $t \mapsto 5$. -/
@[expose] def e6Mod31Nat (a : E6Int) : ℕ :=
  ((a.c0 + a.c1 * 5 + a.c2 * 27 + a.c3 * 11 + a.c4 * 16 + a.c5 * 18) % 31).toNat

/-- Canonical ring homomorphism `E6Int →+* R` into any commutative ring $R$ with $s^3 + 2 = 0$
and $t^2 + t + 1 = 0$. -/
def e6Hom {R : Type*} [CommRing R] {s t : R}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) : E6Int →+* R where
  toFun a :=
    (a.c0 : R) + (a.c1 : R) * t + (a.c2 : R) * s + (a.c3 : R) * (s * t) +
      (a.c4 : R) * s ^ 2 + (a.c5 : R) * (s ^ 2 * t)
  map_one' := by simp [show (1 : E6Int) = ⟨1, 0, 0, 0, 0, 0⟩ from rfl]
  map_zero' := by simp [show (0 : E6Int) = ⟨0, 0, 0, 0, 0, 0⟩ from rfl]
  map_add' a b := by
    change ((E6Int.add a b).c0 : R) + ((E6Int.add a b).c1 : R) * t +
      ((E6Int.add a b).c2 : R) * s + ((E6Int.add a b).c3 : R) * (s * t) +
      ((E6Int.add a b).c4 : R) * s ^ 2 + ((E6Int.add a b).c5 : R) * (s ^ 2 * t) = _
    dsimp [E6Int.add]; push_cast; ring
  map_mul' a b := by
    change ((E6Int.mul a b).c0 : R) + ((E6Int.mul a b).c1 : R) * t +
      ((E6Int.mul a b).c2 : R) * s + ((E6Int.mul a b).c3 : R) * (s * t) +
      ((E6Int.mul a b).c4 : R) * s ^ 2 + ((E6Int.mul a b).c5 : R) * (s ^ 2 * t) = _
    dsimp [E6Int.mul]; push_cast
    linear_combination
      -(a.c2 * b.c4 + a.c4 * b.c2 + (a.c2 * b.c5 + a.c3 * b.c4 + a.c4 * b.c3 + a.c5 * b.c2) * t +
        (a.c3 * b.c5 + a.c5 * b.c3) * t ^ 2 + a.c4 * b.c4 * s +
        (a.c4 * b.c5 + a.c5 * b.c4) * s * t + a.c5 * b.c5 * s * t ^ 2) * hs -
      (a.c1 * b.c1 + (a.c1 * b.c3 + a.c3 * b.c1) * s + (a.c1 * b.c5 + a.c3 * b.c3 + a.c5 * b.c1) *
        s ^ 2 - 2 * (a.c3 * b.c5 + a.c5 * b.c3) - 2 * a.c5 * b.c5 * s) * ht

/-- Reduction homomorphism `E6Int →+* ZMod 31` sending $s \mapsto 27 \equiv -4$ and
$t \mapsto 5$. -/
def e6Mod31 : E6Int →+* ZMod 31 :=
  e6Hom (s := (27 : ZMod 31)) (t := (5 : ZMod 31)) (by decide) (by decide)

lemma e6Mod31_apply (a : E6Int) : e6Mod31 a = e6Mod31Val a := by
  change (a.c0 : ZMod 31) + (a.c1 : ZMod 31) * 5 + (a.c2 : ZMod 31) * 27 +
    (a.c3 : ZMod 31) * (27 * 5) + (a.c4 : ZMod 31) * 27 ^ 2 +
    (a.c5 : ZMod 31) * (27 ^ 2 * 5) = e6Mod31Val a
  unfold e6Mod31Val
  have h1 : (27 : ZMod 31) * 5 = 11 := by decide
  have h2 : (27 : ZMod 31) ^ 2 = 16 := by decide
  have h3 : (16 : ZMod 31) * 5 = 18 := by decide
  rw [h1, h2, h3]

@[simp] theorem e6Mod31_sInt : e6Mod31 sInt = 27 := by rw [e6Mod31_apply]; decide
@[simp] theorem e6Mod31_tInt : e6Mod31 tInt = 5 := by rw [e6Mod31_apply]; decide

private lemma e6Mod31Nat_lt (a : E6Int) : e6Mod31Nat a < 31 := by
  unfold e6Mod31Nat
  have h1 : 0 ≤ (a.c0 + a.c1 * 5 + a.c2 * 27 + a.c3 * 11 + a.c4 * 16 + a.c5 * 18) % 31 :=
    Int.emod_nonneg _ (by decide)
  have h2 : (a.c0 + a.c1 * 5 + a.c2 * 27 + a.c3 * 11 + a.c4 * 16 + a.c5 * 18) % 31 < 31 :=
    Int.emod_lt_of_pos _ (by decide)
  omega

private lemma natCast_e6Mod31Nat (a : E6Int) : (e6Mod31Nat a : ZMod 31) = e6Mod31 a := by
  rw [e6Mod31_apply]
  unfold e6Mod31Nat e6Mod31Val
  set m : ℤ := a.c0 + a.c1 * 5 + a.c2 * 27 + a.c3 * 11 + a.c4 * 16 + a.c5 * 18
  have hm0 : 0 ≤ m % 31 := Int.emod_nonneg m (by decide)
  have hcast : (((m % 31).toNat : ℕ) : ZMod 31) = ((m % 31 : ℤ) : ZMod 31) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hm0]
  rw [hcast]
  have hdiv : (m : ZMod 31) = ((m % 31 : ℤ) : ZMod 31) := by
    have h31 : (31 : ZMod 31) = 0 := by decide
    have hq : m = 31 * (m / 31) + m % 31 := by omega
    conv_lhs => rw [hq]
    push_cast
    rw [h31, zero_mul, zero_add]
  rw [← hdiv]
  simp [m]

/-- The natural-number mod-31 reduction `e6Mod31Nat` equals `(e6Mod31 a).val`. -/
lemma e6Mod31_val_eq_nat (a : E6Int) : (e6Mod31 a).val = e6Mod31Nat a := by
  rw [← natCast_e6Mod31Nat]
  exact ZMod.val_natCast_of_lt (e6Mod31Nat_lt a)

/-- Canonical ring homomorphism `E6Int →+* K` into any field $K$ with $s^3 + 2 = 0$ and
$t^2 + t + 1 = 0$. -/
def e6Lift {K : Type*} [Field K] {s t : K} (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) :
    E6Int →+* K :=
  e6Hom hs ht

lemma e6Lift_apply {K : Type*} [Field K] {s t : K} (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0)
    (a : E6Int) :
    e6Lift hs ht a =
      (a.c0 : K) + (a.c1 : K) * t + (a.c2 : K) * s + (a.c3 : K) * (s * t) +
        (a.c4 : K) * s ^ 2 + (a.c5 : K) * (s ^ 2 * t) := by
  unfold e6Lift e6Hom; rfl

@[simp]
theorem e6Lift_sInt {K : Type*} [Field K] {s t : K} (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) :
    e6Lift hs ht sInt = s := by
  rw [e6Lift_apply]; simp [sInt]

@[simp]
theorem e6Lift_tInt {K : Type*} [Field K] {s t : K} (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) :
    e6Lift hs ht tInt = t := by
  rw [e6Lift_apply]; simp [tInt]

private lemma even_of_cube_even {x : ℤ} (h : (2 : ℤ) ∣ x ^ 3) : (2 : ℤ) ∣ x := by
  rcases Int.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k, by ring⟩
  · rcases h with ⟨m, hm⟩
    have : (2 * k + 1) ^ 3 = 2 * (4 * k ^ 3 + 6 * k ^ 2 + 3 * k) + 1 := by ring
    omega

private lemma cubic_norm_zero_iff (a b c : ℤ)
    (h : a ^ 3 - 2 * b ^ 3 + 4 * c ^ 3 + 6 * a * b * c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  suffices ∀ n : ℕ, ∀ a b c : ℤ, a.natAbs + b.natAbs + c.natAbs ≤ n →
      a ^ 3 - 2 * b ^ 3 + 4 * c ^ 3 + 6 * a * b * c = 0 → a = 0 ∧ b = 0 ∧ c = 0 from
    this (a.natAbs + b.natAbs + c.natAbs) a b c le_rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b c hle hnorm
    have ha2 : (2 : ℤ) ∣ a := even_of_cube_even ⟨b ^ 3 - 2 * c ^ 3 - 3 * a * b * c, by linarith⟩
    rcases ha2 with ⟨a', rfl⟩
    have hb2 : (2 : ℤ) ∣ b := even_of_cube_even ⟨2 * a' ^ 3 + c ^ 3 + 3 * a' * b * c, by linarith⟩
    rcases hb2 with ⟨b', rfl⟩
    have hc2 : (2 : ℤ) ∣ c :=
      even_of_cube_even ⟨2 * b' ^ 3 - a' ^ 3 - 3 * a' * b' * c, by linarith⟩
    rcases hc2 with ⟨c', rfl⟩
    have hnorm' : a' ^ 3 - 2 * b' ^ 3 + 4 * c' ^ 3 + 6 * a' * b' * c' = 0 := by linarith
    by_cases hz : a' = 0 ∧ b' = 0 ∧ c' = 0
    · rcases hz with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
    · have hlt : a'.natAbs + b'.natAbs + c'.natAbs < n := by
        have hpos : 0 < a'.natAbs + b'.natAbs + c'.natAbs := by omega
        have hmul : (2 * a').natAbs + (2 * b').natAbs + (2 * c').natAbs =
            2 * (a'.natAbs + b'.natAbs + c'.natAbs) := by
          simp only [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl]; omega
        omega
      rcases ih _ hlt a' b' c' le_rfl hnorm' with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl⟩

private lemma cubic_ker_zero {K : Type*} [Field K] [CharZero K] {s : K} (hs : s ^ 3 + 2 = 0)
    (a b c : ℤ) (h : (a : K) + (b : K) * s + (c : K) * s ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hnormK : ((a ^ 3 - 2 * b ^ 3 + 4 * c ^ 3 + 6 * a * b * c : ℤ) : K) = 0 := by
    push_cast
    linear_combination
      ((a : K) ^ 2 + 2 * b * c - (a * b + 2 * c ^ 2) * s + (b ^ 2 - a * c) * s ^ 2) * h -
      (b ^ 3 - 2 * a * b * c - 2 * c ^ 3 + (b ^ 2 * c - a * c ^ 2) * s) * hs
  exact cubic_norm_zero_iff a b c (Int.cast_eq_zero.mp hnormK)

private lemma real_cbrt_neg_two_rel : (-((2 : ℝ) ^ ((1 : ℝ) / 3))) ^ 3 + 2 = 0 := by
  have h3 : (((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ)) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  linear_combination -h3

/-- Over any field $K$ of characteristic $0$, the canonical embedding `e6Lift hs ht : E6Int →+* K`
is injective. -/
theorem e6Lift_injective {K : Type*} [Field K] [CharZero K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) : Function.Injective (e6Lift hs ht) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  let A : ℤ := x.c0 ^ 2 - x.c0 * x.c1 + x.c1 ^ 2 -
    2 * (2 * x.c2 * x.c4 - x.c2 * x.c5 - x.c3 * x.c4 + 2 * x.c3 * x.c5)
  let B : ℤ := 2 * x.c0 * x.c2 - x.c0 * x.c3 - x.c1 * x.c2 + 2 * x.c1 * x.c3 -
    2 * (x.c4 ^ 2 - x.c4 * x.c5 + x.c5 ^ 2)
  let C : ℤ := 2 * x.c0 * x.c4 - x.c0 * x.c5 - x.c1 * x.c4 + 2 * x.c1 * x.c5 +
    x.c2 ^ 2 - x.c2 * x.c3 + x.c3 ^ 2
  have hABC_K : (A : K) + (B : K) * s + (C : K) * s ^ 2 = 0 := by
    rw [e6Lift_apply] at hx
    dsimp only [A, B, C]; push_cast
    linear_combination
      ((x.c0 : K) + x.c2 * s + x.c4 * s ^ 2 + (x.c1 + x.c3 * s + x.c5 * s ^ 2) * (-1 - t)) * hx +
      ((x.c1 : K) + x.c3 * s + x.c5 * s ^ 2) ^ 2 * ht -
      (2 * x.c2 * x.c4 - x.c2 * x.c5 - x.c3 * x.c4 + 2 * x.c3 * x.c5 +
        (x.c4 ^ 2 - x.c4 * x.c5 + x.c5 ^ 2) * s) * hs
  rcases cubic_ker_zero hs A B C hABC_K with ⟨hA, hB, hC⟩
  let r : ℝ := -((2 : ℝ) ^ ((1 : ℝ) / 3))
  have hr : r ^ 3 + 2 = 0 := real_cbrt_neg_two_rel
  let uR : ℝ := (x.c0 : ℝ) + x.c2 * r + x.c4 * r ^ 2
  let vR : ℝ := (x.c1 : ℝ) + x.c3 * r + x.c5 * r ^ 2
  have huv : uR ^ 2 - uR * vR + vR ^ 2 = 0 := by
    have h0 : (A : ℝ) + (B : ℝ) * r + (C : ℝ) * r ^ 2 = 0 := by simp [hA, hB, hC]
    dsimp only [uR, vR, A, B, C] at h0 ⊢; push_cast at h0
    linear_combination h0 +
      (2 * x.c2 * x.c4 - x.c2 * x.c5 - x.c3 * x.c4 + 2 * x.c3 * x.c5 +
        (x.c4 ^ 2 - x.c4 * x.c5 + x.c5 ^ 2) * r) * hr
  have hvR : vR = 0 := by nlinarith [sq_nonneg (uR - vR / 2), sq_nonneg vR]
  have huR : uR = 0 := by nlinarith [sq_nonneg uR]
  rcases cubic_ker_zero hr x.c0 x.c2 x.c4 huR with ⟨h0, h2, h4⟩
  rcases cubic_ker_zero hr x.c1 x.c3 x.c5 hvR with ⟨h1, h3, h5⟩
  ext <;> assumption

/-- Concrete real cube root $s = -\sqrt[3]{2}$ embedded in $\mathbb{C}$. -/
noncomputable def sComplex : ℂ := ((-((2 : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) : ℂ)

/-- Concrete primitive cube root of unity
$t = -\frac{1}{2} + \frac{\sqrt{3}}{2} i \in \mathbb{C}$. -/
noncomputable def tComplex : ℂ := -(1 / 2 : ℂ) + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) / 2

/-- The complex element `sComplex` satisfies $s^3 + 2 = 0$. -/
theorem sComplex_rel : sComplex ^ 3 + 2 = 0 := by
  unfold sComplex; exact_mod_cast real_cbrt_neg_two_rel

/-- The complex element `tComplex` satisfies $t^2 + t + 1 = 0$. -/
theorem tComplex_rel : tComplex ^ 2 + tComplex + 1 = 0 := by
  unfold tComplex
  have hsq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  linear_combination (1 / 4 : ℂ) * Complex.I ^ 2 * hsq + (3 / 4 : ℂ) * Complex.I_sq

/-- The concrete number field $\mathbb{Q}(s, t) \subset \mathbb{C}$. -/
noncomputable def E6Subfield : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {sComplex, tComplex}

/-- The generator $s = -\sqrt[3]{2}$ inside `E6Subfield`. -/
noncomputable def sSub : E6Subfield :=
  ⟨sComplex, IntermediateField.subset_adjoin ℚ _ (by simp)⟩

/-- The primitive cube root of unity $t$ inside `E6Subfield`. -/
noncomputable def tSub : E6Subfield :=
  ⟨tComplex, IntermediateField.subset_adjoin ℚ _ (by simp)⟩

/-- The subfield generator `sSub` satisfies $s^3 + 2 = 0$. -/
theorem sSub_rel : sSub ^ 3 + 2 = 0 := by
  apply Subtype.ext
  change (sSub : ℂ) ^ 3 + 2 = 0
  exact sComplex_rel

/-- The subfield generator `tSub` satisfies $t^2 + t + 1 = 0$. -/
theorem tSub_rel : tSub ^ 2 + tSub + 1 = 0 := by
  apply Subtype.ext
  change (tSub : ℂ) ^ 2 + (tSub : ℂ) + 1 = 0
  exact tComplex_rel

/-! ### 2. Exact `E6Int` projective geometry and mod-31 distinctness certificates -/

/-- Cross product of two vectors in `Fin 3 → E6Int`. -/
@[expose] def e6Cross (u v : Fin 3 → E6Int) : Fin 3 → E6Int :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

@[simp]
lemma e6Cross_self (u : Fin 3 → E6Int) : e6Cross u u = 0 := by
  funext i; fin_cases i <;> simp [e6Cross, mul_comm]

/-- Dot product of two vectors in `Fin 3 → E6Int`. -/
@[expose] def e6Dot (u v : Fin 3 → E6Int) : E6Int :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- $3 \times 3$ determinant of three vectors in `Fin 3 → E6Int`. -/
@[expose] def e6Det (u v w : Fin 3 → E6Int) : E6Int :=
  e6Dot u (e6Cross v w)

/-- Certify nonvanishing of a vector's mod-31 reduction using `e6Mod31Nat`. -/
lemma mod31_vec_ne_zero_of_nat {v : Fin 3 → E6Int}
    (h : e6Mod31Nat (v 0) ≠ 0 ∨ e6Mod31Nat (v 1) ≠ 0 ∨ e6Mod31Nat (v 2) ≠ 0) :
    (fun k ↦ e6Mod31 (v k)) ≠ 0 := by
  intro h0
  have hk (k : Fin 3) : e6Mod31Nat (v k) = 0 := by
    rw [← e6Mod31_val_eq_nat, congr_fun h0 k]; rfl
  rcases h with h | h | h
  · exact h (hk 0)
  · exact h (hk 1)
  · exact h (hk 2)

section GeometryHelpers

variable {K : Type*} [Field K] {s t : K} (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0)

/-- Lift a vector in `Fin 3 → E6Int` to `Fin 3 → K` via `e6Lift hs ht`. -/
def liftVec (v : Fin 3 → E6Int) : Fin 3 → K := fun i ↦ e6Lift hs ht (v i)

@[simp]
lemma liftVec_apply (v : Fin 3 → E6Int) (i : Fin 3) :
    liftVec hs ht v i = e6Lift hs ht (v i) := by unfold liftVec; rfl

lemma liftVec_ne_zero [CharZero K] {v : Fin 3 → E6Int} (hv : v ≠ 0) : liftVec hs ht v ≠ 0 :=
  fun h0 ↦ hv (funext fun i ↦ e6Lift_injective hs ht (by simpa [liftVec] using congr_fun h0 i))

lemma liftVec_ne_zero_of_mod31 [CharZero K] {v : Fin 3 → E6Int}
    (hv : (fun i ↦ e6Mod31 (v i)) ≠ 0) : liftVec hs ht v ≠ 0 :=
  liftVec_ne_zero hs ht fun h0 ↦ hv (funext fun i ↦ by simp [h0])

/-- Linear form in `MvPolynomial (Fin 3) K` associated to a coefficient vector in
`Fin 3 → E6Int`. -/
noncomputable def e6LinearForm (L : Fin 3 → E6Int) : MvPolynomial (Fin 3) K :=
  C (e6Lift hs ht (L 0)) * X 0 + C (e6Lift hs ht (L 1)) * X 1 + C (e6Lift hs ht (L 2)) * X 2

lemma e6LinearForm_def (L : Fin 3 → E6Int) :
    e6LinearForm hs ht L =
      C (e6Lift hs ht (L 0)) * X 0 + C (e6Lift hs ht (L 1)) * X 1 +
        C (e6Lift hs ht (L 2)) * X 2 := by unfold e6LinearForm; rfl

lemma isHomogeneous_e6LinearForm (L : Fin 3 → E6Int) :
    (e6LinearForm hs ht L).IsHomogeneous 1 := by
  rw [e6LinearForm_def]
  exact (((isHomogeneous_X K (0 : Fin 3)).C_mul _).add
    ((isHomogeneous_X K (1 : Fin 3)).C_mul _)).add ((isHomogeneous_X K (2 : Fin 3)).C_mul _)

@[simp]
lemma eval_e6LinearForm (L : Fin 3 → E6Int) (v : Fin 3 → K) :
    eval v (e6LinearForm hs ht L) =
      e6Lift hs ht (L 0) * v 0 + e6Lift hs ht (L 1) * v 1 + e6Lift hs ht (L 2) * v 2 := by
  simp [e6LinearForm_def]

lemma eval_e6LinearForm_liftVec (L P : Fin 3 → E6Int) :
    eval (liftVec hs ht P) (e6LinearForm hs ht L) = e6Lift hs ht (e6Dot L P) := by
  simp [e6Dot]

private lemma crossProduct_liftVec (u v : Fin 3 → E6Int) :
    crossProduct (liftVec hs ht u) (liftVec hs ht v) = liftVec hs ht (e6Cross u v) := by
  funext i; rw [cross_apply]
  fin_cases i <;> simp [e6Cross]

lemma mk_liftVec_eq_iff_e6Cross [CharZero K] {u v : Fin 3 → E6Int}
    (hu : liftVec hs ht u ≠ 0) (hv : liftVec hs ht v ≠ 0) :
    Projectivization.mk K (liftVec hs ht u) hu = Projectivization.mk K (liftVec hs ht v) hv ↔
      e6Cross u v = 0 := by
  rw [Projectivization.mk_eq_mk_iff_crossProduct_eq_zero, crossProduct_liftVec]
  exact ⟨fun h ↦ funext fun i ↦ e6Lift_injective hs ht (by simpa using congr_fun h i),
    fun h ↦ funext fun i ↦ by simp [h]⟩

end GeometryHelpers

/-- Two vectors in `Fin 3 → K` orthogonal to two linearly independent vectors `a, b` are
proportional (`crossProduct u v = 0`). -/
lemma dot_eq_zero_of_cross_eq_zero {K : Type*} [Field K] {a b u v : Fin 3 → K}
    (hab : crossProduct a b ≠ 0)
    (hau : a 0 * u 0 + a 1 * u 1 + a 2 * u 2 = 0)
    (hbu : b 0 * u 0 + b 1 * u 1 + b 2 * u 2 = 0)
    (hav : a 0 * v 0 + a 1 * v 1 + a 2 * v 2 = 0)
    (hbv : b 0 * v 0 + b 1 * v 1 + b 2 * v 2 = 0) :
    crossProduct u v = 0 := by
  have hpar (w : Fin 3 → K)
      (haw : a 0 * w 0 + a 1 * w 1 + a 2 * w 2 = 0)
      (hbw : b 0 * w 0 + b 1 * w 1 + b 2 * w 2 = 0) :
      crossProduct (crossProduct a b) w = 0 := by
    rw [cross_cross_eq_smul_sub_smul]
    have h1 : dotProduct a w = 0 := by
      simp only [dotProduct, Fin.sum_univ_three]; linear_combination haw
    have h2 : dotProduct b w = 0 := by
      simp only [dotProduct, Fin.sum_univ_three]; linear_combination hbw
    simp [h1, h2]
  by_cases hu : u = 0
  · subst hu; simp
  · by_cases hv : v = 0
    · subst hv; simp
    · have hmu := (Projectivization.mk_eq_mk_iff_crossProduct_eq_zero hab hu).mpr (hpar u hau hbu)
      have hmv := (Projectivization.mk_eq_mk_iff_crossProduct_eq_zero hab hv).mpr (hpar v hav hbv)
      exact (Projectivization.mk_eq_mk_iff_crossProduct_eq_zero hu hv).mp (hmu.symm.trans hmv)

/-- Multiplicative inverse modulo $31$ on $\{0, \dots, 30\}$ (with `inv31Nat 0 = 0`). -/
@[expose] def inv31Nat (x : ℕ) : ℕ :=
  match x with
  | 1 => 1   | 2 => 16  | 3 => 21  | 4 => 8   | 5 => 25
  | 6 => 26  | 7 => 9   | 8 => 4   | 9 => 7   | 10 => 28
  | 11 => 17 | 12 => 13 | 13 => 12 | 14 => 20 | 15 => 29
  | 16 => 2  | 17 => 11 | 18 => 19 | 19 => 18 | 20 => 14
  | 21 => 3  | 22 => 24 | 23 => 27 | 24 => 22 | 25 => 5
  | 26 => 6  | 27 => 23 | 28 => 10 | 29 => 15 | 30 => 30
  | _ => 0

/-- Canonical base-31 projective code of a triple of residues mod $31$, normalizing the first
nonzero coordinate to $1$. -/
@[expose] def normProj31Nat (u0 u1 u2 : ℕ) : ℕ :=
  if u0 ≠ 0 then
    let inv := inv31Nat u0
    ((inv * u0) % 31) * 961 + ((inv * u1) % 31) * 31 + (inv * u2) % 31
  else if u1 ≠ 0 then
    let inv := inv31Nat u1
    ((inv * u1) % 31) * 31 + (inv * u2) % 31
  else
    let inv := inv31Nat u2
    (inv * u2) % 31

/-- Pure-integer mod-31 projective code of a vector in `Fin 3 → E6Int`. -/
@[expose] def projCode31 (v : Fin 3 → E6Int) : ℕ :=
  normProj31Nat (e6Mod31Nat (v 0)) (e6Mod31Nat (v 1)) (e6Mod31Nat (v 2))

private lemma inv31Nat_lt (n : ℕ) : inv31Nat n < 31 := by
  unfold inv31Nat; split <;> decide

private lemma inv31_mul_self :
    ∀ x : ZMod 31, x ≠ 0 → (inv31Nat x.val : ZMod 31) * x = 1 := by decide

private lemma mul_eq_zero_zmod31 {x y : ZMod 31} (hx : x ≠ 0) (hxy : x * y = 0) : y = 0 := by
  calc y = 1 * y := (one_mul y).symm
    _ = ((inv31Nat x.val : ZMod 31) * x) * y := by rw [inv31_mul_self x hx]
    _ = (inv31Nat x.val : ZMod 31) * (x * y) := mul_assoc _ _ _
    _ = 0 := by rw [hxy, mul_zero]

private lemma inv31_ratio_eq {x y a b : ZMod 31} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x * b = a * y) : (inv31Nat x.val : ZMod 31) * a = (inv31Nat y.val : ZMod 31) * b := by
  have hx' := inv31_mul_self x hx
  have hy' := inv31_mul_self y hy
  calc (inv31Nat x.val : ZMod 31) * a
      = (inv31Nat x.val : ZMod 31) * (1 * a) := by rw [one_mul]
    _ = (inv31Nat x.val : ZMod 31) * ((inv31Nat y.val : ZMod 31) * y * a) := by rw [hy']
    _ = (inv31Nat y.val : ZMod 31) * ((inv31Nat x.val : ZMod 31) * (a * y)) := by ring
    _ = (inv31Nat y.val : ZMod 31) * ((inv31Nat x.val : ZMod 31) * (x * b)) := by rw [← h]
    _ = (inv31Nat y.val : ZMod 31) * (((inv31Nat x.val : ZMod 31) * x) * b) := by ring
    _ = (inv31Nat y.val : ZMod 31) * b := by rw [hx', one_mul]

private lemma inv31_mul_mod31 (x y : ZMod 31) :
    (inv31Nat x.val * y.val) % 31 = ((inv31Nat x.val : ZMod 31) * y).val := by
  rw [ZMod.val_mul, ZMod.val_natCast_of_lt (inv31Nat_lt x.val)]

private lemma projCode31_eq_of_e6Cross {u v : Fin 3 → E6Int}
    (hu : (fun i ↦ e6Mod31 (u i)) ≠ 0) (hv : (fun i ↦ e6Mod31 (v i)) ≠ 0)
    (hc : e6Cross u v = 0) : projCode31 u = projCode31 v := by
  let u31 : Fin 3 → ZMod 31 := fun i ↦ e6Mod31 (u i)
  let v31 : Fin 3 → ZMod 31 := fun i ↦ e6Mod31 (v i)
  have hcr0 : u31 1 * v31 2 = u31 2 * v31 1 := sub_eq_zero.mp (by
    simpa [u31, v31, e6Cross] using congr_arg e6Mod31 (congr_fun hc 0))
  have hcr1 : u31 2 * v31 0 = u31 0 * v31 2 := sub_eq_zero.mp (by
    simpa [u31, v31, e6Cross] using congr_arg e6Mod31 (congr_fun hc 1))
  have hcr2 : u31 0 * v31 1 = u31 1 * v31 0 := sub_eq_zero.mp (by
    simpa [u31, v31, e6Cross] using congr_arg e6Mod31 (congr_fun hc 2))
  have hval_ne (x : ZMod 31) : x.val ≠ 0 ↔ x ≠ 0 := by
    constructor
    · intro h hx; subst hx; exact h rfl
    · intro h hv0; exact h (by rw [← ZMod.natCast_zmod_val x, hv0]; rfl)
  have hu_eq (i : Fin 3) : e6Mod31Nat (u i) = (u31 i).val := (e6Mod31_val_eq_nat (u i)).symm
  have hv_eq (i : Fin 3) : e6Mod31Nat (v i) = (v31 i).val := (e6Mod31_val_eq_nat (v i)).symm
  unfold projCode31 normProj31Nat
  simp only [hu_eq, hv_eq]
  by_cases hu0 : u31 0 ≠ 0
  · have hv0 : v31 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by
      fin_cases i
      · exact h0
      · change v31 1 = 0; exact mul_eq_zero_zmod31 hu0 (by rw [hcr2, h0, mul_zero])
      · change v31 2 = 0; exact mul_eq_zero_zmod31 hu0 (by rw [← hcr1, h0, mul_zero]))
    simp only [ne_eq, (hval_ne _).mpr hu0, (hval_ne _).mpr hv0, not_false_eq_true, ↓reduceIte]
    rw [inv31_mul_mod31, inv31_mul_mod31, inv31_mul_mod31,
      inv31_mul_mod31, inv31_mul_mod31, inv31_mul_mod31,
      inv31_mul_self _ hu0, inv31_mul_self _ hv0,
      inv31_ratio_eq hu0 hv0 hcr2, inv31_ratio_eq hu0 hv0 hcr1.symm]
  · push Not at hu0
    have hv0 : v31 0 = 0 := by
      by_contra hv0
      exact hu (funext fun i ↦ by
        fin_cases i
        · exact hu0
        · change u31 1 = 0
          exact mul_eq_zero_zmod31 hv0 (by rw [mul_comm, ← hcr2, hu0, zero_mul])
        · change u31 2 = 0
          exact mul_eq_zero_zmod31 hv0 (by rw [mul_comm, hcr1, hu0, zero_mul]))
    simp only [hu0, hv0, ZMod.val_zero, ne_eq, not_true_eq_false, ↓reduceIte]
    by_cases hu1 : u31 1 ≠ 0
    · have hv1 : v31 1 ≠ 0 := fun h1 ↦ hv (funext fun i ↦ by
        fin_cases i
        · exact hv0
        · exact h1
        · change v31 2 = 0; exact mul_eq_zero_zmod31 hu1 (by rw [hcr0, h1, mul_zero]))
      simp only [(hval_ne _).mpr hu1, (hval_ne _).mpr hv1, not_false_eq_true, ↓reduceIte]
      rw [inv31_mul_mod31, inv31_mul_mod31, inv31_mul_mod31, inv31_mul_mod31,
        inv31_mul_self _ hu1, inv31_mul_self _ hv1, inv31_ratio_eq hu1 hv1 hcr0]
    · push Not at hu1
      have hv1 : v31 1 = 0 := by
        by_contra hv1
        exact hu (funext fun i ↦ by
          fin_cases i
          · exact hu0
          · exact hu1
          · change u31 2 = 0
            exact mul_eq_zero_zmod31 hv1 (by rw [mul_comm, ← hcr0, hu1, zero_mul]))
      have hu2 : u31 2 ≠ 0 := fun h2 ↦ hu (funext fun i ↦ by fin_cases i <;> assumption)
      have hv2 : v31 2 ≠ 0 := fun h2 ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
      simp only [hu1, hv1, ZMod.val_zero, not_true_eq_false, ↓reduceIte]
      rw [inv31_mul_mod31, inv31_mul_mod31, inv31_mul_self _ hu2, inv31_mul_self _ hv2]

/-- Certify injectivity of a family of `N` projective points over `K` from a sorting permutation
whose mod-31 projective codes are strictly increasing. -/
lemma proj_injective_of_sorted_code31 {K : Type*} [Field K] [CharZero K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) {N : ℕ}
    (v : Fin N → (Fin 3 → E6Int)) (p q : Fin N → Fin N)
    (hpq : ∀ i, p (q i) = i) (hnz : ∀ i, (fun k ↦ e6Mod31 (v i k)) ≠ 0)
    (hsort : ∀ k : Fin (N - 1),
      projCode31 (v (p ⟨k.val, by omega⟩)) < projCode31 (v (p ⟨k.val + 1, by omega⟩))) :
    Function.Injective (fun i : Fin N ↦
      Projectivization.mk K (liftVec hs ht (v i)) (liftVec_ne_zero_of_mod31 hs ht (hnz i))) := by
  cases N with
  | zero => intro i; exact i.elim0
  | succ m =>
    have hmono : StrictMono (fun k : Fin (m + 1) ↦ projCode31 (v (p k))) :=
      Fin.strictMono_iff_lt_succ.mpr fun k ↦ hsort k
    intro i j hij
    have hcr := (mk_liftVec_eq_iff_e6Cross hs ht _ _).mp hij
    have hq : q i = q j :=
      hmono.injective (by simpa [hpq] using projCode31_eq_of_e6Cross (hnz i) (hnz j) hcr)
    rw [← hpq i, ← hpq j, hq]

/-- Indexing helper turning a `List ℕ` into a map `Fin N → Fin N` modulo `N`. -/
@[expose] def finOfList {N : ℕ} (hN : 0 < N) (l : List ℕ) (i : Fin N) : Fin N :=
  ⟨(l.getD i.val 0) % N, Nat.mod_lt _ hN⟩

/-! ### 3. The 36 torsion points of $E[6]$ on $x^3 + y^3 + z^3 = 0$ -/

/-- The element $t^2 = -1 - t$ in `E6Int`. -/
@[expose] def t2Int : E6Int := -1 - tInt

/-- The element $s^2$ in `E6Int`. -/
@[expose] def s2Int : E6Int := sInt ^ 2

/-- Coordinates of the $36$ torsion points $i\alpha + j\beta \in E[6]$ on the Fermat elliptic
curve $x^3 + y^3 + z^3 = 0$. -/
@[expose] def e6PointRaw (i j : ZMod 6) : Fin 3 → E6Int :=
  match i.val, j.val with
  | 0, 0 => ![1, -1, 0]        | 0, 1 => ![sInt, 1, tInt]      | 0, 2 => ![-1, 0, tInt]
  | 0, 3 => ![t2Int, t2Int, sInt] | 0, 4 => ![0, 1, -tInt]     | 0, 5 => ![1, sInt, tInt]
  | 1, 0 => ![1, sInt, 1]      | 1, 1 => ![t2Int, 1, sInt]     | 1, 2 => ![sInt, t2Int, tInt]
  | 1, 3 => ![tInt, sInt, tInt] | 1, 4 => ![tInt, t2Int, sInt] | 1, 5 => ![sInt, 1, t2Int]
  | 2, 0 => ![0, 1, -1]        | 2, 1 => ![tInt, sInt, 1]      | 2, 2 => ![-tInt, 1, 0]
  | 2, 3 => ![sInt, t2Int, t2Int] | 2, 4 => ![-1, 0, t2Int]    | 2, 5 => ![tInt, 1, sInt]
  | 3, 0 => ![1, 1, sInt]      | 3, 1 => ![sInt, t2Int, 1]     | 3, 2 => ![tInt, sInt, t2Int]
  | 3, 3 => ![tInt, tInt, sInt] | 3, 4 => ![sInt, tInt, t2Int] | 3, 5 => ![t2Int, sInt, 1]
  | 4, 0 => ![1, 0, -1]        | 4, 1 => ![1, tInt, sInt]      | 4, 2 => ![0, 1, -t2Int]
  | 4, 3 => ![t2Int, sInt, t2Int] | 4, 4 => ![-t2Int, 1, 0]    | 4, 5 => ![sInt, tInt, 1]
  | 5, 0 => ![sInt, 1, 1]      | 5, 1 => ![1, sInt, t2Int]     | 5, 2 => ![t2Int, tInt, sInt]
  | 5, 3 => ![sInt, tInt, tInt] | 5, 4 => ![t2Int, sInt, tInt] | 5, 5 => ![1, t2Int, sInt]
  | _, _ => ![1, -1, 0]

private lemma e6PointRaw_mod31Nat_ne_zero :
    ∀ p : ZMod 6 × ZMod 6,
      e6Mod31Nat (e6PointRaw p.1 p.2 0) ≠ 0 ∨
      e6Mod31Nat (e6PointRaw p.1 p.2 1) ≠ 0 ∨
      e6Mod31Nat (e6PointRaw p.1 p.2 2) ≠ 0 := by decide

/-- Every raw $6$-torsion coordinate vector is nonzero modulo $31$. -/
lemma e6PointRaw_mod31_ne_zero (p : ZMod 6 × ZMod 6) :
    (fun k ↦ e6Mod31 (e6PointRaw p.1 p.2 k)) ≠ 0 :=
  mod31_vec_ne_zero_of_nat (e6PointRaw_mod31Nat_ne_zero p)

/-- The projective point $i\alpha + j\beta \in E[6] \subset \mathbb{P}^2_K$. -/
def e6Point {K : Type*} [Field K] [CharZero K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) (i j : ZMod 6) :
    Projectivization K (Fin 3 → K) :=
  Projectivization.mk K (liftVec hs ht (e6PointRaw i j))
    (liftVec_ne_zero_of_mod31 hs ht (e6PointRaw_mod31_ne_zero (i, j)))

lemma e6Point_eq_mk {K : Type*} [Field K] [CharZero K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) (i j : ZMod 6) :
    e6Point hs ht i j =
      Projectivization.mk K (liftVec hs ht (e6PointRaw i j))
        (liftVec_ne_zero_of_mod31 hs ht (e6PointRaw_mod31_ne_zero (i, j))) := by
  unfold e6Point; rfl

private lemma e6PointRaw_on_fermatCubic :
    ∀ p : ZMod 6 × ZMod 6,
      (e6PointRaw p.1 p.2 0) ^ 3 + (e6PointRaw p.1 p.2 1) ^ 3 +
        (e6PointRaw p.1 p.2 2) ^ 3 = 0 := by decide

/-- All $36$ points of $E[6]$ lie on the Fermat elliptic curve $x^3 + y^3 + z^3 = 0$. -/
theorem e6Point_on_fermatCubic {K : Type*} [Field K] [CharZero K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) (i j : ZMod 6) :
    ((e6Point hs ht i j).rep 0) ^ 3 + ((e6Point hs ht i j).rep 1) ^ 3 +
      ((e6Point hs ht i j).rep 2) ^ 3 = 0 := by
  rcases (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp
    (Projectivization.mk_rep (e6Point hs ht i j)) with ⟨c, hc⟩
  have hraw : (liftVec hs ht (e6PointRaw i j) 0) ^ 3 +
      (liftVec hs ht (e6PointRaw i j) 1) ^ 3 + (liftVec hs ht (e6PointRaw i j) 2) ^ 3 = 0 := by
    simpa using congr_arg (e6Lift hs ht) (e6PointRaw_on_fermatCubic (i, j))
  rw [congr_fun hc.symm 0, congr_fun hc.symm 1, congr_fun hc.symm 2]
  simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c ^ 3 * hraw

private def fin36ToZ6 (k : Fin 36) : ZMod 6 × ZMod 6 := ((k.val / 6 : ℕ), (k.val % 6 : ℕ))

private def z6ToFin36 (p : ZMod 6 × ZMod 6) : Fin 36 :=
  ⟨p.1.val * 6 + p.2.val, by have := p.1.val_lt; have := p.2.val_lt; omega⟩

private def p36List : List ℕ :=
  [26, 4, 12, 16, 2, 24, 3, 21, 18, 7, 10, 25, 14, 27, 23, 34, 15, 8,
   19, 22, 33, 29, 11, 1, 30, 9, 20, 13, 32, 17, 35, 28, 6, 5, 31, 0]

private def q36List : List ℕ :=
  [35, 23, 4, 6, 1, 33, 32, 9, 17, 25, 10, 22, 2, 27, 12, 16, 3, 29,
   8, 18, 26, 7, 19, 14, 5, 11, 0, 13, 31, 21, 24, 34, 28, 20, 15, 30]

/-- All $36$ points of $E[6]$ are pairwise distinct in $\mathbb{P}^2_K$. -/
theorem e6Point_injective {K : Type*} [Field K] [CharZero K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) :
    Function.Injective (fun p : ZMod 6 × ZMod 6 ↦ e6Point hs ht p.1 p.2) := by
  have hinj36 : Function.Injective (fun k : Fin 36 ↦
      e6Point hs ht (fin36ToZ6 k).1 (fin36ToZ6 k).2) :=
    proj_injective_of_sorted_code31 hs ht
      (fun k : Fin 36 ↦ e6PointRaw (fin36ToZ6 k).1 (fin36ToZ6 k).2)
      (finOfList (by decide : 0 < 36) p36List) (finOfList (by decide : 0 < 36) q36List)
      (by decide) (fun k ↦ e6PointRaw_mod31_ne_zero (fin36ToZ6 k)) (by decide)
  have hinv : ∀ x : ZMod 6 × ZMod 6, fin36ToZ6 (z6ToFin36 x) = x := by decide
  intro p q hpq
  have h1 := hinv p
  have h2 := hinv q
  have hfin : z6ToFin36 p = z6ToFin36 q := hinj36 (by dsimp only; rw [h1, h2]; exact hpq)
  rw [← h1, ← h2, hfin]

/-! #### Chord-tangent group law via monomial automorphisms of $x^3 + y^3 + z^3 = 0$ -/

private def mCyc (v : Fin 3 → E6Int) : Fin 3 → E6Int := ![v 1, v 2, v 0]
private def mSy (v : Fin 3 → E6Int) : Fin 3 → E6Int := ![v 0, tInt * v 1, v 2]
private def mSz (v : Fin 3 → E6Int) : Fin 3 → E6Int := ![v 0, v 1, tInt * v 2]
private def fCyc (p : ZMod 6 × ZMod 6) : ZMod 6 × ZMod 6 := (p.1 + 4, p.2)
private def fSy (p : ZMod 6 × ZMod 6) : ZMod 6 × ZMod 6 := (p.2 + 4, -p.1 - p.2 + 4)
private def fSz (p : ZMod 6 × ZMod 6) : ZMod 6 × ZMod 6 := (p.2, -p.1 - p.2)
private def gCyc (p : ZMod 6 × ZMod 6) : ZMod 6 × ZMod 6 := (p.1 + 2, p.2)
private def gSy (p : ZMod 6 × ZMod 6) : ZMod 6 × ZMod 6 := (-p.1 - p.2 + 2, p.1 + 2)
private def gSz (p : ZMod 6 × ZMod 6) : ZMod 6 × ZMod 6 := (-p.1 - p.2, p.1)

private def GroupLawAt (p₁ : ZMod 6 × ZMod 6) : Prop :=
  ∀ p₂ : ZMod 6 × ZMod 6,
    let p₃ := -(p₁ + p₂)
    if p₁ ≠ p₂ then
      e6Det (e6PointRaw p₁.1 p₁.2) (e6PointRaw p₂.1 p₂.2) (e6PointRaw p₃.1 p₃.2) = 0
    else
      (e6PointRaw p₁.1 p₁.2 0) ^ 2 * e6PointRaw p₃.1 p₃.2 0 +
        (e6PointRaw p₁.1 p₁.2 1) ^ 2 * e6PointRaw p₃.1 p₃.2 1 +
        (e6PointRaw p₁.1 p₁.2 2) ^ 2 * e6PointRaw p₃.1 p₃.2 2 = 0

private lemma groupLawAt_00 : GroupLawAt (0, 0) := by unfold GroupLawAt; decide
private lemma groupLawAt_01 : GroupLawAt (0, 1) := by unfold GroupLawAt; decide

private lemma mCyc_action :
    ∀ p : ZMod 6 × ZMod 6, e6Cross (mCyc (e6PointRaw p.1 p.2))
      (e6PointRaw (fCyc p).1 (fCyc p).2) = 0 := by decide

private lemma mSy_action :
    ∀ p : ZMod 6 × ZMod 6, e6Cross (mSy (e6PointRaw p.1 p.2))
      (e6PointRaw (fSy p).1 (fSy p).2) = 0 := by decide

private lemma mSz_action :
    ∀ p : ZMod 6 × ZMod 6, e6Cross (mSz (e6PointRaw p.1 p.2))
      (e6PointRaw (fSz p).1 (fSz p).2) = 0 := by decide

private lemma groupLawAt_transfer {M : (Fin 3 → E6Int) → (Fin 3 → E6Int)}
    {f g : ZMod 6 × ZMod 6 → ZMod 6 × ZMod 6}
    (hfg : ∀ p, f (g p) = p) (hgf : ∀ p, g (f p) = p)
    (hsum : ∀ p₁ p₂, f (-(p₁ + p₂)) = -(f p₁ + f p₂))
    (hMnz : ∀ v, v ≠ 0 → M v ≠ 0)
    (hact : ∀ p, e6Cross (M (e6PointRaw p.1 p.2)) (e6PointRaw (f p).1 (f p).2) = 0)
    (hdet : ∀ u v w, e6Det u v w = 0 → e6Det (M u) (M v) (M w) = 0)
    (htan : ∀ u w, u 0 ^ 2 * w 0 + u 1 ^ 2 * w 1 + u 2 ^ 2 * w 2 = 0 →
      (M u 0) ^ 2 * M w 0 + (M u 1) ^ 2 * M w 1 + (M u 2) ^ 2 * M w 2 = 0)
    {p₁ : ZMod 6 × ZMod 6} (hp₁ : GroupLawAt p₁) : GroupLawAt (f p₁) := by
  have hprop (p : ZMod 6 × ZMod 6) :
      ∃ c : ℂ, liftVec sComplex_rel tComplex_rel (e6PointRaw (f p).1 (f p).2) =
        c • liftVec sComplex_rel tComplex_rel (M (e6PointRaw p.1 p.2)) := by
    have hne : e6PointRaw p.1 p.2 ≠ 0 := fun h0 ↦
      e6PointRaw_mod31_ne_zero p (funext fun k ↦ by simp [h0])
    have h1 := liftVec_ne_zero sComplex_rel tComplex_rel (hMnz _ hne)
    have h2 := liftVec_ne_zero_of_mod31 sComplex_rel tComplex_rel (e6PointRaw_mod31_ne_zero (f p))
    have hmk := (mk_liftVec_eq_iff_e6Cross sComplex_rel tComplex_rel h1 h2).mpr (hact p)
    rcases (Projectivization.mk_eq_mk_iff' ℂ _ _ h2 h1).mp hmk.symm with ⟨c, hc⟩
    exact ⟨c, hc.symm⟩
  intro q₂
  let p₂ := g q₂
  have hq₂ : f p₂ = q₂ := hfg q₂
  rcases hprop p₁ with ⟨c₁, hc₁⟩; rcases hprop p₂ with ⟨c₂, hc₂⟩
  rcases hprop (-(p₁ + p₂)) with ⟨c₃, hc₃⟩
  rw [hq₂] at hc₂
  dsimp only; rw [show -(f p₁ + q₂) = f (-(p₁ + p₂)) by rw [← hq₂, ← hsum]]
  split_ifs with hne
  · have hpne : p₁ ≠ p₂ := fun heq ↦ hne (by rw [heq, hq₂])
    have hraw := hp₁ p₂
    simp only [ne_eq, hpne, not_false_eq_true, ↓reduceIte] at hraw
    have h0C := congr_arg (e6Lift sComplex_rel tComplex_rel) (hdet _ _ _ hraw)
    apply e6Lift_injective sComplex_rel tComplex_rel
    simp only [e6Det, e6Dot, e6Cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_zero, map_add, map_sub, map_mul] at h0C ⊢
    have h1 := fun i ↦ congr_fun hc₁ i
    have h2 := fun i ↦ congr_fun hc₂ i
    have h3 := fun i ↦ congr_fun hc₃ i
    simp only [liftVec_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3
    rw [h1 0, h1 1, h1 2, h2 0, h2 1, h2 2, h3 0, h3 1, h3 2]
    linear_combination c₁ * c₂ * c₃ * h0C
  · push Not at hne
    have hpeq : p₁ = p₂ := by rw [← hgf p₁, hne, ← hq₂, hgf]
    have hpnotne : ¬ p₁ ≠ p₂ := not_not.mpr hpeq
    have hraw := hp₁ p₂
    simp only [hpnotne, ↓reduceIte] at hraw
    have h0C := congr_arg (e6Lift sComplex_rel tComplex_rel) (htan _ _ hraw)
    apply e6Lift_injective sComplex_rel tComplex_rel
    simp only [map_zero, map_add, map_mul, map_pow] at h0C ⊢
    have h1 := fun i ↦ congr_fun hc₁ i
    have h3 := fun i ↦ congr_fun hc₃ i
    simp only [liftVec_apply, Pi.smul_apply, smul_eq_mul] at h1 h3
    rw [h1 0, h1 1, h1 2, h3 0, h3 1, h3 2]
    linear_combination c₁ ^ 2 * c₃ * h0C

private lemma mul_tInt_eq_zero {x : E6Int} (h : tInt * x = 0) : x = 0 := by
  calc x = tInt ^ 3 * x := by rw [tInt_cube, one_mul]
    _ = tInt ^ 2 * (tInt * x) := by ring
    _ = 0 := by rw [h, mul_zero]

private lemma groupLawAt_fCyc {p : ZMod 6 × ZMod 6} (hp : GroupLawAt p) : GroupLawAt (fCyc p) :=
  groupLawAt_transfer (M := mCyc) (f := fCyc) (g := gCyc) (by decide) (by decide)
    (fun a b ↦ by
      have h : (12 : ZMod 6) = 0 := by decide
      exact Prod.ext (by change -(a.1 + b.1) + 4 = -(a.1 + 4 + (b.1 + 4)); linear_combination h)
        (by change -(a.2 + b.2) = -(a.2 + b.2); rfl))
    (fun v hv h0 ↦ hv (funext fun k ↦ by
      fin_cases k
      · simpa [mCyc] using congr_fun h0 2
      · simpa [mCyc] using congr_fun h0 0
      · simpa [mCyc] using congr_fun h0 1))
    mCyc_action
    (fun u v w h ↦ by simp only [e6Det, e6Dot, e6Cross, mCyc, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h ⊢; linear_combination h)
    (fun u w h ↦ by simp only [mCyc, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; linear_combination h) hp

private lemma groupLawAt_fSy {p : ZMod 6 × ZMod 6} (hp : GroupLawAt p) : GroupLawAt (fSy p) :=
  groupLawAt_transfer (M := mSy) (f := fSy) (g := gSy) (by decide) (by decide)
    (fun a b ↦ by
      have h : (12 : ZMod 6) = 0 := by decide
      exact Prod.ext
        (by change -(a.2 + b.2) + 4 = -(a.2 + 4 + (b.2 + 4)); linear_combination h)
        (by
          change -(-(a.1 + b.1)) - -(a.2 + b.2) + 4 =
            -(-a.1 - a.2 + 4 + (-b.1 - b.2 + 4))
          linear_combination h))
    (fun v hv h0 ↦ hv (funext fun k ↦ by
      fin_cases k
      · simpa [mSy] using congr_fun h0 0
      · exact mul_tInt_eq_zero (by simpa [mSy] using congr_fun h0 1)
      · simpa [mSy] using congr_fun h0 2))
    mSy_action
    (fun u v w h ↦ by simp only [e6Det, e6Dot, e6Cross, mSy, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h ⊢; linear_combination tInt * h)
    (fun u w h ↦ by simp only [mSy, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; linear_combination h + u 1 ^ 2 * w 1 * tInt_cube) hp

private lemma groupLawAt_fSz {p : ZMod 6 × ZMod 6} (hp : GroupLawAt p) : GroupLawAt (fSz p) :=
  groupLawAt_transfer (M := mSz) (f := fSz) (g := gSz) (by decide) (by decide)
    (fun a b ↦ Prod.ext
      (by change -(a.2 + b.2) = -(a.2 + b.2); rfl)
      (by change -(-(a.1 + b.1)) - -(a.2 + b.2) = -(-a.1 - a.2 + (-b.1 - b.2)); ring))
    (fun v hv h0 ↦ hv (funext fun k ↦ by
      fin_cases k
      · simpa [mSz] using congr_fun h0 0
      · simpa [mSz] using congr_fun h0 1
      · exact mul_tInt_eq_zero (by simpa [mSz] using congr_fun h0 2)))
    mSz_action
    (fun u v w h ↦ by simp only [e6Det, e6Dot, e6Cross, mSz, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h ⊢; linear_combination tInt * h)
    (fun u w h ↦ by simp only [mSz, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; linear_combination h + u 2 ^ 2 * w 2 * tInt_cube) hp

private def stepReach (r : ZMod 6 × ZMod 6 → Bool) (p : ZMod 6 × ZMod 6) : Bool :=
  r p || r (gCyc p) || r (gSy p) || r (gSz p)

private lemma stepReach_sound {r : ZMod 6 × ZMod 6 → Bool}
    (hr : ∀ p, r p = true → GroupLawAt p) : ∀ p, stepReach r p = true → GroupLawAt p := by
  have h1 : ∀ q : ZMod 6 × ZMod 6, fCyc (gCyc q) = q := by decide
  have h2 : ∀ q : ZMod 6 × ZMod 6, fSy (gSy q) = q := by decide
  have h3 : ∀ q : ZMod 6 × ZMod 6, fSz (gSz q) = q := by decide
  intro p hp
  simp only [stepReach, Bool.or_eq_true] at hp
  rcases hp with ((h | h) | h) | h
  · exact hr p h
  · rw [← h1 p]; exact groupLawAt_fCyc (hr _ h)
  · rw [← h2 p]; exact groupLawAt_fSy (hr _ h)
  · rw [← h3 p]; exact groupLawAt_fSz (hr _ h)

private def reach0 (p : ZMod 6 × ZMod 6) : Bool := decide (p = (0, 0) ∨ p = (0, 1))

private lemma reach5_all :
    ∀ p : ZMod 6 × ZMod 6,
      stepReach (stepReach (stepReach (stepReach (stepReach reach0)))) p = true := by decide

private lemma groupLawAt_all (p : ZMod 6 × ZMod 6) : GroupLawAt p := by
  have h0 : ∀ q, reach0 q = true → GroupLawAt q := by
    intro q hq
    rcases of_decide_eq_true hq with rfl | rfl
    · exact groupLawAt_00
    · exact groupLawAt_01
  exact stepReach_sound (stepReach_sound (stepReach_sound
    (stepReach_sound (stepReach_sound h0)))) p (reach5_all p)

/-- Chord-tangent group law on $E[6]$: for all $P_1 = i_1\alpha + j_1\beta$,
$P_2 = i_2\alpha + j_2\beta$, and $P_3 = -(i_1 + i_2)\alpha - (j_1 + j_2)\beta$:
* if $(i_1, j_1) \neq (i_2, j_2)$, then $P_1, P_2, P_3$ are collinear ($\det[P_1, P_2, P_3] = 0$);
* if $(i_1, j_1) = (i_2, j_2)$, then $P_3$ lies on the tangent line to $x^3 + y^3 + z^3 = 0$ at
  $P_1$. -/
theorem e6Point_groupLaw {K : Type*} [Field K] [CharZero K] {s t : K}
    (hs : s ^ 3 + 2 = 0) (ht : t ^ 2 + t + 1 = 0) (i₁ j₁ i₂ j₂ : ZMod 6) :
    let P₁ := (e6Point hs ht i₁ j₁).rep
    let P₂ := (e6Point hs ht i₂ j₂).rep
    let P₃ := (e6Point hs ht (-(i₁ + i₂)) (-(j₁ + j₂))).rep
    ((i₁, j₁) ≠ (i₂, j₂) → Matrix.det (Matrix.of ![P₁, P₂, P₃]) = 0) ∧
    ((i₁, j₁) = (i₂, j₂) → P₁ 0 ^ 2 * P₃ 0 + P₁ 1 ^ 2 * P₃ 1 + P₁ 2 ^ 2 * P₃ 2 = 0) := by
  have hrep (i j : ZMod 6) :
      ∃ c : K, (e6Point hs ht i j).rep = c • liftVec hs ht (e6PointRaw i j) := by
    rcases (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp
      (Projectivization.mk_rep (e6Point hs ht i j)) with ⟨c, hc⟩
    exact ⟨c, hc.symm⟩
  rcases hrep i₁ j₁ with ⟨c₁, hc₁⟩; rcases hrep i₂ j₂ with ⟨c₂, hc₂⟩
  rcases hrep (-(i₁ + i₂)) (-(j₁ + j₂)) with ⟨c₃, hc₃⟩
  have hlaw := groupLawAt_all (i₁, j₁) (i₂, j₂)
  dsimp only
  constructor
  · intro hne
    have hraw := hlaw
    simp only [ne_eq, hne, not_false_eq_true, ↓reduceIte, Prod.fst_neg, Prod.snd_neg, Prod.fst_add,
      Prod.snd_add] at hraw
    have h0K := congr_arg (e6Lift hs ht) hraw
    rw [Matrix.det_fin_three, hc₁, hc₂, hc₃]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.smul_apply, smul_eq_mul, liftVec_apply]
    simp only [e6Det, e6Dot, e6Cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_zero, map_add, map_sub, map_mul] at h0K
    linear_combination c₁ * c₂ * c₃ * h0K
  · intro heq
    have hraw := hlaw
    have h' : ¬ ((i₁, j₁) ≠ (i₂, j₂)) := not_not.mpr heq
    simp only [h', ↓reduceIte, Prod.fst_neg, Prod.snd_neg, Prod.fst_add, Prod.snd_add] at hraw
    have h0K := congr_arg (e6Lift hs ht) hraw
    rw [hc₁, hc₃]
    simp only [Pi.smul_apply, smul_eq_mul, liftVec_apply]
    simp only [map_zero, map_add, map_mul, map_pow] at h0K
    linear_combination c₁ ^ 2 * c₃ * h0K

end Papers.arxiv_2510_17029
