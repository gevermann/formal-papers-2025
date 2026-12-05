module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamie Gilchrist, William J. Buchanan, Keir
   Finlow-Bates, "Breaking ECDSA with Two Affinely Related Nonces", arXiv:2504.13737,
   https://arxiv.org/abs/2504.13737. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass

import Mathlib.Tactic.Field
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Background: Modular Arithmetic, Short Weierstrass Curves, and Point Compression

This module formalizes Section 2.1 (*Finite integer fields and modular arithmetic*), Section 2.2
(*Elliptic curves*), and the public-key symmetry/compression observations from Section 2.3 and
Appendix 6.1 (`gen_keys.py`) of Jamie Gilchrist, William J. Buchanan, and Keir Finlow-Bates,
*Breaking ECDSA with Two Affinely Related Nonces* (`arXiv:2504.13737`, `main.tex:61-163, 300-317`).

## Main definitions

- `Papers.arxiv_2504_13737.zmodSmul`: scalar multiplication of a point `G` of order `n` on a
  short Weierstrass curve by a scalar in `ZMod n` (Equation (2), `main.tex:129`).
- `Papers.arxiv_2504_13737.compressedPubKey`: compressed representation `(x, y.val % 2 == 0)`
  encoding the $x$-coordinate and parity bit of a curve point (`main.tex:161`, `gen_keys.py:312`).

## Main results

- Modular reduction, commutativity, and distributivity identities modulo `p` (`main.tex:68-84`):
  `nat_mod_add_mod`, `nat_mod_mul_mod`, `nat_mod_add_comm`, `nat_mod_mul_comm`,
  `nat_mod_add_mul_mod`, `nat_mod_mul_add_mod`, `int_mod_add_mod`, `int_mod_mul_mod`,
  `int_mod_add_mul_mod`, and `int_mod_mul_add_mod`.
- Short Weierstrass equation `y^2 = x^3 + a*x + b` (Equation (1), `main.tex:102`) and explicit
  affine point-addition and point-doubling formulas (`main.tex:118-123`) verified against
  Mathlib's `WeierstrassCurve.Affine.Point` group law (`shortCurve_point_add_of_x_ne`,
  `shortCurve_point_add_self_of_two_mul_y_ne_zero`).
- `ZMod n`-linearity, injectivity, and negation-$x$-invariance of scalar multiplication on a
  point of order `n` (`zmodSmul_add`, `zmodSmul_mul`, `zmodSmul_injective`, `xCoord_zmodSmul_neg`).
- Uniqueness of point decompression from `compressedPubKey` over prime fields of odd characteristic
  (`eq_of_compressedPubKey_eq`, `main.tex:161`).
-/

public section

namespace Papers.arxiv_2504_13737

/-! ### Section 2.1: Finite integer fields and modular arithmetic (`main.tex:63-86`) -/

/-- Modular addition reduction identity (`main.tex:70`):
`(a % p + b % p) % p = (a + b) % p` for natural numbers. -/
theorem nat_mod_add_mod (a b p : ℕ) : (a % p + b % p) % p = (a + b) % p :=
  (Nat.add_mod a b p).symm

/-- Modular multiplication reduction identity (`main.tex:71`):
`((a % p) * (b % p)) % p = (a * b) % p` for natural numbers. -/
theorem nat_mod_mul_mod (a b p : ℕ) : (a % p * (b % p)) % p = (a * b) % p :=
  (Nat.mul_mod a b p).symm

/-- Commutativity of modular addition (`main.tex:76`). -/
theorem nat_mod_add_comm (a b p : ℕ) : a % p + b % p = b % p + a % p :=
  Nat.add_comm _ _

/-- Commutativity of modular multiplication (`main.tex:77`). -/
theorem nat_mod_mul_comm (a b p : ℕ) : a % p * (b % p) = b % p * (a % p) :=
  Nat.mul_comm _ _

/-- Right distributivity modulo `p` (`main.tex:82`). -/
theorem nat_mod_add_mul_mod (a b c p : ℕ) :
    ((a % p + b % p) * c) % p = (a * c + b * c) % p := by
  rw [Nat.mul_mod, ← Nat.add_mod, ← Nat.mul_mod, Nat.add_mul]

/-- Left distributivity modulo `p` (`main.tex:83`, with explicit outer modular reduction). -/
theorem nat_mod_mul_add_mod (a b c p : ℕ) :
    (c % p * (a % p + b % p)) % p = (c * a + c * b) % p := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.mul_mod, Nat.mul_add]

/-- Integer modular addition reduction identity (`main.tex:70`). -/
theorem int_mod_add_mod (a b p : ℤ) : (a % p + b % p) % p = (a + b) % p :=
  (Int.add_emod a b p).symm

/-- Integer modular multiplication reduction identity (`main.tex:71`). -/
theorem int_mod_mul_mod (a b p : ℤ) : (a % p * (b % p)) % p = (a * b) % p :=
  (Int.mul_emod a b p).symm

/-- Integer right distributivity modulo `p` (`main.tex:82`). -/
theorem int_mod_add_mul_mod (a b c p : ℤ) :
    ((a % p + b % p) * c) % p = (a * c + b * c) % p := by
  rw [Int.mul_emod, ← Int.add_emod, ← Int.mul_emod, add_mul]

/-- Integer left distributivity modulo `p` (`main.tex:83`, with explicit outer reduction). -/
theorem int_mod_mul_add_mod (a b c p : ℤ) :
    (c % p * (a % p + b % p)) % p = (c * a + c * b) % p := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.add_emod, ← Int.mul_emod, mul_add]

/-! ### Section 2.2: Short Weierstrass elliptic curves and point addition (`main.tex:88-147`) -/

section ShortWeierstrass

variable {F : Type*} [Field F]

/-- Equation (1) (`main.tex:102`): a point `(x, y)` lies on the short Weierstrass curve
`WeierstrassCurve.shortCurve a b` iff `y ^ 2 = x ^ 3 + a * x + b`. -/
theorem shortCurve_equation_iff (a b x y : F) :
    (WeierstrassCurve.shortCurve a b).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b :=
  WeierstrassCurve.shortCurve_equation_iff a b x y

/-- Negation on a short Weierstrass curve reflects across the $x$-axis (`main.tex:161`):
`negY x y = -y`. -/
theorem shortCurve_negY (a b x y : F) :
    (WeierstrassCurve.shortCurve a b).toAffine.negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY]

/-- Chord slope formula (`main.tex:120`) for two points with distinct $x$-coordinates:
`m = (y₂ - y₁) / (x₂ - x₁)`. -/
theorem shortCurve_slope_of_x_ne [DecidableEq F] (a b : F) {x₁ x₂ : F} (y₁ y₂ : F)
    (hx : x₁ ≠ x₂) :
    (WeierstrassCurve.shortCurve a b).toAffine.slope x₁ x₂ y₁ y₂ = (y₂ - y₁) / (x₂ - x₁) := by
  rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
  have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have hsub' : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx.symm
  field_simp [hsub, hsub']
  ring

/-- Tangent slope formula (`main.tex:121`) for point doubling with `2 * y₁ ≠ 0`:
`m = (3 * x₁ ^ 2 + a) / (2 * y₁)`. -/
theorem shortCurve_slope_self [DecidableEq F] (a b x₁ y₁ : F) (hy : 2 * y₁ ≠ 0) :
    (WeierstrassCurve.shortCurve a b).toAffine.slope x₁ x₁ y₁ y₁ =
      (3 * x₁ ^ 2 + a) / (2 * y₁) := by
  have hy_neg : y₁ ≠ (WeierstrassCurve.shortCurve a b).toAffine.negY x₁ y₁ := by
    rw [shortCurve_negY]
    intro h
    apply hy
    linear_combination h
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_neg, shortCurve_negY]
  have ha₁ : (WeierstrassCurve.shortCurve a b).toAffine.a₁ = 0 :=
    WeierstrassCurve.shortCurve_a₁ a b
  have ha₂ : (WeierstrassCurve.shortCurve a b).toAffine.a₂ = 0 :=
    WeierstrassCurve.shortCurve_a₂ a b
  have ha₄ : (WeierstrassCurve.shortCurve a b).toAffine.a₄ = a :=
    WeierstrassCurve.shortCurve_a₄ a b
  rw [ha₁, ha₂, ha₄]
  ring_nf

/-- Resulting $x$-coordinate formula (`main.tex:122`): `x₃ = m ^ 2 - x₁ - x₂`. -/
theorem shortCurve_addX (a b x₁ x₂ m : F) :
    (WeierstrassCurve.shortCurve a b).toAffine.addX x₁ x₂ m = m ^ 2 - x₁ - x₂ := by
  simp [WeierstrassCurve.Affine.addX]

/-- Resulting $y$-coordinate formula (`main.tex:122`): `y₃ = m * (x₁ - x₃) - y₁`. -/
theorem shortCurve_addY (a b x₁ x₂ y₁ m : F) :
    (WeierstrassCurve.shortCurve a b).toAffine.addY x₁ x₂ y₁ m =
      m * (x₁ - (m ^ 2 - x₁ - x₂)) - y₁ := by
  have ha₁ : (WeierstrassCurve.shortCurve a b).toAffine.a₁ = 0 :=
    WeierstrassCurve.shortCurve_a₁ a b
  have ha₂ : (WeierstrassCurve.shortCurve a b).toAffine.a₂ = 0 :=
    WeierstrassCurve.shortCurve_a₂ a b
  have ha₃ : (WeierstrassCurve.shortCurve a b).toAffine.a₃ = 0 :=
    WeierstrassCurve.shortCurve_a₃ a b
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
    WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX, ha₁, ha₂, ha₃]
  ring

/-- Group addition of two affine points with distinct $x$-coordinates on `shortCurve a b`
computes the exact `(x₃, y₃)` coordinates of the point-addition table (`main.tex:118-123`). -/
theorem shortCurve_point_add_of_x_ne [DecidableEq F] (a b : F) {x₁ y₁ x₂ y₂ : F}
    (h₁ : (WeierstrassCurve.shortCurve a b).toAffine.Nonsingular x₁ y₁)
    (h₂ : (WeierstrassCurve.shortCurve a b).toAffine.Nonsingular x₂ y₂)
    (hx : x₁ ≠ x₂) :
    let m : F := (y₂ - y₁) / (x₂ - x₁)
    let x₃ : F := m ^ 2 - x₁ - x₂
    let y₃ : F := m * (x₁ - x₃) - y₁
    let P : (WeierstrassCurve.shortCurve a b).toAffine.Point := .some x₁ y₁ h₁
    let Q : (WeierstrassCurve.shortCurve a b).toAffine.Point := .some x₂ y₂ h₂
    P + Q ≠ 0 ∧ (P + Q).xCoord = x₃ ∧ (P + Q).yCoord = y₃ := by
  dsimp only
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
  refine ⟨WeierstrassCurve.Affine.Point.some_ne_zero _, ?_, ?_⟩
  · rw [WeierstrassCurve.Affine.Point.xCoord_some, shortCurve_addX,
      shortCurve_slope_of_x_ne a b y₁ y₂ hx]
  · rw [WeierstrassCurve.Affine.Point.yCoord_some, shortCurve_addY,
      shortCurve_slope_of_x_ne a b y₁ y₂ hx]

/-- Point doubling of an affine point with `2 * y₁ ≠ 0` on `shortCurve a b` computes the exact
`(x₃, y₃)` coordinates of the point-doubling row in `main.tex:118-123`. -/
theorem shortCurve_point_add_self_of_two_mul_y_ne_zero [DecidableEq F] (a b : F) {x₁ y₁ : F}
    (h₁ : (WeierstrassCurve.shortCurve a b).toAffine.Nonsingular x₁ y₁)
    (hy : 2 * y₁ ≠ 0) :
    let m : F := (3 * x₁ ^ 2 + a) / (2 * y₁)
    let x₃ : F := m ^ 2 - x₁ - x₁
    let y₃ : F := m * (x₁ - x₃) - y₁
    let P : (WeierstrassCurve.shortCurve a b).toAffine.Point := .some x₁ y₁ h₁
    P + P ≠ 0 ∧ (P + P).xCoord = x₃ ∧ (P + P).yCoord = y₃ := by
  dsimp only
  have hy_neg : y₁ ≠ (WeierstrassCurve.shortCurve a b).toAffine.negY x₁ y₁ := by
    rw [shortCurve_negY]
    intro h
    apply hy
    linear_combination h
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_neg]
  refine ⟨WeierstrassCurve.Affine.Point.some_ne_zero _, ?_, ?_⟩
  · rw [WeierstrassCurve.Affine.Point.xCoord_some, shortCurve_addX,
      shortCurve_slope_self a b x₁ y₁ hy]
  · rw [WeierstrassCurve.Affine.Point.yCoord_some, shortCurve_addY,
      shortCurve_slope_self a b x₁ y₁ hy]

/-- Discriminant of `WeierstrassCurve.shortCurve a b` is `-16 * (4 * a ^ 3 + 27 * b ^ 2)`. -/
theorem shortCurve_discr (a b : F) :
    (WeierstrassCurve.shortCurve a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, WeierstrassCurve.shortCurve_a₁,
    WeierstrassCurve.shortCurve_a₂, WeierstrassCurve.shortCurve_a₃,
    WeierstrassCurve.shortCurve_a₄, WeierstrassCurve.shortCurve_a₆]
  ring

end ShortWeierstrass

/-! ### Scalar multiplication modulo generator order (`main.tex:126-146`) -/

section ScalarMul

variable {A : Type*} [AddCommGroup A]

/-- Scalar multiplication of an additive group element by a residue class `k : ZMod n`,
defined via its canonical representative `k.val • G` (Equation (2), `main.tex:129`). -/
@[expose]
def zmodSmul {n : ℕ} (k : ZMod n) (G : A) : A :=
  k.val • G

/-- Reducing a natural scalar modulo `n` does not change `m • G` when `n • G = 0`. -/
theorem nsmul_mod_eq {n : ℕ} {G : A} (hG : n • G = 0) (m : ℕ) : (m % n) • G = m • G := by
  have hdiv : n * (m / n) + m % n = m := Nat.div_add_mod m n
  calc
    (m % n) • G = 0 + (m % n) • G := (zero_add _).symm
    _ = ((m / n) • (n • G)) + (m % n) • G := by rw [hG, smul_zero]
    _ = ((m / n) * n) • G + (m % n) • G := by rw [← mul_nsmul']
    _ = (n * (m / n) + m % n) • G := by rw [Nat.mul_comm, ← add_nsmul]
    _ = m • G := by rw [hdiv]

/-- `zmodSmul` on a natural cast agrees with natural scalar multiplication when `n • G = 0`. -/
theorem zmodSmul_natCast {n : ℕ} {G : A} (hG : n • G = 0) (m : ℕ) :
    zmodSmul (m : ZMod n) G = m • G := by
  simp only [zmodSmul, ZMod.val_natCast]
  exact nsmul_mod_eq hG m

/-- `zmodSmul 0 G = 0`. -/
@[simp]
theorem zmodSmul_zero {n : ℕ} (G : A) : zmodSmul (0 : ZMod n) G = 0 := by
  simp [zmodSmul]

/-- `zmodSmul 1 G = G` when `n • G = 0`. -/
theorem zmodSmul_one {n : ℕ} {G : A} (hG : n • G = 0) :
    zmodSmul (1 : ZMod n) G = G := by
  simpa using zmodSmul_natCast (n := n) hG 1

/-- Additivity of `zmodSmul` when `n • G = 0`. -/
theorem zmodSmul_add {n : ℕ} [NeZero n] {G : A} (hG : n • G = 0) (k₁ k₂ : ZMod n) :
    zmodSmul (k₁ + k₂) G = zmodSmul k₁ G + zmodSmul k₂ G := by
  simp only [zmodSmul, ZMod.val_add]
  rw [nsmul_mod_eq hG, add_nsmul]

/-- Associativity of `zmodSmul` with ring multiplication when `n • G = 0`. -/
theorem zmodSmul_mul {n : ℕ} {G : A} (hG : n • G = 0) (a k : ZMod n) :
    zmodSmul (a * k) G = zmodSmul a (zmodSmul k G) := by
  simp only [zmodSmul, ZMod.val_mul]
  rw [nsmul_mod_eq hG, mul_nsmul']

/-- Negation law for `zmodSmul` when `n • G = 0`. -/
theorem zmodSmul_neg {n : ℕ} [NeZero n] {G : A} (hG : n • G = 0) (k : ZMod n) :
    zmodSmul (-k) G = -zmodSmul k G := by
  apply eq_neg_of_add_eq_zero_left
  rw [← zmodSmul_add hG, neg_add_cancel, zmodSmul_zero]

/-- Affine relation on scalars lifts directly to the curve subgroup:
`zmodSmul (a * k + b) G = zmodSmul a (zmodSmul k G) + zmodSmul b G`. -/
theorem zmodSmul_affine {n : ℕ} [NeZero n] {G : A} (hG : n • G = 0) (a k b : ZMod n) :
    zmodSmul (a * k + b) G = zmodSmul a (zmodSmul k G) + zmodSmul b G := by
  rw [zmodSmul_add hG, zmodSmul_mul hG]

/-- Scalar multiplication by `ZMod n` is injective whenever `addOrderOf G = n`. -/
theorem zmodSmul_injective {n : ℕ} [NeZero n] {G : A} (hord : addOrderOf G = n) :
    Function.Injective (fun k : ZMod n ↦ zmodSmul k G) := by
  intro k₁ k₂ hk
  have hmod : k₁.val ≡ k₂.val [MOD addOrderOf G] :=
    nsmul_eq_nsmul_iff_modEq.mp hk
  rw [hord] at hmod
  have hval : k₁.val = k₂.val := by
    rwa [Nat.ModEq, Nat.mod_eq_of_lt k₁.val_lt, Nat.mod_eq_of_lt k₂.val_lt] at hmod
  exact ZMod.val_injective n hval

/-- `zmodSmul k G = 0 ↔ k = 0` when `addOrderOf G = n`. -/
theorem zmodSmul_eq_zero_iff {n : ℕ} [NeZero n] {G : A} (hord : addOrderOf G = n)
    (k : ZMod n) : zmodSmul k G = 0 ↔ k = 0 := by
  constructor
  · intro hk
    apply zmodSmul_injective hord
    dsimp only
    rw [hk, zmodSmul_zero]
  · rintro rfl
    exact zmodSmul_zero G

/-- Negating the nonce preserves the $x$-coordinate of `zmodSmul k G` on any elliptic curve. -/
theorem xCoord_zmodSmul_neg {F : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve F}
    {n : ℕ} [NeZero n] {G : W.toAffine.Point} (hG : n • G = 0) (k : ZMod n) :
    (zmodSmul (-k) G).xCoord = (zmodSmul k G).xCoord := by
  rw [zmodSmul_neg hG, WeierstrassCurve.Affine.Point.xCoord_neg]

end ScalarMul

/-! ### Public-key $x$-axis symmetry & point compression (`main.tex:161`, `gen_keys.py:310-313`) -/

section Compression

/-- Compressed public key representation (`main.tex:161`, `gen_keys.py:310-313`):
stores the $x$-coordinate together with the parity (`true` iff `y.val` is even, corresponding to
prefix `0x02`, and `false` iff `y.val` is odd, corresponding to prefix `0x03`). -/
@[expose]
def compressedPubKey {p : ℕ} {a b : ZMod p}
    (P : (WeierstrassCurve.shortCurve a b).toAffine.Point) : ZMod p × Bool :=
  (P.xCoord, P.yCoord.val % 2 == 0)

/-- Over an odd prime field `ZMod p`, two nonzero points on a short Weierstrass curve with the same
compressed public key `(x, y % 2 == 0)` are equal (`main.tex:161`). -/
theorem eq_of_compressedPubKey_eq {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {a b : ZMod p}
    {P Q : (WeierstrassCurve.shortCurve a b).toAffine.Point}
    (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hcomp : compressedPubKey P = compressedPubKey Q) : P = Q := by
  have hx : P.xCoord = Q.xCoord := congrArg Prod.fst hcomp
  have hpar : (P.yCoord.val % 2 == 0) = (Q.yCoord.val % 2 == 0) := congrArg Prod.snd hcomp
  rcases WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xCoord_eq hP hQ hx with h | h
  · exact h
  · have hyQ : P.yCoord = -Q.yCoord := by
      rw [h, WeierstrassCurve.Affine.Point.yCoord_neg hQ, shortCurve_negY]
    by_cases hzero : Q.yCoord = 0
    · have hyP : P.yCoord = Q.yCoord := by rw [hyQ, hzero, neg_zero]
      exact WeierstrassCurve.Affine.Point.eq_of_coords hP hQ hx hyP
    · exfalso
      have : NeZero Q.yCoord := ⟨hzero⟩
      have hneg_val : (-Q.yCoord).val = p - Q.yCoord.val := ZMod.val_neg_of_ne_zero Q.yCoord
      have hlt : Q.yCoord.val < p := Q.yCoord.val_lt
      have hp_odd : p % 2 = 1 := (Fact.out : p.Prime).odd_of_ne_two hp |> Nat.odd_iff.mp
      rw [hyQ, hneg_val] at hpar
      have hpar_iff : (p - Q.yCoord.val) % 2 = 0 ↔ Q.yCoord.val % 2 = 0 := by
        simpa [beq_iff_eq] using hpar
      omega

end Compression

end Papers.arxiv_2504_13737
