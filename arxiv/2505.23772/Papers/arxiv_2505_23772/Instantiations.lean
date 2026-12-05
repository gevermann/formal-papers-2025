module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William J Buchanan, Jamie Gilchrist,
   "Anamorphic Cryptography using Baby-Step Giant-Step Recovery", arXiv:2505.23772,
   https://arxiv.org/abs/2505.23772. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Papers.arxiv_2505_23772.Security
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete Elliptic Curve (`y² = x³ + 7` / `secp256k1`) and Schnorr Group Instantiations

This module instantiates the general anamorphic ECC encryption and BSGS recovery theory of
*Anamorphic Cryptography using Baby-Step Giant-Step Recovery* (`arXiv:2505.23772`,
`main.tex`) on genuine canonical elliptic curve and multiplicative
group carriers from `Mathlib` and `CslibFrontier`:

1. **Canonical injective integer encoding of affine elliptic curve points** (`affinePointToInt`):
   implements the `Int(rY)` / `Int(yC)` point-to-integer map of Algorithms 1 and 2
   (`main.tex:149`, `main.tex:158`, `main.tex:223`, `main.tex:237`) on any
   `WeierstrassCurve.Affine (ZMod p)`.
2. **The Koblitz elliptic curve family `y² = x³ + 7`** (`koblitzCurve`), instantiated to:
   * the exact `secp256k1` curve (`main.tex:54`, `main.tex:135`) over `ZMod secp256k1Prime` with
     its standard SEC 2 generator point `secp256k1Generator`, proved nonsingular;
   * the unconditional prime-field Koblitz curve `koblitzCurve43` over `ZMod 43` with generator
     `koblitzGen43 = (2, 12)` of exact prime order `31`, providing a complete end-to-end
     non-vacuity witness (`ellipticCurve_nonvacuity_witness`) for Algorithms 1–3, public-point
     compromise, shared-secret agreement, and the BSGS vs. brute-force query separation.
3. **Multiplicative DLP / `Cslib.Crypto.schnorrGroups` instantiation** (`schnorrDesc47`):
   a concrete prime-order subgroup `(p = 47, q = 23, g = 2)` of `(ZMod 47)ˣ`, witnessing
   non-vacuity of all `PrimeOrderGroupFamily`, `Vanilla-DLP`, and `BSGS-DLP` theorems.

## Main definitions

* `Papers.arxiv_2505_23772.affinePointToInt`: injective integer encoding of affine points on a
  Weierstrass curve over `ZMod p`.
* `Papers.arxiv_2505_23772.koblitzCurve`: the short Weierstrass curve `y² = x³ + 7`.
* `Papers.arxiv_2505_23772.secp256k1Prime`, `Papers.arxiv_2505_23772.secp256k1Curve`,
  `Papers.arxiv_2505_23772.secp256k1Generator`: the `secp256k1` curve and SEC 2 base point.
* `Papers.arxiv_2505_23772.koblitzCurve43`, `Papers.arxiv_2505_23772.koblitzGen43`: the
  prime-field Koblitz curve `y² = x³ + 7` over `ZMod 43` and generator `(2, 12)` of order `31`.
* `Papers.arxiv_2505_23772.schnorrDesc47`: valid `Cslib.Crypto.schnorrGroups` parameter triple
  `(47, 23, 2)`.

## Main results

* `Papers.arxiv_2505_23772.affinePointToInt_injective`: injectivity of `affinePointToInt`.
* `Papers.arxiv_2505_23772.secp256k1_generator_nonsingular`: nonsingularity of the SEC 2
  `secp256k1` generator point.
* `Papers.arxiv_2505_23772.addOrderOf_koblitzGen43`: `addOrderOf koblitzGen43 = 31`.
* `Papers.arxiv_2505_23772.ellipticCurve_nonvacuity_witness`: unconditional joint-hypothesis
  witness on `koblitzCurve43.Point` verifying Algorithms 1–3, public-point attack, and BSGS query
  speedup simultaneously.
* `Papers.arxiv_2505_23772.schnorr_nonvacuity_witness`: unconditional joint-hypothesis witness
  on `Cslib.Crypto.schnorrGroups` verifying prime-order ElGamal, multiplicative BSGS-DLP, and
  anamorphic indistinguishability simultaneously.
-/

public section

namespace Papers.arxiv_2505_23772

open WeierstrassCurve

/-! ### Canonical Integer Encoding of Affine Elliptic Curve Points -/

/-- Canonical integer encoding of an affine point on a Weierstrass curve `W` over `ZMod p`
(`main.tex:149`, `main.tex:158`, `main.tex:223`, `main.tex:237`): maps the point at infinity `0` to
`0` and each affine point `(x, y)` to `x.val + p * y.val + 1`. -/
def affinePointToInt (p : ℕ) (W : WeierstrassCurve.Affine (ZMod p)) :
    W.Point → ℤ
  | .zero => 0
  | .some x y _ => (x.val : ℤ) + (p : ℤ) * (y.val : ℤ) + 1

/-- `affinePointToInt` maps the point at infinity to `0`. -/
@[simp] theorem affinePointToInt_zero (p : ℕ) (W : WeierstrassCurve.Affine (ZMod p)) :
    affinePointToInt p W 0 = 0 := by rfl

/-- `affinePointToInt` on an affine point `.some x y h`. -/
@[simp] theorem affinePointToInt_some (p : ℕ) (W : WeierstrassCurve.Affine (ZMod p))
    (x y : ZMod p) (h : W.Nonsingular x y) :
    affinePointToInt p W (.some x y h) = (x.val : ℤ) + (p : ℤ) * (y.val : ℤ) + 1 := by rfl

/-- **Injectivity of `affinePointToInt`**: distinct points on `W` over `ZMod p` receive distinct
integer encodings. -/
theorem affinePointToInt_injective (p : ℕ) [NeZero p]
    (W : WeierstrassCurve.Affine (ZMod p)) :
    Function.Injective (affinePointToInt p W) := by
  intro P Q hPQ
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some x y h =>
      simp only [affinePointToInt] at hPQ
      have hx : (0 : ℤ) ≤ x.val := Nat.cast_nonneg _
      have hy : (0 : ℤ) ≤ y.val := Nat.cast_nonneg _
      have hp : (0 : ℤ) ≤ p := Nat.cast_nonneg _
      have hmul : (0 : ℤ) ≤ (p : ℤ) * (y.val : ℤ) := mul_nonneg hp hy
      omega
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      simp only [affinePointToInt] at hPQ
      have hx : (0 : ℤ) ≤ x₁.val := Nat.cast_nonneg _
      have hy : (0 : ℤ) ≤ y₁.val := Nat.cast_nonneg _
      have hp : (0 : ℤ) ≤ p := Nat.cast_nonneg _
      have hmul : (0 : ℤ) ≤ (p : ℤ) * (y₁.val : ℤ) := mul_nonneg hp hy
      omega
    | some x₂ y₂ h₂ =>
      simp only [affinePointToInt] at hPQ
      have hx₁ : x₁.val < p := ZMod.val_lt x₁
      have hx₂ : x₂.val < p := ZMod.val_lt x₂
      have hnat : x₁.val + p * y₁.val = x₂.val + p * y₂.val := by omega
      have hmod := congrArg (· % p) hnat
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx₁, Nat.mod_eq_of_lt hx₂] at hmod
      have hp : 0 < p := NeZero.pos p
      have hy : y₁.val = y₂.val := by
        have hmul : p * y₁.val = p * y₂.val := by omega
        exact Nat.eq_of_mul_eq_mul_left hp hmul
      have hx_eq : x₁ = x₂ := ZMod.val_injective p hmod
      have hy_eq : y₁ = y₂ := ZMod.val_injective p hy
      subst hx_eq
      subst hy_eq
      rfl

/-- Computable equality decision procedure on affine points of a Weierstrass curve over `ZMod p`,
induced by the injective integer encoding `affinePointToInt`. -/
def decidableEqAffinePoint (p : ℕ) [NeZero p] (W : WeierstrassCurve.Affine (ZMod p)) :
    DecidableEq W.Point := fun P Q ↦
  decidable_of_iff (affinePointToInt p W P = affinePointToInt p W Q)
    (affinePointToInt_injective p W).eq_iff

/-! ### The Koblitz Elliptic Curve Family `y² = x³ + 7` and `secp256k1` (`main.tex:54, 135`) -/

/-- The short Weierstrass Koblitz curve `y² = x³ + 7` over any commutative ring `R`, the curve
equation shared by `secp256k1` (`main.tex:54`, `main.tex:135`). -/
def koblitzCurve (R : Type*) [CommRing R] : WeierstrassCurve.Affine R :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := 7 }

/-- The SEC 2 `secp256k1` field modulus `p = 2^256 - 2^32 - 977` (`main.tex:54`, `main.tex:135`). -/
@[expose] def secp256k1Prime : ℕ :=
  2 ^ 256 - 2 ^ 32 - 977

/-- The standard SEC 2 `secp256k1` base-point `x`-coordinate as a natural number. -/
def secp256k1GxNat : ℕ :=
  0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798

/-- The standard SEC 2 `secp256k1` base-point `y`-coordinate as a natural number. -/
def secp256k1GyNat : ℕ :=
  0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8

/-- The `secp256k1` affine Weierstrass curve `y² = x³ + 7` over `ZMod secp256k1Prime`
(`main.tex:54`, `main.tex:135`). -/
def secp256k1Curve : WeierstrassCurve.Affine (ZMod secp256k1Prime) :=
  koblitzCurve (ZMod secp256k1Prime)

/-- **Nonsingularity of the SEC 2 `secp256k1` base point** (`main.tex:54`, `main.tex:135`):
`(secp256k1GxNat, secp256k1GyNat)` lies on `y² = x³ + 7` over `ZMod secp256k1Prime` and has
nonzero `Y`-partial derivative. -/
theorem secp256k1_generator_nonsingular :
    secp256k1Curve.Nonsingular (secp256k1GxNat : ZMod secp256k1Prime)
      (secp256k1GyNat : ZMod secp256k1Prime) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
  simp only [secp256k1Curve, koblitzCurve, zero_mul, add_zero, sub_zero]
  refine ⟨?_, Or.inr ?_⟩
  · have hcast : ((secp256k1GyNat ^ 2 : ℕ) : ZMod secp256k1Prime) =
        ((secp256k1GxNat ^ 3 + 7 : ℕ) : ZMod secp256k1Prime) := by
      rw [ZMod.natCast_eq_natCast_iff']
      norm_num [secp256k1GxNat, secp256k1GyNat, secp256k1Prime]
    simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hcast
  · intro hy
    have h2y : ((2 * secp256k1GyNat : ℕ) : ZMod secp256k1Prime) = 0 := by
      push_cast
      rw [two_mul]
      exact eq_neg_iff_add_eq_zero.mp hy
    have hdvd : secp256k1Prime ∣ 2 * secp256k1GyNat :=
      (ZMod.natCast_eq_zero_iff _ _).mp h2y
    have hmod : (2 * secp256k1GyNat) % secp256k1Prime = 0 := Nat.mod_eq_zero_of_dvd hdvd
    norm_num [secp256k1GyNat, secp256k1Prime] at hmod

/-- The SEC 2 `secp256k1` generator point as a verified `WeierstrassCurve.Affine.Point`
(`main.tex:54`, `main.tex:135`). -/
def secp256k1Generator : secp256k1Curve.Point :=
  .some (secp256k1GxNat : ZMod secp256k1Prime) (secp256k1GyNat : ZMod secp256k1Prime)
    secp256k1_generator_nonsingular

/-! ### Unconditional Prime-Order Koblitz Curve Witness (`y² = x³ + 7` over `𝔽₄₃`, Order `31`) -/

/-- `43` is prime, giving the prime field `ZMod 43` for the concrete Koblitz curve witness. -/
theorem prime_43 : Nat.Prime 43 := by norm_num

/-- Local `Fact` instance witnessing `Nat.Prime 43` for `ZMod 43` field arithmetic. -/
local instance instFactPrime43 : Fact (Nat.Prime 43) := ⟨prime_43⟩

/-- The Koblitz elliptic curve `y² = x³ + 7` over the prime field `ZMod 43`. -/
def koblitzCurve43 : WeierstrassCurve.Affine (ZMod 43) :=
  koblitzCurve (ZMod 43)

/-- Local computable `DecidableEq` instance on `koblitzCurve43.Point` via `affinePointToInt`. -/
local instance instDecidableEqKoblitz43Point : DecidableEq koblitzCurve43.Point :=
  decidableEqAffinePoint 43 koblitzCurve43

private theorem koblitz43_nonsingular {x y : ZMod 43} (heq : y ^ 2 = x ^ 3 + 7)
    (hy : y ≠ -y) : koblitzCurve43.Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
  simp only [koblitzCurve43, koblitzCurve, zero_mul, add_zero, sub_zero]
  exact ⟨heq, Or.inr hy⟩

/-- Generator point `G = (2, 12)` on `y² = x³ + 7` over `ZMod 43` (exact prime order `31`). -/
def koblitzGen43 : koblitzCurve43.Point :=
  .some 2 12 (koblitz43_nonsingular (by decide) (by decide))

private theorem koblitz43_double {x y x₃ y₃ : ZMod 43} (ℓ : ZMod 43)
    {h : koblitzCurve43.Nonsingular x y} {h₃ : koblitzCurve43.Nonsingular x₃ y₃}
    (hy : y ≠ -y) (h2y : y - (-y) ≠ 0) (hℓ : ℓ * (y - (-y)) = 3 * x ^ 2)
    (hx₃ : ℓ ^ 2 - x - x = x₃) (hy₃ : -(ℓ * (x₃ - x) + y) = y₃) :
    WeierstrassCurve.Affine.Point.some x y h + WeierstrassCurve.Affine.Point.some x y h =
      WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ := by
  have hy' : y ≠ koblitzCurve43.negY x y := by
    simpa [koblitzCurve43, koblitzCurve, WeierstrassCurve.Affine.negY] using hy
  have hsl : koblitzCurve43.slope x x y y = ℓ := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy']
    simp only [koblitzCurve43, koblitzCurve, WeierstrassCurve.Affine.negY, mul_zero, zero_mul,
      add_zero, sub_zero]
    exact (div_eq_iff h2y).mpr hℓ.symm
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy']
  have hX : koblitzCurve43.addX x x (koblitzCurve43.slope x x y y) = x₃ := by
    rw [hsl]
    simpa [koblitzCurve43, koblitzCurve, WeierstrassCurve.Affine.addX] using hx₃
  have hY : koblitzCurve43.addY x x y (koblitzCurve43.slope x x y y) = y₃ := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, hX, hsl]
    simpa [koblitzCurve43, koblitzCurve, WeierstrassCurve.Affine.negY] using hy₃
  simp only [hX, hY]

private theorem koblitz43_add {x₁ y₁ x₂ y₂ x₃ y₃ : ZMod 43} (ℓ : ZMod 43)
    {h₁ : koblitzCurve43.Nonsingular x₁ y₁}
    {h₂ : koblitzCurve43.Nonsingular x₂ y₂}
    {h₃ : koblitzCurve43.Nonsingular x₃ y₃}
    (hx : x₁ ≠ x₂) (hdx : x₁ - x₂ ≠ 0) (hℓ : ℓ * (x₁ - x₂) = y₁ - y₂)
    (hx₃ : ℓ ^ 2 - x₁ - x₂ = x₃) (hy₃ : -(ℓ * (x₃ - x₁) + y₁) = y₃) :
    WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ + WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
      WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ := by
  have hsl : koblitzCurve43.slope x₁ x₂ y₁ y₂ = ℓ := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
    exact (div_eq_iff hdx).mpr hℓ.symm
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
  have hX : koblitzCurve43.addX x₁ x₂ (koblitzCurve43.slope x₁ x₂ y₁ y₂) = x₃ := by
    rw [hsl]
    simpa [koblitzCurve43, koblitzCurve, WeierstrassCurve.Affine.addX] using hx₃
  have hY : koblitzCurve43.addY x₁ x₂ y₁ (koblitzCurve43.slope x₁ x₂ y₁ y₂) = y₃ := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, hX, hsl]
    simpa [koblitzCurve43, koblitzCurve, WeierstrassCurve.Affine.negY] using hy₃
  simp only [hX, hY]

private theorem koblitz43_nsmul_31 : (31 : ℕ) • koblitzGen43 = 0 := by
  have hp2 : koblitzCurve43.Nonsingular 7 7 := koblitz43_nonsingular (by decide) (by decide)
  have hp3 : koblitzCurve43.Nonsingular 35 21 := koblitz43_nonsingular (by decide) (by decide)
  have hp4 : koblitzCurve43.Nonsingular 21 18 := koblitz43_nonsingular (by decide) (by decide)
  have hp7 : koblitzCurve43.Nonsingular 25 18 := koblitz43_nonsingular (by decide) (by decide)
  have hp8 : koblitzCurve43.Nonsingular 32 40 := koblitz43_nonsingular (by decide) (by decide)
  have hp15 : koblitzCurve43.Nonsingular 38 21 := koblitz43_nonsingular (by decide) (by decide)
  have hp16 : koblitzCurve43.Nonsingular 38 22 := koblitz43_nonsingular (by decide) (by decide)
  have h2 : (2 : ℕ) • koblitzGen43 = .some 7 7 hp2 := by
    rw [two_nsmul, koblitzGen43]
    exact koblitz43_double 22 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 : (3 : ℕ) • koblitzGen43 = .some 35 21 hp3 := by
    have hsplit : (3 : ℕ) • koblitzGen43 = (2 : ℕ) • koblitzGen43 + koblitzGen43 := by
      rw [← succ_nsmul]
    rw [hsplit, h2, koblitzGen43]
    exact koblitz43_add 42 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 : (4 : ℕ) • koblitzGen43 = .some 21 18 hp4 := by
    have hsplit : (4 : ℕ) • koblitzGen43 = (2 : ℕ) • koblitzGen43 + (2 : ℕ) • koblitzGen43 := by
      rw [← add_nsmul]
    rw [hsplit, h2]
    exact koblitz43_double 32 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7 : (7 : ℕ) • koblitzGen43 = .some 25 18 hp7 := by
    have hsplit : (7 : ℕ) • koblitzGen43 = (4 : ℕ) • koblitzGen43 + (3 : ℕ) • koblitzGen43 := by
      rw [← add_nsmul]
    rw [hsplit, h4, h3]
    exact koblitz43_add 34 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8 : (8 : ℕ) • koblitzGen43 = .some 32 40 hp8 := by
    have hsplit : (8 : ℕ) • koblitzGen43 = (4 : ℕ) • koblitzGen43 + (4 : ℕ) • koblitzGen43 := by
      rw [← add_nsmul]
    rw [hsplit, h4]
    exact koblitz43_double 26 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h15 : (15 : ℕ) • koblitzGen43 = .some 38 21 hp15 := by
    have hsplit : (15 : ℕ) • koblitzGen43 =
        (8 : ℕ) • koblitzGen43 + (7 : ℕ) • koblitzGen43 := by
      rw [← add_nsmul]
    rw [hsplit, h8, h7]
    exact koblitz43_add 40 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h16 : (16 : ℕ) • koblitzGen43 = .some 38 22 hp16 := by
    have hsplit : (16 : ℕ) • koblitzGen43 =
        (8 : ℕ) • koblitzGen43 + (8 : ℕ) • koblitzGen43 := by
      rw [← add_nsmul]
    rw [hsplit, h8]
    exact koblitz43_double 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h31 : (31 : ℕ) • koblitzGen43 =
      (16 : ℕ) • koblitzGen43 + (15 : ℕ) • koblitzGen43 := by
    rw [← add_nsmul]
  rw [h31, h16, h15]
  exact WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by decide)

/-- The generator `koblitzGen43` is nonzero. -/
theorem koblitzGen43_ne_zero : koblitzGen43 ≠ 0 := by
  intro h
  cases h

/-- **Exact prime order of `koblitzGen43`**: `koblitzGen43` has additive order `31` on
`y² = x³ + 7` over `ZMod 43`. -/
theorem addOrderOf_koblitzGen43 : addOrderOf koblitzGen43 = 31 := by
  have : Fact (Nat.Prime 31) := ⟨by norm_num⟩
  exact addOrderOf_eq_prime koblitz43_nsmul_31 koblitzGen43_ne_zero

/-- **Unconditional non-degenerate elliptic-curve witness**: on the prime-order Koblitz curve
`y² = x³ + 7` over `ZMod 43` (`addOrderOf G = 31`, injective point-to-integer encoding
`affinePointToInt 43 koblitzCurve43`), encrypting cover message `m₀ = 6` and covert message
`cm = 20` under Dictator key `sk₀ = 7` and Alice key `t = 11` simultaneously satisfies:
1. Algorithm 2 (`dictatorDecrypt`) recovers `m₀ = 6`;
2. Algorithm 3 (`aliceDecryptBSGS 31` and `aliceDecryptBruteForce 31`) both recover `some 20`;
3. An adversary holding only Alice's public point `tc = 11 • G` recovers `some 20`;
4. Shared-secret agreement holds (`aliceRecoverPoint = 20 • G`);
5. Bounded BSGS uses strictly fewer oracle queries than brute-force (`bsgsQueryBound 31 < 30`). -/
theorem ellipticCurve_nonvacuity_witness :
    let G := koblitzGen43
    let enc := affinePointToInt 43 koblitzCurve43
    let ct := anamorphicEncrypt G enc ((7 : ℤ) • G) (6 : ℤ) (20 : ℤ) (11 : ℤ)
    addOrderOf G = 31 ∧
      Function.Injective enc ∧
      dictatorDecrypt enc (7 : ℤ) ct = 6 ∧
      aliceDecryptBSGS 31 G (11 : ℤ) ct.2 = some 20 ∧
      aliceDecryptBruteForce 31 G (11 : ℤ) ct.2 = some 20 ∧
      aliceDecryptFromPublicPoint 31 G ((11 : ℤ) • G) ct.2 = some 20 ∧
      aliceRecoverPoint G (11 : ℤ) ct.2 = (20 : ℤ) • G ∧
      bsgsQueryBound 31 < 30 := by
  have hord : addOrderOf koblitzGen43 = 0 ∨ 20 < addOrderOf koblitzGen43 :=
    Or.inr (by rw [addOrderOf_koblitzGen43]; omega)
  refine ⟨addOrderOf_koblitzGen43, affinePointToInt_injective 43 koblitzCurve43, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · exact dictatorDecrypt_anamorphicEncrypt koblitzGen43 (affinePointToInt 43 koblitzCurve43)
      7 6 20 11
  · exact aliceDecryptBSGS_anamorphicEncrypt koblitzGen43 (affinePointToInt 43 koblitzCurve43)
      ((7 : ℤ) • koblitzGen43) 6 11 (by norm_num) hord
  · exact aliceDecryptBruteForce_anamorphicEncrypt koblitzGen43
      (affinePointToInt 43 koblitzCurve43) ((7 : ℤ) • koblitzGen43) 6 11 (by norm_num) hord
  · exact aliceDecryptFromPublicPoint_anamorphicEncrypt koblitzGen43
      (affinePointToInt 43 koblitzCurve43) ((7 : ℤ) • koblitzGen43) 6 11 (by norm_num) hord
  · exact aliceRecoverPoint_anamorphicEncrypt koblitzGen43 (affinePointToInt 43 koblitzCurve43)
      ((7 : ℤ) • koblitzGen43) 6 20 11
  · exact bsgsQueryBound_lt_bruteForce (by omega)

/-! ### Concrete `Cslib.Crypto.schnorrGroups` / Multiplicative DLP Witness (`p = 47, q = 23`) -/

/-- Valid Schnorr group parameters `(p = 47, q = 23, g = 2)` inhabiting
`Cslib.Crypto.schnorrGroups.Desc`. -/
def schnorrDesc47 : Cslib.Crypto.schnorrGroups.Desc :=
  ⟨(47, 23, 2),
    { prime_modulus := by norm_num
      prime_order := by norm_num
      one_lt_generator := by decide
      generator_lt := by decide
      generator_pow := by decide }⟩

/-- **Unconditional non-degenerate `PrimeOrderGroupFamily` and multiplicative DLP witness**:
on `Cslib.Crypto.schnorrGroups` with `(p = 47, q = 23, g = 2)`, the prime-order group has order
`23`, generator `g = schnorrGroups.generator schnorrDesc47` satisfies `orderOf g = 23`, both
`BSGS-DLP` (`bsgsRecoverBoundMul`) and `Vanilla-DLP` (`bruteForceRecoverMul`) recover `cm = 17`,
and `boundedBSGSOracleBound 23` recovers `some 17` in at most `bsgsQueryBound 23 < 22` queries. -/
theorem schnorr_nonvacuity_witness :
    let F := Cslib.Crypto.schnorrGroups
    let d := schnorrDesc47
    let g := F.generator d
    let gMul := Cslib.Crypto.SchnorrGroup.generatorUnit d
    F.order d = 23 ∧
      orderOf gMul = 23 ∧
      bsgsRecoverBoundMul 23 gMul (gMul ^ 17) = some 17 ∧
      bruteForceRecoverMul gMul (gMul ^ 17) 23 = some 17 ∧
      (boundedBSGSOracleBound (q := F.order d) 23 g ((17 : ZMod (F.order d)) • g)).evalPure
        (Cslib.Crypto.GenericGroup.groupAnswer (F.order d) g) = some 17 ∧
      bsgsQueryBound 23 < 22 := by
  have hord23 : Cslib.Crypto.schnorrGroups.order schnorrDesc47 = 23 := rfl
  have hpow : Cslib.Crypto.SchnorrGroup.generatorUnit schnorrDesc47 ^ 23 = 1 :=
    Cslib.Crypto.SchnorrGroup.generatorUnit_pow_order schnorrDesc47
  have hne : Cslib.Crypto.SchnorrGroup.generatorUnit schnorrDesc47 ≠ 1 :=
    Cslib.Crypto.SchnorrGroup.generatorUnit_ne_one schnorrDesc47
  have hprime23 : Nat.Prime 23 := by norm_num
  have : Fact (Nat.Prime 23) := ⟨hprime23⟩
  have hordMul : orderOf (Cslib.Crypto.SchnorrGroup.generatorUnit schnorrDesc47) = 23 :=
    orderOf_eq_prime hpow hne
  have hordDisj : orderOf (Cslib.Crypto.SchnorrGroup.generatorUnit schnorrDesc47) = 0 ∨
      17 < orderOf (Cslib.Crypto.SchnorrGroup.generatorUnit schnorrDesc47) :=
    Or.inr (by rw [hordMul]; omega)
  refine ⟨hord23, hordMul, ?_, ?_, ?_, ?_⟩
  · exact bsgsRecoverBoundMul_complete (by omega) hordDisj
  · exact bruteForceRecoverMul_complete (by omega) hordDisj
  · exact evalPure_groupAnswer_boundedBSGSOracleBound
      (Cslib.Crypto.schnorrGroups.smul_generator_injective schnorrDesc47)
      (by norm_num) (by rw [hord23]; norm_num)
  · exact bsgsQueryBound_lt_bruteForce (by omega)

end Papers.arxiv_2505_23772
