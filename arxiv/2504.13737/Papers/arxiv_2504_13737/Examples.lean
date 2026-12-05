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
public import Papers.arxiv_2504_13737.AffineAttack
public import Papers.arxiv_2504_13737.Background
public import Papers.arxiv_2504_13737.ECDSA
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass

/-!
# Concrete Elliptic-Curve Witnesses and Denominator-Sharpness Counterexamples

This module constructs an unconditional intended-domain ECDSA curve witness on the short
Weierstrass curve $E : y^2 = x^3 + 7$ over $\mathbb{F}_{43}$ (the same curve equation as
`secp256k1`) with prime subgroup order $n = 31 \ne 43$ and generator $G = (2, 12)$, and uses it
to prove:

1. Joint non-vacuity of the main affine-nonce key-recovery theorem (Equation (7), `main.tex:240`)
   for both general affine relations (`a = 3, b = 5`) and unit-counter nonces (`a = 1, b = 1`,
   `main.tex:203`) over identical messages (`h₁ = h₂`), plus brute-force recovery (`main.tex:270`).
2. Concrete sharpness counterexamples showing that the non-vanishing denominator condition
   `r₂ * s₁ - a * r₁ * s₂ ≠ 0` is strictly necessary for Equation (7) (`main.tex:240`):
   - `counterexample_neg_nonce_den_zero`: valid distinct nonces `k₂ = -k₁` (`a = -1, b = 0`) over
     the same message always yield `affineRecoveryDen = 0` and `recoverPrivKey = 0 ≠ priv`.
   - `counterexample_counter_nonce_den_zero`: even for unit-counter nonces `k₂ = k₁ + 1`
     (`a = 1, b = 1`, `main.tex:203`) with distinct `r₁ = 7 ≠ 4 = r₂` and valid nonzero
     signatures `(7, 27)` and `(4, 11)` over the same message hash `h = 5`, the denominator
     `r₂ * s₁ - r₁ * s₂` vanishes modulo `31` and Equation (7) fails to recover `priv = 7`.

## Main definitions

- `Papers.arxiv_2504_13737.ecdsaParams43`: unconditional `ECDSAParams 43 31` on
  $y^2 = x^3 + 7 / \mathbb{F}_{43}$ with generator $G = (2, 12)$ of prime order $31$.

## Main results

- `Papers.arxiv_2504_13737.witness_affine_same_message`: non-vacuity witness for
  `ecdsa_affine_nonce_key_recovery` with `a = 3, b = 5` and identical message hashes.
- `Papers.arxiv_2504_13737.witness_counter_same_message`: non-vacuity witness for counter
  nonces `a = 1, b = 1` and identical message hashes.
- `Papers.arxiv_2504_13737.witness_bruteForce_same_message`: non-vacuity witness for
  `ECDSAParams.bruteForceAffine_eq_singleton`.
- `Papers.arxiv_2504_13737.counterexample_neg_nonce_den_zero`: compiling counterexample for
  `a = -1, b = 0`, `k₁ ≠ k₂`, same message.
- `Papers.arxiv_2504_13737.counterexample_counter_nonce_den_zero`: compiling counterexample for
  unit-counter nonces `a = 1, b = 1`, `k₂ = k₁ + 1`, `r₁ ≠ r₂`, same message.
-/

public section

namespace Papers.arxiv_2504_13737

/-- Primality witness `Fact (Nat.Prime 43)` for the base field `ZMod 43`. -/
theorem fact_prime_43 : Fact (Nat.Prime 43) := ⟨by decide⟩

/-- Primality witness `Fact (Nat.Prime 31)` for the generator subgroup order `31`. -/
theorem fact_prime_31 : Fact (Nat.Prime 31) := ⟨by decide⟩

local instance instPrime43 : Fact (Nat.Prime 43) := fact_prime_43
local instance instPrime31 : Fact (Nat.Prime 31) := fact_prime_31

/-- The short Weierstrass curve $y^2 = x^3 + 7$ over $\mathbb{F}_{43}$. -/
abbrev curve43 : WeierstrassCurve (ZMod 43) :=
  WeierstrassCurve.shortCurve (0 : ZMod 43) 7

/-- `curve43` is elliptic (its discriminant is nonzero in `ZMod 43`). -/
theorem curve43_isElliptic : curve43.IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [shortCurve_discr]
  decide

private lemma nonsingular43 {x y : ZMod 43} (heq : y ^ 2 = x ^ 3 + 0 * x + 7) :
    curve43.toAffine.Nonsingular x y := by
  have : curve43.IsElliptic := curve43_isElliptic
  exact (WeierstrassCurve.Affine.equation_iff_nonsingular).mp
    ((shortCurve_equation_iff 0 7 x y).mpr heq)

private lemma point43_add_of_x_ne {x₁ y₁ x₂ y₂ x₃ y₃ m : ZMod 43}
    (h₁ : curve43.toAffine.Nonsingular x₁ y₁)
    (h₂ : curve43.toAffine.Nonsingular x₂ y₂)
    (h₃ : curve43.toAffine.Nonsingular x₃ y₃)
    (hx : x₁ ≠ x₂) (hm : m * (x₂ - x₁) = y₂ - y₁)
    (hx₃ : x₃ = m ^ 2 - x₁ - x₂) (hy₃ : y₃ = m * (x₁ - x₃) - y₁) :
    (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
      WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ : curve43.toAffine.Point) =
      WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ := by
  have hm_eq : (y₂ - y₁) / (x₂ - x₁) = m :=
    (div_eq_iff (sub_ne_zero.mpr hx.symm)).mpr hm.symm
  obtain ⟨hne, hxc, hyc⟩ := shortCurve_point_add_of_x_ne (0 : ZMod 43) 7 h₁ h₂ hx
  apply WeierstrassCurve.Affine.Point.eq_of_coords hne
    (WeierstrassCurve.Affine.Point.some_ne_zero h₃)
  · rw [hxc, WeierstrassCurve.Affine.Point.xCoord_some, hm_eq, ← hx₃]
  · rw [hyc, WeierstrassCurve.Affine.Point.yCoord_some, hm_eq, ← hx₃, ← hy₃]

private lemma point43_double {x₁ y₁ x₃ y₃ m : ZMod 43}
    (h₁ : curve43.toAffine.Nonsingular x₁ y₁)
    (h₃ : curve43.toAffine.Nonsingular x₃ y₃)
    (hy : 2 * y₁ ≠ 0) (hm : m * (2 * y₁) = 3 * x₁ ^ 2 + 0)
    (hx₃ : x₃ = m ^ 2 - x₁ - x₁) (hy₃ : y₃ = m * (x₁ - x₃) - y₁) :
    (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
      WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ : curve43.toAffine.Point) =
      WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ := by
  have hm_eq : (3 * x₁ ^ 2 + 0) / (2 * y₁) = m := (div_eq_iff hy).mpr hm.symm
  obtain ⟨hne, hxc, hyc⟩ := shortCurve_point_add_self_of_two_mul_y_ne_zero (0 : ZMod 43) 7 h₁ hy
  apply WeierstrassCurve.Affine.Point.eq_of_coords hne
    (WeierstrassCurve.Affine.Point.some_ne_zero h₃)
  · rw [hxc, WeierstrassCurve.Affine.Point.xCoord_some, hm_eq, ← hx₃]
  · rw [hyc, WeierstrassCurve.Affine.Point.yCoord_some, hm_eq, ← hx₃, ← hy₃]

private def pt43 (x y : ZMod 43) (h : y ^ 2 = x ^ 3 + 0 * x + 7) : curve43.toAffine.Point :=
  WeierstrassCurve.Affine.Point.some x y (nonsingular43 h)

/-- Generator point `G = (2, 12)` on $y^2 = x^3 + 7$ over $\mathbb{F}_{43}$. -/
def G43 : curve43.toAffine.Point :=
  pt43 2 12 (by decide)

private lemma two_smul_G43 : (2 : ℕ) • G43 = pt43 7 7 (by decide) := by
  rw [two_nsmul, G43, pt43, pt43]
  exact point43_double (m := 22) _ _ (by decide) (by decide) (by decide) (by decide)

private lemma three_smul_G43 : (3 : ℕ) • G43 = pt43 35 21 (by decide) := by
  rw [show (3 : ℕ) • G43 = (2 : ℕ) • G43 + G43 by rw [succ_nsmul], two_smul_G43, G43,
    pt43, pt43, pt43]
  exact point43_add_of_x_ne (m := 42) _ _ _ (by decide) (by decide) (by decide) (by decide)

private lemma four_smul_G43 : (4 : ℕ) • G43 = pt43 21 18 (by decide) := by
  rw [show (4 : ℕ) • G43 = (2 : ℕ) • G43 + (2 : ℕ) • G43 by
    rw [← add_nsmul], two_smul_G43, pt43, pt43]
  exact point43_double (m := 32) _ _ (by decide) (by decide) (by decide) (by decide)

private lemma eight_smul_G43 : (8 : ℕ) • G43 = pt43 32 40 (by decide) := by
  rw [show (8 : ℕ) • G43 = (4 : ℕ) • G43 + (4 : ℕ) • G43 by
    rw [← add_nsmul], four_smul_G43, pt43, pt43]
  exact point43_double (m := 26) _ _ (by decide) (by decide) (by decide) (by decide)

private lemma eleven_smul_G43 : (11 : ℕ) • G43 = pt43 40 25 (by decide) := by
  rw [show (11 : ℕ) • G43 = (8 : ℕ) • G43 + (3 : ℕ) • G43 by
    rw [← add_nsmul], eight_smul_G43, three_smul_G43, pt43, pt43, pt43]
  exact point43_add_of_x_ne (m := 8) _ _ _ (by decide) (by decide) (by decide) (by decide)

private lemma fifteen_smul_G43 : (15 : ℕ) • G43 = pt43 38 21 (by decide) := by
  rw [show (15 : ℕ) • G43 = (11 : ℕ) • G43 + (4 : ℕ) • G43 by
    rw [← add_nsmul], eleven_smul_G43, four_smul_G43, pt43, pt43, pt43]
  exact point43_add_of_x_ne (m := 23) _ _ _ (by decide) (by decide) (by decide) (by decide)

private lemma sixteen_smul_G43 : (16 : ℕ) • G43 = pt43 38 22 (by decide) := by
  rw [show (16 : ℕ) • G43 = (8 : ℕ) • G43 + (8 : ℕ) • G43 by
    rw [← add_nsmul], eight_smul_G43, pt43, pt43]
  exact point43_double (m := 4) _ _ (by decide) (by decide) (by decide) (by decide)

/-- `G43` has exact prime order `31` in `curve43.toAffine.Point`. -/
theorem addOrderOf_G43 : addOrderOf G43 = 31 := by
  have h31 : (31 : ℕ) • G43 = 0 := by
    rw [show (31 : ℕ) • G43 = (16 : ℕ) • G43 + (15 : ℕ) • G43 by rw [← add_nsmul],
      sixteen_smul_G43, fifteen_smul_G43]
    have hneg : pt43 38 22 (by decide) = -pt43 38 21 (by decide) := by
      simp only [pt43]
      apply WeierstrassCurve.Affine.Point.eq_of_coords
        (WeierstrassCurve.Affine.Point.some_ne_zero _)
        (neg_ne_zero.mpr (WeierstrassCurve.Affine.Point.some_ne_zero _))
      · rw [WeierstrassCurve.Affine.Point.xCoord_neg, WeierstrassCurve.Affine.Point.xCoord_some,
          WeierstrassCurve.Affine.Point.xCoord_some]
      · rw [WeierstrassCurve.Affine.Point.yCoord_neg
          (WeierstrassCurve.Affine.Point.some_ne_zero _),
          WeierstrassCurve.Affine.Point.xCoord_some, WeierstrassCurve.Affine.Point.yCoord_some,
          WeierstrassCurve.Affine.Point.yCoord_some, shortCurve_negY]
        decide
    rw [hneg, neg_add_cancel]
  have hne : G43 ≠ 0 := by
    rw [G43, pt43]
    exact WeierstrassCurve.Affine.Point.some_ne_zero _
  exact addOrderOf_eq_prime h31 hne

/-- Unconditional concrete `ECDSAParams 43 31` on $y^2 = x^3 + 7$ over $\mathbb{F}_{43}$ with
generator $G = (2, 12)$ of prime order $31$. -/
@[expose]
def ecdsaParams43 : @ECDSAParams 43 31 fact_prime_43 fact_prime_31 where
  a := 0
  b := 7
  isElliptic := curve43_isElliptic
  G := G43
  order_G := addOrderOf_G43

private lemma rCoord43_2 : ecdsaParams43.rCoord (2 : ZMod 31) = 7 := by
  have hcast : (2 : ZMod 31) = ((2 : ℕ) : ZMod 31) := rfl
  rw [hcast, ecdsaParams43.rCoord_natCast 2]
  change (((2 : ℕ) • G43).xCoord.val : ZMod 31) = 7
  rw [two_smul_G43, pt43, WeierstrassCurve.Affine.Point.xCoord_some]
  decide

private lemma rCoord43_3 : ecdsaParams43.rCoord (3 : ZMod 31) = 4 := by
  have hcast : (3 : ZMod 31) = ((3 : ℕ) : ZMod 31) := rfl
  rw [hcast, ecdsaParams43.rCoord_natCast 3]
  change (((3 : ℕ) • G43).xCoord.val : ZMod 31) = 4
  rw [three_smul_G43, pt43, WeierstrassCurve.Affine.Point.xCoord_some]
  decide

private lemma rCoord43_11 : ecdsaParams43.rCoord (11 : ZMod 31) = 9 := by
  have hcast : (11 : ZMod 31) = ((11 : ℕ) : ZMod 31) := rfl
  rw [hcast, ecdsaParams43.rCoord_natCast 11]
  change (((11 : ℕ) • G43).xCoord.val : ZMod 31) = 9
  rw [eleven_smul_G43, pt43, WeierstrassCurve.Affine.Point.xCoord_some]
  decide

private lemma inv_mul_eq_of_mul_eq {k x y : ZMod 31} (hk : k ≠ 0) (h : x = k * y) :
    k⁻¹ * x = y :=
  (inv_mul_eq_iff_eq_mul₀ hk).mpr h

/-- **Joint non-vacuity witness (general affine relation, same message)**: on `ecdsaParams43`,
with `priv = 7`, `a = 3`, `b = 5`, `k₁ = 2`, `k₂ = 11 = 3 * 2 + 5`, and identical message hash
`h = 9`, both signatures `(7, 29)` and `(9, 15)` are valid and verify against `pubKey 7`, the
denominator `r₂ * s₁ - a * r₁ * s₂ = 8 ≠ 0`, and Equation (7) recovers `priv = 7`. -/
theorem witness_affine_same_message :
    let sig₁ := ecdsaParams43.signScalar 7 2 9
    let sig₂ := ecdsaParams43.signScalar 7 11 9
    ecdsaParams43.IsValidSignature 7 2 9 sig₁ ∧
    ecdsaParams43.IsValidSignature 7 11 9 sig₂ ∧
    (11 : ZMod 31) = 3 * 2 + 5 ∧
    sig₁ = ⟨7, 29⟩ ∧ sig₂ = ⟨9, 15⟩ ∧
    affineRecoveryDen sig₁.r sig₁.s sig₂.r sig₂.s 3 ≠ 0 ∧
    recoverPrivKey (9 : ZMod 31) sig₁.r sig₁.s 9 sig₂.r sig₂.s 3 5 = 7 := by
  have hs₁ : ecdsaParams43.signScalar 7 2 9 = ⟨7, 29⟩ := by
    ext
    · rw [ECDSAParams.signScalar_r, rCoord43_2]
    · rw [ECDSAParams.signScalar_s, rCoord43_2]
      exact inv_mul_eq_of_mul_eq (by decide) (by decide)
  have hs₂ : ecdsaParams43.signScalar 7 11 9 = ⟨9, 15⟩ := by
    ext
    · rw [ECDSAParams.signScalar_r, rCoord43_11]
    · rw [ECDSAParams.signScalar_s, rCoord43_11]
      exact inv_mul_eq_of_mul_eq (by decide) (by decide)
  have hvalid₁ : ecdsaParams43.IsValidSignature 7 2 9 (ecdsaParams43.signScalar 7 2 9) :=
    ecdsaParams43.isValidSignature_signScalar (by decide) (by rw [hs₁]; decide)
      (by rw [hs₁]; decide)
  have hvalid₂ : ecdsaParams43.IsValidSignature 7 11 9 (ecdsaParams43.signScalar 7 11 9) :=
    ecdsaParams43.isValidSignature_signScalar (by decide) (by rw [hs₂]; decide)
      (by rw [hs₂]; decide)
  have hrel : (11 : ZMod 31) = 3 * 2 + 5 := by decide
  have hden : affineRecoveryDen (ecdsaParams43.signScalar 7 2 9).r
      (ecdsaParams43.signScalar 7 2 9).s (ecdsaParams43.signScalar 7 11 9).r
      (ecdsaParams43.signScalar 7 11 9).s 3 ≠ 0 := by
    rw [hs₁, hs₂]
    decide
  refine ⟨hvalid₁, hvalid₂, hrel, hs₁, hs₂, hden,
    ecdsa_affine_nonce_key_recovery ecdsaParams43 hvalid₁ hvalid₂ hrel hden⟩

/-- **Joint non-vacuity witness (unit counter `a = 1, b = 1`, same message, `main.tex:203`)**:
on `ecdsaParams43`, with `priv = 7`, `k₁ = 2`, `k₂ = 3 = k₁ + 1`, and identical message hash
`h = 9`, both signatures `(7, 29)` and `(4, 2)` are valid, `affineRecoveryDen = 9 ≠ 0`, and
Equation (7) recovers `priv = 7`. -/
theorem witness_counter_same_message :
    let sig₁ := ecdsaParams43.signScalar 7 2 9
    let sig₂ := ecdsaParams43.signScalar 7 3 9
    ecdsaParams43.IsValidSignature 7 2 9 sig₁ ∧
    ecdsaParams43.IsValidSignature 7 3 9 sig₂ ∧
    (3 : ZMod 31) = 1 * 2 + 1 ∧
    sig₁ = ⟨7, 29⟩ ∧ sig₂ = ⟨4, 2⟩ ∧
    affineRecoveryDen sig₁.r sig₁.s sig₂.r sig₂.s 1 ≠ 0 ∧
    recoverPrivKey (9 : ZMod 31) sig₁.r sig₁.s 9 sig₂.r sig₂.s 1 1 = 7 := by
  have hs₁ : ecdsaParams43.signScalar 7 2 9 = ⟨7, 29⟩ := by
    ext
    · rw [ECDSAParams.signScalar_r, rCoord43_2]
    · rw [ECDSAParams.signScalar_s, rCoord43_2]
      exact inv_mul_eq_of_mul_eq (by decide) (by decide)
  have hs₂ : ecdsaParams43.signScalar 7 3 9 = ⟨4, 2⟩ := by
    ext
    · rw [ECDSAParams.signScalar_r, rCoord43_3]
    · rw [ECDSAParams.signScalar_s, rCoord43_3]
      exact inv_mul_eq_of_mul_eq (by decide) (by decide)
  have hvalid₁ : ecdsaParams43.IsValidSignature 7 2 9 (ecdsaParams43.signScalar 7 2 9) :=
    ecdsaParams43.isValidSignature_signScalar (by decide) (by rw [hs₁]; decide)
      (by rw [hs₁]; decide)
  have hvalid₂ : ecdsaParams43.IsValidSignature 7 3 9 (ecdsaParams43.signScalar 7 3 9) :=
    ecdsaParams43.isValidSignature_signScalar (by decide) (by rw [hs₂]; decide)
      (by rw [hs₂]; decide)
  have hrel : (3 : ZMod 31) = 1 * 2 + 1 := by decide
  have hden : affineRecoveryDen (ecdsaParams43.signScalar 7 2 9).r
      (ecdsaParams43.signScalar 7 2 9).s (ecdsaParams43.signScalar 7 3 9).r
      (ecdsaParams43.signScalar 7 3 9).s 1 ≠ 0 := by
    rw [hs₁, hs₂]
    decide
  refine ⟨hvalid₁, hvalid₂, hrel, hs₁, hs₂, hden,
    ecdsa_affine_nonce_key_recovery ecdsaParams43 hvalid₁ hvalid₂ hrel hden⟩

/-- **Non-vacuity witness for brute-force search (`main.tex:267-271`)**: searching the candidate
set `{(1, 0), (1, 1), (2, 1), (3, 5)}` on `ecdsaParams43` for the counter-nonce signatures yields
the exact singleton `{7}`. -/
theorem witness_bruteForce_same_message :
    let sig₁ := ecdsaParams43.signScalar 7 2 9
    let sig₂ := ecdsaParams43.signScalar 7 3 9
    let S : Finset (ZMod 31 × ZMod 31) := {(1, 0), (1, 1), (2, 1), (3, 5)}
    ecdsaParams43.bruteForceAffine (ecdsaParams43.pubKey 7) 9 sig₁ 9 sig₂ S = {7} := by
  obtain ⟨hv₁, hv₂, hrel, -, -, hden, -⟩ := witness_counter_same_message
  exact ecdsaParams43.bruteForceAffine_eq_singleton hv₁ hv₂ hrel hden (by decide)

/-- **Sharpness counterexample 1 (negated nonce `k₂ = -k₁`, same message, `main.tex:38, 240`)**:
on `ecdsaParams43`, with nonzero private key `priv = 7`, distinct valid nonces `k₁ = 2` and
`k₂ = 29 = -2` satisfying `k₂ = (-1) * k₁ + 0`, and identical message hash `h = 9`, both
signatures `(7, 29)` and `(7, 2)` are valid ECDSA signatures, yet the denominator of Equation (7)
vanishes (`r₂ * s₁ - a * r₁ * s₂ = 0`) and Equation (7) evaluates to `0 ≠ 7`. -/
theorem counterexample_neg_nonce_den_zero :
    let sig₁ := ecdsaParams43.signScalar 7 2 9
    let sig₂ := ecdsaParams43.signScalar 7 (-2) 9
    (7 : ZMod 31) ≠ 0 ∧
    (2 : ZMod 31) ≠ (-2 : ZMod 31) ∧
    (-2 : ZMod 31) = (-1) * 2 + 0 ∧
    ecdsaParams43.IsValidSignature 7 2 9 sig₁ ∧
    ecdsaParams43.IsValidSignature 7 (-2) 9 sig₂ ∧
    affineRecoveryDen sig₁.r sig₁.s sig₂.r sig₂.s (-1) = 0 ∧
    recoverPrivKey (9 : ZMod 31) sig₁.r sig₁.s 9 sig₂.r sig₂.s (-1) 0 ≠ 7 := by
  have hs₁ : ecdsaParams43.signScalar 7 2 9 = ⟨7, 29⟩ := by
    ext
    · rw [ECDSAParams.signScalar_r, rCoord43_2]
    · rw [ECDSAParams.signScalar_s, rCoord43_2]
      exact inv_mul_eq_of_mul_eq (by decide) (by decide)
  have hs₂ : ecdsaParams43.signScalar 7 (-2) 9 = ⟨7, 2⟩ := by
    rw [ecdsaParams43.signScalar_neg_nonce, hs₁]
    ext <;> decide
  have hvalid₁ : ecdsaParams43.IsValidSignature 7 2 9 (ecdsaParams43.signScalar 7 2 9) :=
    ecdsaParams43.isValidSignature_signScalar (by decide) (by rw [hs₁]; decide)
      (by rw [hs₁]; decide)
  have hvalid₂ : ecdsaParams43.IsValidSignature 7 (-2) 9 (ecdsaParams43.signScalar 7 (-2) 9) :=
    ecdsaParams43.isValidSignature_signScalar (by decide) (by rw [hs₂]; decide)
      (by rw [hs₂]; decide)
  have hden0 : affineRecoveryDen (ecdsaParams43.signScalar 7 2 9).r
      (ecdsaParams43.signScalar 7 2 9).s (ecdsaParams43.signScalar 7 (-2) 9).r
      (ecdsaParams43.signScalar 7 (-2) 9).s (-1) = 0 := by
    rw [hs₁, hs₂]
    decide
  refine ⟨by decide, by decide, by decide, hvalid₁, hvalid₂, hden0, ?_⟩
  rw [recoverPrivKey_eq_zero_of_den_eq_zero hden0]
  decide

/-- **Sharpness counterexample 2 (unit counter `k₂ = k₁ + 1`, distinct `r₁ ≠ r₂`, same message,
`main.tex:203, 240`)**: even for the paper's unit-counter relation `a = 1, b = 1` with distinct
nonces `k₁ = 2`, `k₂ = 3` and distinct `r`-coordinates `r₁ = 7 ≠ 4 = r₂` on `ecdsaParams43`,
signing message hash `h = 5` under `priv = 7` produces two completely valid ECDSA signatures
`(7, 27)` and `(4, 11)` whose denominator `r₂ * s₁ - r₁ * s₂` vanishes modulo `31`, so
Equation (7) cannot be inverted modulo `31` and evaluates to `0 ≠ 7`. -/
theorem counterexample_counter_nonce_den_zero :
    let sig₁ := ecdsaParams43.signScalar 7 2 5
    let sig₂ := ecdsaParams43.signScalar 7 3 5
    (7 : ZMod 31) ≠ 0 ∧
    (2 : ZMod 31) ≠ 3 ∧
    (3 : ZMod 31) = 1 * 2 + 1 ∧
    sig₁ = ⟨7, 27⟩ ∧ sig₂ = ⟨4, 11⟩ ∧
    sig₁.r ≠ sig₂.r ∧
    ecdsaParams43.IsValidSignature 7 2 5 sig₁ ∧
    ecdsaParams43.IsValidSignature 7 3 5 sig₂ ∧
    affineRecoveryDen sig₁.r sig₁.s sig₂.r sig₂.s 1 = 0 ∧
    recoverPrivKey (5 : ZMod 31) sig₁.r sig₁.s 5 sig₂.r sig₂.s 1 1 ≠ 7 := by
  have hs₁ : ecdsaParams43.signScalar 7 2 5 = ⟨7, 27⟩ := by
    ext
    · rw [ECDSAParams.signScalar_r, rCoord43_2]
    · rw [ECDSAParams.signScalar_s, rCoord43_2]
      exact inv_mul_eq_of_mul_eq (by decide) (by decide)
  have hs₂ : ecdsaParams43.signScalar 7 3 5 = ⟨4, 11⟩ := by
    ext
    · rw [ECDSAParams.signScalar_r, rCoord43_3]
    · rw [ECDSAParams.signScalar_s, rCoord43_3]
      exact inv_mul_eq_of_mul_eq (by decide) (by decide)
  have hvalid₁ : ecdsaParams43.IsValidSignature 7 2 5 (ecdsaParams43.signScalar 7 2 5) :=
    ecdsaParams43.isValidSignature_signScalar (by decide) (by rw [hs₁]; decide)
      (by rw [hs₁]; decide)
  have hvalid₂ : ecdsaParams43.IsValidSignature 7 3 5 (ecdsaParams43.signScalar 7 3 5) :=
    ecdsaParams43.isValidSignature_signScalar (by decide) (by rw [hs₂]; decide)
      (by rw [hs₂]; decide)
  have hden0 : affineRecoveryDen (ecdsaParams43.signScalar 7 2 5).r
      (ecdsaParams43.signScalar 7 2 5).s (ecdsaParams43.signScalar 7 3 5).r
      (ecdsaParams43.signScalar 7 3 5).s 1 = 0 := by
    rw [hs₁, hs₂]
    decide
  refine ⟨by decide, by decide, by decide, hs₁, hs₂, by rw [hs₁, hs₂]; decide, hvalid₁, hvalid₂,
    hden0, ?_⟩
  rw [recoverPrivKey_eq_zero_of_den_eq_zero hden0]
  decide

end Papers.arxiv_2504_13737
