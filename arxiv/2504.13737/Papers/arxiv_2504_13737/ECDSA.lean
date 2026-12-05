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

public import CslibFrontier.Crypto.Primitives.ByteString
public import CslibFrontier.Crypto.Primitives.Hash.SHA2
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2504_13737.Background
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass

import Mathlib.Tactic.Field
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# ECDSA Signing, Verification, SHA-256 Hashing, and Classical Nonce Attacks

This module formalizes Section 2.3 (*Digital signing*) and the algebraic attacks summarized in
Section 3 (*Related work*: revealed nonce and nonce reuse) of Jamie Gilchrist, William J.
Buchanan, and Keir Finlow-Bates, *Breaking ECDSA with Two Affinely Related Nonces*
(`arXiv:2504.13737`, `main.tex:149-191, 300-365`).

## Main definitions

- `Papers.arxiv_2504_13737.ECDSAParams`: prime-field short Weierstrass elliptic curve domain
  parameters `(a, b)` over `ZMod p` together with a generator point `G` of prime order `n`.
- `Papers.arxiv_2504_13737.ECDSASignature`: an ECDSA signature pair `(r, s)` in `ZMod n`.
- `Papers.arxiv_2504_13737.sha256Nat` and `Papers.arxiv_2504_13737.sha256Scalar`: big-endian
  SHA-256 message digest via `Cslib.Crypto.SHA2.sha256` reduced modulo `n` (`main.tex:174`,
  `sign_with_offset.py:344-345`).
- `Papers.arxiv_2504_13737.ECDSAParams.pubKey`, `rCoord`, `signScalar`, `IsValidSignature`,
  and `Verify`: public key derivation `pub = priv • G` (Equations (3)–(4), `main.tex:142, 158`),
  ECDSA signing (Equations (5)–(6), `main.tex:170-171, 207`), and signature verification.

## Main results

- `Papers.arxiv_2504_13737.ECDSAParams.pubKey_injective`: distinct private keys in `ZMod n`
  yield distinct public keys.
- `Papers.arxiv_2504_13737.ECDSAParams.IsValidSignature.verify`: every valid ECDSA signature
  verifies against `pub = params.pubKey priv` (`main.tex:152, 165`).
- `Papers.arxiv_2504_13737.revealed_nonce_recovery` and
  `Papers.arxiv_2504_13737.nonce_reuse_recovery`: closed-form private-key recovery for the
  revealed-nonce and nonce-reuse attacks (`main.tex:181`).
-/

public section

namespace Papers.arxiv_2504_13737

/-! ### SHA-256 hash-to-scalar conversion (`main.tex:174`, `sign_with_offset.py:344-345`) -/

/-- Big-endian natural-number interpretation of the 32-byte SHA-256 digest of a byte message
(`main.tex:174`, `sign_with_offset.py:344-345`), built directly on `Cslib.Crypto.SHA2.sha256`. -/
def sha256Nat (msg : List Cslib.Crypto.Byte) : ℕ :=
  Cslib.BitString.binaryValue
    (Cslib.Crypto.bytesToBitsBE (Cslib.Crypto.SHA2.sha256 msg).toList)

/-- SHA-256 digest of a byte message reduced modulo `n` (`sign_with_offset.py:344-345`). -/
def sha256Scalar (n : ℕ) (msg : List Cslib.Crypto.Byte) : ZMod n :=
  (sha256Nat msg : ZMod n)

/-- The big-endian integer value of a 32-byte SHA-256 digest is strictly less than `2 ^ 256`. -/
theorem sha256Nat_lt (msg : List Cslib.Crypto.Byte) : sha256Nat msg < 2 ^ 256 := by
  have hlen :
      (Cslib.Crypto.bytesToBitsBE (Cslib.Crypto.SHA2.sha256 msg).toList).length = 256 := by
    rw [Cslib.Crypto.length_bytesToBitsBE, Cslib.Crypto.FixedBytes.length_toList]
  simpa [sha256Nat, hlen] using
    Cslib.BitString.binaryValue_lt_two_pow
      (Cslib.Crypto.bytesToBitsBE (Cslib.Crypto.SHA2.sha256 msg).toList)

/-! ### ECDSA domain parameters and signatures (`main.tex:135-175`) -/

/-- ECDSA elliptic-curve domain parameters over a prime field `ZMod p` with a generator point `G`
of prime order `n` on the short Weierstrass curve `y^2 = x^3 + a*x + b` (`main.tex:100-175`). -/
@[ext]
structure ECDSAParams (p n : ℕ) [Fact p.Prime] [Fact n.Prime] where
  /-- Linear coefficient `a` of the short Weierstrass curve `y^2 = x^3 + a*x + b`. -/
  a : ZMod p
  /-- Constant coefficient `b` of the short Weierstrass curve `y^2 = x^3 + a*x + b`. -/
  b : ZMod p
  /-- Smoothness (non-vanishing discriminant) of the curve. -/
  isElliptic : (WeierstrassCurve.shortCurve a b).IsElliptic
  /-- Base generator point `G` on the affine curve. -/
  G : (WeierstrassCurve.shortCurve a b).toAffine.Point
  /-- Exact prime order of the generator point `G`. -/
  order_G : addOrderOf G = n

/-- An ECDSA signature `(r, s)` with components in `ZMod n` (`main.tex:167-174`). -/
@[ext]
structure ECDSASignature (n : ℕ) where
  /-- The `r`-component obtained from the $x$-coordinate of `k • G` modulo `n`. -/
  r : ZMod n
  /-- The `s`-component `k⁻¹ * (h + r * priv)` modulo `n`. -/
  s : ZMod n

namespace ECDSAParams

variable {p n : ℕ} [Fact p.Prime] [Fact n.Prime] (params : ECDSAParams p n)

/-- The underlying short Weierstrass curve `y^2 = x^3 + a*x + b` over `ZMod p`. -/
@[expose]
def curve : WeierstrassCurve (ZMod p) :=
  WeierstrassCurve.shortCurve params.a params.b

/-- `n • G = 0` for the generator point `G` of order `n`. -/
theorem order_nsmul_G : n • params.G = 0 := by
  have h := addOrderOf_nsmul_eq_zero params.G
  rwa [params.order_G] at h

/-- The generator point `G` is nonzero (since its order `n` is prime, hence `≠ 1`). -/
theorem G_ne_zero : params.G ≠ 0 := by
  intro h0
  have h1 : addOrderOf params.G = 1 := by simp [h0]
  rw [params.order_G] at h1
  exact (Fact.out : n.Prime).ne_one h1

/-- Public key `pub = priv • G` derived from a private key `priv : ZMod n`
(Equations (3)–(4), `main.tex:142, 158`). -/
@[expose]
def pubKey (priv : ZMod n) : (WeierstrassCurve.shortCurve params.a params.b).toAffine.Point :=
  zmodSmul priv params.G

/-- Public key derivation is injective on `ZMod n`. -/
theorem pubKey_injective : Function.Injective params.pubKey :=
  zmodSmul_injective params.order_G

/-- `pubKey d₁ = pubKey d₂ ↔ d₁ = d₂`. -/
theorem pubKey_eq_iff (d₁ d₂ : ZMod n) : params.pubKey d₁ = params.pubKey d₂ ↔ d₁ = d₂ :=
  params.pubKey_injective.eq_iff

/-- A nonzero private key yields a nonzero public key. -/
theorem pubKey_ne_zero_of_ne_zero {priv : ZMod n} (hpriv : priv ≠ 0) :
    params.pubKey priv ≠ 0 := by
  intro h0
  exact hpriv ((zmodSmul_eq_zero_iff params.order_G priv).mp h0)

/-- The `r`-coordinate `(k • G).xCoord.val mod n` associated to a nonce `k : ZMod n`
(`main.tex:170, 174`, `sign_with_offset.py:348-349`). -/
@[expose]
def rCoord (k : ZMod n) : ZMod n :=
  ((zmodSmul k params.G).xCoord.val : ZMod n)

/-- `rCoord` evaluated on a natural cast `(m : ZMod n)` equals `((m • G).xCoord.val : ZMod n)`. -/
theorem rCoord_natCast (m : ℕ) :
    params.rCoord (m : ZMod n) = ((m • params.G).xCoord.val : ZMod n) := by
  rw [rCoord, zmodSmul_natCast params.order_nsmul_G]

/-- Negating a nonce leaves the ECDSA `r`-coordinate unchanged. -/
theorem rCoord_neg (k : ZMod n) : params.rCoord (-k) = params.rCoord k := by
  simp only [rCoord, xCoord_zmodSmul_neg params.order_nsmul_G]

/-- ECDSA signature computed from private key `priv`, nonce `k`, and scalar message hash `h`
(`main.tex:170-171, 207`, `sign_with_offset.py:348-353`). -/
@[expose, simps]
def signScalar (priv k h : ZMod n) : ECDSASignature n where
  r := params.rCoord k
  s := k⁻¹ * (h + params.rCoord k * priv)

/-- ECDSA signature computed on a raw byte message hashed with SHA-256
(`main.tex:174`, `sign_with_offset.py:344-353`). -/
@[expose]
def signMessage (priv k : ZMod n) (msg : List Cslib.Crypto.Byte) : ECDSASignature n :=
  params.signScalar priv k (sha256Scalar n msg)

/-- Negating the nonce while signing the same message hash negates `s` and preserves `r`
(ECDSA signature malleability). -/
theorem signScalar_neg_nonce (priv k h : ZMod n) :
    params.signScalar priv (-k) h =
      ⟨(params.signScalar priv k h).r, -(params.signScalar priv k h).s⟩ := by
  ext
  · exact params.rCoord_neg k
  · simp [signScalar, params.rCoord_neg]

/-- Validity predicate for an ECDSA signature `(r, s)` produced with private key `priv`,
nonzero nonce `k`, and message hash `h`: requires `k ≠ 0`, `r = rCoord k ≠ 0`, and
`s = k⁻¹ * (h + r * priv) ≠ 0` (`main.tex:167-174, 205-208`). -/
structure IsValidSignature (priv k h : ZMod n) (sig : ECDSASignature n) : Prop where
  /-- The nonce `k` is nonzero modulo `n`. -/
  nonce_ne_zero : k ≠ 0
  /-- The `r`-component equals `(k • G).xCoord.val mod n`. -/
  r_eq : sig.r = params.rCoord k
  /-- The `r`-component is nonzero modulo `n`. -/
  r_ne_zero : sig.r ≠ 0
  /-- The `s`-component satisfies `s = k⁻¹ * (h + r * priv)`. -/
  s_eq : sig.s = k⁻¹ * (h + sig.r * priv)
  /-- The `s`-component is nonzero modulo `n`. -/
  s_ne_zero : sig.s ≠ 0

/-- Standard ECDSA verification predicate against a public key `pub` (`main.tex:152, 165`):
`r ≠ 0`, `s ≠ 0`, and the $x$-coordinate of `(h * s⁻¹) • G + (r * s⁻¹) • pub` reduced modulo `n`
equals `r`. -/
def Verify (pub : (WeierstrassCurve.shortCurve params.a params.b).toAffine.Point)
    (h : ZMod n) (sig : ECDSASignature n) : Prop :=
  sig.r ≠ 0 ∧ sig.s ≠ 0 ∧
    let R := zmodSmul (h * sig.s⁻¹) params.G + zmodSmul (sig.r * sig.s⁻¹) pub
    R ≠ 0 ∧ (R.xCoord.val : ZMod n) = sig.r

/-- Every valid ECDSA signature passes verification under `pub = params.pubKey priv`
(`main.tex:152, 165`). -/
theorem IsValidSignature.verify {priv k h : ZMod n} {sig : ECDSASignature n}
    (hsig : params.IsValidSignature priv k h sig) :
    params.Verify (params.pubKey priv) h sig := by
  refine ⟨hsig.r_ne_zero, hsig.s_ne_zero, ?_, ?_⟩
  · have hlin :
        zmodSmul (h * sig.s⁻¹) params.G + zmodSmul (sig.r * sig.s⁻¹) (params.pubKey priv) =
          zmodSmul k params.G := by
      rw [pubKey, ← zmodSmul_mul params.order_nsmul_G, ← zmodSmul_add params.order_nsmul_G]
      congr 1
      have hs : sig.s = k⁻¹ * (h + sig.r * priv) := hsig.s_eq
      have hk : k ≠ 0 := hsig.nonce_ne_zero
      have hs0 : sig.s ≠ 0 := hsig.s_ne_zero
      have hks : k * sig.s = h + sig.r * priv := by
        rw [hs, ← mul_assoc, mul_inv_cancel₀ hk, one_mul]
      field_simp [hs0]
      linear_combination -hks
    rw [hlin]
    intro h0
    exact hsig.nonce_ne_zero ((zmodSmul_eq_zero_iff params.order_G k).mp h0)
  · have hlin :
        zmodSmul (h * sig.s⁻¹) params.G + zmodSmul (sig.r * sig.s⁻¹) (params.pubKey priv) =
          zmodSmul k params.G := by
      rw [pubKey, ← zmodSmul_mul params.order_nsmul_G, ← zmodSmul_add params.order_nsmul_G]
      congr 1
      have hs : sig.s = k⁻¹ * (h + sig.r * priv) := hsig.s_eq
      have hk : k ≠ 0 := hsig.nonce_ne_zero
      have hs0 : sig.s ≠ 0 := hsig.s_ne_zero
      have hks : k * sig.s = h + sig.r * priv := by
        rw [hs, ← mul_assoc, mul_inv_cancel₀ hk, one_mul]
      field_simp [hs0]
      linear_combination -hks
    rw [hlin, ← rCoord, ← hsig.r_eq]

/-- Constructing `IsValidSignature` directly from `params.signScalar priv k h` when `k`, `r`,
and `s` are nonzero. -/
theorem isValidSignature_signScalar {priv k h : ZMod n}
    (hk : k ≠ 0) (hr : (params.signScalar priv k h).r ≠ 0)
    (hs : (params.signScalar priv k h).s ≠ 0) :
    params.IsValidSignature priv k h (params.signScalar priv k h) where
  nonce_ne_zero := hk
  r_eq := rfl
  r_ne_zero := hr
  s_eq := rfl
  s_ne_zero := hs

end ECDSAParams

/-! ### Section 3: Classical algebraic nonce attacks (`main.tex:181`) -/

section ClassicalAttacks

variable {K : Type*} [Field K]

/-- **Revealed nonce attack** (`main.tex:181`): exposure of a single nonce `k ≠ 0` used in an
ECDSA signature `(r, s)` with `r ≠ 0` directly recovers the private key via
`priv = (k * s - h) / r`. -/
theorem revealed_nonce_recovery {priv k h r s : K} (hk : k ≠ 0) (hr : r ≠ 0)
    (hs : s = k⁻¹ * (h + r * priv)) :
    (k * s - h) / r = priv := by
  have hks : k * s = h + r * priv := by
    rw [hs, ← mul_assoc, mul_inv_cancel₀ hk, one_mul]
  field_simp [hr]
  linear_combination hks

/-- **Nonce reuse attack — nonce recovery** (`main.tex:181`): reusing a single nonce `k ≠ 0`
across two distinct message hashes `h₁ ≠ h₂` yields `s₁ ≠ s₂` and recovers the nonce
`k = (h₁ - h₂) / (s₁ - s₂)`. -/
theorem nonce_reuse_nonce_recovery {priv k h₁ h₂ r s₁ s₂ : K} (hk : k ≠ 0) (hh : h₁ ≠ h₂)
    (hs₁ : s₁ = k⁻¹ * (h₁ + r * priv)) (hs₂ : s₂ = k⁻¹ * (h₂ + r * priv)) :
    s₁ ≠ s₂ ∧ (h₁ - h₂) / (s₁ - s₂) = k := by
  have hdiff : s₁ - s₂ = k⁻¹ * (h₁ - h₂) := by
    rw [hs₁, hs₂]
    ring
  have hs_ne : s₁ - s₂ ≠ 0 := by
    rw [hdiff]
    exact mul_ne_zero (inv_ne_zero hk) (sub_ne_zero.mpr hh)
  refine ⟨sub_ne_zero.mp hs_ne, ?_⟩
  field_simp [hs_ne, hk]
  have hmul : k * (s₁ - s₂) = h₁ - h₂ := by
    rw [hdiff, ← mul_assoc, mul_inv_cancel₀ hk, one_mul]
  linear_combination -hmul

/-- **Nonce reuse attack — private key recovery** (`main.tex:181`): reusing a single nonce `k ≠ 0`
across two distinct message hashes `h₁ ≠ h₂` with `r ≠ 0` recovers the private key via
`priv = (s₂ * h₁ - h₂ * s₁) / (r * (s₁ - s₂))`. -/
theorem nonce_reuse_recovery {priv k h₁ h₂ r s₁ s₂ : K} (hk : k ≠ 0) (hr : r ≠ 0) (hh : h₁ ≠ h₂)
    (hs₁ : s₁ = k⁻¹ * (h₁ + r * priv)) (hs₂ : s₂ = k⁻¹ * (h₂ + r * priv)) :
    (s₂ * h₁ - h₂ * s₁) / (r * (s₁ - s₂)) = priv := by
  have hne : s₁ ≠ s₂ := (nonce_reuse_nonce_recovery hk hh hs₁ hs₂).1
  have hden : r * (s₁ - s₂) ≠ 0 := mul_ne_zero hr (sub_ne_zero.mpr hne)
  have hks₁ : k * s₁ = h₁ + r * priv := by
    rw [hs₁, ← mul_assoc, mul_inv_cancel₀ hk, one_mul]
  have hks₂ : k * s₂ = h₂ + r * priv := by
    rw [hs₂, ← mul_assoc, mul_inv_cancel₀ hk, one_mul]
  field_simp [hden]
  have hkey : k * (s₂ * h₁ - h₂ * s₁) = k * (r * (s₁ - s₂) * priv) := by
    linear_combination h₁ * hks₂ - h₂ * hks₁ + r * priv * (hks₂ - hks₁)
  exact mul_left_cancel₀ hk hkey

end ClassicalAttacks

end Papers.arxiv_2504_13737
