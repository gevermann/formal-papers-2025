module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sefik Serengil, Alper Ozpinar, "LightDSA: A
   Python-Based Hybrid Digital Signature Library and Performance Analysis of RSA, DSA, ECDSA and
   EdDSA in Variable Configurations, Elliptic Curve Forms and Curves", arXiv:2505.23773,
   https://arxiv.org/abs/2505.23773. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_23773.EllipticForms
public import Mathlib.Data.ZMod.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# EdDSA Digital Signatures (`arXiv:2505.23773`, Section 2.4)

Formalizes the Edwards-curve Digital Signature Algorithm (EdDSA) signing, verification, and
correctness proof presented in Section 2.4 (`main.tex:433-511`, Equations
`eq:eddsa_public`–`eq:eddsa_5_2`) of Serengil and Ozpinar (`arXiv:2505.23773`), together with the
reduced-scalar variant modulo subgroup order `n`, nonce-reuse private-key recovery
(`main.tex:442`), and LightDSA's hybrid curve-form instantiations across Edwards, twisted Edwards,
prime-field Weierstrass, and binary-field Koblitz curves.

## Main definitions

* `Papers.arxiv_2505_23773.eddsaPublicKey`: public key `Q_a = k_a • G` (`eq:eddsa_public`).
* `Papers.arxiv_2505_23773.eddsaNonce`: deterministic message-derived nonce
  `r = H (H m + m)` (`eq:eddsa_1`).
* `Papers.arxiv_2505_23773.eddsaNoncePoint`: nonce curve point `R = r • G` (`eq:eddsa_2`).
* `Papers.arxiv_2505_23773.eddsaChallenge`: verification challenge
  `h = (R_x + (Q_a)_x + m) % p` (`eq:eddsa_3`, `eq:eddsa_3_2`).
* `Papers.arxiv_2505_23773.eddsaSignS`: signature scalar `s = r + h * k_a` (`eq:eddsa_4`).
* `Papers.arxiv_2505_23773.eddsaVerifyP1`, `eddsaVerifyP2`, `eddsaVerify`: verifier points
  `P₁ = s • G`, `P₂ = R + h • Q_a`, and acceptance check `P₁ = P₂`
  (`eq:eddsa_4_2`–`eq:eddsa_verify`).

## Main results

* `Papers.arxiv_2505_23773.eddsa_verify_correct` and `eddsa_full_scheme_correct`:
  unconditional correctness `P₁ = P₂` in any commutative additive monoid
  (`eq:eddsa_4_3`–`eq:eddsa_5_2`).
* `Papers.arxiv_2505_23773.eddsa_verify_correct_mod`: correctness with scalar reduction `s % n`
  whenever `n • G = 0`.
* `Papers.arxiv_2505_23773.eddsa_nonce_reuse_recovers_key`: algebraic private-key recovery if a
  nonce `r` is reused across two distinct challenges (`main.tex:442`).
* `Papers.arxiv_2505_23773.eddsa_verify_map_addEquiv`, `eddsa_verify_edwards`,
  `eddsa_verify_twistedEdwards`, `eddsa_verify_weierstrass`, `eddsa_verify_koblitz`, and
  `eddsa_verify_edwardsEquivWeierstrass`: hybrid curve-form instantiations and birational
  equivalence of verification.
-/

public section

namespace Papers.arxiv_2505_23773

/-! ### Part 1: Generic EdDSA Definitions and Correctness -/

/-- EdDSA public key `Q_a = k_a • G` (`main.tex:439`, `eq:eddsa_public`). -/
def eddsaPublicKey {E : Type*} [AddCommMonoid E] (G : E) (ka : ℕ) : E :=
  ka • G

/-- Deterministic EdDSA nonce `r = H (H m + m)` (`main.tex:446`, `eq:eddsa_1`). -/
def eddsaNonce (H : ℕ → ℕ) (m : ℕ) : ℕ :=
  H (H m + m)

/-- EdDSA ephemeral nonce point `R = r • G` (`main.tex:453`, `eq:eddsa_2`). -/
def eddsaNoncePoint {E : Type*} [AddCommMonoid E] (G : E) (r : ℕ) : E :=
  r • G

/-- EdDSA challenge hash `h = (R_x + (Q_a)_x + m) % p` (`main.tex:460, 476`,
`eq:eddsa_3`, `eq:eddsa_3_2`). -/
def eddsaChallenge {E : Type*} (xEnc : E → ℕ) (p : ℕ) (R Qa : E) (m : ℕ) : ℕ :=
  (xEnc R + xEnc Qa + m) % p

/-- EdDSA signature scalar `s = r + h * k_a` (`main.tex:467`, `eq:eddsa_4`). -/
def eddsaSignS (r h ka : ℕ) : ℕ :=
  r + h * ka

/-- First EdDSA verifier point `P₁ = s • G` (`main.tex:483`, `eq:eddsa_4_2`). -/
def eddsaVerifyP1 {E : Type*} [AddCommMonoid E] (G : E) (s : ℕ) : E :=
  s • G

/-- Second EdDSA verifier point `P₂ = R + h • Q_a` (`main.tex:488`, `eq:eddsa_5`). -/
def eddsaVerifyP2 {E : Type*} [AddCommMonoid E] (R Qa : E) (h : ℕ) : E :=
  R + h • Qa

/-- EdDSA verification predicate `P₁ = P₂` (`main.tex:495`, `eq:eddsa_verify`). -/
def eddsaVerify {E : Type*} [AddCommMonoid E] (G R Qa : E) (h s : ℕ) : Prop :=
  eddsaVerifyP1 G s = eddsaVerifyP2 R Qa h

/-- End-to-end EdDSA signing-and-verification predicate wiring Equations
`eq:eddsa_public`–`eq:eddsa_verify` (`main.tex:437-496`). -/
def eddsaSignVerify {E : Type*} [AddCommMonoid E] (G : E) (H : ℕ → ℕ)
    (xEnc : E → ℕ) (p ka m : ℕ) : Prop :=
  let Qa := eddsaPublicKey G ka
  let r := eddsaNonce H m
  let R := eddsaNoncePoint G r
  let h := eddsaChallenge xEnc p R Qa m
  eddsaVerify G R Qa h (eddsaSignS r h ka)

/-- End-to-end reduced-scalar EdDSA signing-and-verification predicate with signature scalar
`s % n` reduced modulo the subgroup order `n`. -/
def eddsaSignVerifyMod {E : Type*} [AddCommMonoid E] (G : E) (H : ℕ → ℕ)
    (xEnc : E → ℕ) (p n ka m : ℕ) : Prop :=
  let Qa := eddsaPublicKey G ka
  let r := eddsaNonce H m
  let R := eddsaNoncePoint G r
  let h := eddsaChallenge xEnc p R Qa m
  eddsaVerify G R Qa h (eddsaSignS r h ka % n)

/-- Core EdDSA correctness proof (`main.tex:500-510`, `eq:eddsa_4_3`–`eq:eddsa_5_2`):
`s • G = (r + h * k_a) • G = r • G + h • (k_a • G) = R + h • Q_a`. -/
theorem eddsa_verify_correct {E : Type*} [AddCommMonoid E] (G : E) (r h ka : ℕ) :
    eddsaVerify G (eddsaNoncePoint G r) (eddsaPublicKey G ka) h (eddsaSignS r h ka) := by
  calc eddsaVerifyP1 G (eddsaSignS r h ka)
      = (r + h * ka) • G := rfl
    _ = r • G + (h * ka) • G := add_nsmul G r (h * ka)
    _ = r • G + h • (ka • G) := by rw [mul_nsmul']
    _ = eddsaVerifyP2 (eddsaNoncePoint G r) (eddsaPublicKey G ka) h := rfl

/-- End-to-end EdDSA scheme correctness wiring Equations `eq:eddsa_public`–`eq:eddsa_5_2`
(`main.tex:437-510`) for any hash function `H : ℕ → ℕ`, coordinate encoding `xEnc : E → ℕ`,
modulus `p`, private key `k_a`, and message `m`. -/
theorem eddsa_full_scheme_correct {E : Type*} [AddCommMonoid E] (G : E) (H : ℕ → ℕ)
    (xEnc : E → ℕ) (p ka m : ℕ) :
    eddsaSignVerify G H xEnc p ka m :=
  eddsa_verify_correct G (eddsaNonce H m)
    (eddsaChallenge xEnc p (eddsaNoncePoint G (eddsaNonce H m)) (eddsaPublicKey G ka) m) ka

/-- Reduced-scalar EdDSA correctness: when `n • G = 0`, reducing `s = (r + h * k_a) % n` still
satisfies the verification equation `P₁ = P₂`. -/
theorem eddsa_verify_correct_mod {E : Type*} [AddCommMonoid E] {n : ℕ} {G : E}
    (hG : n • G = 0) (r h ka : ℕ) :
    eddsaVerify G (eddsaNoncePoint G r) (eddsaPublicKey G ka) h (eddsaSignS r h ka % n) := by
  have hred : (eddsaSignS r h ka % n) • G = eddsaSignS r h ka • G := by
    have hdiv : eddsaSignS r h ka = n * (eddsaSignS r h ka / n) + eddsaSignS r h ka % n :=
      (Nat.div_add_mod (eddsaSignS r h ka) n).symm
    conv_rhs => rw [hdiv]
    rw [add_nsmul, mul_comm n, mul_nsmul', hG, smul_zero, zero_add]
  exact hred.trans (eddsa_verify_correct G r h ka)

/-- Algebraic private-key recovery under EdDSA nonce reuse (`main.tex:442`): if the same nonce `r`
is reused across two signatures with distinct challenges `(h₁ : ZMod n) ≠ (h₂ : ZMod n)` (for
prime subgroup order `n`), then `(s₁ - s₂) * (h₁ - h₂)⁻¹ = k_a` in `ZMod n`. -/
theorem eddsa_nonce_reuse_recovers_key {n : ℕ} [Fact n.Prime] {r h₁ h₂ ka : ℕ}
    (hh : (h₁ : ZMod n) ≠ (h₂ : ZMod n)) :
    ((eddsaSignS r h₁ ka : ZMod n) - (eddsaSignS r h₂ ka : ZMod n)) *
      ((h₁ : ZMod n) - (h₂ : ZMod n))⁻¹ = (ka : ZMod n) := by
  have hsub : (eddsaSignS r h₁ ka : ZMod n) - (eddsaSignS r h₂ ka : ZMod n) =
      (ka : ZMod n) * ((h₁ : ZMod n) - (h₂ : ZMod n)) := by
    simp only [eddsaSignS, Nat.cast_add, Nat.cast_mul]
    ring
  have hne : (h₁ : ZMod n) - (h₂ : ZMod n) ≠ 0 := sub_ne_zero.mpr hh
  rw [hsub, mul_assoc, mul_inv_cancel₀ hne, mul_one]

/-- Exact integer private-key recovery under EdDSA nonce reuse when `k_a < n`. -/
theorem eddsa_nonce_reuse_recovers_key_nat {n : ℕ} [Fact n.Prime] {r h₁ h₂ ka : ℕ}
    (hka : ka < n) (hh : (h₁ : ZMod n) ≠ (h₂ : ZMod n)) :
    (((eddsaSignS r h₁ ka : ZMod n) - (eddsaSignS r h₂ ka : ZMod n)) *
      ((h₁ : ZMod n) - (h₂ : ZMod n))⁻¹).val = ka := by
  rw [eddsa_nonce_reuse_recovers_key hh, ZMod.val_natCast_of_lt hka]

/-! ### Part 2: Hybrid Curve-Form Instantiations and Birational Transport -/

/-- Any additive group isomorphism `e : E₁ ≃+ E₂` preserves and reflects EdDSA verification. -/
theorem eddsa_verify_map_addEquiv {E₁ E₂ : Type*} [AddCommMonoid E₁] [AddCommMonoid E₂]
    (e : E₁ ≃+ E₂) (G R Qa : E₁) (h s : ℕ) :
    eddsaVerify (e G) (e R) (e Qa) h s ↔ eddsaVerify G R Qa h s := by
  simp only [eddsaVerify, eddsaVerifyP1, eddsaVerifyP2, ← map_nsmul, ← map_add]
  exact e.injective.eq_iff

/-- Prime-field Edwards instantiation of EdDSA (`main.tex:108, 433-511, 679-798`). -/
theorem eddsa_verify_edwards {F : Type*} [Field F] (E : EdwardsCurve F) (hd : ¬ IsSquare E.d)
    (G : EdwardsPoint E hd) (H : ℕ → ℕ) (xEnc : EdwardsPoint E hd → ℕ) (p ka m : ℕ) :
    eddsaSignVerify G H xEnc p ka m :=
  eddsa_full_scheme_correct G H xEnc p ka m

/-- Twisted Edwards instantiation of EdDSA (`main.tex:108, 433-511, 679-798`). -/
theorem eddsa_verify_twistedEdwards {F : Type*} [Field F] (T : TwistedEdwardsCurve F) {c : F}
    (hc : c ^ 2 = T.a) (hd : ¬ IsSquare T.d) (G : TwistedEdwardsPoint T hc hd) (H : ℕ → ℕ)
    (xEnc : TwistedEdwardsPoint T hc hd → ℕ) (p ka m : ℕ) :
    eddsaSignVerify G H xEnc p ka m :=
  eddsa_full_scheme_correct G H xEnc p ka m

/-- Prime-field and general Weierstrass instantiation of EdDSA (LightDSA hybrid mode,
`main.tex:93, 106, 516`). -/
theorem eddsa_verify_weierstrass {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F)
    (G : W.toAffine.Point) (H : ℕ → ℕ) (xEnc : W.toAffine.Point → ℕ) (p ka m : ℕ) :
    eddsaSignVerify G H xEnc p ka m :=
  eddsa_full_scheme_correct G H xEnc p ka m

/-- Binary-field Koblitz instantiation of EdDSA (LightDSA hybrid mode,
`main.tex:93, 110, 629-678`), simultaneously certifying nonsingularity `(koblitzCurve a).IsElliptic`
in characteristic `2` and verification correctness. -/
theorem eddsa_verify_koblitz {F : Type*} [Field F] [DecidableEq F] [CharP F 2] (a : F)
    (G : (koblitzCurve a).toAffine.Point) (H : ℕ → ℕ)
    (xEnc : (koblitzCurve a).toAffine.Point → ℕ) (p ka m : ℕ) :
    (koblitzCurve a).IsElliptic ∧ eddsaSignVerify G H xEnc p ka m :=
  ⟨koblitzCurve_isElliptic a, eddsa_verify_weierstrass (koblitzCurve a) G H xEnc p ka m⟩

/-- Birational equivalence of EdDSA verification between a complete Edwards curve and its
corresponding Weierstrass curve (`edwardsPointEquivWeierstrass`). -/
theorem eddsa_verify_edwardsEquivWeierstrass {F : Type*} [Field F] [DecidableEq F]
    (E : EdwardsCurve F) (h2 : (2 : F) ≠ 0) (hd : ¬ IsSquare E.d)
    (G R Qa : EdwardsPoint E hd) (h s : ℕ) :
    eddsaVerify (edwardsPointEquivWeierstrass E h2 hd G)
      (edwardsPointEquivWeierstrass E h2 hd R)
      (edwardsPointEquivWeierstrass E h2 hd Qa) h s ↔
      eddsaVerify G R Qa h s :=
  eddsa_verify_map_addEquiv (edwardsPointEquivWeierstrass E h2 hd) G R Qa h s

/-! ### Part 3: Concrete Non-Degenerate Hybrid Witnesses Across All Curve Forms -/

/-- Concrete non-degenerate EdDSA witness on prime-field Edwards curve `edwards19`
(`x² + y² = 1 + 2 x² y²` over `𝔽₁₉`, order `5`), including unreduced and reduced-scalar
verification as well as nonce-reuse private-key recovery. -/
theorem eddsa_edwards_nonvacuity :
    ∃ (F : Type) (_ : Field F) (E : EdwardsCurve F) (hd : ¬ IsSquare E.d)
      (G : EdwardsPoint E hd) (H : ℕ → ℕ) (xEnc : EdwardsPoint E hd → ℕ) (p ka m : ℕ),
      addOrderOf G = 5 ∧
      eddsaPublicKey G ka ≠ 0 ∧
      eddsaNoncePoint G (eddsaNonce H m) ≠ 0 ∧
      eddsaSignVerify G H xEnc p ka m ∧
      eddsaSignVerifyMod G H xEnc p 5 ka m ∧
      (((eddsaSignS (eddsaNonce H m) 1 ka : ZMod 5) -
          (eddsaSignS (eddsaNonce H m) 2 ka : ZMod 5)) *
        ((1 : ZMod 5) - 2)⁻¹).val = ka := by
  rcases edwards19_order5_witness with ⟨F, hF, E, hd, G, coordVal, _, h5, hord, _⟩
  let H : ℕ → ℕ := fun t => 2 * t + 1
  have h1ne2 : ((1 : ℕ) : ZMod 5) ≠ ((2 : ℕ) : ZMod 5) := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hQa_ne : eddsaPublicKey G 2 ≠ 0 := by
    intro h0
    have hdvd : 5 ∣ 2 := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero h0
    exact absurd hdvd (by decide)
  have hR_ne : eddsaNoncePoint G (eddsaNonce H 1) ≠ 0 := by
    intro h0
    have hdvd : 5 ∣ 9 := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero h0
    exact absurd hdvd (by decide)
  let xEnc : EdwardsPoint E hd → ℕ := fun P => coordVal P.x
  exact ⟨F, hF, E, hd, G, H, xEnc, 19, 2, 1, hord, hQa_ne, hR_ne,
    eddsa_verify_edwards E hd G H xEnc 19 2 1,
    eddsa_verify_correct_mod h5 (eddsaNonce H 1)
      (eddsaChallenge xEnc 19 (eddsaNoncePoint G (eddsaNonce H 1)) (eddsaPublicKey G 2) 1) 2,
    (by
      simpa using eddsa_nonce_reuse_recovers_key_nat (n := 5) (r := eddsaNonce H 1) (ka := 2)
        (by decide) h1ne2)⟩

/-- Concrete non-degenerate EdDSA witness on twisted Edwards curve `twistedEdwards13`
(`-x² + y² = 1 + 7 x² y²` over `𝔽₁₃`, order `3`). -/
theorem eddsa_twistedEdwards_nonvacuity :
    ∃ (F : Type) (_ : Field F) (T : TwistedEdwardsCurve F) (c : F) (hc : c ^ 2 = T.a)
      (hd : ¬ IsSquare T.d) (G : TwistedEdwardsPoint T hc hd) (H : ℕ → ℕ)
      (xEnc : TwistedEdwardsPoint T hc hd → ℕ) (p ka m : ℕ),
      addOrderOf G = 3 ∧
      eddsaPublicKey G ka ≠ 0 ∧
      eddsaNoncePoint G (eddsaNonce H m) ≠ 0 ∧
      eddsaSignVerify G H xEnc p ka m ∧
      eddsaSignVerifyMod G H xEnc p 3 ka m := by
  rcases twistedEdwards13_order3_witness with ⟨F, hF, T, c, hc, hd, G, coordVal, _, h3, hord, _⟩
  let H : ℕ → ℕ := fun t => t + 1
  have hQa_ne : eddsaPublicKey G 2 ≠ 0 := by
    intro h0
    have hdvd : 3 ∣ 2 := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero h0
    exact absurd hdvd (by decide)
  have hR_ne : eddsaNoncePoint G (eddsaNonce H 1) ≠ 0 := by
    intro h0
    have hdvd : 3 ∣ 4 := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero h0
    exact absurd hdvd (by decide)
  let xEnc : TwistedEdwardsPoint T hc hd → ℕ := fun P => coordVal P.x
  exact ⟨F, hF, T, c, hc, hd, G, H, xEnc, 13, 2, 1, hord, hQa_ne, hR_ne,
    eddsa_verify_twistedEdwards T hc hd G H xEnc 13 2 1,
    eddsa_verify_correct_mod h3 (eddsaNonce H 1)
      (eddsaChallenge xEnc 13 (eddsaNoncePoint G (eddsaNonce H 1)) (eddsaPublicKey G 2) 1) 2⟩

/-- Concrete non-degenerate EdDSA witness on prime-field Weierstrass curve `secp13k1`
(`y² = x³ + 7` over `𝔽₁₃`, order `7`) — LightDSA's hybrid EdDSA-on-Weierstrass mode. -/
theorem eddsa_weierstrass_nonvacuity :
    ∃ (F : Type) (_ : Field F) (_ : DecidableEq F) (W : WeierstrassCurve F)
      (G : W.toAffine.Point) (H : ℕ → ℕ) (xEnc : W.toAffine.Point → ℕ) (p ka m : ℕ),
      W.IsElliptic ∧
      addOrderOf G = 7 ∧
      eddsaPublicKey G ka ≠ 0 ∧
      eddsaNoncePoint G (eddsaNonce H m) ≠ 0 ∧
      eddsaSignVerify G H xEnc p ka m ∧
      eddsaSignVerifyMod G H xEnc p 7 ka m := by
  rcases secp13k1_order7_witness with ⟨F, hF, hDec, W, G, coordVal, hEll, _, h7, hord, _⟩
  let H : ℕ → ℕ := fun t => 2 * t + 1
  have hQa_ne : eddsaPublicKey G 3 ≠ 0 := by
    intro h0
    have hdvd : 7 ∣ 3 := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero h0
    exact absurd hdvd (by decide)
  have hR_ne : eddsaNoncePoint G (eddsaNonce H 1) ≠ 0 := by
    intro h0
    have hdvd : 7 ∣ 9 := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero h0
    exact absurd hdvd (by decide)
  let xEnc : W.toAffine.Point → ℕ := fun P => coordVal (weierstrassXCoord W P)
  exact ⟨F, hF, hDec, W, G, H, xEnc, 13, 3, 1, hEll, hord, hQa_ne, hR_ne,
    eddsa_verify_weierstrass W G H xEnc 13 3 1,
    eddsa_verify_correct_mod h7 (eddsaNonce H 1)
      (eddsaChallenge xEnc 13 (eddsaNoncePoint G (eddsaNonce H 1)) (eddsaPublicKey G 3) 1) 3⟩

/-- Concrete non-degenerate EdDSA witness on binary-field Koblitz curve `y² + x y = x³ + x² + 1`
over `𝔽₈` (order `7`) — LightDSA's hybrid EdDSA-on-Koblitz mode. -/
theorem eddsa_koblitz_nonvacuity :
    ∃ (F : Type) (_ : Field F) (_ : DecidableEq F) (_ : CharP F 2)
      (G : (koblitzCurve (1 : F)).toAffine.Point) (H : ℕ → ℕ)
      (xEnc : (koblitzCurve (1 : F)).toAffine.Point → ℕ) (p ka m : ℕ),
      addOrderOf G = 7 ∧
      eddsaPublicKey G ka ≠ 0 ∧
      eddsaNoncePoint G (eddsaNonce H m) ≠ 0 ∧
      eddsaSignVerify G H xEnc p ka m ∧
      eddsaSignVerifyMod G H xEnc p 7 ka m := by
  rcases koblitz_gf8_order7_witness with ⟨F, hF, hDec, hChar, G, coordVal, _, h7, hord, _⟩
  let H : ℕ → ℕ := fun t => 2 * t + 1
  have hQa_ne : eddsaPublicKey G 3 ≠ 0 := by
    intro h0
    have hdvd : 7 ∣ 3 := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero h0
    exact absurd hdvd (by decide)
  have hR_ne : eddsaNoncePoint G (eddsaNonce H 1) ≠ 0 := by
    intro h0
    have hdvd : 7 ∣ 9 := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero h0
    exact absurd hdvd (by decide)
  let xEnc : (koblitzCurve (1 : F)).toAffine.Point → ℕ :=
    fun P => coordVal (weierstrassXCoord (koblitzCurve (1 : F)) P)
  exact ⟨F, hF, hDec, hChar, G, H, xEnc, 8, 3, 1, hord, hQa_ne, hR_ne,
    (eddsa_verify_koblitz (1 : F) G H xEnc 8 3 1).2,
    eddsa_verify_correct_mod h7 (eddsaNonce H 1)
      (eddsaChallenge xEnc 8 (eddsaNoncePoint G (eddsaNonce H 1)) (eddsaPublicKey G 3) 1) 3⟩

end Papers.arxiv_2505_23773
