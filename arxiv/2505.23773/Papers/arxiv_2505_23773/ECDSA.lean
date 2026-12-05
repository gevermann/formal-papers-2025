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
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# ECDSA Digital Signatures and Nonce-Reuse Key Recovery (`arXiv:2505.23773`, Section 2.3)

Formalizes the Elliptic Curve Digital Signature Algorithm (ECDSA) signing, verification,
correctness proof (`main.tex:347-432`, Equations `eq:ecdsa_1`–`eq:ecdsa_10`), algebraic private-key
recovery under nonce reuse (`main.tex:363`), and LightDSA's curve-form-agnostic instantiation
across prime-field Weierstrass, binary-field Koblitz, prime-field Edwards, and twisted Edwards
elliptic curves.

## Main definitions

* `Papers.arxiv_2505_23773.ecdsaPublicKey`: public key `Q_a = k_a • G` (`eq:ecdsa_1`).
* `Papers.arxiv_2505_23773.ecdsaNoncePoint`: ephemeral point `R = k_r • G` (`eq:ecdsa_2`).
* `Papers.arxiv_2505_23773.ecdsaSignR`, `ecdsaSignS`: ECDSA signature components `r = R_x` and
  `s = (m + r * k_a) * k_r⁻¹` in `ZMod n` (`eq:ecdsa_3_r`, `eq:ecdsa_3_s`).
* `Papers.arxiv_2505_23773.ecdsaVerifyU1`, `ecdsaVerifyU2`, `ecdsaVerifyPoint`, `ecdsaVerify`:
  verification points `u₁ = (m / s) • G`, `u₂ = (r / s) • Q_a`, `u₁ + u₂`, and coordinate check
  `(u₁ + u₂)_x = r` (`eq:ecdsa_4`–`eq:ecdsa_6`).

## Main results

* `Papers.arxiv_2505_23773.ecdsa_verify_point_eq`: `u₁ + u₂ = k_r • G = R`
  (`eq:ecdsa_6_2`–`eq:ecdsa_10`).
* `Papers.arxiv_2505_23773.ecdsa_verify_correct`: full ECDSA verification correctness
  `(u₁ + u₂)_x = r` (`eq:ecdsa_6`).
* `Papers.arxiv_2505_23773.ecdsa_nonce_point_ne_zero`: when `addOrderOf G = n` and
  `(k_r : ZMod n) ≠ 0`, the nonce point `R = k_r • G` is nonzero (hence affine).
* `Papers.arxiv_2505_23773.ecdsa_nonce_reuse_recovers_nonce` and
  `ecdsa_nonce_reuse_recovers_key`: exact algebraic recovery of the ephemeral nonce `k_r` and
  private key `k_a` when two distinct messages share the same nonce (`main.tex:363`).
* `Papers.arxiv_2505_23773.ecdsa_verify_weierstrass`, `ecdsa_verify_koblitz`,
  `ecdsa_verify_edwards`, `ecdsa_verify_twistedEdwards`, and `ecdsa_verifyPoint_map_addEquiv`:
  hybrid curve-form instantiations and birational transport across LightDSA's curve families.
-/

public section

namespace Papers.arxiv_2505_23773

/-! ### Part 1: Generic Abelian-Group ECDSA Definitions and Correctness -/

/-- ECDSA public key `Q_a = k_a • G` (`main.tex:353`, `eq:ecdsa_1`). -/
def ecdsaPublicKey {E : Type*} [AddCommGroup E] (G : E) (ka : ℕ) : E :=
  ka • G

/-- ECDSA ephemeral nonce point `R = k_r • G` (`main.tex:360`, `eq:ecdsa_2`). -/
def ecdsaNoncePoint {E : Type*} [AddCommGroup E] (G : E) (kr : ℕ) : E :=
  kr • G

/-- First ECDSA signature component `r = R_x = xCoord (k_r • G)` (`main.tex:369`,
`eq:ecdsa_3_r`). -/
def ecdsaSignR {E Coord : Type*} [AddCommGroup E] (xCoord : E → Coord) (G : E) (kr : ℕ) : Coord :=
  xCoord (ecdsaNoncePoint G kr)

/-- Second ECDSA signature component `s = (m + r * k_a) * k_r⁻¹` in `ZMod n` (`main.tex:374`,
`eq:ecdsa_3_s`), where `rScalar : ZMod n` is the reduction of `r` modulo the subgroup order `n`. -/
def ecdsaSignS {n : ℕ} (m rScalar : ZMod n) (ka kr : ℕ) : ZMod n :=
  (m + rScalar * (ka : ZMod n)) * (kr : ZMod n)⁻¹

/-- First ECDSA verification point `u₁ = (m * s⁻¹) • G` (`main.tex:381`, `eq:ecdsa_4`). -/
def ecdsaVerifyU1 {E : Type*} [AddCommGroup E] {n : ℕ} (G : E) (m s : ZMod n) : E :=
  (m * s⁻¹).val • G

/-- Second ECDSA verification point `u₂ = (r * s⁻¹) • Q_a` (`main.tex:386`, `eq:ecdsa_5`). -/
def ecdsaVerifyU2 {E : Type*} [AddCommGroup E] {n : ℕ} (Qa : E) (rScalar s : ZMod n) : E :=
  (rScalar * s⁻¹).val • Qa

/-- Sum of ECDSA verification points `u₁ + u₂` (`main.tex:393`, `eq:ecdsa_6`). -/
def ecdsaVerifyPoint {E : Type*} [AddCommGroup E] {n : ℕ} (G Qa : E) (m rScalar s : ZMod n) : E :=
  ecdsaVerifyU1 G m s + ecdsaVerifyU2 Qa rScalar s

/-- ECDSA verification predicate `(u₁ + u₂)_x = r` (`main.tex:393`, `eq:ecdsa_6`). -/
def ecdsaVerify {E Coord : Type*} [AddCommGroup E] {n : ℕ} (xCoord : E → Coord) (G Qa : E)
    (m : ZMod n) (r : Coord) (rScalar s : ZMod n) : Prop :=
  xCoord (ecdsaVerifyPoint G Qa m rScalar s) = r

/-- For any point `G` annihilated by `n`, natural scalar multiplication factors through `ZMod n`. -/
theorem smul_eq_zmod_val_smul {E : Type*} [AddCommGroup E] {n : ℕ} {G : E}
    (hG : n • G = 0) (k : ℕ) :
    k • G = (k : ZMod n).val • G := by
  have hdiv : k = n * (k / n) + k % n := (Nat.div_add_mod k n).symm
  calc k • G
      = (n * (k / n) + k % n) • G := by rw [← hdiv]
    _ = (k / n) • (n • G) + (k % n) • G := by rw [add_nsmul, mul_comm n, mul_nsmul']
    _ = (k % n) • G := by rw [hG, smul_zero, zero_add]
    _ = (k : ZMod n).val • G := by rw [ZMod.val_natCast]

/-- Addition of `ZMod n`-indexed scalar multiples of a point annihilated by `n`. -/
theorem zmod_val_smul_add {E : Type*} [AddCommGroup E] {n : ℕ} [NeZero n] {G : E}
    (hG : n • G = 0) (a b : ZMod n) :
    a.val • G + b.val • G = (a + b).val • G := by
  rw [← add_nsmul, smul_eq_zmod_val_smul hG (a.val + b.val)]
  simp [Nat.cast_add]

/-- Iterated `ZMod n`-indexed scalar multiplication of a point annihilated by `n`. -/
theorem zmod_val_smul_mul {E : Type*} [AddCommGroup E] {n : ℕ} [NeZero n] {G : E}
    (hG : n • G = 0) (a b : ZMod n) :
    a.val • (b.val • G) = (a * b).val • G := by
  rw [← mul_nsmul', smul_eq_zmod_val_smul hG (a.val * b.val)]
  simp [Nat.cast_mul]

/-- Scalar-field cancellation identity `m / s + (r / s) * k_a = k_r` in `ZMod n`
(`main.tex:406-428`, `eq:ecdsa_7`–`eq:ecdsa_10`). -/
theorem ecdsa_verify_scalar_eq {n : ℕ} [Fact n.Prime] (m rScalar : ZMod n) (ka kr : ℕ)
    (hkr : (kr : ZMod n) ≠ 0) (hs : ecdsaSignS m rScalar ka kr ≠ 0) :
    m * (ecdsaSignS m rScalar ka kr)⁻¹ +
      rScalar * (ecdsaSignS m rScalar ka kr)⁻¹ * (ka : ZMod n) = (kr : ZMod n) := by
  set s := ecdsaSignS m rScalar ka kr
  have hskr : s * (kr : ZMod n) = m + rScalar * (ka : ZMod n) := by
    simp only [s, ecdsaSignS]
    rw [mul_assoc, inv_mul_cancel₀ hkr, mul_one]
  calc m * s⁻¹ + rScalar * s⁻¹ * (ka : ZMod n)
      = (m + rScalar * (ka : ZMod n)) * s⁻¹ := by ring
    _ = (s * (kr : ZMod n)) * s⁻¹ := by rw [← hskr]
    _ = (kr : ZMod n) := by rw [mul_comm s, mul_assoc, mul_inv_cancel₀ hs, mul_one]

/-- ECDSA verification point identity `u₁ + u₂ = k_r • G = R` (`main.tex:398-429`,
`eq:ecdsa_6_2`–`eq:ecdsa_10`): in any abelian group `E` with `n • G = 0` (`n` prime), whenever
`(k_r : ZMod n) ≠ 0` and `s ≠ 0`, the verifier's sum `u₁ + u₂` recovers `R = k_r • G`. -/
theorem ecdsa_verify_point_eq {E : Type*} [AddCommGroup E] {n : ℕ} [Fact n.Prime] {G : E}
    (hG : n • G = 0) (m rScalar : ZMod n) (ka kr : ℕ)
    (hkr : (kr : ZMod n) ≠ 0) (hs : ecdsaSignS m rScalar ka kr ≠ 0) :
    ecdsaVerifyPoint G (ecdsaPublicKey G ka) m rScalar (ecdsaSignS m rScalar ka kr) =
      ecdsaNoncePoint G kr := by
  set s := ecdsaSignS m rScalar ka kr
  calc ecdsaVerifyPoint G (ecdsaPublicKey G ka) m rScalar s
      = (m * s⁻¹).val • G + (rScalar * s⁻¹).val • (ka • G) := rfl
    _ = (m * s⁻¹).val • G + (rScalar * s⁻¹).val • ((ka : ZMod n).val • G) := by
        rw [smul_eq_zmod_val_smul hG ka]
    _ = (m * s⁻¹).val • G + (rScalar * s⁻¹ * (ka : ZMod n)).val • G := by
        rw [zmod_val_smul_mul hG]
    _ = (m * s⁻¹ + rScalar * s⁻¹ * (ka : ZMod n)).val • G := by
        rw [zmod_val_smul_add hG]
    _ = (kr : ZMod n).val • G := by
        rw [ecdsa_verify_scalar_eq m rScalar ka kr hkr hs]
    _ = ecdsaNoncePoint G kr := (smul_eq_zmod_val_smul hG kr).symm

/-- Full ECDSA signature verification correctness `(u₁ + u₂)_x = r` (`main.tex:393`, `eq:ecdsa_6`)
for any coordinate projection `xCoord : E → Coord` and reduction `toScalar : Coord → ZMod n`. -/
theorem ecdsa_verify_correct {E Coord : Type*} [AddCommGroup E] {n : ℕ} [Fact n.Prime]
    (xCoord : E → Coord) (toScalar : Coord → ZMod n) {G : E} (hG : n • G = 0) (m : ZMod n)
    (ka kr : ℕ) (hkr : (kr : ZMod n) ≠ 0)
    (hs : ecdsaSignS m (toScalar (ecdsaSignR xCoord G kr)) ka kr ≠ 0) :
    ecdsaVerify xCoord G (ecdsaPublicKey G ka) m (ecdsaSignR xCoord G kr)
      (toScalar (ecdsaSignR xCoord G kr))
      (ecdsaSignS m (toScalar (ecdsaSignR xCoord G kr)) ka kr) := by
  unfold ecdsaVerify ecdsaSignR
  rw [ecdsa_verify_point_eq hG m (toScalar (xCoord (ecdsaNoncePoint G kr))) ka kr hkr hs]

/-- Reduced-scalar ECDSA verification check `toScalar (u₁ + u₂)_x = toScalar r` (standard
`x₁ mod n = r mod n` check). -/
theorem ecdsa_verify_reduced_correct {E Coord : Type*} [AddCommGroup E] {n : ℕ} [Fact n.Prime]
    (xCoord : E → Coord) (toScalar : Coord → ZMod n) {G : E} (hG : n • G = 0) (m : ZMod n)
    (ka kr : ℕ) (hkr : (kr : ZMod n) ≠ 0)
    (hs : ecdsaSignS m (toScalar (ecdsaSignR xCoord G kr)) ka kr ≠ 0) :
    toScalar (xCoord (ecdsaVerifyPoint G (ecdsaPublicKey G ka) m
      (toScalar (ecdsaSignR xCoord G kr))
      (ecdsaSignS m (toScalar (ecdsaSignR xCoord G kr)) ka kr))) =
      toScalar (ecdsaSignR xCoord G kr) :=
  congrArg toScalar (ecdsa_verify_correct xCoord toScalar hG m ka kr hkr hs)

/-- Whenever `G` has exact additive order `n` and `(k_r : ZMod n) ≠ 0`, the ephemeral nonce point
`R = k_r • G` is nonzero (hence affine on Weierstrass and Koblitz curves). -/
theorem ecdsa_nonce_point_ne_zero {E : Type*} [AddCommGroup E] {n : ℕ} {G : E}
    (hord : addOrderOf G = n) {kr : ℕ} (hkr : (kr : ZMod n) ≠ 0) :
    ecdsaNoncePoint G kr ≠ 0 := by
  intro hzero
  have hdvd : n ∣ kr := by
    rw [← hord]
    exact addOrderOf_dvd_of_nsmul_eq_zero hzero
  exact hkr ((ZMod.natCast_eq_zero_iff kr n).mpr hdvd)

/-! ### Part 2: Algebraic Private-Key Recovery Under ECDSA Nonce Reuse (`main.tex:363`) -/

/-- If two distinct message hashes `m₁ ≠ m₂` in `ZMod n` are signed with the same nonce `k_r`
(`(k_r : ZMod n) ≠ 0`), their signature scalars `s₁` and `s₂` are distinct (`main.tex:363`). -/
theorem ecdsa_nonce_reuse_s_ne {n : ℕ} [Fact n.Prime] {m₁ m₂ rScalar : ZMod n} {ka kr : ℕ}
    (hkr : (kr : ZMod n) ≠ 0) (hm : m₁ ≠ m₂) :
    ecdsaSignS m₁ rScalar ka kr ≠ ecdsaSignS m₂ rScalar ka kr := by
  intro heq
  apply hm
  have hsub : ecdsaSignS m₁ rScalar ka kr - ecdsaSignS m₂ rScalar ka kr = 0 := sub_eq_zero.mpr heq
  have hfac : (m₁ - m₂) * (kr : ZMod n)⁻¹ = 0 := by
    rw [← hsub]
    simp only [ecdsaSignS]
    ring
  have hinv : (kr : ZMod n)⁻¹ ≠ 0 := inv_ne_zero hkr
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hinv)

/-- Algebraic nonce recovery from ECDSA nonce reuse (`main.tex:363`): given two signatures with
the same nonzero nonce `k_r` on distinct messages `m₁ ≠ m₂`, the signature scalars satisfy
`s₁ ≠ s₂` and `(m₁ - m₂) * (s₁ - s₂)⁻¹ = k_r` in `ZMod n`. -/
theorem ecdsa_nonce_reuse_recovers_nonce {n : ℕ} [Fact n.Prime] {m₁ m₂ rScalar : ZMod n}
    {ka kr : ℕ} (hkr : (kr : ZMod n) ≠ 0) (hm : m₁ ≠ m₂) :
    ecdsaSignS m₁ rScalar ka kr ≠ ecdsaSignS m₂ rScalar ka kr ∧
      (m₁ - m₂) * (ecdsaSignS m₁ rScalar ka kr - ecdsaSignS m₂ rScalar ka kr)⁻¹ =
        (kr : ZMod n) := by
  refine ⟨ecdsa_nonce_reuse_s_ne hkr hm, ?_⟩
  have hdiff : ecdsaSignS m₁ rScalar ka kr - ecdsaSignS m₂ rScalar ka kr =
      (m₁ - m₂) * (kr : ZMod n)⁻¹ := by
    simp only [ecdsaSignS]
    ring
  have hm0 : m₁ - m₂ ≠ 0 := sub_ne_zero.mpr hm
  rw [hdiff, mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hm0, one_mul]

/-- Algebraic private-key recovery from ECDSA nonce reuse (`main.tex:363`): once the reused nonce
`k_r = (m₁ - m₂) * (s₁ - s₂)⁻¹` is recovered and `rScalar ≠ 0`, the attacker recovers the private
key `(s₁ * k_r - m₁) * rScalar⁻¹ = k_a` in `ZMod n`. -/
theorem ecdsa_nonce_reuse_recovers_key {n : ℕ} [Fact n.Prime] {m₁ m₂ rScalar : ZMod n}
    {ka kr : ℕ} (hkr : (kr : ZMod n) ≠ 0) (hr : rScalar ≠ 0) (hm : m₁ ≠ m₂) :
    (ecdsaSignS m₁ rScalar ka kr *
        ((m₁ - m₂) * (ecdsaSignS m₁ rScalar ka kr - ecdsaSignS m₂ rScalar ka kr)⁻¹) - m₁) *
      rScalar⁻¹ = (ka : ZMod n) := by
  rw [(ecdsa_nonce_reuse_recovers_nonce hkr hm).2]
  simp only [ecdsaSignS]
  rw [mul_assoc, inv_mul_cancel₀ hkr, mul_one, add_sub_cancel_left, mul_comm rScalar,
    mul_assoc, mul_inv_cancel₀ hr, mul_one]

/-- Single-fraction closed form of ECDSA nonce-reuse private-key recovery (`main.tex:363`):
`(s₁ * m₂ - s₂ * m₁) * (rScalar * (s₂ - s₁))⁻¹ = k_a` in `ZMod n`. -/
theorem ecdsa_nonce_reuse_recovers_key_closed {n : ℕ} [Fact n.Prime] {m₁ m₂ rScalar : ZMod n}
    {ka kr : ℕ} (hkr : (kr : ZMod n) ≠ 0) (hr : rScalar ≠ 0) (hm : m₁ ≠ m₂) :
    (ecdsaSignS m₁ rScalar ka kr * m₂ - ecdsaSignS m₂ rScalar ka kr * m₁) *
      (rScalar * (ecdsaSignS m₂ rScalar ka kr - ecdsaSignS m₁ rScalar ka kr))⁻¹ =
      (ka : ZMod n) := by
  set s₁ := ecdsaSignS m₁ rScalar ka kr
  set s₂ := ecdsaSignS m₂ rScalar ka kr
  have hsne : s₂ - s₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm (ecdsa_nonce_reuse_s_ne hkr hm))
  have hden : rScalar * (s₂ - s₁) ≠ 0 := mul_ne_zero hr hsne
  have hnum : s₁ * m₂ - s₂ * m₁ = (ka : ZMod n) * (rScalar * (s₂ - s₁)) := by
    simp only [s₁, s₂, ecdsaSignS]
    ring
  rw [hnum, mul_assoc, mul_inv_cancel₀ hden, mul_one]

/-- Exact integer private-key recovery from ECDSA nonce reuse when `k_a < n` (`main.tex:363`). -/
theorem ecdsa_nonce_reuse_recovers_key_nat {n : ℕ} [Fact n.Prime] {m₁ m₂ rScalar : ZMod n}
    {ka kr : ℕ} (hka : ka < n) (hkr : (kr : ZMod n) ≠ 0) (hr : rScalar ≠ 0) (hm : m₁ ≠ m₂) :
    ((ecdsaSignS m₁ rScalar ka kr * m₂ - ecdsaSignS m₂ rScalar ka kr * m₁) *
      (rScalar * (ecdsaSignS m₂ rScalar ka kr - ecdsaSignS m₁ rScalar ka kr))⁻¹).val = ka := by
  rw [ecdsa_nonce_reuse_recovers_key_closed hkr hr hm, ZMod.val_natCast_of_lt hka]

/-! ### Part 3: Hybrid Curve-Form Instantiations and Birational Transport -/

/-- Any additive group isomorphism `e : E₁ ≃+ E₂` transports ECDSA verification points verbatim:
`e (u₁ + u₂) = u₁' + u₂'`, capturing LightDSA's birational equivalence across curve forms. -/
theorem ecdsa_verifyPoint_map_addEquiv {E₁ E₂ : Type*} [AddCommGroup E₁] [AddCommGroup E₂]
    {n : ℕ} (e : E₁ ≃+ E₂) (G Qa : E₁) (m rScalar s : ZMod n) :
    e (ecdsaVerifyPoint G Qa m rScalar s) = ecdsaVerifyPoint (e G) (e Qa) m rScalar s := by
  simp only [ecdsaVerifyPoint, ecdsaVerifyU1, ecdsaVerifyU2, map_add, map_nsmul]

/-- Prime-field and general Weierstrass instantiation of ECDSA (`main.tex:106, 347-432`). -/
theorem ecdsa_verify_weierstrass {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F)
    {n : ℕ} [Fact n.Prime] (toScalar : F → ZMod n) {G : W.toAffine.Point} (hG : n • G = 0)
    (m : ZMod n) (ka kr : ℕ) (hkr : (kr : ZMod n) ≠ 0)
    (hs : ecdsaSignS m (toScalar (ecdsaSignR (weierstrassXCoord W) G kr)) ka kr ≠ 0) :
    ecdsaVerify (weierstrassXCoord W) G (ecdsaPublicKey G ka) m
      (ecdsaSignR (weierstrassXCoord W) G kr)
      (toScalar (ecdsaSignR (weierstrassXCoord W) G kr))
      (ecdsaSignS m (toScalar (ecdsaSignR (weierstrassXCoord W) G kr)) ka kr) :=
  ecdsa_verify_correct (weierstrassXCoord W) toScalar hG m ka kr hkr hs

/-- Binary-field Koblitz instantiation of ECDSA (`main.tex:110, 629-678`), simultaneously
certifying nonsingularity `(koblitzCurve a).IsElliptic` in characteristic `2` and verification
correctness. -/
theorem ecdsa_verify_koblitz {F : Type*} [Field F] [DecidableEq F] [CharP F 2] (a : F)
    {n : ℕ} [Fact n.Prime] (toScalar : F → ZMod n)
    {G : (koblitzCurve a).toAffine.Point} (hG : n • G = 0)
    (m : ZMod n) (ka kr : ℕ) (hkr : (kr : ZMod n) ≠ 0)
    (hs : ecdsaSignS m (toScalar (ecdsaSignR (weierstrassXCoord (koblitzCurve a)) G kr)) ka kr ≠
      0) :
    (koblitzCurve a).IsElliptic ∧
      ecdsaVerify (weierstrassXCoord (koblitzCurve a)) G (ecdsaPublicKey G ka) m
        (ecdsaSignR (weierstrassXCoord (koblitzCurve a)) G kr)
        (toScalar (ecdsaSignR (weierstrassXCoord (koblitzCurve a)) G kr))
        (ecdsaSignS m (toScalar (ecdsaSignR (weierstrassXCoord (koblitzCurve a)) G kr)) ka kr) :=
  ⟨koblitzCurve_isElliptic a,
    ecdsa_verify_weierstrass (koblitzCurve a) toScalar hG m ka kr hkr hs⟩

/-- Prime-field Edwards instantiation of ECDSA (`main.tex:93, 108, 679-798`). -/
theorem ecdsa_verify_edwards {F : Type*} [Field F] (E : EdwardsCurve F) (hd : ¬ IsSquare E.d)
    {n : ℕ} [Fact n.Prime] (toScalar : F → ZMod n) {G : EdwardsPoint E hd} (hG : n • G = 0)
    (m : ZMod n) (ka kr : ℕ) (hkr : (kr : ZMod n) ≠ 0)
    (hs : ecdsaSignS m (toScalar (ecdsaSignR EdwardsPoint.x G kr)) ka kr ≠ 0) :
    ecdsaVerify EdwardsPoint.x G (ecdsaPublicKey G ka) m
      (ecdsaSignR EdwardsPoint.x G kr)
      (toScalar (ecdsaSignR EdwardsPoint.x G kr))
      (ecdsaSignS m (toScalar (ecdsaSignR EdwardsPoint.x G kr)) ka kr) :=
  ecdsa_verify_correct EdwardsPoint.x toScalar hG m ka kr hkr hs

/-- Twisted Edwards instantiation of ECDSA (`main.tex:108, 679-798`). -/
theorem ecdsa_verify_twistedEdwards {F : Type*} [Field F] (T : TwistedEdwardsCurve F) {c : F}
    (hc : c ^ 2 = T.a) (hd : ¬ IsSquare T.d) {n : ℕ} [Fact n.Prime] (toScalar : F → ZMod n)
    {G : TwistedEdwardsPoint T hc hd} (hG : n • G = 0) (m : ZMod n) (ka kr : ℕ)
    (hkr : (kr : ZMod n) ≠ 0)
    (hs : ecdsaSignS m (toScalar (ecdsaSignR TwistedEdwardsPoint.x G kr)) ka kr ≠ 0) :
    ecdsaVerify TwistedEdwardsPoint.x G (ecdsaPublicKey G ka) m
      (ecdsaSignR TwistedEdwardsPoint.x G kr)
      (toScalar (ecdsaSignR TwistedEdwardsPoint.x G kr))
      (ecdsaSignS m (toScalar (ecdsaSignR TwistedEdwardsPoint.x G kr)) ka kr) :=
  ecdsa_verify_correct TwistedEdwardsPoint.x toScalar hG m ka kr hkr hs

/-- Birational transport of ECDSA verification points between a complete Edwards curve and its
corresponding Weierstrass curve (`edwardsPointEquivWeierstrass`). -/
theorem ecdsa_verifyPoint_edwardsEquivWeierstrass {F : Type*} [Field F] [DecidableEq F]
    (E : EdwardsCurve F) (h2 : (2 : F) ≠ 0) (hd : ¬ IsSquare E.d) {n : ℕ}
    (G Qa : EdwardsPoint E hd) (m rScalar s : ZMod n) :
    edwardsPointEquivWeierstrass E h2 hd (ecdsaVerifyPoint G Qa m rScalar s) =
      ecdsaVerifyPoint (edwardsPointEquivWeierstrass E h2 hd G)
        (edwardsPointEquivWeierstrass E h2 hd Qa) m rScalar s :=
  ecdsa_verifyPoint_map_addEquiv (edwardsPointEquivWeierstrass E h2 hd) G Qa m rScalar s

/-- Helper constructing a message pair `(m₁, m₂)` in `ZMod n` (`n` prime, `2 < n`) with
`m₁ ≠ m₂`, `m₁ ≠ 0`, `m₂ ≠ 0`, and `m₁ + rScalar ≠ 0` so that ECDSA signing yields `s₁ ≠ 0`. -/
private lemma exists_ecdsa_msgs {n : ℕ} [Fact n.Prime] (hn : 2 < n) (rScalar : ZMod n) :
    ∃ m₁ m₂ : ZMod n, m₁ ≠ 0 ∧ m₂ ≠ 0 ∧ m₁ ≠ m₂ ∧ m₁ + rScalar * (1 : ℕ) ≠ 0 := by
  have h1ne0 : (1 : ZMod n) ≠ 0 := one_ne_zero
  have h2ne0 : (2 : ZMod n) ≠ 0 := by
    intro h
    have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by simpa using h)
    have hle : n ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have h1ne2 : (1 : ZMod n) ≠ 2 := by
    intro h
    exact h1ne0 (by linear_combination -h)
  by_cases h : (1 : ZMod n) + rScalar * (1 : ℕ) = 0
  · refine ⟨2, 1, h2ne0, h1ne0, h1ne2.symm, ?_⟩
    have h2 : (2 : ZMod n) + rScalar * (1 : ℕ) = 1 := by
      calc (2 : ZMod n) + rScalar * (1 : ℕ)
          = 1 + ((1 : ZMod n) + rScalar * (1 : ℕ)) := by ring
        _ = 1 := by rw [h, add_zero]
    rw [h2]
    exact h1ne0
  · exact ⟨1, 2, h1ne0, h2ne0, h1ne2, h⟩

/-- Concrete non-degenerate ECDSA + nonce-reuse key-recovery witness on prime-field Weierstrass
curve `secp13k1` (`y² = x³ + 7` over `𝔽₁₃`, order `7`), using the standard `ZMod.val` coordinate
reduction modulo `7`. -/
theorem ecdsa_weierstrass_nonvacuity :
    ∃ (F : Type) (_ : Field F) (_ : DecidableEq F) (W : WeierstrassCurve F)
      (G : W.toAffine.Point) (toScalar : F → ZMod 7) (ka kr : ℕ) (m₁ m₂ : ZMod 7),
      W.IsElliptic ∧
      addOrderOf G = 7 ∧
      ka < 7 ∧ (ka : ZMod 7) ≠ 0 ∧ (kr : ZMod 7) ≠ 0 ∧
      m₁ ≠ 0 ∧ m₂ ≠ 0 ∧ m₁ ≠ m₂ ∧
      ecdsaNoncePoint G kr ≠ 0 ∧
      toScalar (ecdsaSignR (weierstrassXCoord W) G kr) ≠ 0 ∧
      ecdsaSignS m₁ (toScalar (ecdsaSignR (weierstrassXCoord W) G kr)) ka kr ≠ 0 ∧
      ecdsaVerify (weierstrassXCoord W) G (ecdsaPublicKey G ka) m₁
        (ecdsaSignR (weierstrassXCoord W) G kr)
        (toScalar (ecdsaSignR (weierstrassXCoord W) G kr))
        (ecdsaSignS m₁ (toScalar (ecdsaSignR (weierstrassXCoord W) G kr)) ka kr) ∧
      ((ecdsaSignS m₁ (toScalar (ecdsaSignR (weierstrassXCoord W) G kr)) ka kr * m₂ -
          ecdsaSignS m₂ (toScalar (ecdsaSignR (weierstrassXCoord W) G kr)) ka kr * m₁) *
        (toScalar (ecdsaSignR (weierstrassXCoord W) G kr) *
          (ecdsaSignS m₂ (toScalar (ecdsaSignR (weierstrassXCoord W) G kr)) ka kr -
            ecdsaSignS m₁ (toScalar (ecdsaSignR (weierstrassXCoord W) G kr)) ka kr))⁻¹).val =
        ka := by
  rcases secp13k1_order7_witness with ⟨F, hF, hDec, W, G, coordVal, hEll, _, h7, hord, h2x⟩
  have h1ne0 : (1 : ZMod 7) ≠ 0 := by decide
  have h2ne0 : (2 : ZMod 7) ≠ 0 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let toScalar : F → ZMod 7 := fun x => (coordVal x : ZMod 7)
  have hrS : toScalar (ecdsaSignR (weierstrassXCoord W) G 2) ≠ 0 := by
    intro h0
    have hdvd : 7 ∣ coordVal (weierstrassXCoord W ((2 : ℕ) • G)) :=
      (ZMod.natCast_eq_zero_iff _ 7).mp h0
    exact h2x (Nat.mod_eq_zero_of_dvd hdvd)
  rcases exists_ecdsa_msgs (n := 7) (by decide)
      (toScalar (ecdsaSignR (weierstrassXCoord W) G 2)) with ⟨m₁, m₂, hm1, hm2, hmne, hnum⟩
  have hs : ecdsaSignS m₁ (toScalar (ecdsaSignR (weierstrassXCoord W) G 2)) 1 2 ≠ 0 :=
    mul_ne_zero hnum (inv_ne_zero h2ne0)
  exact ⟨F, hF, hDec, W, G, toScalar, 1, 2, m₁, m₂, hEll, hord, by decide, h1ne0, h2ne0,
    hm1, hm2, hmne, ecdsa_nonce_point_ne_zero hord h2ne0, hrS, hs,
    ecdsa_verify_weierstrass W toScalar h7 m₁ 1 2 h2ne0 hs,
    ecdsa_nonce_reuse_recovers_key_nat (by decide) h2ne0 hrS hmne⟩

/-- Concrete non-degenerate ECDSA + nonce-reuse key-recovery witness on binary-field Koblitz
curve `y² + x y = x³ + x² + 1` over `𝔽₈` (order `7`), using the polynomial-basis encoding
`gf8ToNat` reduced modulo `7`. -/
theorem ecdsa_koblitz_nonvacuity :
    ∃ (F : Type) (_ : Field F) (_ : DecidableEq F) (_ : CharP F 2)
      (G : (koblitzCurve (1 : F)).toAffine.Point) (toScalar : F → ZMod 7)
      (ka kr : ℕ) (m₁ m₂ : ZMod 7),
      addOrderOf G = 7 ∧
      ka < 7 ∧ (ka : ZMod 7) ≠ 0 ∧ (kr : ZMod 7) ≠ 0 ∧
      m₁ ≠ 0 ∧ m₂ ≠ 0 ∧ m₁ ≠ m₂ ∧
      ecdsaNoncePoint G kr ≠ 0 ∧
      toScalar (ecdsaSignR (weierstrassXCoord (koblitzCurve (1 : F))) G kr) ≠ 0 ∧
      ecdsaSignS m₁ (toScalar (ecdsaSignR (weierstrassXCoord (koblitzCurve (1 : F))) G kr))
        ka kr ≠ 0 ∧
      ecdsaVerify (weierstrassXCoord (koblitzCurve (1 : F))) G (ecdsaPublicKey G ka) m₁
        (ecdsaSignR (weierstrassXCoord (koblitzCurve (1 : F))) G kr)
        (toScalar (ecdsaSignR (weierstrassXCoord (koblitzCurve (1 : F))) G kr))
        (ecdsaSignS m₁ (toScalar (ecdsaSignR (weierstrassXCoord (koblitzCurve (1 : F))) G kr))
          ka kr) := by
  rcases koblitz_gf8_order7_witness with ⟨F, hF, hDec, hChar, G, coordVal, _, h7, hord, h1x⟩
  have h1ne0 : (1 : ZMod 7) ≠ 0 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let toScalar : F → ZMod 7 := fun x => (coordVal x : ZMod 7)
  have hrS : toScalar (ecdsaSignR (weierstrassXCoord (koblitzCurve (1 : F))) G 1) ≠ 0 := by
    intro h0
    have hdvd : 7 ∣ coordVal (weierstrassXCoord (koblitzCurve (1 : F)) G) :=
      (ZMod.natCast_eq_zero_iff _ 7).mp (by simpa [toScalar, ecdsaSignR, ecdsaNoncePoint] using h0)
    exact h1x (Nat.mod_eq_zero_of_dvd hdvd)
  rcases exists_ecdsa_msgs (n := 7) (by decide)
      (toScalar (ecdsaSignR (weierstrassXCoord (koblitzCurve (1 : F))) G 1)) with
    ⟨m₁, m₂, hm1, hm2, hmne, hnum⟩
  have hs : ecdsaSignS m₁
      (toScalar (ecdsaSignR (weierstrassXCoord (koblitzCurve (1 : F))) G 1)) 1 1 ≠ 0 :=
    mul_ne_zero hnum (inv_ne_zero h1ne0)
  exact ⟨F, hF, hDec, hChar, G, toScalar, 1, 1, m₁, m₂, hord, by decide, h1ne0, h1ne0,
    hm1, hm2, hmne, ecdsa_nonce_point_ne_zero hord h1ne0, hrS, hs,
    (ecdsa_verify_koblitz (1 : F) toScalar h7 m₁ 1 1 h1ne0 hs).2⟩

/-- Concrete non-degenerate ECDSA witness on prime-field Edwards curve `edwards19`
(`x² + y² = 1 + 2 x² y²` over `𝔽₁₉`, order `5`) — LightDSA's hybrid ECDSA-on-Edwards mode. -/
theorem ecdsa_edwards_nonvacuity :
    ∃ (F : Type) (_ : Field F) (E : EdwardsCurve F) (hd : ¬ IsSquare E.d)
      (G : EdwardsPoint E hd) (toScalar : F → ZMod 5) (ka kr : ℕ) (m₁ m₂ : ZMod 5),
      addOrderOf G = 5 ∧
      ka < 5 ∧ (ka : ZMod 5) ≠ 0 ∧ (kr : ZMod 5) ≠ 0 ∧
      m₁ ≠ 0 ∧ m₂ ≠ 0 ∧ m₁ ≠ m₂ ∧
      ecdsaNoncePoint G kr ≠ 0 ∧
      toScalar (ecdsaSignR EdwardsPoint.x G kr) ≠ 0 ∧
      ecdsaSignS m₁ (toScalar (ecdsaSignR EdwardsPoint.x G kr)) ka kr ≠ 0 ∧
      ecdsaVerify EdwardsPoint.x G (ecdsaPublicKey G ka) m₁
        (ecdsaSignR EdwardsPoint.x G kr)
        (toScalar (ecdsaSignR EdwardsPoint.x G kr))
        (ecdsaSignS m₁ (toScalar (ecdsaSignR EdwardsPoint.x G kr)) ka kr) := by
  rcases edwards19_order5_witness with ⟨F, hF, E, hd, G, coordVal, _, h5, hord, h1x⟩
  have h1ne0 : (1 : ZMod 5) ≠ 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let toScalar : F → ZMod 5 := fun x => (coordVal x : ZMod 5)
  have hrS : toScalar (ecdsaSignR EdwardsPoint.x G 1) ≠ 0 := by
    intro h0
    have hdvd : 5 ∣ coordVal G.x :=
      (ZMod.natCast_eq_zero_iff _ 5).mp (by simpa [toScalar, ecdsaSignR, ecdsaNoncePoint] using h0)
    exact h1x (Nat.mod_eq_zero_of_dvd hdvd)
  rcases exists_ecdsa_msgs (n := 5) (by decide) (toScalar (ecdsaSignR EdwardsPoint.x G 1)) with
    ⟨m₁, m₂, hm1, hm2, hmne, hnum⟩
  have hs : ecdsaSignS m₁ (toScalar (ecdsaSignR EdwardsPoint.x G 1)) 1 1 ≠ 0 :=
    mul_ne_zero hnum (inv_ne_zero h1ne0)
  exact ⟨F, hF, E, hd, G, toScalar, 1, 1, m₁, m₂, hord, by decide, h1ne0, h1ne0,
    hm1, hm2, hmne, ecdsa_nonce_point_ne_zero hord h1ne0, hrS, hs,
    ecdsa_verify_edwards E hd toScalar h5 m₁ 1 1 h1ne0 hs⟩

/-- Concrete non-degenerate ECDSA witness on twisted Edwards curve `twistedEdwards13`
(`-x² + y² = 1 + 7 x² y²` over `𝔽₁₃`, order `3`). -/
theorem ecdsa_twistedEdwards_nonvacuity :
    ∃ (F : Type) (_ : Field F) (T : TwistedEdwardsCurve F) (c : F) (hc : c ^ 2 = T.a)
      (hd : ¬ IsSquare T.d) (G : TwistedEdwardsPoint T hc hd) (toScalar : F → ZMod 3)
      (ka kr : ℕ) (m₁ m₂ : ZMod 3),
      addOrderOf G = 3 ∧
      ka < 3 ∧ (ka : ZMod 3) ≠ 0 ∧ (kr : ZMod 3) ≠ 0 ∧
      m₁ ≠ 0 ∧ m₂ ≠ 0 ∧ m₁ ≠ m₂ ∧
      ecdsaNoncePoint G kr ≠ 0 ∧
      toScalar (ecdsaSignR TwistedEdwardsPoint.x G kr) ≠ 0 ∧
      ecdsaSignS m₁ (toScalar (ecdsaSignR TwistedEdwardsPoint.x G kr)) ka kr ≠ 0 ∧
      ecdsaVerify TwistedEdwardsPoint.x G (ecdsaPublicKey G ka) m₁
        (ecdsaSignR TwistedEdwardsPoint.x G kr)
        (toScalar (ecdsaSignR TwistedEdwardsPoint.x G kr))
        (ecdsaSignS m₁ (toScalar (ecdsaSignR TwistedEdwardsPoint.x G kr)) ka kr) := by
  rcases twistedEdwards13_order3_witness with ⟨F, hF, T, c, hc, hd, G, coordVal, _, h3, hord, h2x⟩
  have h1ne0 : (1 : ZMod 3) ≠ 0 := by decide
  have h2ne0 : (2 : ZMod 3) ≠ 0 := by decide
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let toScalar : F → ZMod 3 := fun x => (coordVal x : ZMod 3)
  have hrS : toScalar (ecdsaSignR TwistedEdwardsPoint.x G 2) ≠ 0 := by
    intro h0
    have hdvd : 3 ∣ coordVal ((2 : ℕ) • G).x :=
      (ZMod.natCast_eq_zero_iff _ 3).mp h0
    exact h2x (Nat.mod_eq_zero_of_dvd hdvd)
  rcases exists_ecdsa_msgs (n := 3) (by decide)
      (toScalar (ecdsaSignR TwistedEdwardsPoint.x G 2)) with ⟨m₁, m₂, hm1, hm2, hmne, hnum⟩
  have hs : ecdsaSignS m₁ (toScalar (ecdsaSignR TwistedEdwardsPoint.x G 2)) 1 2 ≠ 0 :=
    mul_ne_zero hnum (inv_ne_zero h2ne0)
  exact ⟨F, hF, T, c, hc, hd, G, toScalar, 1, 2, m₁, m₂, hord, by decide, h1ne0, h2ne0,
    hm1, hm2, hmne, ecdsa_nonce_point_ne_zero hord h2ne0, hrS, hs,
    ecdsa_verify_twistedEdwards T hc hd toScalar h3 m₁ 1 2 h2ne0 hs⟩

end Papers.arxiv_2505_23773
