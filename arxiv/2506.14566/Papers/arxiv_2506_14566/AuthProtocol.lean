module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nouha Oualha, "Anonymous Authentication
   using Attribute-based Encryption", arXiv:2506.14566, https://arxiv.org/abs/2506.14566.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Game
public import Papers.arxiv_2506_14566.ABKEM
public import Papers.arxiv_2506_14566.Defs
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Ring

/-!
# Anonymous Authentication Protocol, Section 4.4 Discrepancy & Repair, and Section 5.2 Analysis

This module formalizes the proposed CP-ABKEM*-based anonymous authentication protocol and its
key-confirmation variant (Section 4.4, `main.tex:165-199`), together with the security properties
analyzed in Section 5.2 (`main.tex:206-215`):

* **Section 4.4 key-agreement discrepancy & counterexample (`main.tex:178`)**: Section 4.4
  defines the user's Diffie–Hellman partial key as `B = g₂ ^ b` (`b • g₂ ∈ G₂`) while the server
  encapsulates `K = mpk₂ ^ s = e(g₁, g₂) ^ (a * s) ∈ G_T` and asserts that both parties agree on
  `K_DH = K ^ b = B ^ s`. In general pairings `b • K ∈ G_T` and `s • (b • g₂) ∈ G₂` lie in
  different groups; even when `G₁ = G₂ = G_T = ZMod p` with `e(x, y) = x * y`, they differ
  whenever `(a - 1) * s * b ≠ 0` (`literal_keyAgreement_ne_of_ne_one`, concrete counterexample
  `literal_keyAgreement_false` over `ZMod 5`). Furthermore, computing `b • z = s • (b • g₂)` from
  the public ciphertext element `z = s • g₂` would bypass attribute authorization completely
  (`public_z_bypass_breaks_auth`).
* **Sharp repair (`B = mpk₂ ^ b = b • mpk₂ ∈ G_T`)**: setting `B = b • mpk₂ ∈ G_T` (using the
  public master key component `mpk₂`) restores exact key agreement
  `b • K = s • B = (a * s * b) • g_T` (`repaired_keyAgreement_correct`), exact key-confirmation
  verification (`keyConfirmation_correct`), and algebraic equivalence between unauthorized DH
  key recovery and ABKEM key recovery (`unauthorized_dhKey_recovers_abkemKey`).
* **Section 5.2 security properties**:
  * Standalone server-impersonation / MITM attack proving that standalone execution without TLS
    authenticates only the user and not the server (`standalone_mitm_server_impersonation`,
    `main.tex:207, 209`).
  * MITM service-provider redirect binding via `ID_SP` in the MAC transcript
    (`mitm_redirect_distinct_transcript`, `main.tex:198, 211`).
  * Replay freshness bounds showing that freshly sampled server and user Diffie–Hellman partial
    keys collide with probability `1 / q` (`server_challenge_collision_prob`,
    `user_partialKey_collision_prob`, `replay_transcript_distinct_of_ne`, `main.tex:211`).

## Main definitions

* `Papers.arxiv_2506_14566.zmodPairingParams`: concrete prime-order pairing over `ZMod p`.
* `Papers.arxiv_2506_14566.userPartialKey`, `userSharedKey`, `serverSharedKey`: repaired
  ECDHE-over-ABKEM* key-agreement operations in `GT`.
* `Papers.arxiv_2506_14566.KeyConfirmScheme`, `AuthTranscript`, `userKeyConfirmResponse`,
  `serverVerifyKeyConfirm`: key-confirmation protocol variant (Section 4.4, `main.tex:188-198`).

## Main results

* `Papers.arxiv_2506_14566.literal_keyAgreement_ne_of_ne_one`,
  `Papers.arxiv_2506_14566.literal_keyAgreement_false`: general disproof and concrete `ZMod 5`
  counterexample to the literal Section 4.4 (`main.tex:178`) equation `K ^ b = (g₂ ^ b) ^ s`.
* `Papers.arxiv_2506_14566.repaired_keyAgreement_correct`,
  `Papers.arxiv_2506_14566.keyConfirmation_correct`: correctness of the repaired protocol and
  its key-confirmation variant.
* `Papers.arxiv_2506_14566.unauthorized_dhKey_recovers_abkemKey`: authorization reduction to
  ABKEM key recovery.
* `Papers.arxiv_2506_14566.standalone_mitm_server_impersonation`: standalone server
  impersonation without TLS (Section 5.2, `main.tex:207, 209`).
* `Papers.arxiv_2506_14566.server_challenge_collision_prob`,
  `Papers.arxiv_2506_14566.user_partialKey_collision_prob`: `1 / q` nonce-collision bounds
  underlying replay resistance (Section 5.2, `main.tex:211`).
-/

public section

namespace Papers.arxiv_2506_14566

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-! ### Concrete Prime-Order Pairing & Section 4.4 (`main.tex:178`) Counterexample -/

/-- Concrete prime-order bilinear pairing on `G₁ = G₂ = GT = ZMod p` with `e(x, y) = x * y` and
generators `g₁ = g₂ = 1`. Used for both the Section 4.4 counterexample and non-vacuity witnesses. -/
@[expose] def zmodPairingParams (p : ℕ) [Fact p.Prime] {Attr : Type*}
    (hash : Attr → ZMod p) :
    BilinearPairingParams p (ZMod p) (ZMod p) (ZMod p) Attr where
  pair := LinearMap.mul (ZMod p) (ZMod p)
  g₁ := 1
  g₂ := 1
  hash := hash
  pair_generators_ne_zero := by simp

/-- On `zmodPairingParams p hash`, the target generator `gT` is `1 : ZMod p`. -/
@[simp] theorem zmodPairingParams_gT (p : ℕ) [Fact p.Prime] {Attr : Type*}
    (hash : Attr → ZMod p) :
    (zmodPairingParams p hash).gT = 1 := by
  rw [BilinearPairingParams.gT_eq_pair]
  simp [zmodPairingParams]

/-- **Literal Section 4.4 Key-Agreement Discrepancy** (`main.tex:178`): even when `G₁ = G₂ = G_T`
(`zmodPairingParams p hash`) so that `b_eph • K` and `s • (b_eph • g₂)` share the same carrier,
they agree if and only if `(a - 1) * s * b_eph = 0`. In particular, whenever `a ≠ 1`, `s ≠ 0`,
and `b_eph ≠ 0`, the literal Section 4.4 equation `K ^ b = (g₂ ^ b) ^ s` fails. -/
theorem literal_keyAgreement_iff_eq {p n tailDim : ℕ} [Fact p.Prime] {Attr : Type*}
    (hash : Attr → ZMod p) (msp : LabeledMSP p Attr n tailDim)
    (a b₀ s bEph : ZMod p) (v : Fin tailDim → ZMod p) (rVec : Fin n → ZMod p) :
    let params := zmodPairingParams p hash
    let (mpk, _) := setup params a b₀
    let res := keyEncapStar params mpk msp s v rVec
    let bLit := bEph • params.g₂
    bEph • res.key = s • bLit ↔ (a - 1) * s * bEph = 0 := by
  dsimp only
  rw [keyEncapStar_key, setup_mpk₂, zmodPairingParams_gT]
  dsimp only [zmodPairingParams]
  simp only [smul_eq_mul, mul_one]
  constructor
  · intro h
    have hsub : bEph * (s * a) - s * bEph = 0 := sub_eq_zero.mpr h
    calc
      (a - 1) * s * bEph = bEph * (s * a) - s * bEph := by ring
      _ = 0 := hsub
  · intro h
    apply eq_of_sub_eq_zero
    calc
      bEph * (s * a) - s * bEph = (a - 1) * s * bEph := by ring
      _ = 0 := h

/-- Whenever `a ≠ 1`, `s ≠ 0`, and `bEph ≠ 0` in `ZMod p` (`p` prime), the literal Section 4.4
key-agreement equation `bEph • K = s • (bEph • g₂)` is false. -/
theorem literal_keyAgreement_ne_of_ne_one {p n tailDim : ℕ} [Fact p.Prime] {Attr : Type*}
    (hash : Attr → ZMod p) (msp : LabeledMSP p Attr n tailDim)
    (a b₀ s bEph : ZMod p) (v : Fin tailDim → ZMod p) (rVec : Fin n → ZMod p)
    (ha : a ≠ 1) (hs : s ≠ 0) (hb : bEph ≠ 0) :
    let params := zmodPairingParams p hash
    let (mpk, _) := setup params a b₀
    let res := keyEncapStar params mpk msp s v rVec
    bEph • res.key ≠ s • (bEph • params.g₂) := by
  dsimp only
  intro h
  have hzero := (literal_keyAgreement_iff_eq hash msp a b₀ s bEph v rVec).mp h
  have hne : (a - 1) * s * bEph ≠ 0 := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ha) hs) hb
  exact hne hzero

/-- **Concrete Counterexample to Literal Section 4.4 Key Agreement** (`main.tex:178`):
in `ZMod 5` (prime order `5`) with an authorized single-attribute user `S = {0}` satisfying
`MonotoneFormula.attr 0`, `a = 2`, `b₀ = 1`, `r = 3`, `s = 1`, and `b_eph = 1`, decapsulation
succeeds (`keyDecap = some K`), yet `b_eph • K ≠ s • (b_eph • g₂)`. -/
theorem literal_keyAgreement_false :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let params := zmodPairingParams 5 (fun _ : Fin 2 => (2 : ZMod 5))
    let msp := (MonotoneFormula.attr (0 : Fin 2)).toLabeledMSP 5
    let (mpk, msk) := setup params 2 1
    let sk := keyGen params mpk msk ({0} : Finset (Fin 2)) 3
    let res := keyEncapStar params mpk msp 1 Fin.elim0 (fun _ => 1)
    keyDecap params msp res.ciphertext sk = some res.key ∧
      (1 : ZMod 5) • res.key ≠ (1 : ZMod 5) • ((1 : ZMod 5) • params.g₂) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hsat :
      ((MonotoneFormula.attr (0 : Fin 2)).toLabeledMSP 5).Satisfies ({0} : Finset (Fin 2)) :=
    (MonotoneFormula.toLabeledMSP_satisfies_iff _ _).mpr (by simp [MonotoneFormula.eval_attr])
  refine ⟨keyDecap_keyEncapStar_eq_some _ _ 2 1 3 1 Fin.elim0 (fun _ => 1) hsat, ?_⟩
  exact literal_keyAgreement_ne_of_ne_one (fun _ : Fin 2 => (2 : ZMod 5)) _ 2 1 1 1
    Fin.elim0 (fun _ => 1) (by decide) (by decide) (by decide)

/-- **Why Computing `b_eph • z` Breaks Authorization**: for any pairing parameters and any
encapsulation `res`, an arbitrary adversary with no secret keys can compute
`b_eph • res.ciphertext.z` directly from the public ciphertext `z = s • g₂`, matching
`s • (b_eph • g₂)` even when `keyDecap` returns `none` on the empty attribute set. -/
theorem public_z_bypass_breaks_auth {p n tailDim : ℕ} [Fact p.Prime] {G₁ G₂ GT Attr : Type*}
    [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup GT]
    [Module (ZMod p) G₁] [Module (ZMod p) G₂] [Module (ZMod p) GT]
    (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (msp : LabeledMSP p Attr n tailDim)
    (a b₀ r s bEph : ZMod p) (v : Fin tailDim → ZMod p) (rVec : Fin n → ZMod p) :
    let (mpk, msk) := setup params a b₀
    let res := keyEncapStar params mpk msp s v rVec
    let skEmpty := keyGen params mpk msk ∅ r
    keyDecap params msp res.ciphertext skEmpty = none ∧
      bEph • res.ciphertext.z = s • (bEph • params.g₂) := by
  refine ⟨keyDecap_eq_none_of_not_satisfies params msp _ _ msp.not_satisfies_empty, ?_⟩
  simp only [keyEncapStar_ciphertext_z, smul_smul, mul_comm bEph s]

/-! ### Repaired Section 4.4 Anonymous Authentication Protocol (`B = b • mpk₂ ∈ G_T`) -/

section RepairedProtocol

variable {p : ℕ} {G₁ G₂ GT Attr : Type*}
  [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup GT]
  [Module (ZMod p) G₁] [Module (ZMod p) G₂] [Module (ZMod p) GT]

/-- Repaired user ephemeral Diffie–Hellman partial key `B = b • mpk₂ = e(g₁, g₂) ^ (a * b) ∈ G_T`
(repair of Section 4.4, `main.tex:178`). -/
@[expose] def userPartialKey (mpk : MasterPublicKey G₁ GT) (bEph : ZMod p) : GT :=
  bEph • mpk.mpk₂

/-- User-side shared Diffie–Hellman key `K_DH^U = b • K ∈ G_T` computed from decapsulated `K`. -/
@[expose] def userSharedKey (K : GT) (bEph : ZMod p) : GT :=
  bEph • K

/-- Server-side shared Diffie–Hellman key `K_DH^S = s • B ∈ G_T` computed from retained `s`
(from `KeyEncap*`) and user partial key `B`. -/
@[expose] def serverSharedKey (s : ZMod p) (B : GT) : GT :=
  s • B

/-- Under `setup params a b₀`, the user partial key `B` equals `(b_eph * a) • g_T`. -/
theorem userPartialKey_setup (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (a b₀ bEph : ZMod p) :
    userPartialKey (setup params a b₀).1 bEph = (bEph * a) • params.gT := by
  simp only [userPartialKey, setup_mpk₂, smul_smul]

omit [AddCommGroup G₁] [Module (ZMod p) G₁] in
/-- The server's shared key on `userPartialKey mpk b_eph` equals `(s * b_eph) • mpk₂`. -/
theorem serverSharedKey_userPartialKey (mpk : MasterPublicKey G₁ GT) (s bEph : ZMod p) :
    serverSharedKey s (userPartialKey mpk bEph) = (s * bEph) • mpk.mpk₂ := by
  simp only [serverSharedKey, userPartialKey, smul_smul]

/-- Under `setup params a b₀`, the server's shared key on `userPartialKey` equals
`(a * s * b_eph) • g_T`. -/
theorem serverSharedKey_userPartialKey_setup (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (a b₀ s bEph : ZMod p) :
    serverSharedKey s (userPartialKey (setup params a b₀).1 bEph) =
      (a * s * bEph) • params.gT := by
  rw [serverSharedKey_userPartialKey, setup_mpk₂, smul_smul]
  congr 1; ring

/-- Basic user response in the repaired Section 4.4 anonymous authentication protocol
(Figure 2, `main.tex:178`): decapsulates `C_P` with `sk`; on `some K`, returns `(B, K_DH^U)`. -/
noncomputable def userBasicAuth {n tailDim : ℕ}
    (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (mpk : MasterPublicKey G₁ GT) (msp : LabeledMSP p Attr n tailDim)
    (ct : Ciphertext G₁ G₂ n) (sk : UserSecretKey G₁ G₂ Attr) (bEph : ZMod p) :
    Option (GT × GT) :=
  (keyDecap params msp ct sk).map fun K => (userPartialKey mpk bEph, userSharedKey K bEph)

/-- **Repaired Section 4.4 Key-Agreement Correctness** (Figure 2, `main.tex:178`):
whenever the user's attribute set `S` satisfies `msp`, both parties compute the exact same
shared Diffie–Hellman key `K_DH = (a * s * b_eph) • e(g₁, g₂)`. -/
theorem repaired_keyAgreement_correct {n tailDim : ℕ}
    (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (msp : LabeledMSP p Attr n tailDim)
    (a b₀ r s bEph : ZMod p) (v : Fin tailDim → ZMod p) (rVec : Fin n → ZMod p)
    {S : Finset Attr} (hS : msp.Satisfies S) :
    let (mpk, msk) := setup params a b₀
    let sk := keyGen params mpk msk S r
    let res := keyEncapStar params mpk msp s v rVec
    let B := userPartialKey mpk bEph
    let kShared := (a * s * bEph) • params.gT
    userBasicAuth params mpk msp res.ciphertext sk bEph = some (B, kShared) ∧
      serverSharedKey res.secret B = kShared := by
  dsimp only [userBasicAuth]
  have hdecap :
      keyDecap params msp
          (keyEncapStar params (setup params a b₀).1 msp s v rVec).ciphertext
          (keyGen params (setup params a b₀).1 (setup params a b₀).2 S r) =
        some (keyEncapStar params (setup params a b₀).1 msp s v rVec).key :=
    keyDecap_keyEncapStar_eq_some params msp a b₀ r s v rVec hS
  rw [hdecap]
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
  constructor
  · simp only [userSharedKey, keyEncapStar_key, setup_mpk₂, smul_smul]
    congr 1; ring
  · rw [keyEncapStar_secret, serverSharedKey_userPartialKey_setup]

/-- Unauthorized users (`¬ msp.Satisfies S`) cannot produce a valid honest response in the
basic authentication protocol. -/
theorem repaired_userBasicAuth_rejects_unauthorized {n tailDim : ℕ}
    (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (mpk : MasterPublicKey G₁ GT) (msp : LabeledMSP p Attr n tailDim)
    (ct : Ciphertext G₁ G₂ n) (sk : UserSecretKey G₁ G₂ Attr) (bEph : ZMod p)
    (hnot : ¬ msp.Satisfies sk.attrs) :
    userBasicAuth params mpk msp ct sk bEph = none := by
  simp only [userBasicAuth, keyDecap_eq_none_of_not_satisfies params msp ct sk hnot,
    Option.map_none]

/-! ### Section 4.4 (`main.tex:188-198`): Key Confirmation Variant (KDF + MAC) -/

/-- Transcript authenticated by the key-confirmation MAC (Section 4.4, `main.tex:198`):
binds the server's encapsulation ciphertext `C_P`, the user's partial key `B`, and the
service provider identity `ID_SP`. -/
@[ext] structure AuthTranscript (G₁ G₂ GT : Type*) (n : ℕ) (SPId : Type*) where
  /-- Server's ABKEM ciphertext `C_P` (carrying `z = s • g₂` and policy encapsulation). -/
  ciphertext : Ciphertext G₁ G₂ n
  /-- User's Diffie–Hellman partial key `B = b • mpk₂`. -/
  userShare : GT
  /-- Service provider identity `ID_SP`. -/
  spId : SPId

/-- Key-derivation and message-authentication primitives for the key-confirmation variant
(Section 4.4, Figure 3, `main.tex:198`): `K_d = kdf(K_DH)` and `m = mac(K_d, transcript)`. -/
structure KeyConfirmScheme (GT SessKey Msg Tag : Type*) where
  /-- Key Derivation Function `KDF : G_T → SessKey`. -/
  kdf : GT → SessKey
  /-- Message Authentication Code `MAC : SessKey → Msg → Tag`. -/
  mac : SessKey → Msg → Tag
  /-- MAC verification predicate `Verify : SessKey → Msg → Tag → Bool`. -/
  verify : SessKey → Msg → Tag → Bool
  /-- Soundness of MAC verification on honestly generated tags. -/
  verify_mac : ∀ k msg, verify k msg (mac k msg) = true

/-- User response in the key-confirmation variant (Section 4.4, Figure 3, `main.tex:198`):
decapsulates `K`, computes `B = b • mpk₂`, `K_DH = b • K`, `K_d = kdf K_DH`, and digest
`m = mac K_d ⟨ct, B, idSP⟩`, returning `(B, m, K_d)`. -/
noncomputable def userKeyConfirmResponse {n tailDim : ℕ} {SessKey Tag SPId : Type*}
    (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (kc : KeyConfirmScheme GT SessKey (AuthTranscript G₁ G₂ GT n SPId) Tag)
    (mpk : MasterPublicKey G₁ GT) (msp : LabeledMSP p Attr n tailDim)
    (ct : Ciphertext G₁ G₂ n) (idSP : SPId)
    (sk : UserSecretKey G₁ G₂ Attr) (bEph : ZMod p) :
    Option (GT × Tag × SessKey) :=
  (userBasicAuth params mpk msp ct sk bEph).map fun (B, kDH) =>
    let kDerived := kc.kdf kDH
    let tag := kc.mac kDerived ⟨ct, B, idSP⟩
    (B, tag, kDerived)

/-- Server-side key-confirmation verification (Section 4.4, Figure 3, `main.tex:198`):
recomputes `K_DH^S = s • B`, derives `K_d^S = kdf K_DH^S`, and verifies `tag` against
`⟨ct, B, idSP⟩`. -/
@[expose] def serverVerifyKeyConfirm {n : ℕ} {SessKey Tag SPId : Type*}
    (kc : KeyConfirmScheme GT SessKey (AuthTranscript G₁ G₂ GT n SPId) Tag)
    (s : ZMod p) (ct : Ciphertext G₁ G₂ n) (idSP : SPId) (B : GT) (tag : Tag) : Bool :=
  kc.verify (kc.kdf (serverSharedKey s B)) ⟨ct, B, idSP⟩ tag

/-- **Key-Confirmation Protocol Correctness** (Section 4.4, Figure 3, `main.tex:188-198`):
for every authorized user (`msp.Satisfies S`), the user produces `(B, tag, K_d)` with
`K_d = kdf((a * s * b_eph) • g_T)` and the server accepts `(B, tag)` with the exact same
derived session key. -/
theorem keyConfirmation_correct {n tailDim : ℕ} {SessKey Tag SPId : Type*}
    (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (kc : KeyConfirmScheme GT SessKey (AuthTranscript G₁ G₂ GT n SPId) Tag)
    (msp : LabeledMSP p Attr n tailDim) (idSP : SPId)
    (a b₀ r s bEph : ZMod p) (v : Fin tailDim → ZMod p) (rVec : Fin n → ZMod p)
    {S : Finset Attr} (hS : msp.Satisfies S) :
    let (mpk, msk) := setup params a b₀
    let sk := keyGen params mpk msk S r
    let res := keyEncapStar params mpk msp s v rVec
    let B := userPartialKey mpk bEph
    let kDerived := kc.kdf ((a * s * bEph) • params.gT)
    let tag := kc.mac kDerived ⟨res.ciphertext, B, idSP⟩
    userKeyConfirmResponse params kc mpk msp res.ciphertext idSP sk bEph =
        some (B, tag, kDerived) ∧
      serverVerifyKeyConfirm kc res.secret res.ciphertext idSP B tag = true ∧
      kc.kdf (serverSharedKey res.secret B) = kDerived := by
  obtain ⟨huser, hsrv⟩ :=
    repaired_keyAgreement_correct params msp a b₀ r s bEph v rVec hS
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [userKeyConfirmResponse]
    rw [huser]
    rfl
  · dsimp only [serverVerifyKeyConfirm]
    rw [hsrv]
    exact kc.verify_mac _ _
  · exact hsrv ▸ rfl

/-! ### Section 5.2 (`main.tex:206-215`): Authorization, Standalone MITM & Replay Resistance -/

/-- **Authorization Reduction to ABKEM Key Recovery** (Section 4.1 & Section 5.2,
`main.tex:131, 207`): for prime order `p`, any adversary choosing a nonzero ephemeral exponent
`b_eph ≠ 0` and producing `K_cand = serverSharedKey s (userPartialKey mpk b_eph)` can invert
`b_eph` to recover the ABKEM encapsulated key `K = res.key` directly. Together with
`abkem_unauthorized_advantage_le_dbdh`, unauthorized users cannot compute the shared DH key
under DBDH. -/
theorem unauthorized_dhKey_recovers_abkemKey {n tailDim : ℕ} [Fact p.Prime]
    (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (mpk : MasterPublicKey G₁ GT) (msp : LabeledMSP p Attr n tailDim)
    (s bEph : ZMod p) (v : Fin tailDim → ZMod p) (rVec : Fin n → ZMod p)
    (hb : bEph ≠ 0) (kCand : GT)
    (hmatch : kCand = serverSharedKey s (userPartialKey mpk bEph)) :
    bEph⁻¹ • kCand = (keyEncapStar params mpk msp s v rVec).key := by
  rw [hmatch, serverSharedKey, userPartialKey, keyEncapStar_key, smul_smul, smul_smul]
  congr 1
  calc
    bEph⁻¹ * s * bEph = (bEph⁻¹ * bEph) * s := by ring
    _ = s := by rw [inv_mul_cancel₀ hb, one_mul]

/-- **Standalone Server-Impersonation / MITM Attack** (Section 5.2, `main.tex:207, 209`):
proving the paper's explicit caveat that standalone execution (without TLS server authentication
or a SIGMA-style extension) authenticates only the user and not the server. Any rogue server
knowing only the public `mpk` and `msp` can choose its own fresh `(s', v', rVec')`, encapsulate
via `keyEncapStar`, interact with an honest authorized user, share the exact derived session key
`K_d'`, and pass `serverVerifyKeyConfirm`. -/
theorem standalone_mitm_server_impersonation {n tailDim : ℕ} {SessKey Tag SPId : Type*}
    (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (kc : KeyConfirmScheme GT SessKey (AuthTranscript G₁ G₂ GT n SPId) Tag)
    (msp : LabeledMSP p Attr n tailDim) (idSP : SPId)
    (a b₀ r sRogue bEph : ZMod p)
    (vRogue : Fin tailDim → ZMod p) (rVecRogue : Fin n → ZMod p)
    {S : Finset Attr} (hS : msp.Satisfies S) :
    let (mpk, msk) := setup params a b₀
    let skUser := keyGen params mpk msk S r
    let rogueEncap := keyEncapStar params mpk msp sRogue vRogue rVecRogue
    ∃ (B : GT) (tag : Tag) (kUser : SessKey),
      userKeyConfirmResponse params kc mpk msp rogueEncap.ciphertext idSP skUser bEph =
          some (B, tag, kUser) ∧
        serverVerifyKeyConfirm kc rogueEncap.secret rogueEncap.ciphertext idSP B tag = true ∧
        kc.kdf (serverSharedKey rogueEncap.secret B) = kUser := by
  obtain ⟨hresp, hver, hkey⟩ :=
    keyConfirmation_correct params kc msp idSP a b₀ r sRogue bEph vRogue rVecRogue hS
  exact ⟨_, _, _, hresp, hver, hkey⟩

/-- **Replay Transcript Separation** (Section 5.2, `main.tex:211`): if two sessions draw distinct
server ephemeral secrets `s₁ ≠ s₂` and `c ↦ c • g₂` is injective (order `p`), then the resulting
ciphertexts have distinct `z` components (`ct₁.z ≠ ct₂.z`), so replaying `(B₁, tag₁)` from
session 1 into session 2 targets a strictly distinct MAC transcript. -/
theorem replay_transcript_distinct_of_ne {n tailDim : ℕ} {SPId : Type*}
    (params : BilinearPairingParams p G₁ G₂ GT Attr)
    (hg₂ : Function.Injective fun c : ZMod p => c • params.g₂)
    (mpk : MasterPublicKey G₁ GT) (msp : LabeledMSP p Attr n tailDim)
    {s₁ s₂ : ZMod p} (hs : s₁ ≠ s₂)
    (v₁ v₂ : Fin tailDim → ZMod p) (rVec₁ rVec₂ : Fin n → ZMod p)
    (B : GT) (idSP : SPId) :
    let ct₁ := (keyEncapStar params mpk msp s₁ v₁ rVec₁).ciphertext
    let ct₂ := (keyEncapStar params mpk msp s₂ v₂ rVec₂).ciphertext
    (⟨ct₁, B, idSP⟩ : AuthTranscript G₁ G₂ GT n SPId) ≠ ⟨ct₂, B, idSP⟩ := by
  dsimp only
  intro heq
  have hz : s₁ • params.g₂ = s₂ • params.g₂ :=
    congrArg (fun t => t.ciphertext.z) heq
  exact hs (hg₂ hz)

end RepairedProtocol

/-- **MITM Service-Provider Redirect Binding** (Section 4.4 & Section 5.2, `main.tex:198, 211`):
enclosing `ID_SP` inside the MAC transcript ensures that redirecting a transcript `(C_P, B)` from
`idSP₁` to a different service provider `idSP₂ ≠ idSP₁` always produces a strictly distinct MAC
input, forcing any successful redirect attack to forge the MAC on a fresh message. -/
theorem mitm_redirect_distinct_transcript {G₁ G₂ GT : Type*} {n : ℕ} {SPId : Type*}
    (ct : Ciphertext G₁ G₂ n) (B : GT) {idSP₁ idSP₂ : SPId} (hne : idSP₁ ≠ idSP₂) :
    (⟨ct, B, idSP₁⟩ : AuthTranscript G₁ G₂ GT n SPId) ≠ ⟨ct, B, idSP₂⟩ := by
  intro heq
  exact hne (congrArg AuthTranscript.spId heq)

/-! ### Replay Nonce-Collision Probabilities (Section 5.2, `main.tex:211`) -/

section ReplayFreshness

/-- Helper: two independent uniform draws from `ZMod q` collide with probability `1 / q`. -/
private theorem uniform_zmod_collision_prob (q : ℕ) [NeZero q] :
    (((PMF.uniformOfFintype (ZMod q)).bind fun s₁ =>
      (PMF.uniformOfFintype (ZMod q)).bind fun s₂ =>
        PMF.pure (decide (s₁ = s₂))) true) = (q : ℝ≥0∞)⁻¹ := by
  have hinner : ∀ s₁ : ZMod q,
      ((PMF.uniformOfFintype (ZMod q)).bind fun s₂ => PMF.pure (decide (s₁ = s₂))) true =
        (q : ℝ≥0∞)⁻¹ := by
    intro s₁
    rw [PMF.bind_apply, tsum_fintype]
    rw [Finset.sum_eq_single s₁]
    · simp [PMF.uniformOfFintype_apply, ZMod.card]
    · intro s₂ _ hne
      simp [Ne.symm hne]
    · intro h
      exact absurd (Finset.mem_univ s₁) h
  rw [PMF.bind_apply]
  simp_rw [hinner]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- **Server Challenge Nonce Collision Bound** (Section 5.2, `main.tex:211`): across two
independent sessions drawing uniform `s₁, s₂ : ZMod q`, when `c ↦ c • g₂` is injective (i.e.,
`g₂` has order `q`), the server challenge elements `z₁ = s₁ • g₂` and `z₂ = s₂ • g₂` collide
with exact probability `1 / q`. -/
theorem server_challenge_collision_prob {q : ℕ} [NeZero q] {G₂ : Type*}
    [AddCommGroup G₂] [DecidableEq G₂] [Module (ZMod q) G₂] {g₂ : G₂}
    (hg₂ : Function.Injective fun c : ZMod q => c • g₂) :
    (((PMF.uniformOfFintype (ZMod q)).bind fun s₁ =>
      (PMF.uniformOfFintype (ZMod q)).bind fun s₂ =>
        PMF.pure (decide (s₁ • g₂ = s₂ • g₂))) true) = (q : ℝ≥0∞)⁻¹ := by
  have hdec : ∀ s₁ s₂ : ZMod q, decide (s₁ • g₂ = s₂ • g₂) = decide (s₁ = s₂) := by
    intro s₁ s₂
    exact decide_eq_decide.mpr hg₂.eq_iff
  simp_rw [hdec]
  exact uniform_zmod_collision_prob q

/-- **User Partial-Key Nonce Collision Bound** (Section 5.2, `main.tex:211`): across two
independent sessions drawing uniform `b₁, b₂ : ZMod q`, when `a ≠ 0` (`q` prime) and
`c ↦ c • g_T` is injective, the user Diffie–Hellman partial keys `B₁ = b₁ • (a • g_T)` and
`B₂ = b₂ • (a • g_T)` collide with exact probability `1 / q`. -/
theorem user_partialKey_collision_prob {q : ℕ} [Fact q.Prime] {GT : Type*}
    [AddCommGroup GT] [DecidableEq GT] [Module (ZMod q) GT] {gT : GT}
    (hgT : Function.Injective fun c : ZMod q => c • gT) {a : ZMod q} (ha : a ≠ 0) :
    (((PMF.uniformOfFintype (ZMod q)).bind fun b₁ =>
      (PMF.uniformOfFintype (ZMod q)).bind fun b₂ =>
        PMF.pure (decide (b₁ • (a • gT) = b₂ • (a • gT)))) true) = (q : ℝ≥0∞)⁻¹ := by
  have hinj : Function.Injective fun b : ZMod q => b • (a • gT) := by
    intro b₁ b₂ h
    dsimp only at h
    rw [smul_smul, smul_smul] at h
    exact mul_right_cancel₀ ha (hgT h)
  exact server_challenge_collision_prob hinj

end ReplayFreshness

end Papers.arxiv_2506_14566
