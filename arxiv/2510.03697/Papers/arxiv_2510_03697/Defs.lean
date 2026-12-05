module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, Paolo Serafino, "A
   Time-Bound Signature Scheme for Blockchains", arXiv:2510.03697v1,
   https://arxiv.org/abs/2510.03697v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Linear
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Defs
import CslibFrontier.Probability.PMF

/-!
# Core Definitions for Time-Bound Schnorr Signatures (TB-Sig)

Formalizes Sections 2 and 3 (and the Algebraic Group Model representation definition of
Section 4.5.3) of Benjamin Marsh and Paolo Serafino, *"A Time-Bound Signature Scheme for
Blockchains"* (`arXiv:2510.03697`).

## Main definitions

* `Papers.arxiv_2510_03697.timeCheck` and `Papers.arxiv_2510_03697.timeCheckNat`:
  the time-check function $f_t(t_c, t_e) \in \{0, 1\}$ (`eq:tfunc`, `main.tex:149-154`).
* `Papers.arxiv_2510_03697.TBSignature`: the 3-component time-bound signature
  $\sigma = (R, z, t_e)$ (`main.tex:161`).
* `Papers.arxiv_2510_03697.TBChallengeInput`: the 5-component Fiat–Shamir challenge input
  $(R, Y, m, t_e, f_t(t_c, t_e))$ (`main.tex:159, 167`).
* `Papers.arxiv_2510_03697.schnorrSign`, `Papers.arxiv_2510_03697.schnorrVerify`:
  background Schnorr signing and verification (`main.tex:128-143`), linked to
  `Cslib.Crypto.Protocols.SigmaProtocol.schnorr`.
* `Papers.arxiv_2510_03697.tbSign`, `Papers.arxiv_2510_03697.tbSignPMF`,
  `Papers.arxiv_2510_03697.tbVerify`: deterministic, randomized, and verification algorithms
  for TB-Sig (`main.tex:155-171`).
* `Papers.arxiv_2510_03697.AlgebraicRepresentation`: Algebraic Group Model (AGM)
  linear-combination representation $A = \sum_i a_i \cdot h_i$ (`main.tex:335`).

## Main results

* `Papers.arxiv_2510_03697.tbVerify_eq_schnorr_accepts`: equivalence between TB-Sig
  verification and acceptance in `Cslib.Crypto.Protocols.SigmaProtocol.schnorr`.
* `Papers.arxiv_2510_03697.tbSign_verify_of_le`: completeness of TB-Sig for any
  verification block height $t_c \le t_e$ (`main.tex:155-170`).
* `Papers.arxiv_2510_03697.tbVerify_false_of_gt`: verification fails after expiry
  ($t_c > t_e$) whenever $Y \neq 0$ and the hash does not collide across the validity bit
  (`main.tex:171(i)`).
* `Papers.arxiv_2510_03697.tbVerify_false_of_expiry_ne`: verification fails when a
  different expiry height $t_e' \neq t_e$ is substituted, whenever $Y \neq 0$ and the hash
  does not collide (`main.tex:171(ii)`).
-/

public section

namespace Papers.arxiv_2510_03697

open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.SigmaProtocol
open Cslib.Probability

/-! ### Time check function (`eq:tfunc`, `main.tex:146-154`) -/

/-- Boolean form of the time-check function $f_t(t_c, t_e)$ (`eq:tfunc`, `main.tex:149-154`),
returning `true` iff the current block height `tc` does not exceed the expiry height `te`. -/
def timeCheck (tc te : ℕ) : Bool :=
  decide (tc ≤ te)

/-- Equation lemma characterizing `timeCheck` as `decide (tc ≤ te)`. -/
theorem timeCheck_eq_decide (tc te : ℕ) : timeCheck tc te = decide (tc ≤ te) := by rfl

/-- Natural-number `{0, 1}`-valued form of the time-check function $f_t(t_c, t_e)$
(`eq:tfunc`, `main.tex:149-154`): `1` if `tc ≤ te` and `0` otherwise. -/
def timeCheckNat (tc te : ℕ) : ℕ :=
  if tc ≤ te then 1 else 0

/-- `timeCheck tc te = true` holds iff `tc ≤ te`. -/
theorem timeCheck_eq_true_iff (tc te : ℕ) : timeCheck tc te = true ↔ tc ≤ te := by
  simp [timeCheck]

/-- `timeCheck tc te = false` holds iff `te < tc`. -/
theorem timeCheck_eq_false_iff (tc te : ℕ) : timeCheck tc te = false ↔ te < tc := by
  simp [timeCheck]

/-- Evaluating `timeCheck` at a non-expired height `tc ≤ te` returns `true`. -/
theorem timeCheck_of_le {tc te : ℕ} (h : tc ≤ te) : timeCheck tc te = true :=
  (timeCheck_eq_true_iff tc te).mpr h

/-- Evaluating `timeCheck` at an expired height `te < tc` returns `false`. -/
theorem timeCheck_of_gt {tc te : ℕ} (h : te < tc) : timeCheck tc te = false :=
  (timeCheck_eq_false_iff tc te).mpr h

/-- `timeCheck` is reflexive at the expiry boundary `tc = te`. -/
@[simp]
theorem timeCheck_self (t : ℕ) : timeCheck t t = true :=
  timeCheck_of_le le_rfl

/-- `timeCheck` is `true` at genesis height `0`. -/
@[simp]
theorem timeCheck_zero_left (te : ℕ) : timeCheck 0 te = true :=
  timeCheck_of_le (Nat.zero_le te)

/-- Once expired (`timeCheck tc₁ te = false`), the signature remains expired at every later
block height `tc₂ ≥ tc₁`. -/
theorem timeCheck_false_of_le {tc₁ tc₂ te : ℕ} (h₁ : timeCheck tc₁ te = false)
    (hle : tc₁ ≤ tc₂) : timeCheck tc₂ te = false :=
  timeCheck_of_gt (lt_of_lt_of_le ((timeCheck_eq_false_iff tc₁ te).mp h₁) hle)

/-- `timeCheck` is antitone in the current block height `tc`. -/
theorem timeCheck_antitone_left (te : ℕ) : Antitone fun tc => timeCheck tc te := by
  intro a b hab
  dsimp only
  by_cases hb : b ≤ te
  · rw [timeCheck_of_le hb, timeCheck_of_le (hab.trans hb)]
  · rw [timeCheck_of_gt (Nat.lt_of_not_le hb)]
    exact Bool.false_le _

/-- `timeCheck` is monotone in the expiry height `te`. -/
theorem timeCheck_monotone_right (tc : ℕ) : Monotone fun te => timeCheck tc te := by
  intro a b hab
  dsimp only
  by_cases ha : tc ≤ a
  · rw [timeCheck_of_le ha, timeCheck_of_le (ha.trans hab)]
  · rw [timeCheck_of_gt (Nat.lt_of_not_le ha)]
    exact Bool.false_le _

/-- `timeCheckNat` agrees with `Bool.toNat ∘ timeCheck`. -/
theorem timeCheckNat_eq_toNat (tc te : ℕ) : timeCheckNat tc te = (timeCheck tc te).toNat := by
  by_cases h : tc ≤ te <;> simp [timeCheckNat, timeCheck, h]

/-- `timeCheckNat tc te = 1` iff `tc ≤ te`. -/
theorem timeCheckNat_eq_one_iff (tc te : ℕ) : timeCheckNat tc te = 1 ↔ tc ≤ te := by
  by_cases h : tc ≤ te <;> simp [timeCheckNat, h]

/-- `timeCheckNat tc te = 0` iff `te < tc`. -/
theorem timeCheckNat_eq_zero_iff (tc te : ℕ) : timeCheckNat tc te = 0 ↔ te < tc := by
  by_cases h : tc ≤ te
  · simp [timeCheckNat, h]
  · simp only [timeCheckNat, h, ↓reduceIte, true_iff]
    omega

/-- `timeCheckNat` always takes values in `{0, 1}`. -/
theorem timeCheckNat_le_one (tc te : ℕ) : timeCheckNat tc te ≤ 1 := by
  by_cases h : tc ≤ te <;> simp [timeCheckNat, h]

/-! ### Core TB-Sig data structures (`main.tex:155-171`) -/

/-- A time-bound Schnorr signature $\sigma = (R, z, t_e)$ (`main.tex:161`), appending the
desired expiry block height $t_e$ to the Schnorr commitment $R \in \mathbb{G}$ and response
$z \in \mathbb{Z}_q$. -/
@[ext]
structure TBSignature (G : Type*) (q : ℕ) where
  /-- The Schnorr commitment $R = k \cdot g \in \mathbb{G}$. -/
  commitment : G
  /-- The Schnorr response $z = k + s \cdot c \in \mathbb{Z}_q$. -/
  response : ZMod q
  /-- The desired final validity block height $t_e \in \mathbb{N}$. -/
  expiry : ℕ
deriving DecidableEq

/-- The 5-component Fiat–Shamir challenge input $(R, Y, m, t_e, f_t(t_c, t_e))$ hashed in
TB-Sig signing and verification (`main.tex:159, 167`). -/
@[ext]
structure TBChallengeInput (G Msg : Type*) where
  /-- The commitment $R \in \mathbb{G}$. -/
  commitment : G
  /-- The signer's public key $Y = s \cdot g \in \mathbb{G}$. -/
  publicKey : G
  /-- The signed message $m$. -/
  message : Msg
  /-- The committed expiry block height $t_e$. -/
  expiry : ℕ
  /-- The output bit $f_t(t_c, t_e)$ of the time-check function. -/
  timeValid : Bool
deriving DecidableEq

/-- A vanilla Schnorr signature $\sigma = (R, z)$ (`main.tex:134`). -/
@[ext]
structure SchnorrSignature (G : Type*) (q : ℕ) where
  /-- The commitment $R = k \cdot g \in \mathbb{G}$. -/
  commitment : G
  /-- The response $z = k + s \cdot c \in \mathbb{Z}_q$. -/
  response : ZMod q
deriving DecidableEq

/-- The 3-component Fiat–Shamir challenge input $(R, Y, m)$ of vanilla Schnorr
(`main.tex:132, 138`). -/
@[ext]
structure SchnorrChallengeInput (G Msg : Type*) where
  /-- The commitment $R \in \mathbb{G}$. -/
  commitment : G
  /-- The public key $Y \in \mathbb{G}$. -/
  publicKey : G
  /-- The message $m$. -/
  message : Msg
deriving DecidableEq

/-! ### Vanilla Schnorr background (`main.tex:128-143`) -/

section SchnorrBackground

variable {q : ℕ} {G Msg C : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Deterministic vanilla Schnorr signing (`main.tex:130-135`), written additively so that
$g^k$ is `k • g` and $Y = s • g$. -/
def schnorrSign (g : G) (ι : C ↪ ZMod q) (H : SchnorrChallengeInput G Msg → C)
    (s k : ZMod q) (m : Msg) : SchnorrSignature G q :=
  let R := k • g
  let Y := s • g
  let c := H ⟨R, Y, m⟩
  ⟨R, k + s * ι c⟩

/-- Vanilla Schnorr verification (`main.tex:136-141`): checks $R = g^z \cdot Y^{-c}$, written
additively as `σ.commitment = σ.response • g - ι c • Y`. -/
def schnorrVerify [DecidableEq G] (g : G) (ι : C ↪ ZMod q) (H : SchnorrChallengeInput G Msg → C)
    (Y : G) (m : Msg) (σ : SchnorrSignature G q) : Bool :=
  let c := H ⟨σ.commitment, Y, m⟩
  decide (σ.commitment = σ.response • g - ι c • Y)

/-- Completeness of vanilla Schnorr signatures (`main.tex:128-141`): every honestly signed
message verifies against `Y = s • g`. -/
theorem schnorrSign_verify [DecidableEq G] (g : G) (ι : C ↪ ZMod q)
    (H : SchnorrChallengeInput G Msg → C) (s k : ZMod q) (m : Msg) :
    schnorrVerify g ι H (s • g) m (schnorrSign g ι H s k m) = true := by
  rw [schnorrVerify, decide_eq_true_eq]
  simp only [schnorrSign]
  rw [add_smul, mul_comm s, mul_smul, add_sub_cancel_right]

end SchnorrBackground

/-- Verification of a vanilla Schnorr signature agrees with the acceptance predicate of
`Cslib.Crypto.Protocols.SigmaProtocol.schnorr`. -/
theorem schnorrVerify_eq_schnorr_accepts {q : ℕ} [NeZero q] {G Msg C : Type}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (g : G) (ι : C ↪ ZMod q) (H : SchnorrChallengeInput G Msg → C)
    (Y : G) (m : Msg) (σ : SchnorrSignature G q) :
    schnorrVerify g ι H Y m σ = true ↔
      (schnorr ι g).Accepts Y σ.commitment (H ⟨σ.commitment, Y, m⟩) σ.response := by
  rw [schnorr_accepts_iff]
  simp only [schnorrVerify, decide_eq_true_eq]
  exact ⟨fun h => (eq_sub_iff_add_eq.mp h).symm, fun h => eq_sub_iff_add_eq.mpr h.symm⟩

/-! ### Time-bound Schnorr signing and verification (`main.tex:155-171`) -/

/-- Challenge computation $c = H(R, Y, m, t_e, f_t(t_c, t_e))$ (`main.tex:159, 167`). -/
def tbChallenge {G Msg C : Type*} (H : TBChallengeInput G Msg → C)
    (R Y : G) (m : Msg) (tc te : ℕ) : C :=
  H ⟨R, Y, m, te, timeCheck tc te⟩

/-- Equation lemma evaluating `tbChallenge` at its five challenge components. -/
theorem tbChallenge_eq {G Msg C : Type*} (H : TBChallengeInput G Msg → C)
    (R Y : G) (m : Msg) (tc te : ℕ) :
    tbChallenge H R Y m tc te = H ⟨R, Y, m, te, timeCheck tc te⟩ := by rfl

section TBSigCore

variable {q : ℕ} {G Msg C : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Deterministic TB-Sig signing (`main.tex:157-162`) for a given nonce `k : ZMod q`,
secret key `s : ZMod q`, message `m`, current block height `tc`, and expiry height `te`. -/
def tbSign (g : G) (ι : C ↪ ZMod q) (H : TBChallengeInput G Msg → C)
    (s k : ZMod q) (m : Msg) (tc te : ℕ) : TBSignature G q :=
  let R := k • g
  let Y := s • g
  let c := tbChallenge H R Y m tc te
  ⟨R, k + s * ι c, te⟩

/-- The commitment component of an honest TB-Sig signature is `k • g`. -/
@[simp]
theorem tbSign_commitment (g : G) (ι : C ↪ ZMod q) (H : TBChallengeInput G Msg → C)
    (s k : ZMod q) (m : Msg) (tc te : ℕ) :
    (tbSign g ι H s k m tc te).commitment = k • g := by rfl

/-- The response component of an honest TB-Sig signature is `k + s * ι c`. -/
@[simp]
theorem tbSign_response (g : G) (ι : C ↪ ZMod q) (H : TBChallengeInput G Msg → C)
    (s k : ZMod q) (m : Msg) (tc te : ℕ) :
    (tbSign g ι H s k m tc te).response =
      k + s * ι (tbChallenge H (k • g) (s • g) m tc te) := by rfl

/-- The expiry component of an honest TB-Sig signature is `te`. -/
@[simp]
theorem tbSign_expiry (g : G) (ι : C ↪ ZMod q) (H : TBChallengeInput G Msg → C)
    (s k : ZMod q) (m : Msg) (tc te : ℕ) :
    (tbSign g ι H s k m tc te).expiry = te := by rfl

/-- Randomized TB-Sig signing (`main.tex:157-162`), sampling the nonce `k` uniformly from
`ZMod q`. -/
noncomputable def tbSignPMF [NeZero q] (g : G) (ι : C ↪ ZMod q)
    (H : TBChallengeInput G Msg → C) (s : ZMod q) (m : Msg) (tc te : ℕ) :
    PMF (TBSignature G q) :=
  (PMF.uniformOfFintype (ZMod q)).map fun k => tbSign g ι H s k m tc te

/-- TB-Sig verification (`main.tex:165-170`): computes
`c = H(R, Y, m, t_e, f_t(t_c, t_e))` and checks `R = z • g - ι c • Y`. -/
def tbVerify [DecidableEq G] (g : G) (ι : C ↪ ZMod q) (H : TBChallengeInput G Msg → C)
    (Y : G) (m : Msg) (σ : TBSignature G q) (tc : ℕ) : Bool :=
  let c := tbChallenge H σ.commitment Y m tc σ.expiry
  decide (σ.commitment = σ.response • g - ι c • Y)

/-- Characterization of TB-Sig verification as the additive Schnorr equation
`z • g = R + ι c • Y`. -/
theorem tbVerify_eq_true_iff [DecidableEq G] (g : G) (ι : C ↪ ZMod q)
    (H : TBChallengeInput G Msg → C) (Y : G) (m : Msg) (σ : TBSignature G q) (tc : ℕ) :
    tbVerify g ι H Y m σ tc = true ↔
      σ.response • g = σ.commitment + ι (tbChallenge H σ.commitment Y m tc σ.expiry) • Y := by
  simp only [tbVerify, decide_eq_true_eq]
  exact ⟨fun h => (eq_sub_iff_add_eq.mp h).symm, fun h => eq_sub_iff_add_eq.mpr h.symm⟩

/-- **Completeness of TB-Sig** (`main.tex:155-170`): a signature created at any non-expired
height `tc₀ ≤ te` verifies at every non-expired block height `tc ≤ te`. -/
theorem tbSign_verify_of_le [DecidableEq G] (g : G) (ι : C ↪ ZMod q)
    (H : TBChallengeInput G Msg → C) (s k : ZMod q) (m : Msg) {tc₀ tc te : ℕ}
    (h₀ : tc₀ ≤ te) (h : tc ≤ te) :
    tbVerify g ι H (s • g) m (tbSign g ι H s k m tc₀ te) tc = true := by
  rw [tbVerify_eq_true_iff]
  simp only [tbSign, tbChallenge, timeCheck_of_le h₀, timeCheck_of_le h]
  rw [add_smul, mul_comm s, mul_smul]

/-- Randomized TB-Sig completeness: every signature in the support of `tbSignPMF` (signed at
`tc₀ ≤ te`) verifies at every `tc ≤ te`. -/
theorem tbSignPMF_verify_of_le [NeZero q] [DecidableEq G] (g : G) (ι : C ↪ ZMod q)
    (H : TBChallengeInput G Msg → C) (s : ZMod q) (m : Msg) {tc₀ tc te : ℕ}
    (h₀ : tc₀ ≤ te) (h : tc ≤ te) {σ : TBSignature G q}
    (hσ : σ ∈ (tbSignPMF g ι H s m tc₀ te).support) :
    tbVerify g ι H (s • g) m σ tc = true := by
  obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hσ
  exact tbSign_verify_of_le g ι H s k m h₀ h

/-- **Expiry rejection (`main.tex:171(i)`)**: an honestly signed signature at `tc₀ ≤ te`
fails verification at any expired block height `tc > te`, provided the public key is nonzero
(`s • g ≠ 0`, over a prime-order group) and the hash output differs between `timeValid = true`
and `timeValid = false`. -/
theorem tbVerify_false_of_gt [Fact q.Prime] [DecidableEq G] (g : G) (ι : C ↪ ZMod q)
    (H : TBChallengeInput G Msg → C) (s k : ZMod q) (m : Msg) {tc₀ tc te : ℕ}
    (h₀ : tc₀ ≤ te) (hgt : te < tc) (hY : s • g ≠ 0)
    (hH : H ⟨k • g, s • g, m, te, false⟩ ≠ H ⟨k • g, s • g, m, te, true⟩) :
    tbVerify g ι H (s • g) m (tbSign g ι H s k m tc₀ te) tc = false := by
  rw [Bool.eq_false_iff]
  intro hver
  rw [tbVerify_eq_true_iff] at hver
  simp only [tbSign, tbChallenge, timeCheck_of_le h₀, timeCheck_of_gt hgt] at hver
  have h1 : (k + s * ι (H ⟨k • g, s • g, m, te, true⟩)) • g =
      k • g + ι (H ⟨k • g, s • g, m, te, true⟩) • (s • g) := by
    rw [add_smul, mul_comm s, mul_smul]
  have h2 : ι (H ⟨k • g, s • g, m, te, true⟩) • (s • g) =
      ι (H ⟨k • g, s • g, m, te, false⟩) • (s • g) :=
    add_left_cancel (h1.symm.trans hver)
  have h3 : (ι (H ⟨k • g, s • g, m, te, true⟩) -
      ι (H ⟨k • g, s • g, m, te, false⟩)) • (s • g) = 0 := by
    rw [sub_smul, h2, sub_self]
  have h4 : ι (H ⟨k • g, s • g, m, te, true⟩) - ι (H ⟨k • g, s • g, m, te, false⟩) = 0 :=
    (smul_eq_zero.mp h3).resolve_right hY
  exact hH (ι.injective (sub_eq_zero.mp h4).symm)

/-- **Expiry-tampering rejection (`main.tex:171(ii)`)**: if a verifier checks a signature
`σ = (R, z, te)` after replacing its expiry height by `te' ≠ te`, verification fails whenever
`Y = s • g ≠ 0` and the hash does not collide between `(R, Y, m, te', f_t(tc, te'))` and
`(R, Y, m, te, 1)`. -/
theorem tbVerify_false_of_expiry_ne [Fact q.Prime] [DecidableEq G] (g : G) (ι : C ↪ ZMod q)
    (H : TBChallengeInput G Msg → C) (s k : ZMod q) (m : Msg) {tc₀ tc te te' : ℕ}
    (h₀ : tc₀ ≤ te) (hY : s • g ≠ 0)
    (hH : H ⟨k • g, s • g, m, te', timeCheck tc te'⟩ ≠ H ⟨k • g, s • g, m, te, true⟩) :
    let σ := tbSign g ι H s k m tc₀ te
    tbVerify g ι H (s • g) m ⟨σ.commitment, σ.response, te'⟩ tc = false := by
  dsimp only
  rw [Bool.eq_false_iff]
  intro hver
  rw [tbVerify_eq_true_iff] at hver
  simp only [tbSign, tbChallenge, timeCheck_of_le h₀] at hver
  have h1 : (k + s * ι (H ⟨k • g, s • g, m, te, true⟩)) • g =
      k • g + ι (H ⟨k • g, s • g, m, te, true⟩) • (s • g) := by
    rw [add_smul, mul_comm s, mul_smul]
  have h2 : ι (H ⟨k • g, s • g, m, te, true⟩) • (s • g) =
      ι (H ⟨k • g, s • g, m, te', timeCheck tc te'⟩) • (s • g) :=
    add_left_cancel (h1.symm.trans hver)
  have h3 : (ι (H ⟨k • g, s • g, m, te, true⟩) -
      ι (H ⟨k • g, s • g, m, te', timeCheck tc te'⟩)) • (s • g) = 0 := by
    rw [sub_smul, h2, sub_self]
  have h4 : ι (H ⟨k • g, s • g, m, te, true⟩) -
      ι (H ⟨k • g, s • g, m, te', timeCheck tc te'⟩) = 0 :=
    (smul_eq_zero.mp h3).resolve_right hY
  exact hH (ι.injective (sub_eq_zero.mp h4).symm)

end TBSigCore

/-- Equivalence between TB-Sig verification and acceptance in
`Cslib.Crypto.Protocols.SigmaProtocol.schnorr`. -/
theorem tbVerify_eq_schnorr_accepts {q : ℕ} [NeZero q] {G Msg C : Type}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (g : G) (ι : C ↪ ZMod q) (H : TBChallengeInput G Msg → C)
    (Y : G) (m : Msg) (σ : TBSignature G q) (tc : ℕ) :
    tbVerify g ι H Y m σ tc = true ↔
      (schnorr ι g).Accepts Y σ.commitment
        (tbChallenge H σ.commitment Y m tc σ.expiry) σ.response := by
  rw [tbVerify_eq_true_iff, schnorr_accepts_iff]

/-! ### Algebraic Group Model representation (`main.tex:334-335`) -/

/-- An **algebraic representation** in the Algebraic Group Model (`main.tex:335`): whenever an
algebraic adversary outputs a group element `element : G` after observing previously seen
group elements `basis : Fin n → G`, it supplies a coefficient vector `coeffs : Fin n → ZMod q`
satisfying `element = ∑ i, coeffs i • basis i` (written additively for $\prod h_i^{a_i}$). -/
@[ext]
structure AlgebraicRepresentation (q n : ℕ) {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    (basis : Fin n → G) where
  /-- The output group element $A \in \mathbb{G}$. -/
  element : G
  /-- The representation vector $\mathbf{a} = (a_1, \ldots, a_n) \in \mathbb{Z}_q^n$. -/
  coeffs : Fin n → ZMod q
  /-- The algebraic relation $A = \sum_{i=1}^n a_i \cdot h_i$. -/
  repr_eq : element = ∑ i, coeffs i • basis i

/-- Given an algebraic representation of a commitment `R = a₀ • g + a₁ • Y` relative to the
Schnorr basis `(g, Y)` together with a single verifying transcript `(R, c, z)` where `c ≠ -a₁`,
the discrete logarithm `s` of `Y = s • g` is algebraically determined by
`s = (z - a₀) / (a₁ + c)`. -/
theorem algebraic_extract_single_transcript {q : ℕ} [Fact q.Prime] {G : Type*}
    [AddCommGroup G] [Module (ZMod q) G] {g Y : G} (hg : g ≠ 0)
    (rep : AlgebraicRepresentation q 2 ![g, Y]) {c z : ZMod q}
    (hver : z • g = rep.element + c • Y) (hne : rep.coeffs 1 + c ≠ 0)
    {s : ZMod q} (hY : s • g = Y) :
    (rep.coeffs 1 + c)⁻¹ * (z - rep.coeffs 0) = s := by
  have hrep : rep.element = rep.coeffs 0 • g + rep.coeffs 1 • Y := by
    simpa [Fin.sum_univ_two] using rep.repr_eq
  set a₀ : ZMod q := rep.coeffs 0
  set a₁ : ZMod q := rep.coeffs 1
  rw [hrep] at hver
  rw [← hY] at hver
  have hlin : (z - a₀) • g = ((a₁ + c) * s) • g := by
    rw [sub_smul, add_mul, add_smul, mul_smul, mul_smul]
    rw [hver]
    abel
  have hsc : z - a₀ = (a₁ + c) * s := by
    have hzero : ((z - a₀) - (a₁ + c) * s) • g = 0 := by
      rw [sub_smul, hlin, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hg)
  rw [hsc, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

end Papers.arxiv_2510_03697
