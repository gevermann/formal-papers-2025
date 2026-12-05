module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marija Mikic, Mihajlo Srbakoski, Strahinja
   Praska, "More Efficient Stealth Address Protocol", arXiv:2504.06744,
   https://arxiv.org/abs/2504.06744. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.DiffieHellman.Finite
public import CslibFrontier.Crypto.Computational.DiscreteLog
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.KEM.MLKEM
public import Papers.arxiv_2504_06744.ModularAndKyber
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4.3: The Efficient Curvy Stealth Address Protocol

This module formalizes the Efficient Curvy hybrid stealth address protocol of Section 4.3 of
Marija Mikić, Mihajlo Srbakoski, and Strahinja Praška,
*More Efficient Stealth Address Protocol* (`arXiv:2504.06744`,
`main.tex`, lines 248–301), combining Kyber/ML-KEM
(`Cslib.Crypto.MLKEM`) with additive elliptic-curve scalar multiplication:

- **Protocol structures & Steps 1–10** (`main.tex:252-286`): `KEMScheme` (with canonical
  instantiation `KEMScheme.ofMLKEM`), `StealthMetaAddress` (`M = (K, V)`), `RecipientSecret`
  (`(k, dk)`), `ViewingMaterial` (`(K, dk)`), `Announcement` (`(R, tag)`), `senderDeriveStealthPub`
  (`P = K + XOF(S) * g`), `recipientDeriveStealthKey` (`p = k + XOF(S)`), `scanAnnouncement`, and
  `scanRegistry`.
- **Correctness** (`main.tex:287-290`):
  - `stealth_keypair_consistency`: `P = K + XOF(S) * g = (k + XOF(S)) * g = p * g`.
  - `scanAnnouncement_of_decaps_eq` and `scanRegistry_mem_of_honest_announcement`.
  - `mlkem_efficientCurvy_correct_of_noise_lt_quarter`: end-to-end deterministic correctness for
    the Kyber/ML-KEM instantiation under `‖decryptionNoise‖_∞ < ⌊q / 4⌋`.
  - `efficientCurvy_prob_correctness_ge_one_sub_delta`: end-to-end probabilistic `(1 - δ)`
    correctness lifted from any `(1 - δ)`-correct KEM.
- **View-tag efficiency** (`main.tex:269, 278, 318, 341`): `viewTag_false_positive_prob`
  proves exact false-positive probability `2^(-v)` for a `v`-bit view tag (`1/256` for 1 byte).
- **Security & privacy** (`main.tex:40, 42, 285-287, 330`):
  - `viewParty_scan_eq_recipient_scan`: view-only scanning without the spending key `k`.
  - `stealthKey_eq_iff_spendKey_eq`, `stealthKeyRecovery_eq_dlAdvantage`, and
    `stealthKeyRecovery_negligible_of_discreteLog`: exact equivalence and uniform strict PPT
    reduction from stealth private-key recovery (even given the viewing key and shared secret) to
    `PrimeOrderGroupFamily.DiscreteLog`.
  - `discreteLog_oracle_recovers_stealthKey`: why a discrete-log oracle breaks stealth keys (the
    non-post-quantum trade-off noted at `main.tex:42, 56, 330`).
  - `stealthPub_uniform_of_uniform_xof`, `stealthPub_unlinkable_of_uniform_xof`, and
    `stealthPub_real_vs_uniform_advantage_le`: recipient unlinkability / stealth address privacy.
- **Off-chain scalability** (`main.tex:299-301`): `OnChainCommitment` and
  `offChainCommitment_sound`.
-/

public section

namespace Papers.arxiv_2504_06744

open Cslib Cslib.Crypto Cslib.Crypto.MLKEM Cslib.Crypto.Protocols Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Protocol Structures (Steps 1–10) -/

/-- A Key Encapsulation Mechanism `(KeyGen, Encaps, Decaps)` (`main.tex:254, 260-263, 275`). -/
@[ext]
structure KEMScheme (PK DK CT K : Type) where
  /-- Key generation `(pk, dk) ← KeyGen()`. -/
  keyGen : ProbComp (PK × DK)
  /-- Encapsulation `(c, S) ← Encaps(pk)`. -/
  encaps : PK → ProbComp (CT × K)
  /-- Deterministic decapsulation `S' = Decaps(dk, c)`. -/
  decaps : DK → CT → K

/-- Construct a `KEMScheme` from `Cslib.Crypto.Protocols.MLKEMTransform` over any
`ExplicitCoinPKE`. -/
def KEMScheme.ofMLKEMTransform {PK SK M R CT Hk Z K : Type} [DecidableEq CT]
    (pke : ExplicitCoinPKE PK SK M R CT) (sampleSeed : ProbComp Z) (sampleMsg : ProbComp M)
    (G : M × Hk → K × R) (H : PK → Hk) (J : Z × CT → K) :
    KEMScheme PK (MLKEMTransform.DecapsKey PK SK Hk Z) CT K where
  keyGen := MLKEMTransform.keyGenWith pke sampleSeed H
  encaps := MLKEMTransform.encapsWith pke sampleMsg G H
  decaps := MLKEMTransform.decapsWith pke G J

/-- Canonical Kyber / ML-KEM instantiation of `KEMScheme` directly wrapping
`Cslib.Crypto.MLKEM.{kemKeyGen, kemEncaps, kemDecaps}` (`main.tex:243, 254, 262, 275`). -/
noncomputable def KEMScheme.ofMLKEM (P : Params) [NeZero P.q]
    (G : (Fin P.n → Bool) × (Fin 256 → Bool) → (Fin 256 → Bool) × Coins P)
    (H : PublicKey P → Fin 256 → Bool)
    (J : (Fin 256 → Bool) × Ciphertext P → Fin 256 → Bool) :
    KEMScheme (PublicKey P) (MLKEM.DecapsKey P) (Ciphertext P) (Fin 256 → Bool) where
  keyGen := kemKeyGen P H
  encaps := kemEncaps P G H
  decaps := kemDecaps P G J

/-- A recipient's stealth meta-address `M = (K, V)` registered on ENS (Steps 1–3,
`main.tex:254-258`). -/
@[ext]
structure StealthMetaAddress (G PK : Type) where
  /-- Spending public key `K = k * g` on the elliptic curve. -/
  spendPub : G
  /-- Viewing public key `V` produced by `Kyber.CCA.KeyGen`. -/
  viewPub : PK

/-- A recipient's full secret keys `(k, dk)` consisting of the spending private key `k` and the
KEM decapsulation (viewing) key `dk = (v, z_v, V)` (Step 1, `main.tex:254`). -/
@[ext]
structure RecipientSecret (Scalar DK : Type) where
  /-- Spending private key `k`. -/
  spendKey : Scalar
  /-- Viewing key (KEM decapsulation key). -/
  viewKey : DK

/-- Viewing material `(K, dk)` sufficient to scan announcements and compute stealth public keys
without knowing the spending private key `k` (held by the recipient or an authorized third party
such as a tax inspector, `main.tex:287`). -/
@[ext]
structure ViewingMaterial (G DK : Type) where
  /-- Recipient's spending public key `K = k * g`. -/
  spendPub : G
  /-- Viewing key (KEM decapsulation key). -/
  viewKey : DK

/-- An announcement `(R, tag)` published to the ephemeral public key registry (Step 6,
`main.tex:269`). -/
@[ext]
structure Announcement (CT Tag : Type) where
  /-- Ephemeral public key (KEM ciphertext) `R`. -/
  ephemeralPub : CT
  /-- View tag derived from one or more bytes of `hash(S)`. -/
  tag : Tag

/-- An on-chain hash commitment `(H(R), tag)` paired with off-chain storage of `R`
(Note on scalability, `main.tex:299-301`). -/
@[ext]
structure OnChainCommitment (HashVal Tag : Type) where
  /-- Hash commitment `H(R)` stored on-chain. -/
  ephemeralHash : HashVal
  /-- View tag stored alongside the commitment. -/
  tag : Tag

/-! ### Protocol Algorithms (Steps 1–10) -/

section ProtocolOps

variable {Scalar G PK DK CT K Tag : Type}
variable [CommRing Scalar] [AddCommGroup G] [Module Scalar G]

/-- Step 1 (public spending key): compute `K = k * g` (`main.tex:254`). -/
@[expose] def deriveSpendPub (g : G) (k : Scalar) : G :=
  k • g

/-- Step 1 (meta-address construction): build `M = (k * g, V)` (`main.tex:254`). -/
@[expose] def recipientMetaAddress (g : G) (k : Scalar) (V : PK) : StealthMetaAddress G PK :=
  ⟨deriveSpendPub g k, V⟩

/-- Extract view-only scanning material `(k * g, dk)` from recipient secrets (`main.tex:287`). -/
@[expose] def recipientViewingMaterial (g : G) (sec : RecipientSecret Scalar DK) :
    ViewingMaterial G DK :=
  ⟨deriveSpendPub g sec.spendKey, sec.viewKey⟩

/-- Step 5 (sender stealth public key): compute `P = K + XOF(S) * g` (`main.tex:267`). -/
@[expose] def senderDeriveStealthPub (g : G) (xof : K → Scalar) (Kpub : G) (S : K) : G :=
  Kpub + xof S • g

/-- Step 6 (sender announcement): package `(R, viewTag(S))` (`main.tex:269`). -/
@[expose] def senderAnnouncement (viewTag : K → Tag) (R : CT) (S : K) : Announcement CT Tag :=
  ⟨R, viewTag S⟩

/-- Step 10 (recipient stealth private key): compute `p = k + XOF(S)` (`main.tex:284`). -/
@[expose] def recipientDeriveStealthKey (xof : K → Scalar) (k : Scalar) (S : K) : Scalar :=
  k + xof S

/-- Steps 8–9 (single-announcement scan): decapsulate `S_i = Decaps(dk, R_i)`, compare
`viewTag(S_i)` with `ann.tag`, and if matching compute `P_i = K + XOF(S_i) * g`
(`main.tex:273-281`). -/
@[expose] def scanAnnouncement [DecidableEq Tag] (g : G) (kem : KEMScheme PK DK CT K)
    (xof : K → Scalar) (viewTag : K → Tag) (vm : ViewingMaterial G DK)
    (ann : Announcement CT Tag) : Option (G × K) :=
  let S' := kem.decaps vm.viewKey ann.ephemeralPub
  if viewTag S' = ann.tag then
    some (senderDeriveStealthPub g xof vm.spendPub S', S')
  else
    none

/-- Steps 8–9 (ephemeral public key registry scan): scan a list of announcements and collect
every matching stealth public key and shared secret (`main.tex:273-281`). -/
@[expose] def scanRegistry [DecidableEq Tag] (g : G) (kem : KEMScheme PK DK CT K)
    (xof : K → Scalar) (viewTag : K → Tag) (vm : ViewingMaterial G DK)
    (registry : List (Announcement CT Tag)) : List (G × K) :=
  registry.filterMap (scanAnnouncement g kem xof viewTag vm)

/-- Probabilistic Step 1 (recipient key generation): sample uniform spending key `k` and run
`kem.keyGen` (`main.tex:254`). -/
noncomputable def recipientKeyGenProb [Fintype Scalar] [Nonempty Scalar]
    (g : G) (kem : KEMScheme PK DK CT K) :
    PMF (StealthMetaAddress G PK × RecipientSecret Scalar DK) :=
  (PMF.uniformOfFintype Scalar).bind fun k =>
    (ProbComp.eval kem.keyGen).map fun keys =>
      (recipientMetaAddress g k keys.1, ⟨k, keys.2⟩)

/-- Probabilistic Steps 4–6 (sender encapsulation and stealth address derivation): run
`(R, S) ← kem.encaps M.viewPub`, compute `P = K + XOF(S) * g`, and form announcement
`(R, viewTag S)` (`main.tex:260-270`). -/
noncomputable def senderEncapsProb (g : G) (kem : KEMScheme PK DK CT K)
    (xof : K → Scalar) (viewTag : K → Tag) (M : StealthMetaAddress G PK) :
    PMF (G × Announcement CT Tag × K) :=
  (ProbComp.eval (kem.encaps M.viewPub)).map fun rs =>
    (senderDeriveStealthPub g xof M.spendPub rs.2, senderAnnouncement viewTag rs.1 rs.2, rs.2)

/-! ### Correctness Theorems (`main.tex:287-290`) -/

/-- **Stealth key-pair consistency identity** (`main.tex:289`):
`P = K + XOF(S) * g = (k + XOF(S)) * g = p * g`. -/
theorem stealth_keypair_consistency (g : G) (xof : K → Scalar) (k : Scalar) (S : K) :
    senderDeriveStealthPub g xof (deriveSpendPub g k) S =
      recipientDeriveStealthKey xof k S • g := by
  simp only [senderDeriveStealthPub, deriveSpendPub, recipientDeriveStealthKey, add_smul]

/-- **Single-announcement scan correctness** (Steps 4–10, `main.tex:260-290`): whenever
`kem.decaps dk R = S`, scanning the honest announcement `(R, viewTag S)` matches the view tag,
returns `some (P, S)`, and the recipient's derived private key `p = k + XOF(S)` satisfies
`p • g = P`. -/
theorem scanAnnouncement_of_decaps_eq [DecidableEq Tag] (g : G) (kem : KEMScheme PK DK CT K)
    (xof : K → Scalar) (viewTag : K → Tag) (k : Scalar) (dk : DK) (R : CT) (S : K)
    (hdec : kem.decaps dk R = S) :
    let P := senderDeriveStealthPub g xof (deriveSpendPub g k) S
    let vm := recipientViewingMaterial g ⟨k, dk⟩
    let ann := senderAnnouncement viewTag R S
    scanAnnouncement g kem xof viewTag vm ann = some (P, S) ∧
      recipientDeriveStealthKey xof k S • g = P := by
  intro P vm ann
  refine ⟨?_, (stealth_keypair_consistency g xof k S).symm⟩
  simp only [scanAnnouncement, vm, recipientViewingMaterial, ann, senderAnnouncement, hdec,
    ↓reduceIte, P]

/-- **Registry scan completeness** (Steps 8–9, `main.tex:273-281`): if an honest announcement
`⟨R, viewTag S⟩` with `kem.decaps dk R = S` appears in the ephemeral public key registry, then
`(P, S)` is recovered by `scanRegistry`. -/
theorem scanRegistry_mem_of_honest_announcement [DecidableEq Tag] (g : G)
    (kem : KEMScheme PK DK CT K) (xof : K → Scalar) (viewTag : K → Tag)
    (vm : ViewingMaterial G DK) (R : CT) (S : K) (registry : List (Announcement CT Tag))
    (hmem : senderAnnouncement viewTag R S ∈ registry) (hdec : kem.decaps vm.viewKey R = S) :
    (senderDeriveStealthPub g xof vm.spendPub S, S) ∈
      scanRegistry g kem xof viewTag vm registry := by
  rw [scanRegistry, List.mem_filterMap]
  refine ⟨senderAnnouncement viewTag R S, hmem, ?_⟩
  simp [scanAnnouncement, senderAnnouncement, hdec]

/-- **View-only scanning equivalence** (`main.tex:287`): an authorized third party (e.g., a tax
inspector) holding only `ViewingMaterial ⟨K, dk⟩` (without `k`) computes the exact same stealth
public key as the recipient. -/
theorem viewParty_scan_eq_recipient_scan [DecidableEq Tag] (g : G) (kem : KEMScheme PK DK CT K)
    (xof : K → Scalar) (viewTag : K → Tag) (sec : RecipientSecret Scalar DK)
    (ann : Announcement CT Tag) :
    scanAnnouncement g kem xof viewTag ⟨deriveSpendPub g sec.spendKey, sec.viewKey⟩ ann =
      scanAnnouncement g kem xof viewTag (recipientViewingMaterial g sec) ann :=
  rfl

/-- **End-to-end deterministic correctness for the Kyber/ML-KEM instantiation** (`main.tex:239,
254-290`): for any parameter set `P` and noise bound `B` with `4 * B + 2 < P.q`, if an honest
ML-KEM key `pk = (A, A s + e)` and message `m` produce decryption noise bounded by `B`, then the
Efficient Curvy recipient recovers `some (P_stealth, S)` and derives `p` with
`p • g = P_stealth`. -/
theorem mlkem_efficientCurvy_correct_of_noise_le [DecidableEq Tag] (g : G) (P : Params)
    [NeZero P.q] {B : ℕ} (hB : 4 * B + 2 < P.q)
    (G_hash : (Fin P.n → Bool) × (Fin 256 → Bool) → (Fin 256 → Bool) × Coins P)
    (H_hash : PublicKey P → Fin 256 → Bool)
    (J_hash : (Fin 256 → Bool) × Ciphertext P → Fin 256 → Bool)
    (xof : (Fin 256 → Bool) → Scalar) (viewTag : (Fin 256 → Bool) → Tag)
    (k : Scalar) (A : Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
    (s e : Fin P.k → Fin P.n → ZMod P.q) (z : Fin 256 → Bool) (m : Fin P.n → Bool)
    (r e₁ : Fin P.k → Fin P.n → ZMod P.q) (e₂ : Fin P.n → ZMod P.q)
    (hG : (G_hash (m, H_hash (moduleLWEKeyGen A s e))).2 = (r, e₁, e₂))
    (hnoise : polyInfNorm (decryptionNoise P A s e r e₁ e₂ m) ≤ B) :
    let pk := moduleLWEKeyGen A s e
    let dk : MLKEM.DecapsKey P := { sk := s, pk := pk, pkHash := H_hash pk, seed := z }
    let kem := KEMScheme.ofMLKEM P G_hash H_hash J_hash
    let R := encrypt P pk m (G_hash (m, H_hash pk)).2
    let S := (G_hash (m, H_hash pk)).1
    let P_stealth := senderDeriveStealthPub g xof (deriveSpendPub g k) S
    scanAnnouncement g kem xof viewTag (recipientViewingMaterial g ⟨k, dk⟩)
        (senderAnnouncement viewTag R S) = some (P_stealth, S) ∧
      recipientDeriveStealthKey xof k S • g = P_stealth := by
  intro pk dk kem R S P_stealth
  have hdec : kem.decaps dk R = S :=
    kemDecaps_encrypt_of_noise_le P hB G_hash H_hash J_hash A s e z m r e₁ e₂ hG
      (fun i => (polyInfNorm_le_iff _).mp hnoise i)
  exact scanAnnouncement_of_decaps_eq g kem xof viewTag k dk R S hdec

/-- **End-to-end Kyber (`q = 3329`) deterministic correctness under `‖noise‖_∞ < ⌊q / 4⌋`**
(`main.tex:235, 239, 289`). -/
theorem mlkem_efficientCurvy_correct_of_noise_lt_quarter [DecidableEq Tag] (g : G) (P : Params)
    [NeZero P.q] (hq : P.q = 3329)
    (G_hash : (Fin P.n → Bool) × (Fin 256 → Bool) → (Fin 256 → Bool) × Coins P)
    (H_hash : PublicKey P → Fin 256 → Bool)
    (J_hash : (Fin 256 → Bool) × Ciphertext P → Fin 256 → Bool)
    (xof : (Fin 256 → Bool) → Scalar) (viewTag : (Fin 256 → Bool) → Tag)
    (k : Scalar) (A : Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
    (s e : Fin P.k → Fin P.n → ZMod P.q) (z : Fin 256 → Bool) (m : Fin P.n → Bool)
    (r e₁ : Fin P.k → Fin P.n → ZMod P.q) (e₂ : Fin P.n → ZMod P.q)
    (hG : (G_hash (m, H_hash (moduleLWEKeyGen A s e))).2 = (r, e₁, e₂))
    (hnoise : polyInfNorm (decryptionNoise P A s e r e₁ e₂ m) < P.q / 4) :
    let pk := moduleLWEKeyGen A s e
    let dk : MLKEM.DecapsKey P := { sk := s, pk := pk, pkHash := H_hash pk, seed := z }
    let kem := KEMScheme.ofMLKEM P G_hash H_hash J_hash
    let R := encrypt P pk m (G_hash (m, H_hash pk)).2
    let S := (G_hash (m, H_hash pk)).1
    let P_stealth := senderDeriveStealthPub g xof (deriveSpendPub g k) S
    scanAnnouncement g kem xof viewTag (recipientViewingMaterial g ⟨k, dk⟩)
        (senderAnnouncement viewTag R S) = some (P_stealth, S) ∧
      recipientDeriveStealthKey xof k S • g = P_stealth := by
  have hB : 4 * polyInfNorm (decryptionNoise P A s e r e₁ e₂ m) + 2 < P.q := by omega
  exact mlkem_efficientCurvy_correct_of_noise_le g P hB G_hash H_hash J_hash xof viewTag k A s e
    z m r e₁ e₂ hG le_rfl

/-- End-to-end probabilistic correctness experiment for Efficient Curvy: draw recipient keys
`(M, sec)`, run sender encapsulation `(P, ann, S)`, scan `ann` with `sec`'s viewing material, and
check that the recipient recovers `P` and derives a stealth private key `p` satisfying
`p • g = P`. -/
noncomputable def efficientCurvyCorrectnessExp [Fintype Scalar] [Nonempty Scalar]
    [DecidableEq G] [DecidableEq Tag]
    (g : G) (kem : KEMScheme PK DK CT K) (xof : K → Scalar) (viewTag : K → Tag) : PMF Bool :=
  (recipientKeyGenProb g kem).bind fun pair =>
    (senderEncapsProb g kem xof viewTag pair.1).map fun sent =>
      match scanAnnouncement g kem xof viewTag (recipientViewingMaterial g pair.2) sent.2.1 with
      | some (P', S') =>
        decide (P' = sent.1 ∧ recipientDeriveStealthKey xof pair.2.spendKey S' • g = sent.1)
      | none => false

/-- **End-to-end probabilistic correctness of Efficient Curvy** (`main.tex:244, 254-290`): for any
`(1 - δ)`-correct KEM, the full Efficient Curvy protocol (key generation, encapsulation, view-tag
scanning, stealth public-key match, and stealth private-key derivation `p • g = P`) succeeds with
probability at least `1 - δ`. -/
theorem efficientCurvy_prob_correctness_ge_one_sub_delta [Fintype Scalar] [Nonempty Scalar]
    [DecidableEq G] [DecidableEq Tag] [DecidableEq K]
    (g : G) (kem : KEMScheme PK DK CT K) (xof : K → Scalar) (viewTag : K → Tag)
    {δ : ℝ} (hδ : IsOneMinusDeltaCorrect kem.keyGen kem.encaps kem.decaps δ) :
    1 - δ ≤ ((efficientCurvyCorrectnessExp g kem xof viewTag) true).toReal := by
  refine le_trans ((isOneMinusDeltaCorrect_iff _ _ _ _).mp hδ) ?_
  rw [kemSuccessProb_eq]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  have hmono :
      ((ProbComp.eval kem.keyGen).bind fun keys =>
        (ProbComp.eval (kem.encaps keys.1)).map fun ck =>
          decide (kem.decaps keys.2 ck.1 = ck.2)) true ≤
        (efficientCurvyCorrectnessExp g kem xof viewTag) true := by
    simp only [efficientCurvyCorrectnessExp, recipientKeyGenProb, senderEncapsProb]
    have hconst :
        ((PMF.uniformOfFintype Scalar).bind fun _ =>
            (ProbComp.eval kem.keyGen).bind fun keys =>
              (ProbComp.eval (kem.encaps keys.1)).map fun ck =>
                decide (kem.decaps keys.2 ck.1 = ck.2)) true =
          ((ProbComp.eval kem.keyGen).bind fun keys =>
            (ProbComp.eval (kem.encaps keys.1)).map fun ck =>
              decide (kem.decaps keys.2 ck.1 = ck.2)) true := by
      simp only [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [← hconst]
    simp only [PMF.bind_bind, PMF.bind_map, PMF.bind_apply, Function.comp_apply, PMF.map_comp]
    refine Summable.tsum_le_tsum (fun k => mul_le_mul_right ?_ _)
      CompleteLattice.summable CompleteLattice.summable
    refine Summable.tsum_le_tsum (fun keys => mul_le_mul_right ?_ _)
      CompleteLattice.summable CompleteLattice.summable
    simp only [PMF.map_apply]
    refine Summable.tsum_le_tsum (fun ck => ?_)
      CompleteLattice.summable CompleteLattice.summable
    by_cases hdec : kem.decaps keys.2 ck.1 = ck.2
    · have hscan := scanAnnouncement_of_decaps_eq g kem xof viewTag k keys.2 ck.1 ck.2 hdec
      simp only [hdec, decide_true, ↓reduceIte, recipientMetaAddress, Function.comp_apply,
        hscan.1, hscan.2, and_self]
      exact le_rfl
    · simp [hdec]
  exact hmono

/-! ### Off-Chain Hash Commitment Scalability (`main.tex:299-301`) -/

/-- Produce an on-chain hash commitment `(commitHash R, ann.tag)` from a full announcement
(`main.tex:300`). -/
@[expose] def toOnChainCommitment {HashVal : Type} (commitHash : CT → HashVal)
    (ann : Announcement CT Tag) : OnChainCommitment HashVal Tag :=
  ⟨commitHash ann.ephemeralPub, ann.tag⟩

/-- **Off-chain retrieval soundness** (`main.tex:299-301`): if an off-chain candidate `R'` matches
the on-chain hash commitment `commitHash R`, then either `R' = R` (producing the identical scan
result as direct on-chain storage) or `(R', R)` is an explicit collision of `commitHash`. -/
theorem offChainCommitment_sound [DecidableEq Tag] {HashVal : Type} (g : G)
    (kem : KEMScheme PK DK CT K) (xof : K → Scalar) (viewTag : K → Tag)
    (commitHash : CT → HashVal) (vm : ViewingMaterial G DK)
    (ann : Announcement CT Tag) (R' : CT)
    (hmatch : commitHash R' = (toOnChainCommitment commitHash ann).ephemeralHash) :
    (R' = ann.ephemeralPub ∧
        scanAnnouncement g kem xof viewTag vm ⟨R', ann.tag⟩ =
          scanAnnouncement g kem xof viewTag vm ann) ∨
      (R' ≠ ann.ephemeralPub ∧ commitHash R' = commitHash ann.ephemeralPub) := by
  by_cases heq : R' = ann.ephemeralPub
  · left
    exact ⟨heq, by subst heq; rfl⟩
  · right
    exact ⟨heq, hmatch⟩

end ProtocolOps

/-! ### View-Tag Filtering Probability (`main.tex:269, 278, 318, 341`) -/

/-- Extract the first `v` bits (e.g., `v = 8` for a 1-byte view tag) of a `t`-bit hash output
(`main.tex:269, 318, 341`). -/
@[expose] def prefixViewTag {t v : ℕ} (hvt : v ≤ t) (hashBits : Fin t → Bool) : Fin v → Bool :=
  fun i => hashBits ⟨i.val, lt_of_lt_of_le i.isLt hvt⟩

/-- **View-tag false-positive probability** (`main.tex:269, 278, 318, 341`): for a uniformly
random `t`-bit hash output and any fixed `v`-bit target tag (`v ≤ t`), the probability of an
accidental view-tag match is exactly `2^(-v)`. -/
theorem viewTag_false_positive_prob {t v : ℕ} (hvt : v ≤ t) (target : Fin v → Bool) :
    ((PMF.uniformOfFintype (Fin t → Bool)).map
        (fun h => decide (prefixViewTag hvt h = target))) true =
      ((2 ^ v : ℕ) : ENNReal)⁻¹ := by
  rw [PMF.map_apply]
  have hcard :
      (Finset.univ.filter (fun h : Fin t → Bool => prefixViewTag hvt h = target)).card =
        2 ^ (t - v) := by
    let e : {h : Fin t → Bool // prefixViewTag hvt h = target} ≃ (Fin (t - v) → Bool) :=
      { toFun := fun h i => h.1 ⟨v + i.val, by omega⟩
        invFun := fun tail =>
          ⟨fun j =>
            if hj : j.val < v then target ⟨j.val, hj⟩ else tail ⟨j.val - v, by omega⟩, by
            funext i
            simp [prefixViewTag, i.isLt]⟩
        left_inv := fun ⟨h, hh⟩ => by
          apply Subtype.ext
          funext j
          by_cases hj : j.val < v
          · simp only [hj, ↓reduceDIte]
            have := congrFun hh ⟨j.val, hj⟩
            simpa [prefixViewTag] using this.symm
          · simp only [hj, ↓reduceDIte]
            congr 1
            ext
            dsimp
            omega
        right_inv := fun tail => by
          funext i
          have hnot : ¬ (v + i.val < v) := by omega
          simp only [hnot, ↓reduceDIte]
          congr 1
          ext
          dsimp
          omega }
    have h1 := Fintype.card_congr e
    rw [Fintype.card_subtype, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h1
    exact h1
  rw [tsum_fintype]
  have hsum' :
      (∑ b : Fin t → Bool,
        @ite ENNReal (true = decide (prefixViewTag hvt b = target)) (Classical.propDecidable _)
          ((PMF.uniformOfFintype (Fin t → Bool)) b) 0) =
      ∑ _b ∈ Finset.univ.filter (fun h : Fin t → Bool => prefixViewTag hvt h = target),
        ((2 ^ t : ℕ) : ENNReal)⁻¹ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : prefixViewTag hvt b = target
    · simp [hb, PMF.uniformOfFintype_apply]
    · simp [hb]
  rw [hsum', Finset.sum_const, nsmul_eq_mul, hcard]
  have hpow : (2 ^ t : ℕ) = 2 ^ (t - v) * 2 ^ v := by
    rw [← pow_add, Nat.sub_add_cancel hvt]
  rw [hpow, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _)),
    ← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (ENNReal.natCast_ne_top _), one_mul]

/-- **1-byte view-tag false-positive rate** (`main.tex:318, 341`): for a 1-byte (`8`-bit) view
tag from a `256`-bit hash, the accidental match probability is `1 / 256`. -/
theorem oneByte_viewTag_false_positive_prob (target : Fin 8 → Bool) :
    ((PMF.uniformOfFintype (Fin 256 → Bool)).map
        (fun h => decide (prefixViewTag (by omega : 8 ≤ 256) h = target))) true =
      (256 : ENNReal)⁻¹ := by
  simpa using viewTag_false_positive_prob (by omega : 8 ≤ 256) target

/-! ### Spending-Key Security (Discrete Logarithm Equivalence & PPT Reduction) -/

section DiscreteLogSecurity

variable {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- **Algebraic equivalence with Discrete Logarithm** (`main.tex:285, 330`): a scalar `p` is a
stealth private key for `P = K + XOF(S) * g` if and only if `p - XOF(S)` is a spending private
key for `K`. -/
theorem stealthKey_eq_iff_spendKey_eq {K : Type} (g : G)
    (xof : K → ZMod q) (Kpub : G) (S : K) (p : ZMod q) :
    p • g = senderDeriveStealthPub g xof Kpub S ↔ (p - xof S) • g = Kpub := by
  simp only [senderDeriveStealthPub, sub_smul, sub_eq_iff_eq_add]

/-- **Non-post-quantum trade-off** (`main.tex:42, 56, 330`): any discrete-log oracle `dlog` on the
curve group immediately recovers the exact stealth private key `p = k + XOF(S)` from the public
stealth address `P` alone (without access to `k` or the viewing key). -/
theorem discreteLog_oracle_recovers_stealthKey {K : Type} {g : G} (hg : g ≠ 0)
    (dlog : G → ZMod q) (hdlog : ∀ x : G, dlog x • g = x)
    (xof : K → ZMod q) (k : ZMod q) (S : K) :
    dlog (senderDeriveStealthPub g xof (deriveSpendPub g k) S) =
      recipientDeriveStealthKey xof k S :=
  smul_left_injective (ZMod q) hg
    ((hdlog _).trans (stealth_keypair_consistency g xof k S))

/-- Fixed-group stealth-key recovery experiment against a strong adversary (such as a colluding
sender and viewing-key holder, `main.tex:285-287`) that receives the recipient's spending public
key `K = k * g`, the KEM public and secret viewing keys `(V, dk)`, the ephemeral ciphertext `R`,
the shared secret `S`, and the derived stealth public key `P = K + XOF(S) * g`, and tries to
output `p = k + XOF(S)`. -/
noncomputable def stealthKeyRecoveryExp {PK DK CT K : Type}
    (g : G) (kem : KEMScheme PK DK CT K) (xof : K → ZMod q)
    (A : G → PK → DK → CT → K → G → ProbComp (ZMod q)) : PMF Bool :=
  (PMF.uniformOfFintype (ZMod q)).bind fun k =>
    (ProbComp.eval kem.keyGen).bind fun keys =>
      (ProbComp.eval (kem.encaps keys.1)).bind fun rs =>
        let Kpub := deriveSpendPub g k
        let P := senderDeriveStealthPub g xof Kpub rs.2
        (ProbComp.eval (A Kpub keys.1 keys.2 rs.1 rs.2 P)).map fun pGuess =>
          decide (pGuess = recipientDeriveStealthKey xof k rs.2)

/-- Explicit reduction from stealth-key recovery to the fixed-group discrete-logarithm experiment
`Cslib.Crypto.dlExperiment`: given a challenge `Kpub = k * g`, generate fresh viewing keys
`(V, dk) ← kem.keyGen` and `(R, S) ← kem.encaps V`, run `A` on `(Kpub, V, dk, R, S, P)`, and
output `pGuess - XOF(S)`. -/
def stealthKeyToDL {PK DK CT K : Type}
    (g : G) (kem : KEMScheme PK DK CT K) (xof : K → ZMod q)
    (A : G → PK → DK → CT → K → G → ProbComp (ZMod q)) (Kpub : G) : ProbComp (ZMod q) := do
  let (V, dk) ← kem.keyGen
  let (R, S) ← kem.encaps V
  let pGuess ← A Kpub V dk R S (senderDeriveStealthPub g xof Kpub S)
  return pGuess - xof S

/-- **Exact fixed-group Discrete Logarithm reduction** (`main.tex:285, 330`): the stealth-key
recovery probability of ANY adversary `A` (even with full access to the viewing key and shared
secret) equals the discrete-logarithm advantage of `stealthKeyToDL g kem xof A` in
`Cslib.Crypto.dlExperiment`. -/
theorem stealthKeyRecovery_eq_dlAdvantage {PK DK CT K : Type}
    (g : G) (kem : KEMScheme PK DK CT K) (xof : K → ZMod q)
    (A : G → PK → DK → CT → K → G → ProbComp (ZMod q)) :
    Game.succProbability (stealthKeyRecoveryExp g kem xof A) =
      dlAdvantage q g (stealthKeyToDL g kem xof A) := by
  congr 1
  simp only [stealthKeyRecoveryExp, dlExperiment, stealthKeyToDL, deriveSpendPub,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    PMF.bind_bind, PMF.pure_bind, PMF.map, Function.comp_def]
  refine congrArg _ (funext fun k => ?_)
  refine congrArg _ (funext fun keys => ?_)
  refine congrArg _ (funext fun rs => ?_)
  refine congrArg _ (funext fun pGuess => ?_)
  congr 1
  rw [decide_eq_decide]
  simp only [recipientDeriveStealthKey]
  exact ⟨fun h => by rw [h, add_sub_cancel_right], fun h => by rw [← h, sub_add_cancel]⟩

end DiscreteLogSecurity

/-! ### Asymptotic PPT Reduction on `PrimeOrderGroupFamily` (`main.tex:285, 330`) -/

section AsymptoticDiscreteLog

/-- Word-level stealth-key recovery game on a `PrimeOrderGroupFamily` `F`: given parameters `d`,
uniform spending key `k`, and an efficiently computable scalar shift `shift n d` (representing
`XOF(S)` known to the sender or viewing-key holder), the adversary receives `(d, encode(K),
encode(P), shift)` and wins iff its binary output equals `k + shift` modulo `F.order d`. -/
noncomputable def familyStealthKeyGame (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (shift : ℕ → F.Desc → ℕ)
    (A : ℕ → F.Desc × List Bool × List Bool × ℕ → ProbComp (List Bool)) (n : ℕ) : Game := do
  let d ← setup n
  let k ← PMF.uniformOfFintype (ZMod (F.order d))
  let Kpub := k • F.generator d
  let s : ZMod (F.order d) := (shift n d : ZMod (F.order d))
  let P := Kpub + s • F.generator d
  let guess ← ProbComp.eval (A n (d, F.encode d Kpub, F.encode d P, shift n d))
  return decide ((ofBits guess : ZMod (F.order d)) = k + s)

/-- Explicit word-level reduction turning a stealth-key adversary `A` on `PrimeOrderGroupFamily`
into a `DiscreteLog` adversary: given `(d, encK)`, compute `encP = add(d, encK, smul(d, shift,
encG))`, run `A` to get `pBits`, and output `(ofBits pBits + (order - shift % order)) % order`
in binary. -/
def familyStealthToDL (F : PrimeOrderGroupFamily) (shift : ℕ → F.Desc → ℕ)
    (A : ℕ → F.Desc × List Bool × List Bool × ℕ → ProbComp (List Bool)) :
    ℕ → F.Desc × List Bool → ProbComp (List Bool) :=
  fun n input =>
    (fun pBits =>
      Nat.bits ((ofBits pBits + (F.order input.1 - shift n input.1 % F.order input.1)) %
        F.order input.1)) <$>
      A n (input.1, input.2,
        F.add (input.1, input.2,
          F.smul (input.1, shift n input.1, F.encode input.1 (F.generator input.1))),
        shift n input.1)

/-- Exact game equality between `familyStealthKeyGame` and `F.discreteLogGame` for the explicit
reduction `familyStealthToDL`. -/
theorem familyStealthKeyGame_eq_discreteLogGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (shift : ℕ → F.Desc → ℕ)
    (A : ℕ → F.Desc × List Bool × List Bool × ℕ → ProbComp (List Bool)) (n : ℕ) :
    familyStealthKeyGame F setup shift A n =
      F.discreteLogGame setup (familyStealthToDL F shift A) n := by
  simp only [familyStealthKeyGame, PrimeOrderGroupFamily.discreteLogGame, familyStealthToDL,
    ProbComp.eval_map, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map,
    Function.comp_def]
  refine congrArg _ (funext fun d => ?_)
  refine congrArg _ (funext fun k => ?_)
  rw [F.smul_encode, F.add_encode]
  refine congrArg _ (funext fun pBits => ?_)
  congr 1
  simp only [decide_eq_decide]
  have hof : ofBits (Nat.bits ((ofBits pBits + (F.order d - shift n d % F.order d)) % F.order d)) =
      (ofBits pBits + (F.order d - shift n d % F.order d)) % F.order d :=
    ofBits_bits _
  rw [hof]
  have hq : 0 < F.order d := (F.prime_order d).pos
  have hle : shift n d % F.order d ≤ F.order d := le_of_lt (Nat.mod_lt _ hq)
  have hcast :
      (((ofBits pBits + (F.order d - shift n d % F.order d)) % F.order d : ℕ) :
          ZMod (F.order d)) =
        (ofBits pBits : ZMod (F.order d)) - (shift n d : ZMod (F.order d)) := by
    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hle, ZMod.natCast_self, ZMod.natCast_mod]
    ring
  rw [hcast]
  exact ⟨fun h => by rw [h, add_sub_cancel_right], fun h => by rw [← h, sub_add_cancel]⟩

/-- **Asymptotic PPT security of Efficient Curvy stealth private keys under `DiscreteLog`**
(`main.tex:285, 330`): if `F.DiscreteLog setup` holds and `shift` is computable in polynomial
time, then every uniform strict PPT adversary trying to recover `p = k + shift` from `(d, K, P,
shift)` has negligible advantage. -/
theorem stealthKeyRecovery_negligible_of_discreteLog (F : PrimeOrderGroupFamily)
    {setup : ℕ → PMF F.Desc} (hdl : F.DiscreteLog setup)
    {shift : ℕ → F.Desc → ℕ}
    (hshift : ComputableInPolyTime (fun p : ℕ × F.Desc => shift p.1 p.2)
      (encPair encUnary F.encDesc) encNat)
    {A : ℕ → F.Desc × List Bool × List Bool × ℕ → ProbComp (List Bool)}
    (hA : IsPPTOn
      (encPair encUnary (encPair F.encDesc (encPair encBits (encPair encBits encNat))))
      encBits (fun x => A x.1 x.2)) :
    Negligible fun n => Game.succProbability (familyStealthKeyGame F setup shift A n) := by
  have hred_ppt :
      IsPPTOn (encPair encUnary (encPair F.encDesc encBits)) encBits
        (fun x => familyStealthToDL F shift A x.1 x.2) := by
    let E := encPair encUnary (encPair F.encDesc encBits)
    have hx1 : ComputableInPolyTime (fun x : ℕ × F.Desc × List Bool => x.1) E encUnary :=
      ComputableInPolyTime.fst encUnary (encPair F.encDesc encBits)
    have hxd : ComputableInPolyTime (fun x : ℕ × F.Desc × List Bool => x.2.1) E F.encDesc :=
      (ComputableInPolyTime.fst F.encDesc encBits).comp
        (ComputableInPolyTime.snd encUnary (encPair F.encDesc encBits))
    have hxk : ComputableInPolyTime (fun x : ℕ × F.Desc × List Bool => x.2.2) E encBits :=
      (ComputableInPolyTime.snd F.encDesc encBits).comp
        (ComputableInPolyTime.snd encUnary (encPair F.encDesc encBits))
    have hsh :
        ComputableInPolyTime (fun x : ℕ × F.Desc × List Bool => shift x.1 x.2.1) E encNat :=
      hshift.comp (hx1.prod hxd)
    have hencG :
        ComputableInPolyTime (fun x : ℕ × F.Desc × List Bool =>
          F.encode x.2.1 (F.generator x.2.1)) E encBits :=
      F.computableInPolyTime_generator.comp hxd
    have hencShiftG :
        ComputableInPolyTime (fun x : ℕ × F.Desc × List Bool =>
          F.smul (x.2.1, shift x.1 x.2.1, F.encode x.2.1 (F.generator x.2.1))) E encBits :=
      F.computableInPolyTime_smul.comp (hxd.prod (hsh.prod hencG))
    have hencP :
        ComputableInPolyTime (fun x : ℕ × F.Desc × List Bool =>
          F.add (x.2.1, x.2.2,
            F.smul (x.2.1, shift x.1 x.2.1, F.encode x.2.1 (F.generator x.2.1)))) E encBits :=
      F.computableInPolyTime_add.comp (hxd.prod (hxk.prod hencShiftG))
    have hprep :
        ComputableInPolyTime
          (fun x : ℕ × F.Desc × List Bool =>
            (x.1, x.2.1, x.2.2,
              F.add (x.2.1, x.2.2,
                F.smul (x.2.1, shift x.1 x.2.1, F.encode x.2.1 (F.generator x.2.1))),
              shift x.1 x.2.1)) E
          (encPair encUnary (encPair F.encDesc (encPair encBits (encPair encBits encNat)))) :=
      hx1.prod (hxd.prod (hxk.prod (hencP.prod hsh)))
    have hpost :
        ComputableInPolyTime
          (fun p : (ℕ × F.Desc × List Bool) × List Bool =>
            Nat.bits ((ofBits p.2 + (F.order p.1.2.1 - shift p.1.1 p.1.2.1 % F.order p.1.2.1)) %
              F.order p.1.2.1))
          (encPair E encBits) encBits := by
      have hp1 := ComputableInPolyTime.fst E encBits
      have hsh' :
          ComputableInPolyTime (fun p : (ℕ × F.Desc × List Bool) × List Bool =>
            shift p.1.1 p.1.2.1) (encPair E encBits) encNat :=
        hsh.comp hp1
      have hq' :
          ComputableInPolyTime (fun p : (ℕ × F.Desc × List Bool) × List Bool =>
            F.order p.1.2.1) (encPair E encBits) encNat :=
        (F.computableInPolyTime_order.comp hxd).comp hp1
      have hof :
          ComputableInPolyTime (fun p : (ℕ × F.Desc × List Bool) × List Bool => ofBits p.2)
            (encPair E encBits) encNat :=
        ComputableInPolyTime.bitsToNat.comp (ComputableInPolyTime.snd E encBits)
      have hmod1 := ComputableInPolyTime.binary_mod' hsh' hq'
      have hsub1 := ComputableInPolyTime.binary_sub' hq' hmod1
      have hadd1 := ComputableInPolyTime.binary_add' hof hsub1
      have hnum := ComputableInPolyTime.binary_mod' hadd1 hq'
      exact ComputableInPolyTime.natBits.comp hnum
    have hpre : IsPPTOn E encBits (fun x =>
        A x.1 (x.2.1, x.2.2,
          F.add (x.2.1, x.2.2,
            F.smul (x.2.1, shift x.1 x.2.1, F.encode x.2.1 (F.generator x.2.1))),
          shift x.1 x.2.1)) :=
      hA.preprocess hprep
    have hres := IsPPTOn.map_with (f := fun (x : ℕ × F.Desc × List Bool) (a : List Bool) =>
      Nat.bits ((ofBits a + (F.order x.2.1 - shift x.1 x.2.1 % F.order x.2.1)) %
        F.order x.2.1)) hpre hpost
    simpa only [familyStealthToDL, E] using hres
  have hneg := hdl (familyStealthToDL F shift A) hred_ppt
  simpa only [familyStealthKeyGame_eq_discreteLogGame F setup shift A] using hneg

end AsymptoticDiscreteLog

/-! ### Stealth Address Unlinkability / Recipient Anonymity (`main.tex:40, 287`) -/

section Unlinkability

variable {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- **One-time stealth address mask (perfect unlinkability under uniform XOF output)**
(`main.tex:40, 287`): if `g` generates `G` (`α ↦ α • g` is bijective) and `xof` maps a shared
secret distribution `μ` to the uniform distribution on `ZMod q`, then the stealth public key
`P = K + XOF(S) * g` is uniformly distributed over `G`, completely independent of the recipient's
spending public key `K`. -/
theorem stealthPub_uniform_of_uniform_xof [Fintype G] {K : Type} {g : G}
    (hg : Function.Bijective fun α : ZMod q => α • g)
    (xof : K → ZMod q) (μ : PMF K)
    (hxof : μ.map xof = PMF.uniformOfFintype (ZMod q)) (Kpub : G) :
    μ.map (fun S => senderDeriveStealthPub g xof Kpub S) = PMF.uniformOfFintype G := by
  have hcomp :
      μ.map (fun S => senderDeriveStealthPub g xof Kpub S) =
        (μ.map xof).map (fun α : ZMod q => α • g + Kpub) := by
    rw [PMF.map_comp]
    refine congrArg (fun f => μ.map f) (funext fun S => ?_)
    simp [senderDeriveStealthPub, add_comm]
  rw [hcomp, hxof]
  have h1 := uniformOfFintype_bind_smul_add (q := q) (g := g) hg.2 Kpub PMF.pure
  have h2 := uniformOfFintype_bind_smul (q := q) (g := g) hg PMF.pure
  simpa only [PMF.map, Function.comp_def, PMF.bind_pure] using h1.trans h2

/-- **Zero distinguishing advantage between any two recipients under uniform XOF output**
(`main.tex:40, 287`): for any two recipients `K₀, K₁ ∈ G`, their stealth public key distributions
are identical. -/
theorem stealthPub_unlinkable_of_uniform_xof {K : Type} {g : G}
    (hg : Function.Bijective fun α : ZMod q => α • g)
    (xof : K → ZMod q) (μ : PMF K)
    (hxof : μ.map xof = PMF.uniformOfFintype (ZMod q)) (K₀ K₁ : G) :
    μ.map (fun S => senderDeriveStealthPub g xof K₀ S) =
      μ.map (fun S => senderDeriveStealthPub g xof K₁ S) := by
  let _ : Fintype G := Fintype.ofBijective _ hg
  rw [stealthPub_uniform_of_uniform_xof hg xof μ hxof K₀,
    stealthPub_uniform_of_uniform_xof hg xof μ hxof K₁]

/-- Real unlinkability game for a recipient spending key `Kpub`: draw `(V, _) ← kem.keyGen` and
`(R, S) ← kem.encaps V`, compute `P = Kpub + XOF(S) * g`, and run distinguisher `D` on
`(V, R, P)`. -/
noncomputable def stealthPubRealGame {PK DK CT K : Type}
    (g : G) (kem : KEMScheme PK DK CT K) (xof : K → ZMod q) (Kpub : G)
    (D : PK → CT → G → ProbComp Bool) : Game :=
  (ProbComp.eval kem.keyGen).bind fun keys =>
    (ProbComp.eval (kem.encaps keys.1)).bind fun rs =>
      ProbComp.eval (D keys.1 rs.1 (senderDeriveStealthPub g xof Kpub rs.2))

/-- Ideal (KEM-decoupled) unlinkability game: replace the real KEM shared secret `S` with an
independent sample `S_ideal ← idealKeyLaw`. -/
noncomputable def stealthPubIdealKeyGame {PK DK CT K : Type}
    (g : G) (kem : KEMScheme PK DK CT K) (xof : K → ZMod q) (idealKeyLaw : PMF K) (Kpub : G)
    (D : PK → CT → G → ProbComp Bool) : Game :=
  (ProbComp.eval kem.keyGen).bind fun keys =>
    (ProbComp.eval (kem.encaps keys.1)).bind fun rs =>
      idealKeyLaw.bind fun S_ideal =>
        ProbComp.eval (D keys.1 rs.1 (senderDeriveStealthPub g xof Kpub S_ideal))

/-- Uniform stealth-address game: `P` is replaced by a fresh uniformly random group element
`U ← G`, completely independent of `Kpub`. -/
noncomputable def stealthPubUniformGame [Fintype G] {PK DK CT K : Type}
    (kem : KEMScheme PK DK CT K) (D : PK → CT → G → ProbComp Bool) : Game :=
  (ProbComp.eval kem.keyGen).bind fun keys =>
    (ProbComp.eval (kem.encaps keys.1)).bind fun rs =>
      (PMF.uniformOfFintype G).bind fun U =>
        ProbComp.eval (D keys.1 rs.1 U)

/-- **Recipient unlinkability bound from KEM key indistinguishability + XOF uniformity**
(`main.tex:40, 287`): for any two recipients `K₀, K₁ ∈ G` and any distinguisher `D`, the
advantage of distinguishing `K₀`'s stealth public key `(V, R, P₀)` from `K₁`'s `(V, R, P₁)` is
bounded by the sum of the two KEM real-vs-ideal distinguishing advantages (when `xof` pushes
`idealKeyLaw` to uniform on `ZMod q`). -/
theorem stealthPub_unlinkability_advantage_le {PK DK CT K : Type} {g : G}
    (hg : Function.Bijective fun α : ZMod q => α • g)
    (kem : KEMScheme PK DK CT K) (xof : K → ZMod q) (idealKeyLaw : PMF K)
    (hxof : idealKeyLaw.map xof = PMF.uniformOfFintype (ZMod q))
    (K₀ K₁ : G) (D : PK → CT → G → ProbComp Bool) :
    Game.advantage (stealthPubRealGame g kem xof K₀ D) (stealthPubRealGame g kem xof K₁ D) ≤
      Game.advantage (stealthPubRealGame g kem xof K₀ D)
          (stealthPubIdealKeyGame g kem xof idealKeyLaw K₀ D) +
        Game.advantage (stealthPubRealGame g kem xof K₁ D)
          (stealthPubIdealKeyGame g kem xof idealKeyLaw K₁ D) := by
  let _ : Fintype G := Fintype.ofBijective _ hg
  have hideal : ∀ Kpub : G,
      stealthPubIdealKeyGame g kem xof idealKeyLaw Kpub D = stealthPubUniformGame kem D := by
    intro Kpub
    simp only [stealthPubIdealKeyGame, stealthPubUniformGame]
    refine congrArg _ (funext fun keys => ?_)
    refine congrArg _ (funext fun rs => ?_)
    rw [← stealthPub_uniform_of_uniform_xof hg xof idealKeyLaw hxof Kpub, PMF.bind_map]
    rfl
  calc
    Game.advantage (stealthPubRealGame g kem xof K₀ D) (stealthPubRealGame g kem xof K₁ D)
        ≤ Game.advantage (stealthPubRealGame g kem xof K₀ D) (stealthPubUniformGame kem D) +
            Game.advantage (stealthPubUniformGame kem D) (stealthPubRealGame g kem xof K₁ D) :=
          Game.advantage_triangle _ _ _
    _ = Game.advantage (stealthPubRealGame g kem xof K₀ D)
            (stealthPubIdealKeyGame g kem xof idealKeyLaw K₀ D) +
          Game.advantage (stealthPubRealGame g kem xof K₁ D)
            (stealthPubIdealKeyGame g kem xof idealKeyLaw K₁ D) := by
          congr 1
          · rw [hideal K₀]
          · rw [Game.advantage_comm, hideal K₁]

end Unlinkability

end Papers.arxiv_2504_06744
