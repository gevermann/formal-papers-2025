module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Correia, Ivan Silva, Ivone Amorim,
   Eva Maia, Isabel Praça, "Federated Learning: An approach with Hybrid Homomorphic Encryption",
   arXiv:2509.03427, https://arxiv.org/abs/2509.03427. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Encryption.Hybrid
public import CslibFrontier.Crypto.Computational.Encryption.KEMDEM
public import CslibFrontier.Crypto.Game.Experiment
public import Papers.arxiv_2509_03427.Protocol

import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Languages.Probabilistic.Traverse
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-!
# Threat Model Security Analysis (Section 4.2: SP.1, SP.2, SP.3, and Confidentiality Breaks)

This module formalizes the threat model, security guarantees, and threat-model boundary attacks
from Section 4.2 (`main.tex:239-248`) of P. Correia, I. Silva, I. Amorim, E. Maia, and I. Praça,
*Federated Learning: An approach with Hybrid Homomorphic Encryption* (`arXiv:2509.03427`),
directly on `Cslib.Crypto.KEM`, `Cslib.Crypto.Encryption`, `Cslib.Crypto.Game`, and
`Cslib.Crypto.distAdvantage`:

- **SP.1 (Transmission confidentiality, `main.tex:243, 246`)**: concrete single-client CPA bounds
  via `Cslib.Crypto.KEM.advantage_hybrid_le` and `Cslib.Crypto.KEM.advantage_hybrid_le_two_mul`,
  asymptotic IND-CPA security via `Cslib.Crypto.Encryption.KEMINDCPA.hybrid_indcpa`, and a full
  `K`-client hybrid-argument reduction (`sp1_multiClient_advantage_le`) via
  `Cslib.Crypto.Game.advantage_hybrid_le_sum` and `Cslib.ProbComp.eval_mapM_splice`.
- **SP.2 (Confidentiality of individual client updates during server aggregation,
  `main.tex:243, 247`)**: data-processing reduction for the honest-but-curious server's entire
  aggregation trace (public/evaluation keys, uploads, all intermediate Algorithm 1 HESD
  ciphertexts, and aggregated ciphertexts, without `HE_sk`), yielding both single-client and
  multi-client bounds as well as simulation-based privacy (`sp2_simulation_privacy_le`).
- **SP.3 (Confidentiality of aggregated global model weights, `main.tex:243, 247`)**: reduction
  for an honest-but-curious server observing `((HE_pk, HE_eval), w_HE^agg)`.
- **Necessity of Assumptions A.1, A.2, and A.4 (`main.tex:241, 247`)**: constructive key-recovery
  and exact distinguishing-advantage-`1` break theorems for a single malicious client holding the
  shared `HE_sk` (`maliciousClient_break_advantage_eq_one`) and for a server colluding with a
  client or malicious TPA (`colludingServer_break_advantage_eq_one`).
-/

public section

namespace Papers.arxiv_2509_03427

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Data-Processing Equality for View Distributions -/

/-- Randomized post-processing data-processing identity: running any local probabilistic
computation `post` on a view distribution `v₀` or `v₁` before invoking distinguisher `D` has the
exact same distinguishing advantage as folding `post` into `D`. -/
private theorem distAdvantage_bind_eq {V W : Type} (v₀ v₁ : ProbComp V) (post : V → ProbComp W)
    (D : W → Experiment) :
    distAdvantage (v₀ >>= post) (v₁ >>= post) D = distAdvantage v₀ v₁ (fun v ↦ post v >>= D) := by
  simp only [distAdvantage, Experiment.advantage, ProbComp.eval_bind, PMF.bind_bind]

namespace HHEFedAvgScheme

variable {q : ℕ} [NeZero q] (S : HHEFedAvgScheme q)

/-! ### SP.1: Confidentiality of Client Updates During Transmission (`main.tex:243, 246`) -/

/-- **SP.1 (Single-Client Transmission Confidentiality — Two-Distinguisher Bound,
`main.tex:243, 246`)**: for any two-stage adversary `A` observing `(HE_pk, HE_eval)` and the
transmitted ciphertext `(sk_HE, w_SKE)`, its CPA advantage is bounded by the KEM advantages of
the two per-bit KEM distinguishers plus the one-time DEM advantage of `toChunkCipher`, directly
by `Cslib.Crypto.KEM.advantage_hybrid_le`. -/
theorem sp1_transmission_advantage_le (valid : List (List (ZMod q)) → List (List (ZMod q)) → Bool)
    {σ : Type}
    (A : TwoStage (S.PK × S.EvalKey) (MessagePair (List (List (ZMod q))))
      (S.KeyCT × List S.SymCT) Bool σ) :
    Experiment.advantage
        (S.toHybridPKE.cpaExperiment (fun _ ↦ valid) A false)
        (S.toHybridPKE.cpaExperiment (fun _ ↦ valid) A true) ≤
      Experiment.advantage
          (S.toServerKeyKEM.cpaExperiment S.sampleSymKey
            (KEM.hybridDistinguisher S.toChunkCipher valid A false) false)
          (S.toServerKeyKEM.cpaExperiment S.sampleSymKey
            (KEM.hybridDistinguisher S.toChunkCipher valid A false) true) +
        Experiment.advantage
          (S.toServerKeyKEM.cpaExperiment S.sampleSymKey
            (KEM.hybridDistinguisher S.toChunkCipher valid A true) false)
          (S.toServerKeyKEM.cpaExperiment S.sampleSymKey
            (KEM.hybridDistinguisher S.toChunkCipher valid A true) true) +
        Experiment.advantage
          (S.toChunkCipher.oneTimeExperiment S.sampleSymKey valid
            (KEM.hybridCipherAdversary S.toServerKeyKEM A) false)
          (S.toChunkCipher.oneTimeExperiment S.sampleSymKey valid
            (KEM.hybridCipherAdversary S.toServerKeyKEM A) true) :=
  KEM.advantage_hybrid_le S.toServerKeyKEM S.sampleSymKey S.toChunkCipher valid A

/-- **SP.1 (Single-Client Transmission Confidentiality — Hidden-Bit Bound,
`main.tex:243, 246`)**: concrete bound with a single hidden-bit KEM distinguisher and one-time
chunk-cipher adversary, directly by `Cslib.Crypto.KEM.advantage_hybrid_le_two_mul`. -/
theorem sp1_transmission_advantage_le_two_mul
    (valid : List (List (ZMod q)) → List (List (ZMod q)) → Bool) {σ : Type}
    (A : TwoStage (S.PK × S.EvalKey) (MessagePair (List (List (ZMod q))))
      (S.KeyCT × List S.SymCT) Bool σ) :
    Experiment.advantage
        (S.toHybridPKE.cpaExperiment (fun _ ↦ valid) A false)
        (S.toHybridPKE.cpaExperiment (fun _ ↦ valid) A true) ≤
      2 * Experiment.advantage
          (S.toServerKeyKEM.cpaExperiment S.sampleSymKey
            (KEM.hybridHiddenBitDistinguisher S.toChunkCipher valid A) false)
          (S.toServerKeyKEM.cpaExperiment S.sampleSymKey
            (KEM.hybridHiddenBitDistinguisher S.toChunkCipher valid A) true) +
        Experiment.advantage
          (S.toChunkCipher.oneTimeExperiment S.sampleSymKey valid
            (KEM.hybridCipherAdversary S.toServerKeyKEM A) false)
          (S.toChunkCipher.oneTimeExperiment S.sampleSymKey valid
            (KEM.hybridCipherAdversary S.toServerKeyKEM A) true) :=
  KEM.advantage_hybrid_le_two_mul S.toServerKeyKEM S.sampleSymKey S.toChunkCipher valid A

/-- **SP.1 (External Eavesdropper Bound, `main.tex:241, 246`)**: external passive eavesdropper
bound using only the public key `HE_pk` (`toKeyKEM.hybrid toChunkCipher`). -/
theorem sp1_external_eavesdropper_advantage_le
    (valid : List (List (ZMod q)) → List (List (ZMod q)) → Bool) {σ : Type}
    (A : TwoStage S.PK (MessagePair (List (List (ZMod q))))
      (S.KeyCT × List S.SymCT) Bool σ) :
    Experiment.advantage
        ((S.toKeyKEM.hybrid S.toChunkCipher).cpaExperiment (fun _ ↦ valid) A false)
        ((S.toKeyKEM.hybrid S.toChunkCipher).cpaExperiment (fun _ ↦ valid) A true) ≤
      2 * Experiment.advantage
          (S.toKeyKEM.cpaExperiment S.sampleSymKey
            (KEM.hybridHiddenBitDistinguisher S.toChunkCipher valid A) false)
          (S.toKeyKEM.cpaExperiment S.sampleSymKey
            (KEM.hybridHiddenBitDistinguisher S.toChunkCipher valid A) true) +
        Experiment.advantage
          (S.toChunkCipher.oneTimeExperiment S.sampleSymKey valid
            (KEM.hybridCipherAdversary S.toKeyKEM A) false)
          (S.toChunkCipher.oneTimeExperiment S.sampleSymKey valid
            (KEM.hybridCipherAdversary S.toKeyKEM A) true) :=
  KEM.advantage_hybrid_le_two_mul S.toKeyKEM S.sampleSymKey S.toChunkCipher valid A

/-- **SP.1 (Asymptotic IND-CPA Security of Serialized HHE Transmission, `main.tex:243, 246`)**:
combining any `KEMINDCPA`-secure HE key-encapsulation layer with a one-time IND-CPA symmetric
cipher yields an asymptotically IND-CPA secure hybrid transmission scheme, directly recalling
`Cslib.Crypto.Encryption.KEMINDCPA.hybrid_indcpa`. -/
theorem sp1_asymptotic_indcpa {keyLen : ℕ → ℕ} {Msg : Type} {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hkem : Encryption.KEMINDCPA keyLen keyGen encaps)
    (hdem : Encryption.DEMOneTimeKeyINDCPAOf encMsg keyLen encryptSym)
    (hkeyGen : IsPPTOn encUnary (encPair encBits encBits) keyGen)
    (hencaps : IsPPTOn (encPair encUnary encBits) (encPair encBits encBits)
      (fun p ↦ encaps p.1 p.2))
    (hencryptSym : IsPPTOn (encKeyedInput encMsg) encBits
      (fun ⟨n, k, msg⟩ ↦ encryptSym n k msg)) :
    Encryption.INDCPAOf encMsg keyGen (Encryption.hybridEncrypt encaps encryptSym) :=
  hkem.hybrid_indcpa hdem hkeyGen hencaps hencryptSym

/-! ### Multi-Client Transcript Hybrid Reduction (`A.1`–`A.5` → `SP.1`) -/

/-- Encrypt one client's chunked weight vector under a fresh independent symmetric key `sk_i`
(Assumptions A.1 and A.2, `main.tex:199, 205, 241`). -/
def encryptClientEntry (pk : S.PK) (entry : List (List (ZMod q)) × ℕ) :
    ProbComp (S.KeyCT × List S.SymCT × ℕ) := do
  let skSym ← S.sampleSymKey
  let skHE ← S.encryptKey pk skSym
  let wSKE ← S.toChunkCipher.encrypt skSym entry.1
  return (skHE, wSKE, entry.2)

/-- Full multi-client channel transcript observed by the honest-but-curious server or a passive
eavesdropper under Assumptions A.1–A.5: `(HE_pk, HE_eval)` together with each client's
`(sk^i_HE, w^i_SKE, n_i)` (never `HE_sk`). -/
def multiClientTranscript (entries : List (List (List (ZMod q)) × ℕ)) :
    ProbComp ((S.PK × S.EvalKey) × List (S.KeyCT × List S.SymCT × ℕ)) := do
  let keys ← S.keyGen
  let uploads ← entries.mapM (S.encryptClientEntry keys.1)
  return ((keys.1, keys.2.2), uploads)

/-- Single-client reduction adversary splicing a challenge hybrid ciphertext `(sk_HE, w_SKE)` at
one client position between `before` and `after`, while simulating all other clients honestly
using only `(HE_pk, HE_eval)`. -/
def spliceClientAdversary (before after : List (List (List (ZMod q)) × ℕ))
    (m₀ m₁ : List (List (ZMod q))) (count : ℕ)
    (D : ((S.PK × S.EvalKey) × List (S.KeyCT × List S.SymCT × ℕ)) → Experiment) :
    TwoStage (S.PK × S.EvalKey) (MessagePair (List (List (ZMod q))))
      (S.KeyCT × List S.SymCT) Bool (S.PK × S.EvalKey) where
  choose pub := return (⟨m₀, m₁⟩, pub)
  guess pub ct := do
    let front ← before.mapM (S.encryptClientEntry pub.1)
    let back ← after.mapM (S.encryptClientEntry pub.1)
    D (pub, front ++ (ct.1, ct.2, count) :: back)

/-- Exact distribution equivalence between the CPA experiment of `spliceClientAdversary` on bit
`b` and running `D` on `multiClientTranscript` with `m₀` (if `b = false`) or `m₁` (if
`b = true`) at the spliced client slot. -/
theorem eval_cpaExperiment_spliceClientAdversary
    (before after : List (List (List (ZMod q)) × ℕ))
    (m₀ m₁ : List (List (ZMod q))) (count : ℕ)
    (D : ((S.PK × S.EvalKey) × List (S.KeyCT × List S.SymCT × ℕ)) → Experiment) (b : Bool) :
    ProbComp.eval
        (S.toHybridPKE.cpaExperiment (fun _ _ _ ↦ true)
          (S.spliceClientAdversary before after m₀ m₁ count D) b) =
      ProbComp.eval
        (S.multiClientTranscript (before ++ (if b then m₁ else m₀, count) :: after) >>= D) := by
  rw [S.eval_toHybridPKE_cpaExperiment]
  simp only [spliceClientAdversary, multiClientTranscript, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.pure_bind, PMF.bind_bind, ↓reduceIte]
  congr 1 with keys : 1
  have hsplice := ProbComp.eval_mapM_splice (S.encryptClientEntry keys.1)
    before (if b then m₁ else m₀, count) after
  have hbind := congrArg
    (fun μ : PMF (List (S.KeyCT × List S.SymCT × ℕ)) ↦
      μ.bind fun uploads ↦ ProbComp.eval (D ((keys.1, keys.2.2), uploads)))
    hsplice
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind] at hbind
  rw [← hbind]
  cases b <;>
    simp only [Bool.false_eq_true, ↓reduceIte, MessagePair.select_false, MessagePair.select_true,
      encryptClientEntry, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]

/-- Concrete single-client confidentiality bound inside a multi-client round: replacing one
client's update `m₀` with `m₁` changes any distinguisher's acceptance probability by at most
`2 * Adv_KEM + Adv_DEM` of the explicit splicing reduction. -/
theorem sp1_singleClient_splice_advantage_le
    (before after : List (List (List (ZMod q)) × ℕ))
    (m₀ m₁ : List (List (ZMod q))) (count : ℕ)
    (D : ((S.PK × S.EvalKey) × List (S.KeyCT × List S.SymCT × ℕ)) → Experiment) :
    distAdvantage
        (S.multiClientTranscript (before ++ (m₀, count) :: after))
        (S.multiClientTranscript (before ++ (m₁, count) :: after)) D ≤
      2 * Experiment.advantage
          (S.toServerKeyKEM.cpaExperiment S.sampleSymKey
            (KEM.hybridHiddenBitDistinguisher S.toChunkCipher (fun _ _ ↦ true)
              (S.spliceClientAdversary before after m₀ m₁ count D)) false)
          (S.toServerKeyKEM.cpaExperiment S.sampleSymKey
            (KEM.hybridHiddenBitDistinguisher S.toChunkCipher (fun _ _ ↦ true)
              (S.spliceClientAdversary before after m₀ m₁ count D)) true) +
        Experiment.advantage
          (S.toChunkCipher.oneTimeExperiment S.sampleSymKey (fun _ _ ↦ true)
            (KEM.hybridCipherAdversary S.toServerKeyKEM
              (S.spliceClientAdversary before after m₀ m₁ count D)) false)
          (S.toChunkCipher.oneTimeExperiment S.sampleSymKey (fun _ _ ↦ true)
            (KEM.hybridCipherAdversary S.toServerKeyKEM
              (S.spliceClientAdversary before after m₀ m₁ count D)) true) := by
  have h0 := S.eval_cpaExperiment_spliceClientAdversary before after m₀ m₁ count D false
  have h1 := S.eval_cpaExperiment_spliceClientAdversary before after m₀ m₁ count D true
  simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1
  have hbound := S.sp1_transmission_advantage_le_two_mul (fun _ _ ↦ true)
    (S.spliceClientAdversary before after m₀ m₁ count D)
  simpa only [distAdvantage, Experiment.advantage, h0, h1] using hbound

/-- The `i`-th hybrid list of client entries interpolating between `m₀` (`i = 0`) and `m₁`
(`i = K`): clients with index `< i` encrypt `m₁`, and clients with index `≥ i` encrypt `m₀`. -/
def hybridEntries {K : ℕ} (m₀ m₁ : Fin K → List (List (ZMod q))) (counts : Fin K → ℕ)
    (i : ℕ) : List (List (List (ZMod q)) × ℕ) :=
  List.ofFn fun k : Fin K ↦ (if k.val < i then m₁ k else m₀ k, counts k)

omit [NeZero q] in
/-- Splitting `hybridEntries` at index `i < K` isolates client `i` between identical prefix and
suffix lists. -/
private theorem hybridEntries_split {K : ℕ} (m₀ m₁ : Fin K → List (List (ZMod q)))
    (counts : Fin K → ℕ) {i : ℕ} (hi : i < K) :
    let before : List (List (List (ZMod q)) × ℕ) :=
      List.ofFn fun k : Fin i ↦ (m₁ ⟨k.val, lt_trans k.isLt hi⟩, counts ⟨k.val, lt_trans k.isLt hi⟩)
    let after : List (List (List (ZMod q)) × ℕ) :=
      List.ofFn fun k : Fin (K - (i + 1)) ↦
        (m₀ ⟨i + 1 + k.val, by omega⟩, counts ⟨i + 1 + k.val, by omega⟩)
    hybridEntries m₀ m₁ counts i = before ++ (m₀ ⟨i, hi⟩, counts ⟨i, hi⟩) :: after ∧
    hybridEntries m₀ m₁ counts (i + 1) = before ++ (m₁ ⟨i, hi⟩, counts ⟨i, hi⟩) :: after := by
  dsimp only
  constructor
  · apply List.ext_getElem
    · simp only [hybridEntries, List.length_ofFn, List.length_append, List.length_cons]
      omega
    · intro j hj₁ hj₂
      simp only [hybridEntries, List.getElem_ofFn]
      rcases Nat.lt_trichotomy j i with hlt | rfl | hgt
      · rw [List.getElem_append_left (by simp [hlt])]
        simp [hlt]
      · rw [List.getElem_append_right (by simp)]
        simp
      · rw [List.getElem_append_right (by simp; omega)]
        have hnotlt : ¬ j < i := by omega
        have hne : j - i ≠ 0 := by omega
        simp only [hnotlt, ↓reduceIte, List.length_ofFn, List.getElem_cons, hne,
          List.getElem_ofFn]
        congr 2 <;> exact Fin.ext (by dsimp only; omega)
  · apply List.ext_getElem
    · simp only [hybridEntries, List.length_ofFn, List.length_append, List.length_cons]
      omega
    · intro j hj₁ hj₂
      simp only [hybridEntries, List.getElem_ofFn]
      rcases Nat.lt_trichotomy j i with hlt | rfl | hgt
      · rw [List.getElem_append_left (by simp [hlt])]
        have hlt' : j < i + 1 := by omega
        simp [hlt']
      · rw [List.getElem_append_right (by simp)]
        simp
      · rw [List.getElem_append_right (by simp; omega)]
        have hnotlt : ¬ j < i + 1 := by omega
        have hne : j - i ≠ 0 := by omega
        simp only [hnotlt, ↓reduceIte, List.length_ofFn, List.getElem_cons, hne,
          List.getElem_ofFn]
        congr 2 <;> exact Fin.ext (by dsimp only; omega)

/-- The `i`-th single-client hybrid adversary for a `K`-client transcript distinguisher `D`
(`i < K`). -/
def clientHopAdversary {K : ℕ} (m₀ m₁ : Fin K → List (List (ZMod q))) (counts : Fin K → ℕ)
    (D : ((S.PK × S.EvalKey) × List (S.KeyCT × List S.SymCT × ℕ)) → Experiment)
    (i : Fin K) :
    TwoStage (S.PK × S.EvalKey) (MessagePair (List (List (ZMod q))))
      (S.KeyCT × List S.SymCT) Bool (S.PK × S.EvalKey) :=
  S.spliceClientAdversary
    (List.ofFn fun k : Fin i.val ↦
      (m₁ ⟨k.val, lt_trans k.isLt i.isLt⟩, counts ⟨k.val, lt_trans k.isLt i.isLt⟩))
    (List.ofFn fun k : Fin (K - (i.val + 1)) ↦
      (m₀ ⟨i.val + 1 + k.val, by omega⟩, counts ⟨i.val + 1 + k.val, by omega⟩))
    (m₀ i) (m₁ i) (counts i) D

/-- **SP.1 (Multi-Client Transmission Confidentiality via Hybrid Argument, `main.tex:243, 246`)**:
for any `K` honest clients with independent symmetric keys, any distinguisher `D` observing
`(HE_pk, HE_eval)` and all `K` client transmissions `(sk^k_HE, w^k_SKE, n_k)` distinguishes two
weight profiles `m₀, m₁` with advantage at most the sum over all `K` clients of each client's
KEM+DEM hybrid advantage (`Cslib.Crypto.Game.advantage_hybrid_le_sum` +
`Cslib.Crypto.KEM.advantage_hybrid_le_two_mul`). -/
theorem sp1_multiClient_advantage_le {K : ℕ} (m₀ m₁ : Fin K → List (List (ZMod q)))
    (counts : Fin K → ℕ)
    (D : ((S.PK × S.EvalKey) × List (S.KeyCT × List S.SymCT × ℕ)) → Experiment) :
    distAdvantage
        (S.multiClientTranscript (List.ofFn fun k ↦ (m₀ k, counts k)))
        (S.multiClientTranscript (List.ofFn fun k ↦ (m₁ k, counts k))) D ≤
      ∑ i : Fin K,
        (2 * Experiment.advantage
            (S.toServerKeyKEM.cpaExperiment S.sampleSymKey
              (KEM.hybridHiddenBitDistinguisher S.toChunkCipher (fun _ _ ↦ true)
                (S.clientHopAdversary m₀ m₁ counts D i)) false)
            (S.toServerKeyKEM.cpaExperiment S.sampleSymKey
              (KEM.hybridHiddenBitDistinguisher S.toChunkCipher (fun _ _ ↦ true)
                (S.clientHopAdversary m₀ m₁ counts D i)) true) +
          Experiment.advantage
            (S.toChunkCipher.oneTimeExperiment S.sampleSymKey (fun _ _ ↦ true)
              (KEM.hybridCipherAdversary S.toServerKeyKEM
                (S.clientHopAdversary m₀ m₁ counts D i)) false)
            (S.toChunkCipher.oneTimeExperiment S.sampleSymKey (fun _ _ ↦ true)
              (KEM.hybridCipherAdversary S.toServerKeyKEM
                (S.clientHopAdversary m₀ m₁ counts D i)) true)) := by
  let games : ℕ → Game := fun i ↦
    ProbComp.eval (S.multiClientTranscript (hybridEntries m₀ m₁ counts i) >>= D)
  have h0 : hybridEntries m₀ m₁ counts 0 = List.ofFn fun k ↦ (m₀ k, counts k) := by
    simp [hybridEntries]
  have hK : hybridEntries m₀ m₁ counts K = List.ofFn fun k ↦ (m₁ k, counts k) := by
    simp only [hybridEntries]
    congr 1
    funext k
    simp [k.isLt]
  have hsum := Game.advantage_hybrid_le_sum games K
  have hstart : distAdvantage
      (S.multiClientTranscript (List.ofFn fun k ↦ (m₀ k, counts k)))
      (S.multiClientTranscript (List.ofFn fun k ↦ (m₁ k, counts k))) D =
      Game.advantage (games 0) (games K) := by
    simp only [distAdvantage, Experiment.advantage, games, h0, hK]
  rw [hstart]
  refine hsum.trans ?_
  have hreindex :
      ∑ i ∈ Finset.range K, Game.advantage (games i) (games (i + 1)) =
        ∑ i : Fin K, Game.advantage (games i.val) (games (i.val + 1)) :=
    (Fin.sum_univ_eq_sum_range (fun i ↦ Game.advantage (games i) (games (i + 1))) K).symm
  rw [hreindex]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  obtain ⟨hL, hR⟩ := hybridEntries_split m₀ m₁ counts i.isLt
  have hstep := S.sp1_singleClient_splice_advantage_le
    (List.ofFn fun k : Fin i.val ↦
      (m₁ ⟨k.val, lt_trans k.isLt i.isLt⟩, counts ⟨k.val, lt_trans k.isLt i.isLt⟩))
    (List.ofFn fun k : Fin (K - (i.val + 1)) ↦
      (m₀ ⟨i.val + 1 + k.val, by omega⟩, counts ⟨i.val + 1 + k.val, by omega⟩))
    (m₀ i) (m₁ i) (counts i) D
  simpa only [games, distAdvantage, Experiment.advantage, hL, hR, clientHopAdversary] using hstep

/-! ### SP.2: Confidentiality During Server Aggregation (`main.tex:243, 247`) -/

/-- Local server aggregation post-processing step (Algorithm 1 + Section 5, `main.tex:216-217,
282`): using ONLY `(HE_pk, HE_eval)` and received uploads (never `HE_sk`), computes all
intermediate HESD ciphertexts and the final aggregated homomorphic ciphertext. -/
def serverAggregationStep
    (view : (S.PK × S.EvalKey) × List (S.KeyCT × List S.SymCT × ℕ)) :
    ProbComp ((S.PK × S.EvalKey) × List (S.KeyCT × List S.SymCT × ℕ) ×
      List (List S.HECT) × List S.HECT) := do
  let hesdOutputs ← view.2.mapM fun u ↦ S.alg1ChunkBasedHESD view.1.2 u.1 u.2.1
  let scaled := List.zipWith (fun he u ↦ S.scaleCipherChunks view.1.2 u.2.2 he) hesdOutputs view.2
  let aggCT := S.sumCipherChunkLists view.1.2 scaled
  return (view.1, view.2, hesdOutputs, aggCT)

/-- Complete view of the honest-but-curious server during the Server Aggregation Phase
(Assumptions A.1–A.4, `main.tex:241, 247`): public/evaluation keys, all client transcripts, all
intermediate HESD homomorphic ciphertexts, and the final aggregated global ciphertext. -/
def serverAggregationView (entries : List (List (List (ZMod q)) × ℕ)) :
    ProbComp ((S.PK × S.EvalKey) × List (S.KeyCT × List S.SymCT × ℕ) ×
      List (List S.HECT) × List S.HECT) :=
  S.multiClientTranscript entries >>= S.serverAggregationStep

/-- **SP.2 (Confidentiality of Individual Client Updates During Aggregation — Single Target
Client, `main.tex:243, 247`)**: any honest-but-curious server distinguisher `D` observing the
entire aggregation trace (including all HESD outputs and aggregated ciphertexts) distinguishes
two updates `m₀, m₁` of a target client with advantage at most one single-client KEM+DEM
reduction (via data-processing + `sp1_singleClient_splice_advantage_le`). -/
theorem sp2_singleClient_during_aggregation_le
    (before after : List (List (List (ZMod q)) × ℕ))
    (m₀ m₁ : List (List (ZMod q))) (count : ℕ)
    (D : ((S.PK × S.EvalKey) × List (S.KeyCT × List S.SymCT × ℕ) ×
      List (List S.HECT) × List S.HECT) → Experiment) :
    distAdvantage
        (S.serverAggregationView (before ++ (m₀, count) :: after))
        (S.serverAggregationView (before ++ (m₁, count) :: after)) D ≤
      2 * Experiment.advantage
          (S.toServerKeyKEM.cpaExperiment S.sampleSymKey
            (KEM.hybridHiddenBitDistinguisher S.toChunkCipher (fun _ _ ↦ true)
              (S.spliceClientAdversary before after m₀ m₁ count
                (fun v ↦ S.serverAggregationStep v >>= D))) false)
          (S.toServerKeyKEM.cpaExperiment S.sampleSymKey
            (KEM.hybridHiddenBitDistinguisher S.toChunkCipher (fun _ _ ↦ true)
              (S.spliceClientAdversary before after m₀ m₁ count
                (fun v ↦ S.serverAggregationStep v >>= D))) true) +
        Experiment.advantage
          (S.toChunkCipher.oneTimeExperiment S.sampleSymKey (fun _ _ ↦ true)
            (KEM.hybridCipherAdversary S.toServerKeyKEM
              (S.spliceClientAdversary before after m₀ m₁ count
                (fun v ↦ S.serverAggregationStep v >>= D))) false)
          (S.toChunkCipher.oneTimeExperiment S.sampleSymKey (fun _ _ ↦ true)
            (KEM.hybridCipherAdversary S.toServerKeyKEM
              (S.spliceClientAdversary before after m₀ m₁ count
                (fun v ↦ S.serverAggregationStep v >>= D))) true) := by
  unfold serverAggregationView
  rw [distAdvantage_bind_eq]
  exact S.sp1_singleClient_splice_advantage_le before after m₀ m₁ count
    (fun v ↦ S.serverAggregationStep v >>= D)

/-- **SP.2 (Confidentiality During Server Aggregation — Full Multi-Client Profile,
`main.tex:243, 247`)**: any honest-but-curious server distinguisher `D` observing the entire
aggregation trace distinguishes two `K`-client update profiles `m₀, m₁` with advantage at most
the `K`-client KEM+DEM hybrid sum. -/
theorem sp2_server_aggregation_confidentiality_le {K : ℕ}
    (m₀ m₁ : Fin K → List (List (ZMod q))) (counts : Fin K → ℕ)
    (D : ((S.PK × S.EvalKey) × List (S.KeyCT × List S.SymCT × ℕ) ×
      List (List S.HECT) × List S.HECT) → Experiment) :
    distAdvantage
        (S.serverAggregationView (List.ofFn fun k ↦ (m₀ k, counts k)))
        (S.serverAggregationView (List.ofFn fun k ↦ (m₁ k, counts k))) D ≤
      ∑ i : Fin K,
        (2 * Experiment.advantage
            (S.toServerKeyKEM.cpaExperiment S.sampleSymKey
              (KEM.hybridHiddenBitDistinguisher S.toChunkCipher (fun _ _ ↦ true)
                (S.clientHopAdversary m₀ m₁ counts
                  (fun v ↦ S.serverAggregationStep v >>= D) i)) false)
            (S.toServerKeyKEM.cpaExperiment S.sampleSymKey
              (KEM.hybridHiddenBitDistinguisher S.toChunkCipher (fun _ _ ↦ true)
                (S.clientHopAdversary m₀ m₁ counts
                  (fun v ↦ S.serverAggregationStep v >>= D) i)) true) +
          Experiment.advantage
            (S.toChunkCipher.oneTimeExperiment S.sampleSymKey (fun _ _ ↦ true)
              (KEM.hybridCipherAdversary S.toServerKeyKEM
                (S.clientHopAdversary m₀ m₁ counts
                  (fun v ↦ S.serverAggregationStep v >>= D) i)) false)
            (S.toChunkCipher.oneTimeExperiment S.sampleSymKey (fun _ _ ↦ true)
              (KEM.hybridCipherAdversary S.toServerKeyKEM
                (S.clientHopAdversary m₀ m₁ counts
                  (fun v ↦ S.serverAggregationStep v >>= D) i)) true)) := by
  unfold serverAggregationView
  rw [distAdvantage_bind_eq]
  exact S.sp1_multiClient_advantage_le m₀ m₁ counts (fun v ↦ S.serverAggregationStep v >>= D)

/-- Zero-filled dummy chunk profile matching the public chunk-length shape of a client update
profile `m` (used by the semi-honest server simulator). -/
def zeroShapeChunks (chunks : List (List (ZMod q))) : List (List (ZMod q)) :=
  chunks.map fun ch ↦ List.replicate ch.length 0

/-- Semi-honest simulator for the honest-but-curious server's aggregation view: knowing only the
public sample counts and chunk dimensions (zero private weights), encrypts zero-filled dummy
chunks under fresh keys and runs Algorithm 1 HESD + homomorphic aggregation. -/
def serverViewSimulator {K : ℕ} (m : Fin K → List (List (ZMod q))) (counts : Fin K → ℕ) :
    ProbComp ((S.PK × S.EvalKey) × List (S.KeyCT × List S.SymCT × ℕ) ×
      List (List S.HECT) × List S.HECT) :=
  S.serverAggregationView (List.ofFn fun k ↦ (zeroShapeChunks (m k), counts k))

/-- **SP.2 (Simulation-Based Semi-Honest Server Privacy, `main.tex:243, 247`)**: the real
honest-but-curious server aggregation view on any client weight profile `m` is indistinguishable
from `serverViewSimulator` (which sees zero private weights) up to the `K`-client KEM+DEM
hybrid advantage. -/
theorem sp2_simulation_privacy_le {K : ℕ}
    (m : Fin K → List (List (ZMod q))) (counts : Fin K → ℕ)
    (D : ((S.PK × S.EvalKey) × List (S.KeyCT × List S.SymCT × ℕ) ×
      List (List S.HECT) × List S.HECT) → Experiment) :
    distAdvantage
        (S.serverAggregationView (List.ofFn fun k ↦ (m k, counts k)))
        (S.serverViewSimulator m counts) D ≤
      ∑ i : Fin K,
        (2 * Experiment.advantage
            (S.toServerKeyKEM.cpaExperiment S.sampleSymKey
              (KEM.hybridHiddenBitDistinguisher S.toChunkCipher (fun _ _ ↦ true)
                (S.clientHopAdversary m (fun k ↦ zeroShapeChunks (m k)) counts
                  (fun v ↦ S.serverAggregationStep v >>= D) i)) false)
            (S.toServerKeyKEM.cpaExperiment S.sampleSymKey
              (KEM.hybridHiddenBitDistinguisher S.toChunkCipher (fun _ _ ↦ true)
                (S.clientHopAdversary m (fun k ↦ zeroShapeChunks (m k)) counts
                  (fun v ↦ S.serverAggregationStep v >>= D) i)) true) +
          Experiment.advantage
            (S.toChunkCipher.oneTimeExperiment S.sampleSymKey (fun _ _ ↦ true)
              (KEM.hybridCipherAdversary S.toServerKeyKEM
                (S.clientHopAdversary m (fun k ↦ zeroShapeChunks (m k)) counts
                  (fun v ↦ S.serverAggregationStep v >>= D) i)) false)
            (S.toChunkCipher.oneTimeExperiment S.sampleSymKey (fun _ _ ↦ true)
              (KEM.hybridCipherAdversary S.toServerKeyKEM
                (S.clientHopAdversary m (fun k ↦ zeroShapeChunks (m k)) counts
                  (fun v ↦ S.serverAggregationStep v >>= D) i)) true)) :=
  S.sp2_server_aggregation_confidentiality_le m (fun k ↦ zeroShapeChunks (m k)) counts D

/-! ### SP.3: Confidentiality of Aggregated Global Model Weights (`main.tex:243, 247`) -/

/-- Local server computation producing the aggregated encrypted global model `((HE_pk, HE_eval),
w_HE^agg)` from client uploads without `HE_sk`. -/
def aggregatedModelStep
    (view : (S.PK × S.EvalKey) × List (S.KeyCT × List S.SymCT × ℕ)) :
    ProbComp ((S.PK × S.EvalKey) × List S.HECT) := do
  let aggCT ← S.serverAggregate view.1.2 view.2
  return (view.1, aggCT)

/-- Server view of the aggregated encrypted global model weights (`main.tex:243, 247`). -/
def aggregatedModelView (entries : List (List (List (ZMod q)) × ℕ)) :
    ProbComp ((S.PK × S.EvalKey) × List S.HECT) :=
  S.multiClientTranscript entries >>= S.aggregatedModelStep

/-- **SP.3 (Confidentiality of Aggregated Model Weights, `main.tex:243, 247`)**: any
honest-but-curious server distinguisher `D` observing `((HE_pk, HE_eval), w_HE^agg)` (without
`HE_sk`) distinguishes two client update profiles `m₀, m₁` (yielding arbitrarily different
aggregated global weights) with advantage at most the `K`-client KEM+DEM hybrid sum. -/
theorem sp3_aggregated_weights_confidentiality_le {K : ℕ}
    (m₀ m₁ : Fin K → List (List (ZMod q))) (counts : Fin K → ℕ)
    (D : ((S.PK × S.EvalKey) × List S.HECT) → Experiment) :
    distAdvantage
        (S.aggregatedModelView (List.ofFn fun k ↦ (m₀ k, counts k)))
        (S.aggregatedModelView (List.ofFn fun k ↦ (m₁ k, counts k))) D ≤
      ∑ i : Fin K,
        (2 * Experiment.advantage
            (S.toServerKeyKEM.cpaExperiment S.sampleSymKey
              (KEM.hybridHiddenBitDistinguisher S.toChunkCipher (fun _ _ ↦ true)
                (S.clientHopAdversary m₀ m₁ counts
                  (fun v ↦ S.aggregatedModelStep v >>= D) i)) false)
            (S.toServerKeyKEM.cpaExperiment S.sampleSymKey
              (KEM.hybridHiddenBitDistinguisher S.toChunkCipher (fun _ _ ↦ true)
                (S.clientHopAdversary m₀ m₁ counts
                  (fun v ↦ S.aggregatedModelStep v >>= D) i)) true) +
          Experiment.advantage
            (S.toChunkCipher.oneTimeExperiment S.sampleSymKey (fun _ _ ↦ true)
              (KEM.hybridCipherAdversary S.toServerKeyKEM
                (S.clientHopAdversary m₀ m₁ counts
                  (fun v ↦ S.aggregatedModelStep v >>= D) i)) false)
            (S.toChunkCipher.oneTimeExperiment S.sampleSymKey (fun _ _ ↦ true)
              (KEM.hybridCipherAdversary S.toServerKeyKEM
                (S.clientHopAdversary m₀ m₁ counts
                  (fun v ↦ S.aggregatedModelStep v >>= D) i)) true)) := by
  unfold aggregatedModelView
  rw [distAdvantage_bind_eq]
  exact S.sp1_multiClient_advantage_le m₀ m₁ counts (fun v ↦ S.aggregatedModelStep v >>= D)

/-! ### Threat-Model Boundary: Malicious Client & Collusion Breaks (`main.tex:241, 247`) -/

/-- Explicit key-recovery attack executed by a single malicious client holding the shared
homomorphic secret key `HE_sk` (`main.tex:247`): decrypts an honest client's `sk_HE` with
`HE_sk`, then decrypts the honest client's symmetric ciphertext chunks `w_SKE` with `sk`. -/
def maliciousClientRecover (sk : S.SK) (skHE : S.KeyCT) (wSKE : List S.SymCT) :
    Option (List (List (ZMod q))) :=
  (S.decryptKey sk skHE).bind fun skSym ↦ S.toChunkCipher.decrypt skSym wSKE

/-- **Malicious-Client Exact Update Recovery (`main.tex:247`)**: under `S.Correct`, a single
malicious client possessing the shared `HE_sk` recovers any honest client's exact quantized
weight chunks from `(sk_HE, w_SKE)`. -/
theorem maliciousClient_recovers_exact_chunks (hS : S.Correct)
    {keys : S.PK × S.SK × S.EvalKey} (hkeys : keys ∈ (ProbComp.eval S.keyGen).support)
    {skSym : S.SKSym} {skHE : S.KeyCT}
    (hskHE : skHE ∈ (ProbComp.eval (S.encryptKey keys.1 skSym)).support)
    {chunks : List (List (ZMod q))} {wSKE : List S.SymCT}
    (hwSKE : wSKE ∈ (ProbComp.eval (S.toChunkCipher.encrypt skSym chunks)).support) :
    S.maliciousClientRecover keys.2.1 skHE wSKE = some chunks := by
  unfold maliciousClientRecover
  rw [hS.keyEnc_correct keys hkeys skSym skHE hskHE, Option.bind_some]
  exact S.toChunkCipher_correct hS skSym chunks wSKE hwSKE

/-- View of a malicious client holding the shared `HE_sk` (from Setup Phase `main.tex:199`) and
observing an honest client's transmission `(sk_HE, w_SKE)` for quantized chunks `chunks`. -/
def maliciousClientView (chunks : List (List (ZMod q))) :
    ProbComp ((S.PK × S.SK × S.EvalKey) × (S.KeyCT × List S.SymCT)) := do
  let keys ← S.keyGen
  let skSym ← S.sampleSymKey
  let skHE ← S.encryptKey keys.1 skSym
  let wSKE ← S.toChunkCipher.encrypt skSym chunks
  return (keys, (skHE, wSKE))

/-- Malicious-client distinguisher checking whether `maliciousClientRecover` returns `some m₀`. -/
def maliciousClientDistinguisher (m₀ : List (List (ZMod q))) :
    ((S.PK × S.SK × S.EvalKey) × (S.KeyCT × List S.SymCT)) → Experiment :=
  fun v ↦ pure (decide (S.maliciousClientRecover v.1.2.1 v.2.1 v.2.2 = some m₀))

/-- Helper: if a deterministic test `f` evaluates to a constant `b` on every point in the support
of `p`, then `p >>= (pure ∘ f)` evaluates to `PMF.pure b`. -/
private theorem eval_bind_pure_eq_of_support {α β : Type} (p : ProbComp α) (f : α → β) (b : β)
    (h : ∀ a ∈ (ProbComp.eval p).support, f a = b) :
    ProbComp.eval (p >>= fun a ↦ pure (f a)) = PMF.pure b := by
  rw [ProbComp.eval_bind]
  have hcongr := Probability.PMF.bind_congr_on_support (ProbComp.eval p)
    (fun a ↦ ProbComp.eval (pure (f a))) (fun _ ↦ PMF.pure b)
    (fun a ha ↦ by rw [ProbComp.eval_pure, h a ha])
  rw [hcongr, PMF.bind_const]

/-- **Total Confidentiality Break Against a Single Malicious Client (`main.tex:247`)**: when
Assumption A.2 fails (a single malicious client exploits the shared `HE_sk`), for any two
distinct chunked updates `m₀ ≠ m₁`, `maliciousClientDistinguisher m₀` achieves exact
distinguishing advantage `1`. -/
theorem maliciousClient_break_advantage_eq_one (hS : S.Correct)
    {m₀ m₁ : List (List (ZMod q))} (hne : m₀ ≠ m₁) :
    distAdvantage (S.maliciousClientView m₀) (S.maliciousClientView m₁)
      (S.maliciousClientDistinguisher m₀) = 1 := by
  have heval0 :
      ProbComp.eval (S.maliciousClientView m₀ >>= S.maliciousClientDistinguisher m₀) =
        PMF.pure true := by
    refine eval_bind_pure_eq_of_support (S.maliciousClientView m₀) _ true fun v hv ↦ ?_
    simp only [maliciousClientView, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hv
    obtain ⟨keys, hkeys, skSym, _, skHE, hskHE, wSKE, hwSKE, rfl⟩ := hv
    rw [S.maliciousClient_recovers_exact_chunks hS hkeys hskHE hwSKE]
    simp
  have heval1 :
      ProbComp.eval (S.maliciousClientView m₁ >>= S.maliciousClientDistinguisher m₀) =
        PMF.pure false := by
    refine eval_bind_pure_eq_of_support (S.maliciousClientView m₁) _ false fun v hv ↦ ?_
    simp only [maliciousClientView, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hv
    obtain ⟨keys, hkeys, skSym, _, skHE, hskHE, wSKE, hwSKE, rfl⟩ := hv
    rw [S.maliciousClient_recovers_exact_chunks hS hkeys hskHE hwSKE]
    simp [hne.symm]
  simp only [distAdvantage, Experiment.advantage, heval0, heval1, Game.advantage_pure_false,
    Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]

/-- View of a colluding server (violating A.4) or a server aided by a malicious TPA leaking
`HE_sk` (violating A.1, `main.tex:241, 247`): observes the full key triple including `HE_sk`
together with the aggregated global ciphertext `w_HE^agg`. -/
noncomputable def colludingServerView {K d : ℕ} (α : ℝ) (chunkSize : ℕ)
    (weights : Fin K → Fin d → ℝ) (counts : Fin K → ℕ) :
    ProbComp ((S.PK × S.SK × S.EvalKey) × List S.HECT) := do
  let keys ← S.keyGen
  let entries : List (List (List (ZMod q)) × ℕ) :=
    List.ofFn fun k : Fin K ↦ (quantizeAndChunk q α chunkSize [List.ofFn (weights k)], counts k)
  let uploads ← entries.mapM (S.encryptClientEntry keys.1)
  let aggCT ← S.serverAggregate keys.2.2 uploads
  return (keys, aggCT)

/-- Colluding-server distinguisher running Algorithm 3 with the leaked `HE_sk` and testing whether
the recovered global model equals `expected`. -/
noncomputable def colludingServerDistinguisher (totalSamples : ℕ) (α : ℝ)
    (expected : List ℝ) : ((S.PK × S.SK × S.EvalKey) × List S.HECT) → Experiment :=
  fun v ↦ pure (decide (S.alg3DecryptAndDequantize v.1.2.1 totalSamples α v.2 = some expected))

/-- **Total Confidentiality Break Under Server–Client Collusion or Malicious TPA
(`main.tex:241, 247`)**: when `HE_sk` is leaked to the server (violating A.1 or A.4), for any
two client weight profiles whose quantized FedAvg models differ (under the no-overflow bound),
running Algorithm 3 achieves exact distinguishing advantage `1` against SP.3. -/
theorem colludingServer_break_advantage_eq_one (hS : S.Correct)
    (hq : Odd q) {K d : ℕ} (hK : 0 < K) {α : ℝ} (hα : 0 < α) (chunkSize : ℕ)
    (weights₀ weights₁ : Fin K → Fin d → ℝ) (counts : Fin K → ℕ)
    (hcap : 127 * ∑ k : Fin K, counts k ≤ q / 2)
    (hne : fedAvg (fun k j ↦ dequantize 8 α (quantize 8 α (weights₀ k j) : ℝ)) counts ≠
      fedAvg (fun k j ↦ dequantize 8 α (quantize 8 α (weights₁ k j) : ℝ)) counts) :
    distAdvantage
        (S.colludingServerView α chunkSize weights₀ counts)
        (S.colludingServerView α chunkSize weights₁ counts)
        (S.colludingServerDistinguisher (∑ k : Fin K, counts k) α
          (List.ofFn (fedAvg
            (fun k j ↦ dequantize 8 α (quantize 8 α (weights₀ k j) : ℝ)) counts))) = 1 := by
  have hrec :
      ∀ (w : Fin K → Fin d → ℝ) (v : (S.PK × S.SK × S.EvalKey) × List S.HECT),
        v ∈ (ProbComp.eval (S.colludingServerView α chunkSize w counts)).support →
        S.alg3DecryptAndDequantize v.1.2.1 (∑ k : Fin K, counts k) α v.2 =
          some (List.ofFn (fedAvg
            (fun k j ↦ dequantize 8 α (quantize 8 α (w k j) : ℝ)) counts)) := by
    intro w v hv
    simp only [colludingServerView, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hv
    obtain ⟨keys, hkeys, uploads, huploads, aggCT, hagg, rfl⟩ := hv
    have hrel := (ProbComp.mem_support_mapM_iff _ _ _).mp huploads
    have hlen : uploads.length = K := by
      have := hrel.length_eq
      simpa using this.symm
    have hget : ∀ k : Fin K,
        uploads[k.val]'(by omega) ∈
          (ProbComp.eval (S.encryptClientEntry keys.1
            (quantizeAndChunk q α chunkSize [List.ofFn (w k)], counts k))).support := by
      intro k
      have hk := List.forall₂_iff_get.mp hrel
      have h := hk.2 k.val (by simp) (by omega)
      simpa using h
    have hex : ∀ k : Fin K, ∃ skSym,
        (uploads[k.val]'(by omega)).1 ∈ (ProbComp.eval (S.encryptKey keys.1 skSym)).support ∧
        (uploads[k.val]'(by omega)).2.1 ∈
          (ProbComp.eval (S.alg2EncryptWeights skSym α chunkSize [List.ofFn (w k)])).support ∧
        (uploads[k.val]'(by omega)).2.2 = counts k := by
      intro k
      have hk := hget k
      simp only [encryptClientEntry, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hk
      obtain ⟨skSym, _, skHE, hskHE, wSKE, hwSKE, heq⟩ := hk
      refine ⟨skSym, ?_, ?_, ?_⟩
      · rw [heq]; exact hskHE
      · rw [heq]; exact hwSKE
      · rw [heq]
    choose skSyms hskHEs hwSKEs hcnts using hex
    have huploads_eq : uploads = List.ofFn fun k : Fin K ↦
        ((uploads[k.val]'(by omega)).1, (uploads[k.val]'(by omega)).2.1, counts k) := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi₁ hi₂
        simp only [List.getElem_ofFn, ← hcnts ⟨i, by omega⟩]
    rw [huploads_eq] at hagg
    exact S.endToEnd_hheFedAvg_exact_quantized hS hq hK hα chunkSize hkeys w counts hcap
      skSyms (fun k ↦ (uploads[k.val]'(by omega)).1)
      (fun k ↦ (uploads[k.val]'(by omega)).2.1) hskHEs hwSKEs hagg
  have hlist_ne :
      List.ofFn (fedAvg (fun k j ↦ dequantize 8 α (quantize 8 α (weights₀ k j) : ℝ)) counts) ≠
      List.ofFn (fedAvg (fun k j ↦ dequantize 8 α (quantize 8 α (weights₁ k j) : ℝ)) counts) := by
    intro heq
    apply hne
    funext j
    have := congrArg (fun l ↦ l[j.val]?) heq
    simpa using this
  have heval0 :
      ProbComp.eval (S.colludingServerView α chunkSize weights₀ counts >>=
        S.colludingServerDistinguisher (∑ k : Fin K, counts k) α
          (List.ofFn (fedAvg
            (fun k j ↦ dequantize 8 α (quantize 8 α (weights₀ k j) : ℝ)) counts))) =
        PMF.pure true := by
    refine eval_bind_pure_eq_of_support _ _ true fun v hv ↦ ?_
    rw [hrec weights₀ v hv]
    simp
  have heval1 :
      ProbComp.eval (S.colludingServerView α chunkSize weights₁ counts >>=
        S.colludingServerDistinguisher (∑ k : Fin K, counts k) α
          (List.ofFn (fedAvg
            (fun k j ↦ dequantize 8 α (quantize 8 α (weights₀ k j) : ℝ)) counts))) =
        PMF.pure false := by
    refine eval_bind_pure_eq_of_support _ _ false fun v hv ↦ ?_
    rw [hrec weights₁ v hv]
    simp [hlist_ne.symm]
  simp only [distAdvantage, Experiment.advantage, heval0, heval1, Game.advantage_pure_false,
    Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]

end HHEFedAvgScheme

end Papers.arxiv_2509_03427
