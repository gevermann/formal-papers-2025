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

public import CslibFrontier.Crypto.Computational.Encryption.Cipher
public import CslibFrontier.Crypto.Computational.Encryption.KEM
public import CslibFrontier.Crypto.Computational.Encryption.KEMDEM
public import CslibFrontier.Crypto.Computational.Encryption.Scheme
public import CslibFrontier.Languages.Probabilistic.Basic
public import Papers.arxiv_2509_03427.Quantization

import CslibFrontier.Languages.Probabilistic.Traverse
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# HHE-Based Federated Learning Protocol and Algorithms 1–3

This module formalizes the Hybrid Homomorphic Encryption Federated Learning (HHE-FL) protocol
from Sections 4.1 and 5 of P. Correia, I. Silva, I. Amorim, E. Maia, and I. Praça,
*Federated Learning: An approach with Hybrid Homomorphic Encryption* (`arXiv:2509.03427`),
directly on top of `Cslib.Crypto.KEM`, `Cslib.Crypto.Cipher`, `Cslib.Crypto.PKE`, and
`Cslib.Crypto.KEM.hybrid`:

- `HHEFedAvgScheme`: algebraic and probabilistic interface for an HHE-FL instantiation pairing a
  symmetric stream cipher over `ZMod q` chunks (PASTA) with an additively homomorphic public-key
  scheme supporting Homomorphic Evaluation of Symmetric Decryption (BFV + HESD).
- Canonical `Cslib.Crypto` bridges: `toKeyKEM`, `toServerKeyKEM`, `toChunkCipher`, and
  `toHybridPKE := toServerKeyKEM.hybrid toChunkCipher`, with correctness derived directly from
  `Cslib.Crypto.KEM.hybrid_correct`.
- Exact formalizations of Algorithm 1 (`alg1ChunkBasedHESD`, `main.tex:286-306`), Algorithm 2
  (`alg2EncryptWeights`, `main.tex:324-351`), Server Aggregation with dropout exclusion
  (`serverAggregate`, `main.tex:217, 282`), and Algorithm 3 (`alg3DecryptAndDequantize`,
  `main.tex:363-404`).
- End-to-end correctness and quantization-error bounds (`endToEnd_hheFedAvg_exact_quantized`,
  `endToEnd_hheFedAvg_error_bound`, `endToEnd_chosenConfig_error_bound`) and dropout-resilient
  round execution (`activeSubset_round_correct`).
-/

public section

namespace Papers.arxiv_2509_03427

open Cslib Cslib.Crypto

/-! ### HHE-FL Cryptographic Architecture and Canonical `Cslib.Crypto` Bridges -/

/-- Hybrid Homomorphic Encryption scheme for Federated Averaging over `ZMod q` chunks
(Sections 4.1 and 5, `main.tex:198-228, 281-404`). Pairs a symmetric cipher on `List (ZMod q)`
chunks (`Cslib.Crypto.Cipher`) with a homomorphic public-key layer generating `(HE_pk, HE_sk,
HE_eval)`, encrypting client symmetric keys, evaluating the symmetric decryption circuit
homomorphically (`hesd`), and aggregating ciphertexts via homomorphic addition and scalar
multiplication. -/
structure HHEFedAvgScheme (q : ℕ) [NeZero q] where
  /-- Homomorphic public key type (`HE_pk`). -/
  PK : Type
  /-- Homomorphic secret key type (`HE_sk`). -/
  SK : Type
  /-- Homomorphic evaluation key type (`HE_eval`). -/
  EvalKey : Type
  /-- Client symmetric key type (`sk_i`). -/
  SKSym : Type
  /-- Homomorphic encryption of a client symmetric key (`sk_HE`). -/
  KeyCT : Type
  /-- Symmetric encryption of a plaintext chunk (`w_SKE` chunk). -/
  SymCT : Type
  /-- Homomorphic encryption of a plaintext chunk (`w_HE` chunk). -/
  HECT : Type
  /-- Setup Phase TPA key generation outputting `(HE_pk, HE_sk, HE_eval)` (`main.tex:199`). -/
  keyGen : ProbComp (PK × SK × EvalKey)
  /-- Setup Phase sampler for each client's unique symmetric key `sk_i` (`main.tex:199`). -/
  sampleSymKey : ProbComp SKSym
  /-- Symmetric cipher encrypting/decrypting `ZMod q` chunks (PASTA, `main.tex:346`). -/
  symCipher : Cipher SKSym (List (ZMod q)) SymCT
  /-- Homomorphic encryption of a client's symmetric key under `HE_pk` (`main.tex:205`). -/
  encryptKey : PK → SKSym → ProbComp KeyCT
  /-- Homomorphic decryption of an encrypted symmetric key under `HE_sk` (`main.tex:247`). -/
  decryptKey : SK → KeyCT → Option SKSym
  /-- Homomorphic Evaluation of Symmetric Decryption on one chunk (Algorithm 1, `main.tex:300`). -/
  hesd : EvalKey → KeyCT → SymCT → ProbComp HECT
  /-- Homomorphic decryption of one ciphertext chunk under `HE_sk` (Algorithm 3, `main.tex:375`).
  -/
  decryptChunk : SK → HECT → Option (List (ZMod q))
  /-- Homomorphic coordinatewise addition of two ciphertext chunks (`main.tex:282`). -/
  homAdd : EvalKey → HECT → HECT → HECT
  /-- Homomorphic scalar multiplication of a ciphertext chunk by a sample count `n_k`
  (`main.tex:282`). -/
  homScalarMul : EvalKey → ℕ → HECT → HECT

namespace HHEFedAvgScheme

variable {q : ℕ} [NeZero q] (S : HHEFedAvgScheme q)

/-- Exact cryptographic correctness of an `HHEFedAvgScheme`: key encryption, symmetric encryption,
HESD transciphering, and homomorphic linear operations all agree with plaintext arithmetic in
`ZMod q`. -/
structure Correct : Prop where
  /-- Decrypting an honestly encrypted symmetric key recovers the symmetric key. -/
  keyEnc_correct :
    ∀ keys ∈ (ProbComp.eval S.keyGen).support,
      ∀ skSym c, c ∈ (ProbComp.eval (S.encryptKey keys.1 skSym)).support →
        S.decryptKey keys.2.1 c = some skSym
  /-- The underlying symmetric cipher is correct (`Cslib.Crypto.Cipher.Correct`). -/
  sym_correct : S.symCipher.Correct
  /-- Algorithm 1 single-chunk HESD transforms an encrypted key and symmetric chunk ciphertext
  into a homomorphic ciphertext decrypting to the original `ZMod q` chunk. -/
  hesd_correct :
    ∀ keys ∈ (ProbComp.eval S.keyGen).support,
      ∀ skSym skHE, skHE ∈ (ProbComp.eval (S.encryptKey keys.1 skSym)).support →
      ∀ chunk symCT, symCT ∈ (ProbComp.eval (S.symCipher.encrypt skSym chunk)).support →
      ∀ heCT, heCT ∈ (ProbComp.eval (S.hesd keys.2.2 skHE symCT)).support →
        S.decryptChunk keys.2.1 heCT = some chunk
  /-- Homomorphic addition adds equal-length encrypted chunks coordinatewise in `ZMod q`. -/
  homAdd_correct :
    ∀ keys ∈ (ProbComp.eval S.keyGen).support,
      ∀ c₁ c₂ v₁ v₂,
        S.decryptChunk keys.2.1 c₁ = some v₁ →
        S.decryptChunk keys.2.1 c₂ = some v₂ →
        v₁.length = v₂.length →
        S.decryptChunk keys.2.1 (S.homAdd keys.2.2 c₁ c₂) =
          some (List.zipWith (· + ·) v₁ v₂)
  /-- Homomorphic scalar multiplication multiplies every coordinate in `ZMod q` by `n`. -/
  homScalarMul_correct :
    ∀ keys ∈ (ProbComp.eval S.keyGen).support,
      ∀ (n : ℕ) c v,
        S.decryptChunk keys.2.1 c = some v →
        S.decryptChunk keys.2.1 (S.homScalarMul keys.2.2 n c) =
          some (v.map (fun x ↦ (n : ZMod q) * x))

/-- The key-encapsulation view of the HE key-encryption layer with public key `(HE_pk, HE_eval)`:
models the exact public material distributed to the server in the Setup Phase (`main.tex:199`). -/
@[expose] def toServerKeyKEM : KEM (S.PK × S.EvalKey) S.SK S.KeyCT S.SKSym where
  keyGen := do
    let keys ← S.keyGen
    return ((keys.1, keys.2.2), keys.2.1)
  encaps p := do
    let skSym ← S.sampleSymKey
    let skHE ← S.encryptKey p.1 skSym
    return (skHE, skSym)
  decaps := S.decryptKey

/-- The key-encapsulation view of the HE key-encryption layer with public key `HE_pk` alone. -/
@[expose] def toKeyKEM : KEM S.PK S.SK S.KeyCT S.SKSym where
  keyGen := do
    let keys ← S.keyGen
    return (keys.1, keys.2.1)
  encaps pk := do
    let skSym ← S.sampleSymKey
    let skHE ← S.encryptKey pk skSym
    return (skHE, skSym)
  decaps := S.decryptKey

/-- Chunkwise symmetric encryption cipher on `List (List (ZMod q))` induced by `S.symCipher`
(Algorithm 2 loop, `main.tex:344-348`). -/
@[expose] def toChunkCipher : Cipher S.SKSym (List (List (ZMod q))) (List S.SymCT) where
  encrypt skSym chunks := chunks.mapM (S.symCipher.encrypt skSym)
  decrypt skSym cts := cts.mapM (S.symCipher.decrypt skSym)

/-- Canonical KEM–DEM hybrid encryption scheme induced by `S` via `Cslib.Crypto.KEM.hybrid`:
encrypting a chunked weight vector outputs `(sk_HE, w_SKE)` with public key `(HE_pk, HE_eval)`. -/
@[expose] def toHybridPKE :
    PKE (S.PK × S.EvalKey) S.SK (List (List (ZMod q))) (S.KeyCT × List S.SymCT) :=
  S.toServerKeyKEM.hybrid S.toChunkCipher

/-- Correctness of `toServerKeyKEM` follows from `S.Correct`. -/
theorem toServerKeyKEM_correct (hS : S.Correct) : S.toServerKeyKEM.Correct := by
  intro pkeys hpkeys ck hck
  simp only [toServerKeyKEM, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hpkeys hck
  obtain ⟨keys, hkeys, rfl⟩ := hpkeys
  obtain ⟨skSym, _, skHE, hskHE, rfl⟩ := hck
  exact hS.keyEnc_correct keys hkeys skSym skHE hskHE

/-- Correctness of `toKeyKEM` follows from `S.Correct`. -/
theorem toKeyKEM_correct (hS : S.Correct) : S.toKeyKEM.Correct := by
  intro pkeys hpkeys ck hck
  simp only [toKeyKEM, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hpkeys hck
  obtain ⟨keys, hkeys, rfl⟩ := hpkeys
  obtain ⟨skSym, _, skHE, hskHE, rfl⟩ := hck
  exact hS.keyEnc_correct keys hkeys skSym skHE hskHE

/-- Correctness of the chunkwise symmetric cipher `toChunkCipher` follows from `S.Correct`. -/
theorem toChunkCipher_correct (hS : S.Correct) : S.toChunkCipher.Correct := by
  intro skSym chunks cts hcts
  have hrel := (ProbComp.mem_support_mapM_iff (S.symCipher.encrypt skSym) chunks cts).mp hcts
  clear hcts
  change cts.mapM (S.symCipher.decrypt skSym) = some chunks
  induction hrel with
  | nil => rfl
  | cons hhead _ ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, hS.sym_correct skSym _ _ hhead, ih,
      Option.bind_some, Option.pure_def]

/-- Correctness of the HHE-FL hybrid encryption scheme `toHybridPKE` follows directly from
`Cslib.Crypto.KEM.hybrid_correct`. -/
theorem toHybridPKE_correct (hS : S.Correct) : S.toHybridPKE.Correct :=
  KEM.hybrid_correct (S.toServerKeyKEM_correct hS) (S.toChunkCipher_correct hS)

/-- Semantic evaluation formula for the CPA experiment of `S.toHybridPKE`, exposing key
generation, fresh symmetric-key sampling, key encryption, and chunk encryption without requiring
callers to unfold `toHybridPKE` or `toServerKeyKEM`. -/
theorem eval_toHybridPKE_cpaExperiment
    (valid : (S.PK × S.EvalKey) → List (List (ZMod q)) → List (List (ZMod q)) → Bool) {σ : Type}
    (A : TwoStage (S.PK × S.EvalKey) (MessagePair (List (List (ZMod q))))
      (S.KeyCT × List S.SymCT) Bool σ) (b : Bool) :
    ProbComp.eval (S.toHybridPKE.cpaExperiment valid A b) =
      (ProbComp.eval S.keyGen).bind fun keys ↦
        (ProbComp.eval (A.choose (keys.1, keys.2.2))).bind fun choice ↦
          if valid (keys.1, keys.2.2) choice.1.msg₀ choice.1.msg₁ = true then
            (ProbComp.eval S.sampleSymKey).bind fun skSym ↦
              (ProbComp.eval (S.encryptKey keys.1 skSym)).bind fun skHE ↦
                (ProbComp.eval (S.toChunkCipher.encrypt skSym (choice.1.select b))).bind
                  fun wSKE ↦ ProbComp.eval (A.guess choice.2 (skHE, wSKE))
          else PMF.pure false := by
  simp only [toHybridPKE, KEM.hybrid, toServerKeyKEM, PKE.cpaExperiment, eval_lrExperiment,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind]

/-! ### Exact Algorithms 1, 2, 3 and Server Aggregation -/

omit [NeZero q] in
/-- Quantize and chunk a multi-layer client model (`main.tex:332-345`, Algorithm 2 lines 1–5):
flattens all layers, clips to `[-α, α]`, scales by `127 / α`, rounds to signed `int8`, encodes
modulo `q`, and splits into chunks of size `chunkSize`. -/
noncomputable def quantizeAndChunk (q : ℕ) (α : ℝ) (chunkSize : ℕ)
    (layers : List (List ℝ)) : List (List (ZMod q)) :=
  splitChunks chunkSize (layers.flatten.map (fun x ↦ ((quantize 8 α x : ℤ) : ZMod q)))

/-- Algorithm 2 (`alg:encrypt`, `main.tex:324-351`): quantize and symmetrically encrypt local
model weights into a list of PASTA ciphertext chunks. -/
@[expose] noncomputable def alg2EncryptWeights (skSym : S.SKSym) (α : ℝ) (chunkSize : ℕ)
    (layers : List (List ℝ)) : ProbComp (List S.SymCT) :=
  S.toChunkCipher.encrypt skSym (quantizeAndChunk q α chunkSize layers)

/-- Client Training Phase upload (`main.tex:205`): encrypts local weights via Algorithm 2 and
encrypts the client's symmetric key `sk_i` under `HE_pk`, outputting `(sk_HE, w_SKE)`. -/
noncomputable def clientTrainUpload (pk : S.PK) (skSym : S.SKSym) (α : ℝ) (chunkSize : ℕ)
    (layers : List (List ℝ)) : ProbComp (S.KeyCT × List S.SymCT) := do
  let skHE ← S.encryptKey pk skSym
  let wSKE ← S.alg2EncryptWeights skSym α chunkSize layers
  return (skHE, wSKE)

/-- Algorithm 1 (`alg:hesd_chunks`, `main.tex:286-306`): Chunk-Based Homomorphic Evaluation of
Symmetric Decryption for a single client. -/
def alg1ChunkBasedHESD (evk : S.EvalKey) (skHE : S.KeyCT) (wSKE : List S.SymCT) :
    ProbComp (List S.HECT) :=
  wSKE.mapM (S.hesd evk skHE)

/-- Homomorphic scalar multiplication applied to every ciphertext chunk of a client
(`main.tex:282`). -/
def scaleCipherChunks (evk : S.EvalKey) (count : ℕ) (cts : List S.HECT) : List S.HECT :=
  cts.map (S.homScalarMul evk count)

/-- Homomorphic chunkwise addition of two encrypted weight chunk lists (`main.tex:282`). -/
def addCipherChunks (evk : S.EvalKey) (cts₁ cts₂ : List S.HECT) : List S.HECT :=
  List.zipWith (S.homAdd evk) cts₁ cts₂

/-- Sum a nonempty list of encrypted chunk vectors homomorphically. -/
def sumCipherChunkLists (evk : S.EvalKey) : List (List S.HECT) → List S.HECT
  | [] => []
  | first :: rest => rest.foldl (S.addCipherChunks evk) first

/-- Server Aggregation Phase (`main.tex:216-217, 282`): runs Algorithm 1 (chunk-based HESD) on
each participating client upload `(sk_HE, w_SKE, n_k)`, scales each client's homomorphic chunks
by `n_k`, and homomorphically sums them across all participating clients (excluding dropouts). -/
def serverAggregate (evk : S.EvalKey) (uploads : List (S.KeyCT × List S.SymCT × ℕ)) :
    ProbComp (List S.HECT) := do
  let scaled ← uploads.mapM fun u ↦ do
    let heParams ← S.alg1ChunkBasedHESD evk u.1 u.2.1
    return S.scaleCipherChunks evk u.2.2 heParams
  return S.sumCipherChunkLists evk scaled

/-- Algorithm 3 (`alg:client_decrypt`, `main.tex:363-404`): decrypts every aggregated ciphertext
chunk with `HE_sk`, concatenates all chunks, restores signed integers via centered modular
decoding modulo `q`, divides by total samples `n`, and dequantizes by `127 / α`. -/
noncomputable def alg3DecryptAndDequantize (sk : S.SK) (totalSamples : ℕ) (α : ℝ)
    (wHE : List S.HECT) : Option (List ℝ) :=
  (wHE.mapM (S.decryptChunk sk)).map fun decryptedChunks ↦
    decryptedChunks.flatten.map fun u ↦
      dequantize 8 α ((centeredDecode q u : ℝ) / (totalSamples : ℝ))

/-! ### Correctness of Algorithms 1–3 and End-to-End HHE-FedAvg -/

/-- Correctness of Algorithm 1 (`alg:hesd_chunks`, `main.tex:286-306`): for any supported key
triple, symmetric key `sk_i`, encrypted key `sk_HE`, and symmetrically encrypted chunk list
`w_SKE`, every output of `alg1ChunkBasedHESD` decrypts chunkwise to the exact plaintext chunks. -/
theorem alg1ChunkBasedHESD_correct (hS : S.Correct)
    {keys : S.PK × S.SK × S.EvalKey} (hkeys : keys ∈ (ProbComp.eval S.keyGen).support)
    {skSym : S.SKSym} {skHE : S.KeyCT}
    (hskHE : skHE ∈ (ProbComp.eval (S.encryptKey keys.1 skSym)).support)
    {chunks : List (List (ZMod q))} {wSKE : List S.SymCT}
    (hwSKE : wSKE ∈ (ProbComp.eval (S.toChunkCipher.encrypt skSym chunks)).support)
    {heParams : List S.HECT}
    (hhe : heParams ∈ (ProbComp.eval (S.alg1ChunkBasedHESD keys.2.2 skHE wSKE)).support) :
    heParams.mapM (S.decryptChunk keys.2.1) = some chunks := by
  have hrel1 := (ProbComp.mem_support_mapM_iff (S.symCipher.encrypt skSym) chunks wSKE).mp hwSKE
  have hrel2 := (ProbComp.mem_support_mapM_iff (S.hesd keys.2.2 skHE) wSKE heParams).mp hhe
  clear hwSKE hhe
  induction hrel1 generalizing heParams with
  | nil =>
    cases hrel2
    rfl
  | cons hhead _ ih =>
    cases hrel2 with
    | cons hhesd htail =>
      simp only [List.mapM_cons, Option.bind_eq_bind,
        hS.hesd_correct keys hkeys skSym skHE hskHE _ _ hhead _ hhesd, ih htail,
        Option.bind_some, Option.pure_def]

/-- Scaling ciphertext chunks by `n` multiplies every decrypted `ZMod q` entry by `n`. -/
theorem decrypt_scaleCipherChunks (hS : S.Correct)
    {keys : S.PK × S.SK × S.EvalKey} (hkeys : keys ∈ (ProbComp.eval S.keyGen).support)
    (count : ℕ) {cts : List S.HECT} {chunks : List (List (ZMod q))}
    (hdec : cts.mapM (S.decryptChunk keys.2.1) = some chunks) :
    (S.scaleCipherChunks keys.2.2 count cts).mapM (S.decryptChunk keys.2.1) =
      some (chunks.map (List.map (fun x ↦ (count : ZMod q) * x))) := by
  induction cts generalizing chunks with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hdec
    subst hdec
    rfl
  | cons c cs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hdec
    obtain ⟨v, hv, vs, hvs, rfl⟩ := hdec
    have htail := ih hvs
    simp only [scaleCipherChunks] at htail ⊢
    simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind,
      hS.homScalarMul_correct keys hkeys count c v hv, htail, Option.bind_some, Option.pure_def]

/-- Adding two encrypted chunk lists with matching chunk-length profiles adds their decrypted
chunks coordinatewise in `ZMod q`. -/
theorem decrypt_addCipherChunks (hS : S.Correct)
    {keys : S.PK × S.SK × S.EvalKey} (hkeys : keys ∈ (ProbComp.eval S.keyGen).support)
    {cts₁ cts₂ : List S.HECT} {chunks₁ chunks₂ : List (List (ZMod q))}
    (hdec₁ : cts₁.mapM (S.decryptChunk keys.2.1) = some chunks₁)
    (hdec₂ : cts₂.mapM (S.decryptChunk keys.2.1) = some chunks₂)
    (hlen : chunks₁.map List.length = chunks₂.map List.length) :
    (S.addCipherChunks keys.2.2 cts₁ cts₂).mapM (S.decryptChunk keys.2.1) =
      some (List.zipWith (List.zipWith (· + ·)) chunks₁ chunks₂) := by
  induction cts₁ generalizing cts₂ chunks₁ chunks₂ with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hdec₁
    subst hdec₁
    cases cts₂ with
    | nil =>
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hdec₂
      subst hdec₂
      rfl
    | cons c₂ cs₂ =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hdec₂
      obtain ⟨_, _, _, _, rfl⟩ := hdec₂
      simp at hlen
  | cons c₁ cs₁ ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hdec₁
    obtain ⟨v₁, hv₁, vs₁, hvs₁, rfl⟩ := hdec₁
    cases cts₂ with
    | nil =>
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hdec₂
      subst hdec₂
      simp at hlen
    | cons c₂ cs₂ =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hdec₂
      obtain ⟨v₂, hv₂, vs₂, hvs₂, rfl⟩ := hdec₂
      simp only [List.map_cons, List.cons.injEq] at hlen
      have htail := ih hvs₁ hvs₂ hlen.2
      simp only [addCipherChunks] at htail ⊢
      simp only [List.zipWith_cons_cons, List.mapM_cons, Option.bind_eq_bind,
        hS.homAdd_correct keys hkeys c₁ c₂ v₁ v₂ hv₁ hv₂ hlen.1,
        htail, Option.bind_some, Option.pure_def]

/-- Folding `addCipherChunks` over a list of chunk lists that all decode to `splitChunks c` of
`d`-element `ZMod q` vectors decrypts to `splitChunks c` of their coordinatewise vector sum. -/
private theorem decrypt_foldl_addCipherChunks (hS : S.Correct)
    {keys : S.PK × S.SK × S.EvalKey} (hkeys : keys ∈ (ProbComp.eval S.keyGen).support)
    (c d : ℕ) :
    ∀ (rest : List (List S.HECT)) (vecs : List (Fin d → ZMod q))
      (accCT : List S.HECT) (accVec : Fin d → ZMod q),
      accCT.mapM (S.decryptChunk keys.2.1) = some (splitChunks c (List.ofFn accVec)) →
      List.Forall₂
        (fun ct v ↦ ct.mapM (S.decryptChunk keys.2.1) = some (splitChunks c (List.ofFn v)))
        rest vecs →
      (rest.foldl (S.addCipherChunks keys.2.2) accCT).mapM (S.decryptChunk keys.2.1) =
        some (splitChunks c (List.ofFn (fun j ↦ accVec j + (vecs.map (fun v ↦ v j)).sum))) := by
  intro rest
  induction rest with
  | nil =>
    intro vecs accCT accVec hacc hrel
    cases hrel
    simpa only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero] using hacc
  | cons ct rest ih =>
    intro vecs accCT accVec hacc hrel
    cases hrel with
    | cons hhead htail =>
      rename_i v vs
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hlen : (splitChunks c (List.ofFn accVec)).map List.length =
          (splitChunks c (List.ofFn v)).map List.length :=
        map_length_splitChunks_eq c (by simp)
      have hstep := S.decrypt_addCipherChunks hS hkeys hacc hhead hlen
      rw [zipWith_splitChunks c (· + ·) (by simp)] at hstep
      have hzip : List.zipWith (· + ·) (List.ofFn accVec) (List.ofFn v) =
          List.ofFn (fun j ↦ accVec j + v j) := by
        apply List.ext_getElem
        · simp
        · intro i hi₁ hi₂
          simp
      rw [hzip] at hstep
      have hres := ih vs (S.addCipherChunks keys.2.2 accCT ct) (fun j ↦ accVec j + v j) hstep htail
      simpa only [add_assoc] using hres

/-- Exact modular decryption of `serverAggregate` for `K` active clients (`0 < K`): running
Algorithm 1 (HESD) on each client, homomorphically scaling by `counts k`, and summing produces
homomorphic ciphertext chunks whose decryption equals `splitChunks chunkSize` of the exact
coordinatewise modular weighted sum `∑ k, (counts k : ZMod q) * (quantize 8 α (weights k j))`. -/
theorem serverAggregate_correct (hS : S.Correct)
    {K d : ℕ} (hK : 0 < K) (α : ℝ) (chunkSize : ℕ)
    {keys : S.PK × S.SK × S.EvalKey} (hkeys : keys ∈ (ProbComp.eval S.keyGen).support)
    (weights : Fin K → Fin d → ℝ) (counts : Fin K → ℕ)
    (skSyms : Fin K → S.SKSym) (skHEs : Fin K → S.KeyCT) (wSKEs : Fin K → List S.SymCT)
    (hskHEs : ∀ k : Fin K, skHEs k ∈ (ProbComp.eval (S.encryptKey keys.1 (skSyms k))).support)
    (hwSKEs : ∀ k : Fin K,
      wSKEs k ∈ (ProbComp.eval
        (S.alg2EncryptWeights (skSyms k) α chunkSize [List.ofFn (weights k)])).support)
    {aggCT : List S.HECT}
    (hagg : aggCT ∈ (ProbComp.eval
      (S.serverAggregate keys.2.2
        (List.ofFn fun k : Fin K ↦ (skHEs k, wSKEs k, counts k)))).support) :
    aggCT.mapM (S.decryptChunk keys.2.1) =
      some (splitChunks chunkSize (List.ofFn fun j : Fin d ↦
        ∑ k : Fin K, (counts k : ZMod q) * ((quantize 8 α (weights k j) : ℤ) : ZMod q))) := by
  simp only [serverAggregate, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hagg
  obtain ⟨scaled, hscaled, rfl⟩ := hagg
  have hrelScaled := (ProbComp.mem_support_mapM_iff _ _ _).mp hscaled
  have hscaled_dec :
      List.Forall₂
        (fun (k : Fin K) (ct : List S.HECT) ↦
          ct.mapM (S.decryptChunk keys.2.1) =
            some (splitChunks chunkSize (List.ofFn fun j : Fin d ↦
              (counts k : ZMod q) * ((quantize 8 α (weights k j) : ℤ) : ZMod q))))
        (List.finRange K) scaled := by
    have hofFn : List.ofFn (fun k : Fin K ↦ (skHEs k, wSKEs k, counts k)) =
        (List.finRange K).map (fun k : Fin K ↦ (skHEs k, wSKEs k, counts k)) :=
      List.ofFn_eq_map
    rw [hofFn, List.forall₂_map_left_iff] at hrelScaled
    refine hrelScaled.imp fun k ct hct ↦ ?_
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hct
    obtain ⟨heParams, hhe, rfl⟩ := hct
    have hdec1 := S.alg1ChunkBasedHESD_correct hS hkeys (hskHEs k) (hwSKEs k) hhe
    have hdec2 := S.decrypt_scaleCipherChunks hS hkeys (counts k) hdec1
    rw [hdec2]
    congr 1
    unfold quantizeAndChunk
    rw [map_splitChunks]
    congr 1
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_ofFn]
    rfl
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  rw [List.finRange_succ] at hscaled_dec
  cases scaled with
  | nil =>
    cases hscaled_dec
  | cons ct0 rest =>
    cases hscaled_dec with
    | cons h0 hrest =>
      rw [sumCipherChunkLists]
      have hrest' :
          List.Forall₂
            (fun ct (v : Fin d → ZMod q) ↦
              ct.mapM (S.decryptChunk keys.2.1) = some (splitChunks chunkSize (List.ofFn v)))
            rest
            ((List.finRange m).map fun k : Fin m ↦ fun j : Fin d ↦
              (counts k.succ : ZMod q) * ((quantize 8 α (weights k.succ j) : ℤ) : ZMod q)) := by
        rw [List.forall₂_map_left_iff] at hrest
        rw [List.forall₂_map_right_iff]
        exact hrest.flip
      have hfold := S.decrypt_foldl_addCipherChunks hS hkeys chunkSize d rest _ ct0 _ h0 hrest'
      rw [hfold]
      congr 3
      funext j
      simp only [List.map_map, Fin.sum_univ_succ]
      congr 1

/-- **End-to-End HHE-FedAvg Exact Quantized Correctness** (Algorithms 1 + 2 + 3 + Eq. (1)):
when `q` is odd, `α > 0`, `0 < K`, `0 < ∑_k n_k`, and the no-overflow condition
`127 * ∑_k n_k ≤ q / 2` holds, composing Client Quantize-and-Encrypt (Algorithm 2), Server
Chunk-Based HESD + Homomorphic Aggregation (Algorithm 1 & Section 5), and Client
Decrypt-and-Dequantize (Algorithm 3) recovers the exact FedAvg of the quantized local weights. -/
theorem endToEnd_hheFedAvg_exact_quantized (hS : S.Correct)
    (hq : Odd q) {K d : ℕ} (hK : 0 < K) {α : ℝ} (hα : 0 < α) (chunkSize : ℕ)
    {keys : S.PK × S.SK × S.EvalKey} (hkeys : keys ∈ (ProbComp.eval S.keyGen).support)
    (weights : Fin K → Fin d → ℝ) (counts : Fin K → ℕ)
    (hcap : 127 * ∑ k : Fin K, counts k ≤ q / 2)
    (skSyms : Fin K → S.SKSym) (skHEs : Fin K → S.KeyCT) (wSKEs : Fin K → List S.SymCT)
    (hskHEs : ∀ k : Fin K, skHEs k ∈ (ProbComp.eval (S.encryptKey keys.1 (skSyms k))).support)
    (hwSKEs : ∀ k : Fin K,
      wSKEs k ∈ (ProbComp.eval
        (S.alg2EncryptWeights (skSyms k) α chunkSize [List.ofFn (weights k)])).support)
    {aggCT : List S.HECT}
    (hagg : aggCT ∈ (ProbComp.eval
      (S.serverAggregate keys.2.2
        (List.ofFn fun k : Fin K ↦ (skHEs k, wSKEs k, counts k)))).support) :
    S.alg3DecryptAndDequantize keys.2.1 (∑ k : Fin K, counts k) α aggCT =
      some (List.ofFn (fedAvg
        (fun k j ↦ dequantize 8 α (quantize 8 α (weights k j) : ℝ)) counts)) := by
  have hdec := S.serverAggregate_correct hS hK α chunkSize hkeys weights counts
    skSyms skHEs wSKEs hskHEs hwSKEs hagg
  unfold alg3DecryptAndDequantize
  rw [hdec, Option.map_some]
  congr 1
  rw [flatten_splitChunks, List.map_ofFn]
  congr 1
  funext j
  simp only [Function.comp_apply]
  have hnoov := centeredDecode_weightedSum_eq hq
    (fun k : Fin K ↦ quantize 8 α (weights k j)) counts (M := 127)
    (fun k ↦ by simpa [intMax_eight] using abs_quantize_le (b := 8) hα (weights k j))
    hcap
  rw [hnoov, fedAvg_eq_div_sum]
  push_cast
  rw [dequantize_div, dequantize_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact dequantize_mul_left 8 α (counts k : ℝ) (quantize 8 α (weights k j) : ℝ)

/-- **End-to-End HHE-FedAvg Quantization Error Bound** (Algorithms 1 + 2 + 3 + Eq. (1)):
under the hypotheses of `endToEnd_hheFedAvg_exact_quantized`, when total samples `∑_k n_k > 0`
and all client weights lie in `[-α, α]`, every decrypted global weight coordinate returned by
Algorithm 3 lies within `α / 254` of the exact plaintext FedAvg Eq. (1). -/
theorem endToEnd_hheFedAvg_error_bound (hS : S.Correct)
    (hq : Odd q) {K d : ℕ} (hK : 0 < K) {α : ℝ} (hα : 0 < α) (chunkSize : ℕ)
    {keys : S.PK × S.SK × S.EvalKey} (hkeys : keys ∈ (ProbComp.eval S.keyGen).support)
    (weights : Fin K → Fin d → ℝ) (counts : Fin K → ℕ)
    (hn : 0 < ∑ k : Fin K, counts k)
    (hcap : 127 * ∑ k : Fin K, counts k ≤ q / 2)
    (hclip : ∀ k j, weights k j ∈ Set.Icc (-α) α)
    (skSyms : Fin K → S.SKSym) (skHEs : Fin K → S.KeyCT) (wSKEs : Fin K → List S.SymCT)
    (hskHEs : ∀ k : Fin K, skHEs k ∈ (ProbComp.eval (S.encryptKey keys.1 (skSyms k))).support)
    (hwSKEs : ∀ k : Fin K,
      wSKEs k ∈ (ProbComp.eval
        (S.alg2EncryptWeights (skSyms k) α chunkSize [List.ofFn (weights k)])).support)
    {aggCT : List S.HECT}
    (hagg : aggCT ∈ (ProbComp.eval
      (S.serverAggregate keys.2.2
        (List.ofFn fun k : Fin K ↦ (skHEs k, wSKEs k, counts k)))).support) :
    ∃ globalWeights : Fin d → ℝ,
      S.alg3DecryptAndDequantize keys.2.1 (∑ k : Fin K, counts k) α aggCT =
        some (List.ofFn globalWeights) ∧
      ∀ j : Fin d, |globalWeights j - fedAvg weights counts j| ≤ α / 254 := by
  refine ⟨fedAvg (fun k j ↦ dequantize 8 α (quantize 8 α (weights k j) : ℝ)) counts, ?_, ?_⟩
  · exact S.endToEnd_hheFedAvg_exact_quantized hS hq hK hα chunkSize hkeys weights counts hcap
      skSyms skHEs wSKEs hskHEs hwSKEs hagg
  · intro j
    exact abs_fedAvg_sub_le hn fun k ↦
      abs_dequantize_quantize_eight_sub_le hα (hclip k j)

/-- **Table 1 Chosen Configuration End-to-End Bound** (`main.tex:425-447`): for `q = 65537`,
`K = 4` training clients, `n_k = 63` batches per client, and clipping bound `α = 5`, the full
HHE-FL protocol executes with zero modular overflow and coordinatewise error at most `5 / 254`
relative to plaintext FedAvg. -/
theorem endToEnd_chosenConfig_error_bound (S : HHEFedAvgScheme pastaModulus) (hS : S.Correct)
    {d : ℕ} (chunkSize : ℕ)
    {keys : S.PK × S.SK × S.EvalKey} (hkeys : keys ∈ (ProbComp.eval S.keyGen).support)
    (weights : Fin 4 → Fin d → ℝ)
    (hclip : ∀ k j, weights k j ∈ Set.Icc (-5 : ℝ) 5)
    (skSyms : Fin 4 → S.SKSym) (skHEs : Fin 4 → S.KeyCT) (wSKEs : Fin 4 → List S.SymCT)
    (hskHEs : ∀ k : Fin 4, skHEs k ∈ (ProbComp.eval (S.encryptKey keys.1 (skSyms k))).support)
    (hwSKEs : ∀ k : Fin 4,
      wSKEs k ∈ (ProbComp.eval
        (S.alg2EncryptWeights (skSyms k) 5 chunkSize [List.ofFn (weights k)])).support)
    {aggCT : List S.HECT}
    (hagg : aggCT ∈ (ProbComp.eval
      (S.serverAggregate keys.2.2
        (List.ofFn fun k : Fin 4 ↦ (skHEs k, wSKEs k, 63)))).support) :
    ∃ globalWeights : Fin d → ℝ,
      S.alg3DecryptAndDequantize keys.2.1 252 5 aggCT = some (List.ofFn globalWeights) ∧
      ∀ j : Fin d, |globalWeights j - fedAvg weights (fun _ ↦ 63) j| ≤ 5 / 254 := by
  have hsum : ∑ _ : Fin 4, (63 : ℕ) = 252 := by simp
  have h := S.endToEnd_hheFedAvg_error_bound hS pastaModulus_odd (by norm_num) (α := 5)
    (by norm_num) chunkSize hkeys weights (fun _ ↦ 63) (by simp)
    (by rw [hsum, pastaModulus_eq]; norm_num) hclip skSyms skHEs wSKEs hskHEs hwSKEs hagg
  simpa only [hsum] using h

/-! ### Section 4.1 (`main.tex:193-228`): Dropout-Resilient Round Execution -/

/-- One training-and-aggregation round with client dropouts (`main.tex:217`): given `N` registered
clients and an active subset `active : List (Fin N)` of clients that complete local training
without dropping out, the server aggregates only `active` clients and clients recover the exact
quantized FedAvg over the participating subset. -/
theorem activeSubset_round_correct (hS : S.Correct)
    (hq : Odd q) {N d : ℕ} (active : List (Fin N)) (hact : 0 < active.length)
    {α : ℝ} (hα : 0 < α) (chunkSize : ℕ)
    {keys : S.PK × S.SK × S.EvalKey} (hkeys : keys ∈ (ProbComp.eval S.keyGen).support)
    (weights : Fin N → Fin d → ℝ) (counts : Fin N → ℕ)
    (hn : 0 < ∑ k : Fin active.length, counts (active.get k))
    (hcap : 127 * ∑ k : Fin active.length, counts (active.get k) ≤ q / 2)
    (hclip : ∀ k : Fin active.length, ∀ j : Fin d, weights (active.get k) j ∈ Set.Icc (-α) α)
    (skSyms : Fin N → S.SKSym) (skHEs : Fin N → S.KeyCT) (wSKEs : Fin N → List S.SymCT)
    (hskHEs : ∀ i : Fin N, skHEs i ∈ (ProbComp.eval (S.encryptKey keys.1 (skSyms i))).support)
    (hwSKEs : ∀ i : Fin N,
      wSKEs i ∈ (ProbComp.eval
        (S.alg2EncryptWeights (skSyms i) α chunkSize [List.ofFn (weights i)])).support)
    {aggCT : List S.HECT}
    (hagg : aggCT ∈ (ProbComp.eval
      (S.serverAggregate keys.2.2
        (active.map fun i ↦ (skHEs i, wSKEs i, counts i)))).support) :
    ∃ globalWeights : Fin d → ℝ,
      S.alg3DecryptAndDequantize keys.2.1
          (∑ k : Fin active.length, counts (active.get k)) α aggCT =
        some (List.ofFn globalWeights) ∧
      ∀ j : Fin d,
        |globalWeights j -
          fedAvg (fun k ↦ weights (active.get k)) (fun k ↦ counts (active.get k)) j| ≤
        α / 254 := by
  have hmap : active.map (fun i ↦ (skHEs i, wSKEs i, counts i)) =
      List.ofFn (fun k : Fin active.length ↦
        (skHEs (active.get k), wSKEs (active.get k), counts (active.get k))) := by
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      simp
  rw [hmap] at hagg
  exact S.endToEnd_hheFedAvg_error_bound hS hq hact hα chunkSize hkeys
    (fun k ↦ weights (active.get k)) (fun k ↦ counts (active.get k)) hn hcap hclip
    (fun k ↦ skSyms (active.get k)) (fun k ↦ skHEs (active.get k))
    (fun k ↦ wSKEs (active.get k)) (fun k ↦ hskHEs (active.get k))
    (fun k ↦ hwSKEs (active.get k)) hagg

end HHEFedAvgScheme

end Papers.arxiv_2509_03427
