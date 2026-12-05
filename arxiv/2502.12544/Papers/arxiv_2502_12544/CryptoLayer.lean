module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachith Dassanayaka, "Mixing Algorithm for
   Extending the Tiers of the Unapparent Information Send through the Audio Streams",
   arXiv:2502.12544, https://arxiv.org/abs/2502.12544. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12544.Mixing
public import Papers.arxiv_2502_12544.SignalAnalysis
public import CslibFrontier.Crypto.Computational.Encryption.Cipher
public import Cslib.Crypto.Protocols.PerfectSecrecy.Basic
import Mathlib.Tactic.Positivity

/-!
# Dual-Layer Cryptographic Composition & Non-Vacuity Witnesses

Formalization of the dual-layer encryption-then-steganography architecture from Sections 3.3, 4.1,
4.2, 6, and 7 of Sachith Dassanayaka, *"Mixing Algorithm for Extending the Tiers of the Unapparent
Information Send through the Audio Streams"* (`arXiv:2502.12544`), built directly on upstream
`Cslib.Crypto.Cipher` (`CslibFrontier`) and `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`
(`Cslib`).

## Main definitions

* `Papers.arxiv_2502_12544.LengthPreserving`: byte-length preservation of a symmetric cipher
  (Section 4.1: encryption does not alter message byte length).
* `Papers.arxiv_2502_12544.stegoCipher`, `Papers.arxiv_2502_12544.stegoCipherFixed`:
  composition of a symmetric `Cslib.Crypto.Cipher` with Regular or Excessive audio embedding.
* `Papers.arxiv_2502_12544.embedAdversary`, `Papers.arxiv_2502_12544.embedFixedAdversary`:
  black-box two-stage reduction adversaries capturing full compromise of the steganographic layer.
* `Papers.arxiv_2502_12544.stegoEncScheme`: information-theoretic `EncScheme` obtained by
  composing an `EncScheme` over `FixedBytes m` with audio steganographic embedding.
* `Papers.arxiv_2502_12544.byteOtpCipher`, `Papers.arxiv_2502_12544.byteOtpEncScheme`:
  concrete modular-byte one-time pad instantiations on `FixedBytes m`.

## Main results

* `Papers.arxiv_2502_12544.stegoCipher_correct_on`,
  `Papers.arxiv_2502_12544.stegoCipherFixed_correct`: end-to-end encrypt-embed / extract-decrypt
  correctness, header preservation, and length preservation.
* `Papers.arxiv_2502_12544.stegoCipher_oneTimeAdvantage_eq`,
  `Papers.arxiv_2502_12544.stegoCipherFixed_oneTimeAdvantage_eq`: exact zero-loss one-time
  chosen-plaintext security reduction showing message confidentiality holds even if the
  steganographic layer is completely compromised (Section 7).
* `Papers.arxiv_2502_12544.stegoEncScheme_perfectlySecret`: preservation of information-theoretic
  perfect secrecy under audio steganographic embedding.
* `Papers.arxiv_2502_12544.nonvacuity_wav_dual_layer`: unconditional non-degenerate joint witness
  for a 44-byte-header WAV-sized cover audio stream (`M = 120`) and multi-byte messages (`m = 2, 3`)
  establishing correctness, perfect secrecy, and strictly positive cover/distortion energies.
-/

public section

namespace Papers.arxiv_2502_12544

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.PerfectSecrecy

/-! ### Length-preserving symmetric cipher composition (`Cslib.Crypto.Cipher`) -/

/-- A byte-stream symmetric cipher is length-preserving if every ciphertext in the support of
encryption has the exact same byte length as the plaintext (Section 4.1). -/
def LengthPreserving {K : Type} (E : Cipher K (List Byte) (List Byte)) : Prop :=
  ∀ k msg ct, ct ∈ (ProbComp.eval (E.encrypt k msg)).support → ct.length = msg.length

/-- Compose a variable-length symmetric cipher `E` with Regular or Excessive steganographic
embedding into a fixed cover audio stream `cover` with header length `H` and message format byte
`fmt` (Sections 4.1 & 4.2). -/
def stegoCipher {K : Type} (E : Cipher K (List Byte) (List Byte)) (mode : HideMode) (H : ℕ)
    (cover : List Byte) (fmt : Byte) : Cipher K (List Byte) (List Byte) where
  encrypt k msg := do
    let ct ← E.encrypt k msg
    return embed mode H cover fmt ct
  decrypt k stego :=
    match extract H stego with
    | some (_, ct) => E.decrypt k ct
    | none => none

/-- End-to-end correctness, length preservation, and header preservation of `stegoCipher` for
every admissible message length `msg.length < 2 ^ 32`. -/
theorem stegoCipher_correct_on {K : Type} {E : Cipher K (List Byte) (List Byte)}
    {mode : HideMode} {H : ℕ} {cover : List Byte} {fmt : Byte}
    (hcorr : E.Correct) (hlen : LengthPreserving E)
    {k : K} {msg stego : List Byte}
    (hadm : admissible mode cover.length H msg.length) (hsize : msg.length < 2 ^ 32)
    (hstego : stego ∈ (ProbComp.eval ((stegoCipher E mode H cover fmt).encrypt k msg)).support) :
    (stegoCipher E mode H cover fmt).decrypt k stego = some msg ∧
    stego.length = cover.length ∧
    stego.take H = cover.take H := by
  simp only [stegoCipher, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hstego
  rcases hstego with ⟨ct, hct, rfl⟩
  have hctlen : ct.length = msg.length := hlen k msg ct hct
  have hadm' : admissible mode cover.length H ct.length := by rw [hctlen]; exact hadm
  have hsize' : ct.length < 2 ^ 32 := by rw [hctlen]; exact hsize
  refine ⟨?_, length_embed mode H cover fmt ct, embed_take_header mode H cover fmt ct⟩
  simp only [stegoCipher, extract_embed_of_admissible hadm' hsize']
  exact hcorr k msg ct hct

/-- Fixed-length (`FixedBytes m`) symmetric cipher composed with audio steganography. -/
def stegoCipherFixed {K : Type} {m : ℕ} (E : Cipher K (FixedBytes m) (FixedBytes m))
    (mode : HideMode) (H : ℕ) (cover : List Byte) (fmt : Byte) :
    Cipher K (FixedBytes m) (List Byte) where
  encrypt k msg := do
    let ct ← E.encrypt k msg
    return embed mode H cover fmt ct.toList
  decrypt k stego :=
    match extract H stego with
    | some (_, ct) =>
      if h : ct.length = m then E.decrypt k (FixedBytes.ofListExact ct h) else none
    | none => none

private theorem fixedBytes_ofListExact_toList {m : ℕ} (ct : FixedBytes m) :
    FixedBytes.ofListExact ct.toList (FixedBytes.length_toList ct) = ct := by
  have hto : (FixedBytes.ofListExact ct.toList (FixedBytes.length_toList ct)).toList =
      ct.toList := FixedBytes.toList_ofListExact ct.toList (FixedBytes.length_toList ct)
  funext i
  have hi : i.val < ct.toList.length := by rw [FixedBytes.length_toList]; exact i.isLt
  have hget := congrArg (fun l => l[i.val]?) hto
  simp only [FixedBytes.toList, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at hget
  exact hget

/-- On fixed-length messages `FixedBytes m`, `stegoCipherFixed` satisfies the exact upstream
`Cslib.Crypto.Cipher.Correct` predicate whenever the cover audio meets the capacity bound and
`m < 2 ^ 32`. -/
theorem stegoCipherFixed_correct {K : Type} {m : ℕ}
    {E : Cipher K (FixedBytes m) (FixedBytes m)} {mode : HideMode} {H : ℕ} {cover : List Byte}
    {fmt : Byte} (hcorr : E.Correct) (hadm : admissible mode cover.length H m)
    (hsize : m < 2 ^ 32) :
    (stegoCipherFixed E mode H cover fmt).Correct := by
  intro k msg stego hstego
  simp only [stegoCipherFixed, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hstego
  rcases hstego with ⟨ct, hct, rfl⟩
  have hadm' : admissible mode cover.length H ct.toList.length := by
    rw [FixedBytes.length_toList]; exact hadm
  have hsize' : ct.toList.length < 2 ^ 32 := by
    rw [FixedBytes.length_toList]; exact hsize
  simp only [stegoCipherFixed, extract_embed_of_admissible hadm' hsize',
    FixedBytes.length_toList, ↓reduceDIte, fixedBytes_ofListExact_toList]
  exact hcorr k msg ct hct

/-! ### Dual-layer computational security reduction (Section 7) -/

/-- Black-box two-stage reduction adversary that embeds a raw ciphertext challenge into the known
cover audio stream `(mode, H, cover, fmt)` before invoking the steganographic adversary `A`. -/
def embedAdversary {M σ : Type} (mode : HideMode) (H : ℕ) (cover : List Byte) (fmt : Byte)
    (A : TwoStage Unit (MessagePair M) (List Byte) Bool σ) :
    TwoStage Unit (MessagePair M) (List Byte) Bool σ where
  choose := A.choose
  guess state ct := A.guess state (embed mode H cover fmt ct)

/-- Fixed-length version of `embedAdversary` mapping `FixedBytes m` ciphertexts into embedded
audio streams. -/
def embedFixedAdversary {M σ : Type} {m : ℕ} (mode : HideMode) (H : ℕ) (cover : List Byte)
    (fmt : Byte) (A : TwoStage Unit (MessagePair M) (List Byte) Bool σ) :
    TwoStage Unit (MessagePair M) (FixedBytes m) Bool σ where
  choose := A.choose
  guess state ct := A.guess state (embed mode H cover fmt ct.toList)

/-- Exact distribution identity between the one-time CPA experiment of `stegoCipher` and the
one-time CPA experiment of the underlying cipher `E` with the reduction adversary
`embedAdversary` (Section 7 dual-layer confidentiality). -/
theorem stegoCipher_eval_oneTimeExperiment {K σ : Type}
    (E : Cipher K (List Byte) (List Byte)) (mode : HideMode) (H : ℕ) (cover : List Byte)
    (fmt : Byte) (sampleKey : ProbComp K) (valid : List Byte → List Byte → Bool)
    (A : TwoStage Unit (MessagePair (List Byte)) (List Byte) Bool σ) (b : Bool) :
    ProbComp.eval ((stegoCipher E mode H cover fmt).oneTimeExperiment sampleKey valid A b) =
      ProbComp.eval (E.oneTimeExperiment sampleKey valid
        (embedAdversary mode H cover fmt A) b) := by
  simp only [Cipher.oneTimeExperiment, ProbComp.eval_bind, eval_lrExperiment, stegoCipher,
    embedAdversary]
  congr 1; funext k
  congr 1; funext p
  split
  · simp [ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  · rfl

/-- Zero-loss advantage preservation (Section 7): even if the steganographic embedding algorithm,
mode, header length, format byte, and cover audio are completely known to the adversary, its
one-time distinguishing advantage against `stegoCipher` equals the advantage of `embedAdversary`
against the underlying cipher `E`. -/
theorem stegoCipher_oneTimeAdvantage_eq {K σ : Type}
    (E : Cipher K (List Byte) (List Byte)) (mode : HideMode) (H : ℕ) (cover : List Byte)
    (fmt : Byte) (sampleKey : ProbComp K) (valid : List Byte → List Byte → Bool)
    (A : TwoStage Unit (MessagePair (List Byte)) (List Byte) Bool σ) :
    Experiment.advantage
        ((stegoCipher E mode H cover fmt).oneTimeExperiment sampleKey valid A false)
        ((stegoCipher E mode H cover fmt).oneTimeExperiment sampleKey valid A true) =
      Experiment.advantage
        (E.oneTimeExperiment sampleKey valid (embedAdversary mode H cover fmt A) false)
        (E.oneTimeExperiment sampleKey valid (embedAdversary mode H cover fmt A) true) := by
  simp only [Experiment.advantage, stegoCipher_eval_oneTimeExperiment]

/-- Exact distribution identity for fixed-length messages `FixedBytes m`. -/
theorem stegoCipherFixed_eval_oneTimeExperiment {K σ : Type} {m : ℕ}
    (E : Cipher K (FixedBytes m) (FixedBytes m)) (mode : HideMode) (H : ℕ) (cover : List Byte)
    (fmt : Byte) (sampleKey : ProbComp K) (valid : FixedBytes m → FixedBytes m → Bool)
    (A : TwoStage Unit (MessagePair (FixedBytes m)) (List Byte) Bool σ) (b : Bool) :
    ProbComp.eval ((stegoCipherFixed E mode H cover fmt).oneTimeExperiment sampleKey valid A b) =
      ProbComp.eval (E.oneTimeExperiment sampleKey valid
        (embedFixedAdversary mode H cover fmt A) b) := by
  simp only [Cipher.oneTimeExperiment, ProbComp.eval_bind, eval_lrExperiment, stegoCipherFixed,
    embedFixedAdversary]
  congr 1; funext k
  congr 1; funext p
  split
  · simp [ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  · rfl

/-- Zero-loss advantage preservation for fixed-length messages `FixedBytes m`. -/
theorem stegoCipherFixed_oneTimeAdvantage_eq {K σ : Type} {m : ℕ}
    (E : Cipher K (FixedBytes m) (FixedBytes m)) (mode : HideMode) (H : ℕ) (cover : List Byte)
    (fmt : Byte) (sampleKey : ProbComp K) (valid : FixedBytes m → FixedBytes m → Bool)
    (A : TwoStage Unit (MessagePair (FixedBytes m)) (List Byte) Bool σ) :
    Experiment.advantage
        ((stegoCipherFixed E mode H cover fmt).oneTimeExperiment sampleKey valid A false)
        ((stegoCipherFixed E mode H cover fmt).oneTimeExperiment sampleKey valid A true) =
      Experiment.advantage
        (E.oneTimeExperiment sampleKey valid (embedFixedAdversary mode H cover fmt A) false)
        (E.oneTimeExperiment sampleKey valid (embedFixedAdversary mode H cover fmt A) true) := by
  simp only [Experiment.advantage, stegoCipherFixed_eval_oneTimeExperiment]

/-! ### Information-theoretic perfect secrecy preservation (`Cslib` `EncScheme`) -/

/-- Compose an information-theoretic `EncScheme` on `FixedBytes m` with Regular or Excessive audio
steganographic embedding. -/
noncomputable def stegoEncScheme {K : Type} {m : ℕ}
    (scheme : EncScheme (FixedBytes m) K (FixedBytes m)) (mode : HideMode) (H : ℕ)
    (cover : List Byte) (fmt : Byte) (hadm : admissible mode cover.length H m)
    (hsize : m < 2 ^ 32) : EncScheme (FixedBytes m) K (List Byte) where
  gen := scheme.gen
  enc k msg := (scheme.enc k msg).map fun ct => embed mode H cover fmt ct.toList
  dec k stego :=
    match extract H stego with
    | some (_, ct) =>
      if h : ct.length = m then scheme.dec k (FixedBytes.ofListExact ct h) else fun _ => 0
    | none => fun _ => 0
  correct k hk msg stego hstego := by
    rw [PMF.mem_support_map_iff] at hstego
    rcases hstego with ⟨ct, hct, rfl⟩
    have hadm' : admissible mode cover.length H ct.toList.length := by
      rw [FixedBytes.length_toList]; exact hadm
    have hsize' : ct.toList.length < 2 ^ 32 := by
      rw [FixedBytes.length_toList]; exact hsize
    simp only [extract_embed_of_admissible hadm' hsize', FixedBytes.length_toList, ↓reduceDIte,
      fixedBytes_ofListExact_toList]
    exact scheme.correct k hk msg ct hct

/-- Perfect secrecy is preserved under Regular or Excessive audio steganographic embedding: if the
underlying encryption scheme `scheme` is `PerfectlySecret`, then the composed audio-steganography
scheme `stegoEncScheme` is also `PerfectlySecret`. -/
theorem stegoEncScheme_perfectlySecret {K : Type} {m : ℕ}
    {scheme : EncScheme (FixedBytes m) K (FixedBytes m)} {mode : HideMode} {H : ℕ}
    {cover : List Byte} {fmt : Byte} (hadm : admissible mode cover.length H m)
    (hsize : m < 2 ^ 32) (hsec : scheme.PerfectlySecret) :
    (stegoEncScheme scheme mode H cover fmt hadm hsize).PerfectlySecret := by
  rw [EncScheme.perfectlySecret_iff_ciphertextIndist] at hsec ⊢
  intro m₀ m₁
  have hdist : ∀ msg : FixedBytes m,
      (stegoEncScheme scheme mode H cover fmt hadm hsize).ciphertextDist msg =
        (scheme.ciphertextDist msg).map (fun ct => embed mode H cover fmt ct.toList) := by
    intro msg
    exact (PMF.map_bind scheme.gen (fun k => scheme.enc k msg)
      (fun ct => embed mode H cover fmt ct.toList)).symm
  rw [hdist m₀, hdist m₁, hsec m₀ m₁]

/-! ### Concrete bytewise OTP instantiation and non-degenerate WAV witness -/

/-- Bytewise modular addition on `FixedBytes m` (modulo `256`). -/
def byteAdd {m : ℕ} (k msg : FixedBytes m) : FixedBytes m :=
  fun i => ⟨((k i).val + (msg i).val) % 256, Nat.mod_lt _ (by decide)⟩

/-- Bytewise modular subtraction on `FixedBytes m` (modulo `256`). -/
def byteSub {m : ℕ} (k ct : FixedBytes m) : FixedBytes m :=
  fun i => ⟨((ct i).val + 256 - (k i).val) % 256, Nat.mod_lt _ (by decide)⟩

/-- Modular subtraction is a left inverse to modular addition on `FixedBytes m`. -/
theorem byteSub_byteAdd {m : ℕ} (k msg : FixedBytes m) : byteSub k (byteAdd k msg) = msg := by
  funext i
  apply Fin.ext
  have hk := (k i).isLt
  have hm := (msg i).isLt
  simp only [byteSub, byteAdd]
  omega

/-- Modular addition is a right inverse to modular subtraction on `FixedBytes m`. -/
theorem byteAdd_byteSub {m : ℕ} (k ct : FixedBytes m) : byteAdd k (byteSub k ct) = ct := by
  funext i
  apply Fin.ext
  have hk := (k i).isLt
  have hc := (ct i).isLt
  simp only [byteSub, byteAdd]
  omega

/-- Concrete deterministic bytewise modular one-time pad as a `Cslib.Crypto.Cipher`. -/
def byteOtpCipher (m : ℕ) : Cipher (FixedBytes m) (FixedBytes m) (FixedBytes m) where
  encrypt k msg := pure (byteAdd k msg)
  decrypt k ct := some (byteSub k ct)

/-- `byteOtpCipher m` is a correct `Cslib.Crypto.Cipher`. -/
theorem byteOtpCipher_correct (m : ℕ) : (byteOtpCipher m).Correct := by
  intro k msg ct hct
  simp only [byteOtpCipher, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
  subst hct
  simp only [byteOtpCipher, byteSub_byteAdd]

/-- Concrete information-theoretic bytewise modular one-time pad as a `Cslib` `EncScheme` with
uniform keys over `FixedBytes m`. -/
noncomputable def byteOtpEncScheme (m : ℕ) :
    EncScheme (FixedBytes m) (FixedBytes m) (FixedBytes m) :=
  EncScheme.ofPure (Cslib.Probability.PMF.uniformOfFintype (FixedBytes m)) byteAdd byteSub
    fun k msg => byteSub_byteAdd k msg

/-- `byteOtpEncScheme m` satisfies `Cslib`'s `EncScheme.PerfectlySecret` for every `m : ℕ`. -/
theorem byteOtpEncScheme_perfectlySecret (m : ℕ) : (byteOtpEncScheme m).PerfectlySecret := by
  rw [EncScheme.perfectlySecret_iff_ciphertextIndist]
  intro m₀ m₁
  have hUnif : ∀ msg : FixedBytes m,
      (byteOtpEncScheme m).ciphertextDist msg =
        Cslib.Probability.PMF.uniformOfFintype (FixedBytes m) := by
    intro msg
    let e : FixedBytes m ≃ FixedBytes m :=
      { toFun := fun k => byteAdd k msg
        invFun := fun ct => byteSub msg ct
        left_inv := fun k => by
          funext i; apply Fin.ext
          have hk := (k i).isLt; have hm := (msg i).isLt
          simp only [byteSub, byteAdd]; omega
        right_inv := fun ct => by
          funext i; apply Fin.ext
          have hc := (ct i).isLt; have hm := (msg i).isLt
          simp only [byteSub, byteAdd]; omega }
    have hmap : (byteOtpEncScheme m).ciphertextDist msg =
        (Cslib.Probability.PMF.uniformOfFintype (FixedBytes m)).map e := rfl
    rw [hmap]
    exact Cslib.Probability.PMF.uniformOfFintype_map_equiv e
  rw [hUnif m₀, hUnif m₁]

/-- Non-degenerate 120-byte WAV-header (`H = 44`) cover audio stream used in the joint witness. -/
def wavCoverSample : List Byte :=
  (List.range 120).map fun i => ⟨(37 * i + 13) % 256, Nat.mod_lt _ (by decide)⟩

/-- Sample 3-byte plaintext message used in the joint WAV witness. -/
def wavMsgSample : FixedBytes 3 :=
  fun i => ⟨(i.val + 1) * 41, by omega⟩

/-- Unconditional non-degenerate joint-hypothesis witness on a realistic WAV-sized (`H = 44`,
`M = 120`) non-constant audio cover stream and an odd-length 3-byte message (`m = 3`),
simultaneously inhabiting:
1. Both Regular and Excessive capacity admissibility conditions,
2. Upstream `Cslib.Crypto.Cipher.Correct` for both Regular and Excessive composed ciphers,
3. Upstream `EncScheme.PerfectlySecret` for both Regular and Excessive composed schemes,
4. Strictly positive cover signal energy and strictly positive Regular/Excessive distortion
   energies (inhabiting all hypotheses of `embedRegular_segmentalSNRdB_ge` and
   `embedExcessive_segmentalSNRdB_ge`). -/
theorem nonvacuity_wav_dual_layer :
    ∃ (hreg : admissible .regular wavCoverSample.length 44 3)
      (hexc : admissible .excessive wavCoverSample.length 44 3)
      (hsz : 3 < 2 ^ 32),
      (stegoCipherFixed (byteOtpCipher 3) .regular 44 wavCoverSample ⟨84, by decide⟩).Correct ∧
      (stegoCipherFixed (byteOtpCipher 3) .excessive 44 wavCoverSample ⟨84, by decide⟩).Correct ∧
      (stegoEncScheme (byteOtpEncScheme 3) .regular 44 wavCoverSample ⟨84, by decide⟩
        hreg hsz).PerfectlySecret ∧
      (stegoEncScheme (byteOtpEncScheme 3) .excessive 44 wavCoverSample ⟨84, by decide⟩
        hexc hsz).PerfectlySecret ∧
      0 < signalEnergy (byteSignal wavCoverSample) ∧
      0 < byteDistortion wavCoverSample
        (embedRegular 44 wavCoverSample ⟨84, by decide⟩ wavMsgSample.toList)
        (length_embedRegular 44 wavCoverSample ⟨84, by decide⟩ wavMsgSample.toList) ∧
      0 < byteDistortion wavCoverSample
        (embedExcessive 44 wavCoverSample ⟨84, by decide⟩ wavMsgSample.toList)
        (length_embedExcessive 44 wavCoverSample ⟨84, by decide⟩ wavMsgSample.toList) := by
  have hlen : wavCoverSample.length = 120 := by simp [wavCoverSample]
  have hreg' : regularAdmissible wavCoverSample.length 44 3 := by
    rw [regularAdmissible_iff, hlen]; omega
  have hreg : admissible .regular wavCoverSample.length 44 3 := by
    rw [admissible_regular]; exact hreg'
  have hexc : admissible .excessive wavCoverSample.length 44 3 := by
    rw [admissible_excessive]; exact excessiveAdmissible_of_regularAdmissible hreg'
  have hsz : 3 < 2 ^ 32 := by decide
  let fmt : Byte := ⟨84, by decide⟩
  refine ⟨hreg, hexc, hsz,
    stegoCipherFixed_correct (byteOtpCipher_correct 3) hreg hsz,
    stegoCipherFixed_correct (byteOtpCipher_correct 3) hexc hsz,
    stegoEncScheme_perfectlySecret hreg hsz (byteOtpEncScheme_perfectlySecret 3),
    stegoEncScheme_perfectlySecret hexc hsz (byteOtpEncScheme_perfectlySecret 3), ?_, ?_, ?_⟩
  · refine signalEnergy_pos_of_ne_zero (i := ⟨0, by rw [hlen]; omega⟩) ?_
    rw [byteSignal_apply]
    have h0 : (wavCoverSample[0]'(by rw [hlen]; omega)).val = 13 := by simp [wavCoverSample]
    rw [h0]
    norm_num
  · have h52 : 44 + 1 + 7 < wavCoverSample.length := by rw [hlen]; omega
    refine byteDistortion_pos_of_ne (length_embedRegular 44 wavCoverSample fmt wavMsgSample.toList)
      h52 ?_
    intro heq
    have hbit := congrArg getLsb heq
    rw [embedRegular_getElem_fmt (by omega) h52, getLsb_setLsb] at hbit
    have hfl : 7 < (byteBitsBE fmt).length := by
      rw [byteBitsBE, Cslib.BitString.length_binaryWord fmt.isLt]; decide
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfl, Option.getD_some,
      byteBitsBE_getElem_seven fmt, getLsb_eq_decide, getLsb_eq_decide] at hbit
    have h52_val : (wavCoverSample[44 + 1 + 7]'h52).val = 145 := by simp [wavCoverSample]
    rw [h52_val] at hbit
    simp [fmt] at hbit
  · have h44 : 44 < wavCoverSample.length := by rw [hlen]; omega
    refine byteDistortion_pos_of_ne
      (length_embedExcessive 44 wavCoverSample fmt wavMsgSample.toList) h44 ?_
    intro heq
    have hbit := congrArg getLsb heq
    rw [embedExcessive_getElem_mode h44, getLsb_setLsb, getLsb_eq_decide] at hbit
    have h44_val : (wavCoverSample[44]'h44).val = 105 := by simp [wavCoverSample]
    rw [h44_val] at hbit
    norm_num at hbit

end Papers.arxiv_2502_12544
