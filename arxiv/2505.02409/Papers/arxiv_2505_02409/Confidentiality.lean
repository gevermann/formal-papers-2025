module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Om Rathod, Aastha Baid, Aswani Kumar
   Cherukuri, "Encrypted Federated Search Using Homomorphic Encryption", arXiv:2505.02409,
   https://arxiv.org/abs/2505.02409. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Crypto.Protocols.PerfectSecrecy.Defs
public import Cslib.Crypto.Protocols.PerfectSecrecy.Encryption
public import Cslib.Crypto.Protocols.PerfectSecrecy.OneTimePad
public import Cslib.Probability.PMF
public import CslibFrontier.Crypto.Computational.Encryption.Basic
public import CslibFrontier.Crypto.Computational.Encryption.LoRCPA
public import CslibFrontier.Crypto.Computational.Homomorphic.Basic
public import CslibFrontier.Crypto.Game
public import Papers.arxiv_2505_02409.Encoding
public import Papers.arxiv_2505_02409.HomomorphicEval
import Cslib.Computability.Circuit.Boolean.Synthesis
import Cslib.Crypto.Protocols.PerfectSecrecy.Basic
import CslibFrontier.Crypto.Computational.Encryption.LoRCPA.FromSingle
import CslibFrontier.Foundations.Data.BitString.List

/-!
# Query/Record Confidentiality, Keyless FHE Dot-Product Circuits, and §6.2 Discrepancy Analysis

This module formalizes the confidentiality guarantees claimed in Sections 3.3, 4.4, 5.3, and 6.2
(`paper.md:67, 101, 164, 258-270`) of Om Rathod, Aastha Baid, and Aswani Kumar Cherukuri,
*Encrypted Federated Search Using Homomorphic Encryption* (`arXiv:2505.02409`), reusing canonical
cryptographic interfaces and theorems from `Cslib` and `CslibFrontier`, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Papers.arxiv_2505_02409.encodeSearchTermBits` and
  `Papers.arxiv_2505_02409.vectorizeCrimeTypeBits`: fixed-length Boolean vector encodings
  (`List Bool` of length `keywords.length`).
- `Papers.arxiv_2505_02409.encodeSearchTermBitVec`: `BitVec keywords.length` query encoding for
  perfect-secrecy instantiation via `Cslib.Crypto.Protocols.PerfectSecrecy.otp`.
- `Papers.arxiv_2505_02409.booleanDotProductFn`: Boolean inner-product / overlap matching
  predicate `⋁ᵢ (qᵢ ∧ rᵢ)` on `d + d` input wires.

## Main results

- `Papers.arxiv_2505_02409.query_serverView_indist_of_perfectSecrecy` and
  `Papers.arxiv_2505_02409.query_posterior_eq_prior_of_perfectSecrecy`: information-theoretic
  server-view indistinguishability and zero posterior leakage for a keyless server via
  `Cslib.Crypto.Protocols.PerfectSecrecy`.
- `Papers.arxiv_2505_02409.otp_query_perfect_confidentiality`: unconditional witness over the
  paper's 72-category vocabulary using `Cslib.Crypto.Protocols.PerfectSecrecy.otp`.
- `Papers.arxiv_2505_02409.multiRecord_wordLoRINDCPA_of_wordINDCPA`: multi-record / multi-field
  left-or-right CPA confidentiality for fixed-length encrypted database records from single-message
  `WordINDCPA` via `Cslib.Crypto.Encryption.WordINDCPA.wordLoRINDCPA`.
- `Papers.arxiv_2505_02409.exists_booleanDotProduct_circuit` and
  `Papers.arxiv_2505_02409.fhe_booleanDotProduct_correct`: synthesis of an explicit Boolean
  matching circuit of size `≤ 2 * d + 1` (`≤ 145` gates for `d = 72`) via
  `Cslib.Circuits.Synthesis` and keyless homomorphic evaluation correctness on
  `Cslib.Crypto.Homomorphic.Scheme`.
- `Papers.arxiv_2505_02409.section62_server_recovers_plaintext_crimeType` and
  `Papers.arxiv_2505_02409.section62_server_breaks_record_indistinguishability`: formal proof
  that the server-side `decrypt_ckks_vector` call in `§6.2, paper.md:260-261` deterministically
  recovers the plaintext binary crime-type vector (distinguishing advantage `1` on
  `"Identity Theft"` vs. `"Burglary"`), contradicting the prose claim of zero plaintext exposure
  during server-side search.
-/

public section

namespace Papers.arxiv_2505_02409

open Cslib
open Cslib.Crypto.Protocols.PerfectSecrecy
open Cslib.Crypto.Encryption
open Cslib.Crypto.Homomorphic
open Cslib.Circuits
open Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal

/-- Fixed-length Boolean list encoding of a search query (`length = keywords.length`). -/
def encodeSearchTermBits (keywords : List String) (query : String) : List Bool :=
  keywords.map fun k ↦ decide (normalizeTerm query = normalizeTerm k)

/-- Fixed-length Boolean list encoding of a stored crime type (`length = keywords.length`). -/
def vectorizeCrimeTypeBits (keywords : List String) (crimeType : String) : List Bool :=
  keywords.map fun k ↦ isSubstringBool (normalizeTerm k) (normalizeTerm crimeType)

/-- Length of `encodeSearchTermBits` is independent of the query string. -/
theorem encodeSearchTermBits_length (keywords : List String) (query : String) :
    (encodeSearchTermBits keywords query).length = keywords.length := by
  unfold encodeSearchTermBits
  exact List.length_map _

/-- Length of `vectorizeCrimeTypeBits` is independent of the crime type string. -/
theorem vectorizeCrimeTypeBits_length (keywords : List String) (crimeType : String) :
    (vectorizeCrimeTypeBits keywords crimeType).length = keywords.length := by
  unfold vectorizeCrimeTypeBits
  exact List.length_map _

/-- Fixed-width `BitVec keywords.length` encoding of a search query. -/
def encodeSearchTermBitVec (keywords : List String) (query : String) : BitVec keywords.length :=
  BitVec.cast (encodeSearchTermBits_length keywords query)
    (BitVec.ofBoolListLE (encodeSearchTermBits keywords query))

/-- Information-theoretic query confidentiality (`§3.3, §5.3, paper.md:67, 154`): under any
perfectly secret encryption scheme (`Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`), any two
queries induce identical server-side view distributions under any keyless homomorphic evaluator
`serverEval : C → Out`. -/
theorem query_serverView_indist_of_perfectSecrecy {Query M K C Out : Type}
    (scheme : EncScheme M K C) (hsec : scheme.PerfectlySecret)
    (encode : Query → M) (serverEval : C → Out) (q₀ q₁ : Query) :
    (scheme.ciphertextDist (encode q₀)).map serverEval =
      (scheme.ciphertextDist (encode q₁)).map serverEval := by
  have hind : scheme.CiphertextIndist :=
    (EncScheme.perfectlySecret_iff_ciphertextIndist scheme).mp hsec
  rw [hind (encode q₀) (encode q₁)]

/-- Zero posterior query leakage (`§3.3, §5.3`): given any prior distribution over search queries
and a perfectly secret encryption scheme, conditioning on any observed server ciphertext in the
marginal support leaves the posterior query distribution unchanged. -/
theorem query_posterior_eq_prior_of_perfectSecrecy {Query M K C : Type}
    (scheme : EncScheme M K C) (hsec : scheme.PerfectlySecret)
    (encode : Query → M) (prior : PMF Query) (c : C)
    (hc : c ∈ (prior.bind fun q ↦ scheme.ciphertextDist (encode q)).support) :
    Cslib.Probability.PMF.posteriorDist prior
        (fun q ↦ scheme.ciphertextDist (encode q)) c hc = prior := by
  have hind : scheme.CiphertextIndist :=
    (EncScheme.perfectlySecret_iff_ciphertextIndist scheme).mp hsec
  exact Cslib.Probability.PMF.posteriorDist_eq_prior_of_outputIndist prior
    (fun q ↦ scheme.ciphertextDist (encode q)) (fun q₀ q₁ ↦ hind (encode q₀) (encode q₁)) c hc

/-- Unconditional intended-domain witness of query confidentiality on the paper's 72-category
vocabulary (`§6.2, §6.5`), instantiated via `Cslib.Crypto.Protocols.PerfectSecrecy.otp`:
`"Identity Theft"` and `"Burglary"` produce identical encrypted query views for any keyless
server computation `serverEval`. -/
theorem otp_query_perfect_confidentiality {Out : Type}
    (serverEval : BitVec paperKeywords.length → Out) :
    ((otp paperKeywords.length).ciphertextDist
        (encodeSearchTermBitVec paperKeywords "Identity Theft")).map serverEval =
      ((otp paperKeywords.length).ciphertextDist
        (encodeSearchTermBitVec paperKeywords "Burglary")).map serverEval :=
  query_serverView_indist_of_perfectSecrecy (otp paperKeywords.length)
    (otp_perfectlySecret paperKeywords.length)
    (encodeSearchTermBitVec paperKeywords) serverEval "Identity Theft" "Burglary"

/-- Multi-record / multi-field computational confidentiality (`§3.3, §5.3`): any uniformly PPT
public-key encryption scheme satisfying single-message `WordINDCPA` with polynomially bounded
ciphertext length satisfies `WordLoRINDCPA` across any polynomial number `Q` of equal-length
database records or fields (reusing `Cslib.Crypto.Encryption.WordINDCPA.wordLoRINDCPA`). -/
theorem multiRecord_wordLoRINDCPA_of_wordINDCPA
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {Q ctBound : ℕ → ℕ}
    (hencrypt : IsPPTOn (Cslib.Crypto.encKeyedInput encBits) encBits
      (fun ⟨n, k, msg⟩ ↦ encrypt n k msg))
    (hctBound : Cslib.PolynomiallyBounded ctBound)
    (hctLen : ∀ n k msg c, c ∈ (ProbComp.eval (encrypt n k msg)).support →
      c.length ≤ ctBound n)
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (h : WordINDCPA keyGen encrypt) :
    WordLoRINDCPA keyGen encrypt Q :=
  h.wordLoRINDCPA hencrypt hctBound hctLen hQ

/-- Equal-length admissibility for serialized crime-type vectors: any two database crime-type
bitstrings over the same keyword vocabulary have identical bit length, satisfying the equal-length
admissibility condition of `WordLoRINDCPA`. -/
theorem vectorizeCrimeTypeBits_eq_length (keywords : List String) (c₀ c₁ : String) :
    (vectorizeCrimeTypeBits keywords c₀).length =
      (vectorizeCrimeTypeBits keywords c₁).length := by
  rw [vectorizeCrimeTypeBits_length, vectorizeCrimeTypeBits_length]

/-- Boolean inner-product / overlap matching function on `d + d` input bits: returns `true` iff
there exists a coordinate `i : Fin d` where both query bit `i` and record bit `i` are `true`. -/
def booleanDotProductFn (d : ℕ) : BooleanFunction (d + d) :=
  fun x ↦ decide (∃ i : Fin d, (x (Fin.castAdd d i) && x (Fin.natAdd d i)) = true)

/-- Circuit synthesis for Boolean inner-product matching (`§5.3, §6.2`): for every vocabulary
dimension `d`, there exists a Boolean circuit `c` over `Cslib.Circuits.Boolean.signature` with
`d + d` inputs, `1` output, and at most `2 * d + 1` gates computing `booleanDotProductFn d`
(at most `145` gates for the paper's `d = 72` keywords). -/
theorem exists_booleanDotProduct_circuit (d : ℕ) :
    ∃ c : Circuit Boolean.signature (d + d) 1,
      c.Computes Boolean.interpretation (single (booleanDotProductFn d)) ∧
        c.size ≤ 2 * d + 1 := by
  have hpair : ∀ i : Fin d,
      Synthesis Boolean.interpretation (inputs (d + d))
        {fun x ↦ x (Fin.castAdd d i) && x (Fin.natAdd d i)} 1 := by
    intro i
    have hq : Synthesis Boolean.interpretation (inputs (d + d))
        {fun x ↦ x (Fin.castAdd d i)} 0 :=
      Synthesis.of_mem ⟨Fin.castAdd d i, rfl⟩
    have hr : Synthesis Boolean.interpretation (inputs (d + d))
        {fun x ↦ x (Fin.natAdd d i)} 0 :=
      Synthesis.of_mem ⟨Fin.natAdd d i, rfl⟩
    simpa using hq.and hr
  have hdisj := Synthesis.exists_mem (Finset.univ : Finset (Fin d))
    (fun i x ↦ x (Fin.castAdd d i) && x (Fin.natAdd d i))
    (fun _ ↦ 1) (fun i _ ↦ hpair i)
  have hdisj' : Synthesis Boolean.interpretation (inputs (d + d))
      {booleanDotProductFn d} (2 * d + 1) := by
    have hcost : (∑ _i ∈ (Finset.univ : Finset (Fin d)), (1 + 1)) + 1 = 2 * d + 1 := by
      simp [Nat.mul_comm]
    rw [← hcost]
    convert hdisj using 2
    funext x
    apply Bool.eq_iff_iff.mpr
    simp [booleanDotProductFn]
  exact hdisj'.exists_circuit

/-- Keyless homomorphic evaluation correctness on `Cslib.Crypto.Homomorphic.Scheme`: evaluating
the synthesized Boolean matching circuit `c` homomorphically on freshly encrypted query and record
bit vectors `qBits ++ rBits` (with zero server-side decryption) produces a ciphertext that decrypts
under `keys.2` to `decide (∃ i : Fin d, qBits[i.val] && rBits[i.val])`. -/
theorem fhe_booleanDotProduct_correct (E : Scheme) (hE : E.Correct) {d n : ℕ}
    {c : Circuit Boolean.signature (d + d) 1}
    (hc : c.Computes Boolean.interpretation (single (booleanDotProductFn d)))
    (hperm : E.permitted n ⟨d + d, c⟩)
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (E.keyGen n)).support)
    {qBits rBits : List Bool} (hq : qBits.length = d) (hr : rBits.length = d)
    {inputs : List (List Bool)}
    (hinputs : inputs ∈ (ProbComp.eval (E.encryptBits n keys.1 (qBits ++ rBits))).support)
    {out : List Bool}
    (hout : out ∈ (ProbComp.eval (E.evaluate n keys.1 ⟨d + d, c⟩ inputs)).support) :
    E.decrypt n keys.2 out =
      decide (∃ i : Fin d, (qBits[i.val]'(hq.symm ▸ i.isLt) &&
        rBits[i.val]'(hr.symm ▸ i.isLt)) = true) := by
  have hfresh : E.FreshInputs n keys.1 (qBits ++ rBits) inputs :=
    (E.mem_support_encryptBits_iff n keys.1 (qBits ++ rBits) inputs).mp hinputs
  have hlen : (qBits ++ rBits).length = d + d := by
    simp [hq, hr]
  have hdec := hE.decrypt_evaluate n keys hkeys ⟨d + d, c⟩ hperm (qBits ++ rBits) inputs
    hlen hfresh out hout
  rw [hdec]
  have heval := congrFun (hc (Cslib.BitString.ofList (d + d) (qBits ++ rBits))) 0
  rw [heval]
  change booleanDotProductFn d (Cslib.BitString.ofList (d + d) (qBits ++ rBits)) = _
  unfold booleanDotProductFn
  rw [Cslib.BitString.ofList_append hq hr]
  congr 1
  apply propext
  constructor
  · rintro ⟨i, hi⟩
    rw [Fin.append_left, Fin.append_right] at hi
    refine ⟨i, ?_⟩
    simpa [Cslib.BitString.ofList, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem, hq, hr] using hi
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [Fin.append_left, Fin.append_right]
    simpa [Cslib.BitString.ofList, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem, hq, hr] using hi

/-- Exact correspondence between Boolean overlap matching and `plaintextCrimeMatch` on
duplicate-free keyword lists (`§6.2–§6.3`): `encodeSearchTermBits` and `vectorizeCrimeTypeBits`
overlap at some coordinate iff `normalizeTerm query` is in the vocabulary and is a substring of
`normalizeTerm crimeType`. -/
theorem booleanDotProduct_bits_iff {keywords : List String}
    (query crimeType : String) :
    (∃ i : Fin keywords.length,
        ((encodeSearchTermBits keywords query)[i.val]'(by
            rw [encodeSearchTermBits_length]; exact i.isLt) &&
          (vectorizeCrimeTypeBits keywords crimeType)[i.val]'(by
            rw [vectorizeCrimeTypeBits_length]; exact i.isLt)) = true) ↔
      normalizeTerm query ∈ keywords.map normalizeTerm ∧
        isSubstring (normalizeTerm query) (normalizeTerm crimeType) := by
  constructor
  · rintro ⟨i, hi⟩
    simp only [encodeSearchTermBits, vectorizeCrimeTypeBits, List.getElem_map, Bool.and_eq_true,
      decide_eq_true_eq] at hi
    rcases hi with ⟨heq, hsub⟩
    rw [isSubstringBool_eq_true_iff] at hsub
    refine ⟨?_, ?_⟩
    · rw [heq]
      exact List.mem_map.mpr ⟨keywords[i.val], List.getElem_mem i.isLt, rfl⟩
    · rw [heq]
      exact hsub
  · rintro ⟨hmem, hsub⟩
    obtain ⟨k, hk_mem, hk_eq⟩ := List.mem_map.mp hmem
    obtain ⟨i₀, hi₀, rfl⟩ := List.mem_iff_getElem.mp hk_mem
    refine ⟨⟨i₀, hi₀⟩, ?_⟩
    simp only [encodeSearchTermBits, vectorizeCrimeTypeBits, List.getElem_map, Bool.and_eq_true,
      decide_eq_true_eq]
    refine ⟨hk_eq.symm, ?_⟩
    rw [isSubstringBool_eq_true_iff, hk_eq]
    exact hsub

/-- Formal analysis of the §6.2 server-decryption discrepancy (`paper.md:260-261`): when the
search server possesses `sk` and executes `decodeBinaryVector (1/2) (S.dec sk ct)` on a stored
CKKS ciphertext `ct = S.enc pk (vectorizeCrimeType keywords crimeType)` with `encErr < 1 / 2`,
it deterministically recovers the exact plaintext indicator vector
`vectorizeCrimeType keywords crimeType`. -/
theorem section62_server_recovers_plaintext_crimeType {PK SK C : Type*}
    {keywords : List String} (hd : 0 < keywords.length)
    (S : ApproxHEScheme keywords.length PK SK C) (pk : PK) (sk : SK)
    {encErr dotErr : ℝ≥0} (hbound : S.HasErrorBounds hd pk sk encErr dotErr)
    (henc : (encErr : ℝ) < 1 / 2) (crimeType : String) :
    decodeBinaryVector paperDecodeThreshold
        (S.dec sk (S.enc pk (vectorizeCrimeType keywords crimeType))) =
      vectorizeCrimeType keywords crimeType := by
  apply decodeBinaryVector_exact_of_err_lt_half (vectorizeCrimeType_binary keywords crimeType)
  intro i
  have hle : ∀ j, |vectorizeCrimeType keywords crimeType j| ≤ 1 := by
    intro j
    rcases vectorizeCrimeType_binary keywords crimeType j with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]; norm_num
  exact lt_of_le_of_lt (hbound.dec_enc_err _ hle i) henc

/-- Distinguishing-advantage consequence of the §6.2 server-decryption discrepancy
(`paper.md:260-261`): on the paper's 72-category vocabulary, a server holding `sk` distinguishes
an encrypted `"Identity Theft"` record from an encrypted `"Burglary"` record with `Game.advantage`
equal to `1` (`Cslib.Crypto.Game.advantage`), demonstrating that confidentiality requires omitting
the server-side `decrypt_ckks_vector` call. -/
theorem section62_server_breaks_record_indistinguishability {PK SK C : Type*}
    (hd : 0 < paperKeywords.length)
    (S : ApproxHEScheme paperKeywords.length PK SK C) (pk : PK) (sk : SK)
    {encErr dotErr : ℝ≥0} (hbound : S.HasErrorBounds hd pk sk encErr dotErr)
    (henc : (encErr : ℝ) < 1 / 2) :
    let distinguish : C → Bool := fun ct ↦
      by
        classical
        exact decide (decodeBinaryVector paperDecodeThreshold (S.dec sk ct) =
          vectorizeCrimeType paperKeywords "Identity Theft")
    Cslib.Crypto.Game.advantage
      (PMF.pure (distinguish (S.enc pk (vectorizeCrimeType paperKeywords "Identity Theft"))))
      (PMF.pure (distinguish (S.enc pk (vectorizeCrimeType paperKeywords "Burglary")))) = 1 := by
  classical
  dsimp only
  have h1 := section62_server_recovers_plaintext_crimeType hd S pk sk hbound henc "Identity Theft"
  have h2 := section62_server_recovers_plaintext_crimeType hd S pk sk hbound henc "Burglary"
  have hne : vectorizeCrimeType paperKeywords "Burglary" ≠
      vectorizeCrimeType paperKeywords "Identity Theft" := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin paperKeywords.length) ↦
      v ⟨0, hd⟩) heq
    rw [vectorizeCrimeType_apply, vectorizeCrimeType_apply] at h0
    have hkw0 : paperKeywords[0] = "Identity Theft" := rfl
    rw [hkw0] at h0
    have hsub1 : isSubstring (normalizeTerm "Identity Theft") (normalizeTerm "Identity Theft") :=
      isSubstring_refl _
    have hsub2 : ¬ isSubstring (normalizeTerm "Identity Theft") (normalizeTerm "Burglary") := by
      decide
    simp [hsub1, hsub2] at h0
  rw [h1, h2]
  simp only [decide_true, decide_eq_false hne]
  rw [Cslib.Crypto.Game.advantage_pure_true_left]
  ext
  simp [Cslib.Crypto.Game.failProbability]

end Papers.arxiv_2505_02409
