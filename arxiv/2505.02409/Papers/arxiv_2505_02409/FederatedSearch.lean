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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2505_02409.Encoding
public import Papers.arxiv_2505_02409.HomomorphicEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Hybrid CKKS+BFV Database Schema, Federated Search Aggregation, and Post-Query Filtering

This module formalizes the multi-agency federated database schema (`encrypted_crime_reports`,
§6.3 `paper.md:280-290`), field-wise hybrid CKKS+BFV encryption (§5.1–§5.3, §6.3
`paper.md:124-165, 330-431`), federated result aggregation and post-query attribute filtering
(§6.5 `paper.md:504-521`), and the additive latency-overhead accounting formula (§6.4
`paper.md:453-456`) from Om Rathod, Aastha Baid, and Aswani Kumar Cherukuri, *Encrypted Federated
Search Using Homomorphic Encryption* (`arXiv:2505.02409`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `Papers.arxiv_2505_02409.PlainCrimeRecord` and
  `Papers.arxiv_2505_02409.EncryptedCrimeRecord`: plaintext and 9-column hybrid-encrypted
  records matching `CREATE TABLE encrypted_crime_reports` (`§6.3, paper.md:280-290`).
- `Papers.arxiv_2505_02409.ExactBFVScheme`, `Papers.arxiv_2505_02409.ExactBFVScheme.IsCorrect`,
  and `Papers.arxiv_2505_02409.maskedBFVScheme`: exact BFV integer-vector encryption interface
  and concrete additive-mask instantiation over `Fin maxLen → ZMod t`.
- `Papers.arxiv_2505_02409.hybridEncryptRecord` and
  `Papers.arxiv_2505_02409.decryptRecordPayload`: field-wise hybrid CKKS+BFV record encryption
  and authorized BFV payload decryption (`§5.3, §6.3, paper.md:162, 402-431`).
- `Papers.arxiv_2505_02409.AgencyDatabase`, `Papers.arxiv_2505_02409.federatedSearch`,
  `Papers.arxiv_2505_02409.federatedSearchIdeal`: multi-agency encrypted search across autonomous
  agency databases.
- `Papers.arxiv_2505_02409.QueryFilter` and `Papers.arxiv_2505_02409.applyQueryFilter`:
  post-query filtering by `location`, `date`, and `criminalName` (`§6.5, paper.md:512-521`).
- `Papers.arxiv_2505_02409.encryptionLatencyOverhead`: latency overhead decomposition (`§6.4,
  paper.md:456`).

## Main results

- `Papers.arxiv_2505_02409.hybridEncryptRecord_payload_roundTrip`: exact payload recovery for
  valid plaintext records under correct BFV decryption.
- `Papers.arxiv_2505_02409.federatedSearch_eq_pooled`: federated search across partitioned
  agencies equals searching the pooled union of records.
- `Papers.arxiv_2505_02409.federatedSearch_decrypt_eq_plaintext_filter`: end-to-end federated
  soundness and completeness under CKKS noise bounds and BFV correctness.
- `Papers.arxiv_2505_02409.applyQueryFilter_comm`,
  `Papers.arxiv_2505_02409.applyQueryFilter_idempotent`, and
  `Papers.arxiv_2505_02409.applyQueryFilter_append`: algebraic laws for post-query filtering.
- `Papers.arxiv_2505_02409.sampleFederation_identityTheft_portland_witness`: concrete 3-agency
  end-to-end witness for the §6.5 `"Identity Theft"` + `"Portland"` test scenario.
- `Papers.arxiv_2505_02409.encryptionLatencyOverhead_paper_exact`: exact evaluation of the §6.4
  formula `20.5 - 3 × 0.058 = 20.326` (vs. the paper's `"≈ 19 seconds"` estimate).
-/

public section

namespace Papers.arxiv_2505_02409

open scoped NNReal

/-- Plaintext crime report matching the columns of `encrypted_crime_reports`
(`§6.3, paper.md:280-290`). -/
@[ext]
structure PlainCrimeRecord where
  /-- Record primary key (`id`). -/
  id : ℕ
  /-- Identifier in centralized key table (`encryption_key_id`). -/
  encryptionKeyId : ℕ
  /-- Crime category string (`crime_type`). -/
  crimeType : String
  /-- Incident location (`location`). -/
  location : String
  /-- Narrative description (`description`). -/
  description : String
  /-- Incident date (`date`). -/
  date : String
  /-- Incident time (`time`). -/
  time : String
  /-- Suspect / criminal name (`criminal_name`). -/
  criminalName : String
  deriving DecidableEq

/-- Decrypted human-readable payload returned by the Decryption Authority (`§5.3, paper.md:162`).
-/
@[ext]
structure DecryptedPayload where
  /-- Record primary key (`id`). -/
  id : ℕ
  /-- Key identifier (`encryption_key_id`). -/
  encryptionKeyId : ℕ
  /-- Decrypted location. -/
  location : String
  /-- Decrypted description. -/
  description : String
  /-- Decrypted date. -/
  date : String
  /-- Decrypted time. -/
  time : String
  /-- Decrypted criminal name. -/
  criminalName : String
  deriving DecidableEq

/-- Extract the plaintext payload fields of a `PlainCrimeRecord`. -/
def PlainCrimeRecord.toPayload (r : PlainCrimeRecord) : DecryptedPayload where
  id := r.id
  encryptionKeyId := r.encryptionKeyId
  location := r.location
  description := r.description
  date := r.date
  time := r.time
  criminalName := r.criminalName

/-- 9-column encrypted record matching `CREATE TABLE encrypted_crime_reports`
(`§6.3, paper.md:280-290, 333-341`). -/
@[ext]
structure EncryptedCrimeRecord (C_ckks C_bfv : Type*) where
  /-- Auto-increment primary key (`id`). -/
  id : ℕ
  /-- Key management table ID (`encryption_key_id`). -/
  encryptionKeyId : ℕ
  /-- CKKS-encrypted vectorized crime type stored as main column (`crime_type`). -/
  crimeType : C_ckks
  /-- BFV-encrypted location (`location`). -/
  location : C_bfv
  /-- BFV-encrypted description (`description`). -/
  description : C_bfv
  /-- BFV-encrypted date (`date`). -/
  date : C_bfv
  /-- BFV-encrypted time (`time`). -/
  time : C_bfv
  /-- BFV-encrypted criminal name (`criminal_name`). -/
  criminalName : C_bfv
  /-- Duplicate CKKS-encrypted crime-type index column (`encrypted_crime_type`). -/
  encryptedCrimeType : C_ckks

/-- Exact BFV integer-vector encryption interface over `Fin maxLen → ZMod t`
(`§2, §6.3, paper.md:25, 396-400`). -/
@[ext]
structure ExactBFVScheme (maxLen t : ℕ) (PK SK C : Type*) where
  /-- Encrypt a plaintext `ZMod t`-vector under a public key. -/
  enc : PK → (Fin maxLen → ZMod t) → C
  /-- Decrypt a ciphertext under a secret key. -/
  dec : SK → C → (Fin maxLen → ZMod t)

/-- Exact decryption correctness for a key pair `(pk, sk)` of an `ExactBFVScheme`. -/
def ExactBFVScheme.IsCorrect {maxLen t : ℕ} {PK SK C : Type*}
    (B : ExactBFVScheme maxLen t PK SK C) (pk : PK) (sk : SK) : Prop :=
  ∀ v : Fin maxLen → ZMod t, B.dec sk (B.enc pk v) = v

/-- Concrete non-degenerate additive-mask exact BFV model over `Fin maxLen → ZMod t` where
encryption adds a key mask in `Fin maxLen → ZMod t` and decryption subtracts the matching mask. -/
def maskedBFVScheme (maxLen t : ℕ) :
    ExactBFVScheme maxLen t (Fin maxLen → ZMod t) (Fin maxLen → ZMod t) (Fin maxLen → ZMod t) where
  enc pk v i := v i + pk i
  dec sk c i := c i - sk i

/-- Matching key masks satisfy `IsCorrect` for `maskedBFVScheme`. -/
theorem maskedBFVScheme_isCorrect (maxLen t : ℕ) (k : Fin maxLen → ZMod t) :
    (maskedBFVScheme maxLen t).IsCorrect k k := by
  intro v
  funext i
  change v i + k i - k i = v i
  ring

/-- Validity condition for a single string under BFV fixed-length encoding (`len ≤ maxLen` and
every character code in `(0, t)`). -/
def BFVStringValid (maxLen t : ℕ) (s : String) : Prop :=
  s.toList.length ≤ maxLen ∧ ∀ c ∈ s.toList, 0 < c.toNat ∧ c.toNat < t

/-- Validity of all five BFV-encrypted textual fields of a `PlainCrimeRecord`. -/
def PlainCrimeRecord.BFVValid (maxLen t : ℕ) (r : PlainCrimeRecord) : Prop :=
  BFVStringValid maxLen t r.location ∧
    BFVStringValid maxLen t r.description ∧
    BFVStringValid maxLen t r.date ∧
    BFVStringValid maxLen t r.time ∧
    BFVStringValid maxLen t r.criminalName

/-- Field-wise hybrid encryption of a crime report (`§6.3, paper.md:402-431`): `crime_type` is
vectorized and encrypted with CKKS (stored in both `crimeType` and `encryptedCrimeType`), while
the five textual payload fields are ASCII-encoded and encrypted with BFV. -/
noncomputable def hybridEncryptRecord {PK_c SK_c C_c PK_b SK_b C_b : Type*}
    {keywords : List String} {maxLen t : ℕ}
    (S : ApproxHEScheme keywords.length PK_c SK_c C_c) (pk_c : PK_c)
    (B : ExactBFVScheme maxLen t PK_b SK_b C_b) (pk_b : PK_b)
    (r : PlainCrimeRecord) : EncryptedCrimeRecord C_c C_b :=
  let ctCrime := S.enc pk_c (vectorizeCrimeType keywords r.crimeType)
  { id := r.id
    encryptionKeyId := r.encryptionKeyId
    crimeType := ctCrime
    location := B.enc pk_b (encodeStringBFV maxLen t r.location)
    description := B.enc pk_b (encodeStringBFV maxLen t r.description)
    date := B.enc pk_b (encodeStringBFV maxLen t r.date)
    time := B.enc pk_b (encodeStringBFV maxLen t r.time)
    criminalName := B.enc pk_b (encodeStringBFV maxLen t r.criminalName)
    encryptedCrimeType := ctCrime }

/-- The indexed `encrypted_crime_type` column duplicates the encrypted `crime_type` column
(`§6.3, paper.md:333-337, 423, 429`). -/
theorem hybridEncryptRecord_crimeType_eq_index {PK_c SK_c C_c PK_b SK_b C_b : Type*}
    {keywords : List String} {maxLen t : ℕ}
    (S : ApproxHEScheme keywords.length PK_c SK_c C_c) (pk_c : PK_c)
    (B : ExactBFVScheme maxLen t PK_b SK_b C_b) (pk_b : PK_b)
    (r : PlainCrimeRecord) :
    (hybridEncryptRecord S pk_c B pk_b r).crimeType =
      (hybridEncryptRecord S pk_c B pk_b r).encryptedCrimeType := by
  rfl

/-- Authorized decryption of the five BFV-encrypted payload fields of an encrypted record
(`§5.3, paper.md:162`). -/
def decryptRecordPayload {C_c PK_b SK_b C_b : Type*} {maxLen t : ℕ}
    (B : ExactBFVScheme maxLen t PK_b SK_b C_b) (sk_b : SK_b)
    (rec : EncryptedCrimeRecord C_c C_b) : DecryptedPayload where
  id := rec.id
  encryptionKeyId := rec.encryptionKeyId
  location := decodeStringBFV maxLen t (B.dec sk_b rec.location)
  description := decodeStringBFV maxLen t (B.dec sk_b rec.description)
  date := decodeStringBFV maxLen t (B.dec sk_b rec.date)
  time := decodeStringBFV maxLen t (B.dec sk_b rec.time)
  criminalName := decodeStringBFV maxLen t (B.dec sk_b rec.criminalName)

/-- Exact payload round-trip theorem for hybrid encryption (`§5.3, §6.3`): decrypting the BFV
fields of a hybrid-encrypted valid `PlainCrimeRecord` recovers every payload field identically. -/
theorem hybridEncryptRecord_payload_roundTrip {PK_c SK_c C_c PK_b SK_b C_b : Type*}
    {keywords : List String} {maxLen t : ℕ} [NeZero t]
    (S : ApproxHEScheme keywords.length PK_c SK_c C_c) (pk_c : PK_c)
    (B : ExactBFVScheme maxLen t PK_b SK_b C_b) (pk_b : PK_b) (sk_b : SK_b)
    (hB : B.IsCorrect pk_b sk_b) {r : PlainCrimeRecord} (hvalid : r.BFVValid maxLen t) :
    decryptRecordPayload B sk_b (hybridEncryptRecord S pk_c B pk_b r) = r.toPayload := by
  rcases hvalid with ⟨hloc, hdesc, hdate, htime, hname⟩
  unfold decryptRecordPayload hybridEncryptRecord PlainCrimeRecord.toPayload
  dsimp only
  rw [hB, hB, hB, hB, hB]
  rw [decodeStringBFV_encodeStringBFV hloc.1 hloc.2,
    decodeStringBFV_encodeStringBFV hdesc.1 hdesc.2,
    decodeStringBFV_encodeStringBFV hdate.1 hdate.2,
    decodeStringBFV_encodeStringBFV htime.1 htime.2,
    decodeStringBFV_encodeStringBFV hname.1 hname.2]

/-- Autonomous participating agency database (`§5.1, paper.md:124`). -/
@[ext]
structure AgencyDatabase (C_ckks C_bfv : Type*) where
  /-- Agency identifier. -/
  agencyId : String
  /-- Locally held encrypted crime reports. -/
  records : List (EncryptedCrimeRecord C_ckks C_bfv)

/-- Encrypted search predicate on a single database using the §6.2 pipeline (`paper.md:260-269`). -/
noncomputable def searchEncryptedRecords {PK_c SK_c C_c C_b : Type*}
    (keywords : List String) (hd : 0 < keywords.length)
    (S : ApproxHEScheme keywords.length PK_c SK_c C_c) (pk_c : PK_c) (sk_c : SK_c)
    (query : String) (records : List (EncryptedCrimeRecord C_c C_b)) :
    List (EncryptedCrimeRecord C_c C_b) := by
  classical
  exact records.filter fun rec ↦
    decide (paperMatchThreshold <
      evalSection62DotProduct S hd pk_c sk_c (encodeSearchTerm keywords query)
        rec.encryptedCrimeType)

/-- Encrypted search predicate using ideal non-decrypting server evaluation
(`§5.3, paper.md:158`). -/
noncomputable def searchEncryptedRecordsIdeal {PK_c SK_c C_c C_b : Type*}
    (keywords : List String) (hd : 0 < keywords.length)
    (S : ApproxHEScheme keywords.length PK_c SK_c C_c) (pk_c : PK_c) (sk_c : SK_c)
    (query : String) (records : List (EncryptedCrimeRecord C_c C_b)) :
    List (EncryptedCrimeRecord C_c C_b) := by
  classical
  exact records.filter fun rec ↦
    decide (paperMatchThreshold <
      evalIdealHomomorphicDotProduct S hd pk_c sk_c (encodeSearchTerm keywords query)
        rec.encryptedCrimeType)

/-- Federated search across autonomous agencies followed by encrypted result aggregation
(`§5.2–§5.3, paper.md:138-161`). -/
noncomputable def federatedSearch {PK_c SK_c C_c C_b : Type*}
    (keywords : List String) (hd : 0 < keywords.length)
    (S : ApproxHEScheme keywords.length PK_c SK_c C_c) (pk_c : PK_c) (sk_c : SK_c)
    (query : String) (agencies : List (AgencyDatabase C_c C_b)) :
    List (EncryptedCrimeRecord C_c C_b) :=
  agencies.flatMap fun a ↦ searchEncryptedRecords keywords hd S pk_c sk_c query a.records

/-- Ideal non-decrypting federated search across autonomous agencies (`§5.3, paper.md:158-161`). -/
noncomputable def federatedSearchIdeal {PK_c SK_c C_c C_b : Type*}
    (keywords : List String) (hd : 0 < keywords.length)
    (S : ApproxHEScheme keywords.length PK_c SK_c C_c) (pk_c : PK_c) (sk_c : SK_c)
    (query : String) (agencies : List (AgencyDatabase C_c C_b)) :
    List (EncryptedCrimeRecord C_c C_b) :=
  agencies.flatMap fun a ↦ searchEncryptedRecordsIdeal keywords hd S pk_c sk_c query a.records

/-- Federated partition invariance (`§5.1–§5.3`): searching each autonomous agency locally and
aggregating the encrypted matches yields the exact same result list as searching the pooled union
of all agencies' encrypted records. -/
theorem federatedSearch_eq_pooled {PK_c SK_c C_c C_b : Type*}
    (keywords : List String) (hd : 0 < keywords.length)
    (S : ApproxHEScheme keywords.length PK_c SK_c C_c) (pk_c : PK_c) (sk_c : SK_c)
    (query : String) (agencies : List (AgencyDatabase C_c C_b)) :
    federatedSearch keywords hd S pk_c sk_c query agencies =
      searchEncryptedRecords keywords hd S pk_c sk_c query
        (agencies.flatMap AgencyDatabase.records) := by
  unfold federatedSearch searchEncryptedRecords
  induction agencies with
  | nil => simp
  | cons a rest ih =>
    simp [List.flatMap_cons, List.filter_append, ih]

/-- Horizontal scalability / additivity (`§6.4, paper.md:494`): appending new participating agencies
extends the federated result list additively without altering existing agencies' matches. -/
theorem federatedSearch_append {PK_c SK_c C_c C_b : Type*}
    (keywords : List String) (hd : 0 < keywords.length)
    (S : ApproxHEScheme keywords.length PK_c SK_c C_c) (pk_c : PK_c) (sk_c : SK_c)
    (query : String) (agencies₁ agencies₂ : List (AgencyDatabase C_c C_b)) :
    federatedSearch keywords hd S pk_c sk_c query (agencies₁ ++ agencies₂) =
      federatedSearch keywords hd S pk_c sk_c query agencies₁ ++
        federatedSearch keywords hd S pk_c sk_c query agencies₂ := by
  unfold federatedSearch
  exact List.flatMap_append

/-- Plaintext match predicate corresponding to `encode_search_term` + `vectorize_crime_type`
(`§6.2–§6.3`). -/
@[expose] def plaintextCrimeMatch (keywords : List String) (query crimeType : String) : Prop :=
  normalizeTerm query ∈ keywords.map normalizeTerm ∧
    isSubstring (normalizeTerm query) (normalizeTerm crimeType)

/-- Decidability of `plaintextCrimeMatch`. -/
instance instDecidablePlaintextCrimeMatch (keywords : List String) (query crimeType : String) :
    Decidable (plaintextCrimeMatch keywords query crimeType) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- End-to-end federated soundness and completeness theorem (`§5.3, §6.2–§6.3`): encrypting
autonomous agencies' plaintext databases with the hybrid CKKS+BFV scheme, running `federatedSearch`
across all agencies, and decrypting matched payloads yields the exact same list of payloads as
filtering the pooled plaintext databases by `plaintextCrimeMatch`. -/
theorem federatedSearch_decrypt_eq_plaintext_filter {PK_c SK_c C_c PK_b SK_b C_b : Type*}
    {keywords : List String} (hd : 0 < keywords.length)
    (hnodup : (keywords.map normalizeTerm).Nodup)
    {maxLen t : ℕ} [NeZero t]
    (S : ApproxHEScheme keywords.length PK_c SK_c C_c) (pk_c : PK_c) (sk_c : SK_c)
    {encErr dotErr : ℝ≥0}
    (hbound : S.HasErrorBounds hd pk_c sk_c encErr dotErr)
    (henc : (encErr : ℝ) < 1 / 2) (hdot : (dotErr : ℝ) ≤ paperMatchThreshold)
    (B : ExactBFVScheme maxLen t PK_b SK_b C_b) (pk_b : PK_b) (sk_b : SK_b)
    (hB : B.IsCorrect pk_b sk_b)
    (plainAgencies : List (String × List PlainCrimeRecord))
    (hvalid : ∀ a ∈ plainAgencies, ∀ r ∈ a.2, r.BFVValid maxLen t)
    (query : String) :
    let encAgencies : List (AgencyDatabase C_c C_b) :=
      plainAgencies.map fun a ↦
        ⟨a.1, a.2.map (hybridEncryptRecord S pk_c B pk_b)⟩
    (federatedSearch keywords hd S pk_c sk_c query encAgencies).map
        (decryptRecordPayload B sk_b) =
      ((plainAgencies.flatMap Prod.snd).filter fun r ↦
        decide (plaintextCrimeMatch keywords query r.crimeType)).map
        PlainCrimeRecord.toPayload := by
  classical
  dsimp only
  rw [federatedSearch_eq_pooled]
  have hpool : ∀ l : List (String × List PlainCrimeRecord),
      ((l.map fun a ↦
        (⟨a.1, a.2.map (hybridEncryptRecord S pk_c B pk_b)⟩ : AgencyDatabase C_c C_b)).flatMap
        AgencyDatabase.records) =
      (l.flatMap Prod.snd).map (hybridEncryptRecord S pk_c B pk_b) := by
    intro l
    induction l with
    | nil => rfl
    | cons a rest ih =>
      simp [List.flatMap_cons, List.map_append, ih]
  rw [hpool plainAgencies]
  unfold searchEncryptedRecords
  rw [List.filter_map]
  have hpred : (fun r : PlainCrimeRecord ↦
      decide (paperMatchThreshold <
        evalSection62DotProduct S hd pk_c sk_c (encodeSearchTerm keywords query)
          (hybridEncryptRecord S pk_c B pk_b r).encryptedCrimeType)) =
      (fun r : PlainCrimeRecord ↦
        decide (plaintextCrimeMatch keywords query r.crimeType)) := by
    funext r
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact evalSection62DotProduct_match_iff hd hnodup S pk_c sk_c hbound henc hdot
      query r.crimeType
  have hcomp : ((fun rec ↦ decide (paperMatchThreshold <
      evalSection62DotProduct S hd pk_c sk_c (encodeSearchTerm keywords query)
        rec.encryptedCrimeType)) ∘
      hybridEncryptRecord S pk_c B pk_b) =
      (fun r ↦ decide (plaintextCrimeMatch keywords query r.crimeType)) := hpred
  rw [hcomp, List.map_map]
  apply List.map_congr_left
  intro r hr
  have hr_mem : r ∈ plainAgencies.flatMap Prod.snd := (List.mem_filter.mp hr).1
  obtain ⟨a, ha_mem, hr_in⟩ := List.mem_flatMap.mp hr_mem
  exact hybridEncryptRecord_payload_roundTrip S pk_c B pk_b sk_b hB (hvalid a ha_mem r hr_in)

/-- Optional post-query attribute filter (`§6.5, paper.md:512-521`: location, date, criminal name).
-/
@[ext]
structure QueryFilter where
  /-- Optional case-insensitive exact match on `location` (e.g., `"Portland"`). -/
  location : Option String := none
  /-- Optional case-insensitive exact match on `date`. -/
  date : Option String := none
  /-- Optional case-insensitive exact match on `criminalName`. -/
  criminalName : Option String := none
  deriving DecidableEq

/-- Helper predicate matching an optional filter criterion against a field string. -/
def optionFieldMatches (criterion : Option String) (value : String) : Bool :=
  match criterion with
  | none => true
  | some target => decide (normalizeTerm target = normalizeTerm value)

/-- Whether a `DecryptedPayload` satisfies all specified attributes of a `QueryFilter`. -/
def QueryFilter.matchesPayload (f : QueryFilter) (p : DecryptedPayload) : Bool :=
  optionFieldMatches f.location p.location &&
    optionFieldMatches f.date p.date &&
    optionFieldMatches f.criminalName p.criminalName

/-- Apply a post-query attribute filter to decrypted search results (`§6.5, paper.md:515`). -/
def applyQueryFilter (f : QueryFilter) (results : List DecryptedPayload) :
    List DecryptedPayload :=
  results.filter f.matchesPayload

/-- Post-query filtering distributes over multi-agency concatenation. -/
theorem applyQueryFilter_append (f : QueryFilter) (xs ys : List DecryptedPayload) :
    applyQueryFilter f (xs ++ ys) = applyQueryFilter f xs ++ applyQueryFilter f ys := by
  unfold applyQueryFilter
  exact List.filter_append _ _

/-- Post-query filtering is commutative across sequential filters (`location`, `date`, `name`). -/
theorem applyQueryFilter_comm (f₁ f₂ : QueryFilter) (xs : List DecryptedPayload) :
    applyQueryFilter f₁ (applyQueryFilter f₂ xs) =
      applyQueryFilter f₂ (applyQueryFilter f₁ xs) := by
  unfold applyQueryFilter
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.filter_cons]
    cases h1 : f₁.matchesPayload x <;> cases h2 : f₂.matchesPayload x <;>
      simp [h1, h2, ih]

/-- Post-query filtering is idempotent. -/
theorem applyQueryFilter_idempotent (f : QueryFilter) (xs : List DecryptedPayload) :
    applyQueryFilter f (applyQueryFilter f xs) = applyQueryFilter f xs := by
  unfold applyQueryFilter
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.filter_cons]
    cases h : f.matchesPayload x <;> simp [h, ih]

/-- Every record returned by `applyQueryFilter` already belongs to the input result set (refinement
without re-querying encrypted databases, `§6.5, paper.md:515`). -/
theorem mem_of_mem_applyQueryFilter {f : QueryFilter} {xs : List DecryptedPayload}
    {p : DecryptedPayload} (hp : p ∈ applyQueryFilter f xs) :
    p ∈ xs :=
  (List.mem_filter.mp hp).1

/-- Additive encryption latency overhead over `numNodes` sequential federated databases:
`totalEncrypted - numNodes * singlePlain` (`§6.4, paper.md:453-456`). -/
def encryptionLatencyOverhead (totalEncrypted singlePlain : ℝ) (numNodes : ℕ) : ℝ :=
  totalEncrypted - (numNodes : ℝ) * singlePlain

/-- Exact arithmetic check for the §6.4 latency estimate (`paper.md:453-456`): with `3` databases,
`0.058` s single-database plaintext latency (`0.174` s pooled), and `20.5` s encrypted federated
latency, the exact difference is `20.326` s (exceeding `20` s and differing from the paper's
approximate `"≈ 19 seconds"` figure by `1.326` s). -/
theorem encryptionLatencyOverhead_paper_exact :
    encryptionLatencyOverhead (205 / 10) (58 / 1000) 3 = 20326 / 1000 ∧
      encryptionLatencyOverhead (205 / 10) (58 / 1000) 3 - 19 = 1326 / 1000 := by
  unfold encryptionLatencyOverhead
  norm_num

/-- Concrete 3-agency sample dataset modeling the §6.4–§6.5 `"Identity Theft"` / `"Portland"`
scenario (`paper.md:453, 504-521`). -/
def samplePlainAgencies : List (String × List PlainCrimeRecord) :=
  [ ("Agency_1",
      [ ⟨1, 4, "Identity Theft", "Portland", "Stolen SSN filing", "2025-01-12", "14:20", "J. Doe"⟩,
        ⟨2, 4, "Burglary", "Portland", "Storefront entry", "2025-01-14", "02:10", "A. Smith"⟩ ]),
    ("Agency_2",
      [ ⟨3, 4, "Identity Theft", "Seattle", "Account takeover", "2025-02-01", "09:15", "M. Roe"⟩,
        ⟨4, 4, "Credit Card Fraud", "Portland", "Cloned card", "2025-02-03", "18:45", "K. Lee"⟩ ]),
    ("Agency_3",
      [ ⟨5, 4, "Identity Theft", "Portland", "Synthetic ID loan", "2025-03-05", "11:00", "R. Kim"⟩
      ]) ]

private theorem bfvStringValid_of_decide (s : String)
    (h1 : decide (s.toList.length ≤ paperBFVMaxLength) = true)
    (h2 : s.toList.all (fun c ↦ decide (0 < c.toNat ∧ c.toNat < 257)) = true) :
    BFVStringValid paperBFVMaxLength 257 s := by
  refine ⟨of_decide_eq_true h1, ?_⟩
  intro c hc
  exact of_decide_eq_true (List.all_eq_true.mp h2 c hc)

/-- End-to-end unconditional 3-agency witness (`§6.5, paper.md:504-521`): using the concrete
non-degenerate `quantizedCKKSScheme` (`d = 72`, `Δ = 2 ^ 40`, noise `± 10⁻³`) and
`maskedBFVScheme 30 257` (with non-zero key mask `fun i ↦ (i.val + 17 : ZMod 257)`), searching
`"Identity Theft"` across all three agencies returns decrypted record IDs `[1, 3, 5]`, and
post-query filtering by `location = some "Portland"` returns record IDs `[1, 5]`. -/
theorem sampleFederation_identityTheft_portland_witness :
    ∃ (hd : 0 < paperKeywords.length),
      let bfvKey : Fin paperBFVMaxLength → ZMod 257 := fun i ↦ ((i.val + 17 : ℕ) : ZMod 257)
      let encAgencies := samplePlainAgencies.map fun a ↦
        (⟨a.1, a.2.map (hybridEncryptRecord (quantizedCKKSScheme paperKeywords.length)
          paperCKKSPublic (maskedBFVScheme paperBFVMaxLength 257) bfvKey)⟩ :
          AgencyDatabase (QuantizedCKKSCt paperKeywords.length) (Fin paperBFVMaxLength → ZMod 257))
      let decrypted :=
        (federatedSearch paperKeywords hd (quantizedCKKSScheme paperKeywords.length)
          paperCKKSPublic paperCKKSSecret "Identity Theft" encAgencies).map
          (decryptRecordPayload (maskedBFVScheme paperBFVMaxLength 257) bfvKey)
      let filtered := applyQueryFilter { location := some "Portland" } decrypted
      decrypted.map DecryptedPayload.id = [1, 3, 5] ∧
        filtered.map DecryptedPayload.id = [1, 5] := by
  obtain ⟨hd, encErr, dotErr, hbound, henc, hdot, _⟩ := paperQuantizedCKKS_witness
  refine ⟨hd, ?_⟩
  have : NeZero 257 := ⟨by omega⟩
  have hvalid : ∀ a ∈ samplePlainAgencies, ∀ r ∈ a.2, r.BFVValid paperBFVMaxLength 257 := by
    intro a ha r hr
    simp only [samplePlainAgencies, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    · rcases hr with rfl | rfl <;>
        exact ⟨bfvStringValid_of_decide _ (by decide) (by decide),
          bfvStringValid_of_decide _ (by decide) (by decide),
          bfvStringValid_of_decide _ (by decide) (by decide),
          bfvStringValid_of_decide _ (by decide) (by decide),
          bfvStringValid_of_decide _ (by decide) (by decide)⟩
    · rcases hr with rfl | rfl <;>
        exact ⟨bfvStringValid_of_decide _ (by decide) (by decide),
          bfvStringValid_of_decide _ (by decide) (by decide),
          bfvStringValid_of_decide _ (by decide) (by decide),
          bfvStringValid_of_decide _ (by decide) (by decide),
          bfvStringValid_of_decide _ (by decide) (by decide)⟩
    · subst hr
      exact ⟨bfvStringValid_of_decide _ (by decide) (by decide),
        bfvStringValid_of_decide _ (by decide) (by decide),
        bfvStringValid_of_decide _ (by decide) (by decide),
        bfvStringValid_of_decide _ (by decide) (by decide),
        bfvStringValid_of_decide _ (by decide) (by decide)⟩
  dsimp only
  set bfvKey : Fin paperBFVMaxLength → ZMod 257 := fun i ↦ ((i.val + 17 : ℕ) : ZMod 257)
  have hfed := federatedSearch_decrypt_eq_plaintext_filter hd paperKeywords_normalize_nodup
    (quantizedCKKSScheme paperKeywords.length) paperCKKSPublic paperCKKSSecret hbound henc hdot
    (maskedBFVScheme paperBFVMaxLength 257) bfvKey bfvKey
    (maskedBFVScheme_isCorrect paperBFVMaxLength 257 bfvKey)
    samplePlainAgencies hvalid "Identity Theft"
  dsimp only at hfed
  rw [hfed]
  constructor
  · decide
  · decide

end Papers.arxiv_2505_02409
