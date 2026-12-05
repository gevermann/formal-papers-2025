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
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.List.Infix
import Mathlib.Tactic.Linarith

/-!
# Query Vectorization, 72-Keyword Crime Taxonomy, and BFV String Encoding

This module formalizes the plaintext-to-vector and plaintext-to-integer encodings specified in
Section 6.2 (`paper.md:213-252`) and Section 6.3 (`paper.md:388-400`) of Om Rathod, Aastha Baid,
and Aswani Kumar Cherukuri, *Encrypted Federated Search Using Homomorphic Encryption*
(`arXiv:2505.02409`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Papers.arxiv_2505_02409.normalizeTerm`: lowercase character-list normalization matching
  Python's `s.lower()`.
- `Papers.arxiv_2505_02409.isSubstring`: contiguous substring relation via `List.IsInfix`.
- `Papers.arxiv_2505_02409.encodeSearchTerm`: exact case-insensitive one-hot query encoding
  into `EuclideanSpace ℝ (Fin keywords.length)` (`encode_search_term`, §6.2 `paper.md:242-244`).
- `Papers.arxiv_2505_02409.vectorizeCrimeType`: case-insensitive substring indicator vector for
  stored crime types (`vectorize_crime_type`, §6.3 `paper.md:388-394`).
- `Papers.arxiv_2505_02409.encodeExactCrimeType`: exact one-hot crime-type vector (§5.3).
- `Papers.arxiv_2505_02409.paperKeywords`: verbatim 72-category crime taxonomy (§6.2
  `paper.md:218-230`).
- `Papers.arxiv_2505_02409.encodeStringNat`, `Papers.arxiv_2505_02409.encodeStringBFV`,
  `Papers.arxiv_2505_02409.decodeStringBFV`: fixed-length zero-padded ASCII-to-`ZMod t` encoding
  and null-terminated decoding (`encrypt_string_bfv`, §6.3 `paper.md:396-400`, default
  `paperBFVMaxLength = 30`).

## Main results

- `Papers.arxiv_2505_02409.inner_encodeSearchTerm_vectorizeCrimeType`: exact inner-product
  characterization in `EuclideanSpace ℝ (Fin keywords.length)` for any duplicate-free keyword list.
- `Papers.arxiv_2505_02409.paperKeywords_normalize_nodup`: the 72 normalized keywords are
  pairwise distinct.
- `Papers.arxiv_2505_02409.paperKeywords_fraud_overlap_match`: querying `"Fraud"` matches
  `"Credit Card Fraud"` with inner product `1` under substring vectorization, witnessing keyword
  overlap in the paper's 72-category vocabulary (§6.4 `paper.md:491`).
- `Papers.arxiv_2505_02409.decodeStringBFV_encodeStringBFV`: exact round-trip recovery for
  non-null strings of length `≤ maxLen` with character codes `< t`.
- `Papers.arxiv_2505_02409.encodeStringBFV_truncation_collision`,
  `Papers.arxiv_2505_02409.encodeStringBFV_modulus_collision`, and
  `Papers.arxiv_2505_02409.encodeStringBFV_null_collision`: sharpness witnesses showing each
  hypothesis of BFV string invertibility is necessary.
-/

public section

namespace Papers.arxiv_2505_02409

/-- Default maximum string length (`max_length = 30`) used in BFV textual field encryption
(`§6.3, paper.md:396`). -/
@[expose] def paperBFVMaxLength : ℕ := 30

/-- Character-wise lowercase normalization matching Python's `s.lower()` (`§6.2, paper.md:243`). -/
@[expose] def normalizeTerm (s : String) : List Char :=
  s.toList.map Char.toLower

/-- Contiguous substring predicate on normalized character lists, matching Python's
`word.lower() in crime_type.lower()` (`§6.3, paper.md:392`). -/
def isSubstring (needle haystack : List Char) : Prop :=
  needle <:+: haystack

/-- Computable Boolean check for contiguous substring containment. -/
@[expose] def isSubstringBool (needle haystack : List Char) : Bool :=
  haystack.tails.any (fun t ↦ needle.isPrefixOf t)

/-- Equivalence between `isSubstringBool` and `isSubstring`. -/
theorem isSubstringBool_eq_true_iff (needle haystack : List Char) :
    isSubstringBool needle haystack = true ↔ isSubstring needle haystack := by
  unfold isSubstringBool isSubstring
  rw [List.any_eq_true]
  constructor
  · rintro ⟨t, ht, hpre⟩
    rw [List.mem_tails] at ht
    rw [List.isPrefixOf_iff_prefix] at hpre
    obtain ⟨s, hst⟩ := ht
    obtain ⟨u, rfl⟩ := hpre
    exact ⟨s, u, by simpa [List.append_assoc] using hst⟩
  · rintro ⟨s, u, heq⟩
    refine ⟨needle ++ u, ?_, ?_⟩
    · rw [List.mem_tails]
      exact ⟨s, by simpa [List.append_assoc] using heq⟩
    · rw [List.isPrefixOf_iff_prefix]
      exact ⟨u, rfl⟩

/-- Decidability of `isSubstring` backed by `isSubstringBool`. -/
instance instDecidableIsSubstring (needle haystack : List Char) :
    Decidable (isSubstring needle haystack) :=
  decidable_of_iff (isSubstringBool needle haystack = true)
    (isSubstringBool_eq_true_iff needle haystack)

/-- Reflexivity of `isSubstring`: every character list is a substring of itself. -/
theorem isSubstring_refl (s : List Char) : isSubstring s s :=
  ⟨[], [], by simp⟩

/-- Exact case-insensitive query encoding into `EuclideanSpace ℝ (Fin keywords.length)`
corresponding to `encode_search_term(search_term, known_crime_types)` (`§6.2, paper.md:242-244`). -/
noncomputable def encodeSearchTerm (keywords : List String) (query : String) :
    EuclideanSpace ℝ (Fin keywords.length) :=
  WithLp.toLp 2 fun i : Fin keywords.length ↦
    if normalizeTerm query = normalizeTerm keywords[i.val] then (1 : ℝ) else 0

/-- Coordinate evaluation of `encodeSearchTerm`. -/
theorem encodeSearchTerm_apply (keywords : List String) (query : String)
    (i : Fin keywords.length) :
    encodeSearchTerm keywords query i =
      if normalizeTerm query = normalizeTerm keywords[i.val] then (1 : ℝ) else 0 := by
  rfl

/-- Case-insensitive substring vectorization of a stored `crime_type` field into
`EuclideanSpace ℝ (Fin keywords.length)`, corresponding to `vectorize_crime_type`
(`§6.3, paper.md:388-394`). -/
noncomputable def vectorizeCrimeType (keywords : List String) (crimeType : String) :
    EuclideanSpace ℝ (Fin keywords.length) :=
  WithLp.toLp 2 fun i : Fin keywords.length ↦
    if isSubstring (normalizeTerm keywords[i.val]) (normalizeTerm crimeType) then (1 : ℝ) else 0

/-- Coordinate evaluation of `vectorizeCrimeType`. -/
theorem vectorizeCrimeType_apply (keywords : List String) (crimeType : String)
    (i : Fin keywords.length) :
    vectorizeCrimeType keywords crimeType i =
      if isSubstring (normalizeTerm keywords[i.val]) (normalizeTerm crimeType)
      then (1 : ℝ) else 0 := by
  rfl

/-- Exact case-insensitive one-hot encoding of a `crime_type` field (`§5.3, paper.md:158`). -/
noncomputable def encodeExactCrimeType (keywords : List String) (crimeType : String) :
    EuclideanSpace ℝ (Fin keywords.length) :=
  encodeSearchTerm keywords crimeType

/-- Coordinate evaluation of `encodeExactCrimeType`. -/
theorem encodeExactCrimeType_apply (keywords : List String) (crimeType : String)
    (i : Fin keywords.length) :
    encodeExactCrimeType keywords crimeType i =
      if normalizeTerm crimeType = normalizeTerm keywords[i.val] then (1 : ℝ) else 0 := by
  rfl

/-- Every coordinate of `encodeSearchTerm` lies in `{0, 1}`. -/
theorem encodeSearchTerm_binary (keywords : List String) (query : String)
    (i : Fin keywords.length) :
    encodeSearchTerm keywords query i = 0 ∨ encodeSearchTerm keywords query i = 1 := by
  rw [encodeSearchTerm_apply]
  split_ifs <;> simp

/-- Every coordinate of `vectorizeCrimeType` lies in `{0, 1}`. -/
theorem vectorizeCrimeType_binary (keywords : List String) (crimeType : String)
    (i : Fin keywords.length) :
    vectorizeCrimeType keywords crimeType i = 0 ∨
      vectorizeCrimeType keywords crimeType i = 1 := by
  rw [vectorizeCrimeType_apply]
  split_ifs <;> simp

/-- When `normalizeTerm query` does not occur in `keywords.map normalizeTerm`, `encodeSearchTerm`
produces the zero vector. -/
theorem encodeSearchTerm_eq_zero_of_not_mem (keywords : List String) (query : String)
    (h : normalizeTerm query ∉ keywords.map normalizeTerm) :
    encodeSearchTerm keywords query = 0 := by
  ext i
  rw [encodeSearchTerm_apply, PiLp.zero_apply]
  have hne : normalizeTerm query ≠ normalizeTerm keywords[i.val] := by
    intro heq
    apply h
    rw [heq]
    exact List.mem_map.mpr ⟨keywords[i.val], List.getElem_mem i.isLt, rfl⟩
  simp only [hne, ↓reduceIte]

private theorem norm_keyword_ne_of_nodup {keywords : List String}
    (hnodup : (keywords.map normalizeTerm).Nodup) {i₀ j : Fin keywords.length}
    (hji : j ≠ i₀) {query : String} (hk_eq : normalizeTerm keywords[i₀.val] = normalizeTerm query) :
    normalizeTerm query ≠ normalizeTerm keywords[j.val] := by
  intro hq
  have heq : normalizeTerm keywords[j.val] = normalizeTerm keywords[i₀.val] :=
    hq.symm.trans hk_eq.symm
  have hidx : (keywords.map normalizeTerm)[j.val] = (keywords.map normalizeTerm)[i₀.val] := by
    simpa using heq
  exact hji (Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hidx))

/-- When the normalized keywords are pairwise distinct and `normalizeTerm query` appears in the
vocabulary, `encodeSearchTerm` is a unit one-hot vector with coordinate sum `1`. -/
theorem encodeSearchTerm_sum_eq_one_of_mem {keywords : List String} {query : String}
    (hnodup : (keywords.map normalizeTerm).Nodup)
    (hmem : normalizeTerm query ∈ keywords.map normalizeTerm) :
    ∑ i : Fin keywords.length, encodeSearchTerm keywords query i = 1 := by
  obtain ⟨k, hk_mem, hk_eq⟩ := List.mem_map.mp hmem
  obtain ⟨i₀, hi₀, rfl⟩ := List.mem_iff_getElem.mp hk_mem
  let idx : Fin keywords.length := ⟨i₀, hi₀⟩
  have hk_eq' : normalizeTerm keywords[idx.val] = normalizeTerm query := hk_eq
  rw [Finset.sum_eq_single idx]
  · simp only [encodeSearchTerm_apply, hk_eq', ↓reduceIte]
  · intro j _ hji
    have hne := norm_keyword_ne_of_nodup hnodup hji hk_eq'
    simp only [encodeSearchTerm_apply, hne, ↓reduceIte]
  · intro hi₀
    exact (hi₀ (Finset.mem_univ idx)).elim

/-- Exact Euclidean norm of `encodeSearchTerm`: equals `1` on known keywords (assuming distinct
normalized entries). -/
theorem norm_encodeSearchTerm_of_mem {keywords : List String} {query : String}
    (hnodup : (keywords.map normalizeTerm).Nodup)
    (hmem : normalizeTerm query ∈ keywords.map normalizeTerm) :
    ‖encodeSearchTerm keywords query‖ = 1 := by
  have hsq : ‖encodeSearchTerm keywords query‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hpt : ∀ i : Fin keywords.length,
        ‖encodeSearchTerm keywords query i‖ ^ 2 = encodeSearchTerm keywords query i := by
      intro i
      rcases encodeSearchTerm_binary keywords query i with h0 | h1
      · simp [h0]
      · simp [h1]
    simp_rw [hpt]
    exact encodeSearchTerm_sum_eq_one_of_mem hnodup hmem
  nlinarith [norm_nonneg (encodeSearchTerm keywords query)]

/-- Exact dot-product characterization between an encoded search query (`§6.2, paper.md:242-244`)
and a vectorized database crime type (`§6.3, paper.md:388-394`) over any duplicate-free keyword
list: the Euclidean inner product equals `1` if `normalizeTerm query` is in the vocabulary and is a
substring of `normalizeTerm crimeType`, and `0` otherwise. -/
theorem inner_encodeSearchTerm_vectorizeCrimeType {keywords : List String}
    (hnodup : (keywords.map normalizeTerm).Nodup) (query crimeType : String) :
    inner ℝ (encodeSearchTerm keywords query) (vectorizeCrimeType keywords crimeType) =
      if normalizeTerm query ∈ keywords.map normalizeTerm ∧
          isSubstring (normalizeTerm query) (normalizeTerm crimeType)
      then (1 : ℝ) else 0 := by
  rw [PiLp.inner_apply]
  by_cases hmem : normalizeTerm query ∈ keywords.map normalizeTerm
  · obtain ⟨k, hk_mem, hk_eq⟩ := List.mem_map.mp hmem
    obtain ⟨i₀, hi₀, rfl⟩ := List.mem_iff_getElem.mp hk_mem
    let idx : Fin keywords.length := ⟨i₀, hi₀⟩
    have hk_eq' : normalizeTerm keywords[idx.val] = normalizeTerm query := hk_eq
    rw [Finset.sum_eq_single idx]
    · simp only [RCLike.inner_apply, conj_trivial, encodeSearchTerm_apply,
        vectorizeCrimeType_apply, hk_eq', ↓reduceIte, mul_one, hmem, true_and]
    · intro j _ hji
      have hne := norm_keyword_ne_of_nodup hnodup hji hk_eq'
      simp only [RCLike.inner_apply, conj_trivial, encodeSearchTerm_apply, hne, ↓reduceIte,
        mul_zero]
    · intro hidx
      exact (hidx (Finset.mem_univ idx)).elim
  · have hzero : encodeSearchTerm keywords query = 0 :=
      encodeSearchTerm_eq_zero_of_not_mem keywords query hmem
    simp [hzero, hmem]

/-- Corollary: for any duplicate-free keyword list, the inner product of `encodeSearchTerm` and
`vectorizeCrimeType` is always binary (`0` or `1`). -/
theorem inner_encodeSearchTerm_vectorizeCrimeType_binary {keywords : List String}
    (hnodup : (keywords.map normalizeTerm).Nodup) (query crimeType : String) :
    inner ℝ (encodeSearchTerm keywords query) (vectorizeCrimeType keywords crimeType) = 0 ∨
      inner ℝ (encodeSearchTerm keywords query) (vectorizeCrimeType keywords crimeType) = 1 := by
  rw [inner_encodeSearchTerm_vectorizeCrimeType hnodup]
  split_ifs <;> simp

/-- Exact dot-product characterization when stored records use exact one-hot encoding
(`§5.3, paper.md:158`): the inner product is `1` iff `normalizeTerm query` is a known keyword and
equals `normalizeTerm crimeType`. -/
theorem inner_encodeSearchTerm_encodeExactCrimeType {keywords : List String}
    (hnodup : (keywords.map normalizeTerm).Nodup) (query crimeType : String) :
    inner ℝ (encodeSearchTerm keywords query) (encodeExactCrimeType keywords crimeType) =
      if normalizeTerm query ∈ keywords.map normalizeTerm ∧
          normalizeTerm query = normalizeTerm crimeType
      then (1 : ℝ) else 0 := by
  rw [PiLp.inner_apply]
  by_cases hmem : normalizeTerm query ∈ keywords.map normalizeTerm
  · obtain ⟨k, hk_mem, hk_eq⟩ := List.mem_map.mp hmem
    obtain ⟨i₀, hi₀, rfl⟩ := List.mem_iff_getElem.mp hk_mem
    let idx : Fin keywords.length := ⟨i₀, hi₀⟩
    have hk_eq' : normalizeTerm keywords[idx.val] = normalizeTerm query := hk_eq
    rw [Finset.sum_eq_single idx]
    · simp only [RCLike.inner_apply, conj_trivial, encodeSearchTerm_apply,
        encodeExactCrimeType_apply, hk_eq', ↓reduceIte, mul_one, hmem, true_and, eq_comm]
    · intro j _ hji
      have hne := norm_keyword_ne_of_nodup hnodup hji hk_eq'
      simp only [RCLike.inner_apply, conj_trivial, encodeSearchTerm_apply, hne, ↓reduceIte,
        mul_zero]
    · intro hidx
      exact (hidx (Finset.mem_univ idx)).elim
  · have hzero : encodeSearchTerm keywords query = 0 :=
      encodeSearchTerm_eq_zero_of_not_mem keywords query hmem
    simp [hzero, hmem]

/-- Verbatim 72-category crime taxonomy listed in `§6.2, paper.md:218-230`. -/
@[expose] def paperKeywords : List String :=
  [ "Identity Theft", "Burglary", "Auto Theft", "Assault", "Fraud", "Shoplifting",
    "Vandalism", "Drug Possession", "DUI", "Cyber Attack", "Robbery", "Trespassing",
    "Embezzlement", "Stalking", "Arson", "Illegal Weapon Possession", "Blackmail",
    "Counterfeiting", "Child Endangerment", "Extortion", "Hit and Run", "Public Intoxication",
    "Forgery", "Illegal Dumping", "Human Trafficking", "Money Laundering", "Kidnapping",
    "Harassment", "Tax Evasion", "Illegal Gambling", "Credit Card Fraud", "Drug Distribution",
    "Prostitution", "Bribery", "Insider Trading", "Child Abuse", "Grand Theft",
    "Domestic Violence", "Impersonation", "Cyberbullying", "Additional Insurance Fraud",
    "Reckless Driving", "Animal Cruelty", "Carjacking", "Online Scam", "Ponzi Scheme",
    "Theft of Services", "Unlawful Possession of Firearm", "Loitering", "Check Fraud",
    "Child Neglect", "Corporate Espionage", "Perjury", "Drug Trafficking", "Criminal Mischief",
    "Disorderly Conduct", "Larceny", "Illegal Immigration", "Homicide",
    "Breaking and Entering", "Copyright Infringement", "Fare Evasion", "Credit Card Theft",
    "Illegal Firearms Sale", "Pickpocketing", "Child Pornography", "Bomb Threat", "Elder Abuse",
    "Illegal Waste Disposal", "Road Rage", "Wire Fraud", "Illegal Drug Manufacturing" ]

/-- The paper's crime-type vocabulary contains exactly 72 categories (`§6.2, paper.md:218-230`). -/
theorem paperKeywords_length : paperKeywords.length = 72 := by
  rfl

/-- All 72 normalized entries of `paperKeywords` are pairwise distinct. -/
theorem paperKeywords_normalize_nodup : (paperKeywords.map normalizeTerm).Nodup := by
  decide

/-- Positive intended-domain witness (`§6.5, paper.md:504`): searching for `"Identity Theft"`
against a record with crime type `"Identity Theft"` yields exact inner product `1`. -/
theorem paperKeywords_identityTheft_match :
    inner ℝ (encodeSearchTerm paperKeywords "Identity Theft")
      (vectorizeCrimeType paperKeywords "Identity Theft") = 1 := by
  rw [inner_encodeSearchTerm_vectorizeCrimeType paperKeywords_normalize_nodup]
  have hcond : normalizeTerm "Identity Theft" ∈ paperKeywords.map normalizeTerm ∧
      isSubstring (normalizeTerm "Identity Theft") (normalizeTerm "Identity Theft") :=
    ⟨by decide, isSubstring_refl _⟩
  simp [hcond]

/-- Negative intended-domain witness: searching for `"Identity Theft"` against `"Burglary"` yields
exact inner product `0`. -/
theorem paperKeywords_identityTheft_burglary_nomatch :
    inner ℝ (encodeSearchTerm paperKeywords "Identity Theft")
      (vectorizeCrimeType paperKeywords "Burglary") = 0 := by
  rw [inner_encodeSearchTerm_vectorizeCrimeType paperKeywords_normalize_nodup]
  have hnsub : ¬ isSubstring (normalizeTerm "Identity Theft") (normalizeTerm "Burglary") := by
    decide
  simp only [hnsub, and_false, ↓reduceIte]

/-- Keyword-overlap witness in `paperKeywords` (`§6.2–§6.4, paper.md:242-244, 388-394, 491`):
because `vectorize_crime_type` tests substring containment (`word.lower() in crime_type`),
querying `"Fraud"` produces inner product `1` against a distinct category `"Credit Card Fraud"`,
even though `normalizeTerm "Fraud" ≠ normalizeTerm "Credit Card Fraud"`. -/
theorem paperKeywords_fraud_overlap_match :
    normalizeTerm "Fraud" ≠ normalizeTerm "Credit Card Fraud" ∧
      inner ℝ (encodeSearchTerm paperKeywords "Fraud")
        (vectorizeCrimeType paperKeywords "Credit Card Fraud") = 1 := by
  refine ⟨by decide, ?_⟩
  rw [inner_encodeSearchTerm_vectorizeCrimeType paperKeywords_normalize_nodup]
  have hcond : normalizeTerm "Fraud" ∈ paperKeywords.map normalizeTerm ∧
      isSubstring (normalizeTerm "Fraud") (normalizeTerm "Credit Card Fraud") :=
    ⟨by decide, by decide⟩
  simp [hcond]

/-- Fixed-length ASCII integer vectorization `[ord(c) for c in text[:max_length]]` zero-padded to
`maxLen` (`encrypt_string_bfv`, `§6.3, paper.md:396-400`). -/
def encodeStringNat (maxLen : ℕ) (s : String) : Fin maxLen → ℕ :=
  fun i ↦ (s.toList.getD i.val '\x00').toNat

/-- Coordinate evaluation of `encodeStringNat`. -/
theorem encodeStringNat_apply (maxLen : ℕ) (s : String) (i : Fin maxLen) :
    encodeStringNat maxLen s i = (s.toList.getD i.val '\x00').toNat := by
  rfl

/-- Fixed-length BFV plaintext vector encoding into `Fin maxLen → ZMod t`
(`§6.3, paper.md:396-400`). -/
def encodeStringBFV (maxLen t : ℕ) (s : String) : Fin maxLen → ZMod t :=
  fun i ↦ (encodeStringNat maxLen s i : ZMod t)

/-- Coordinate evaluation of `encodeStringBFV`. -/
theorem encodeStringBFV_apply (maxLen t : ℕ) (s : String) (i : Fin maxLen) :
    encodeStringBFV maxLen t s i = ((s.toList.getD i.val '\x00').toNat : ZMod t) := by
  rfl

/-- Decode a fixed-length natural-number ASCII vector by reading up to the first zero-padding slot.
-/
def decodeStringNat (maxLen : ℕ) (v : Fin maxLen → ℕ) : String :=
  String.ofList (((List.finRange maxLen).map v).takeWhile (· ≠ 0) |>.map Char.ofNat)

/-- Decode a fixed-length BFV plaintext vector in `Fin maxLen → ZMod t` back to a `String`. -/
def decodeStringBFV (maxLen t : ℕ) (v : Fin maxLen → ZMod t) : String :=
  decodeStringNat maxLen (fun i ↦ (v i).val)

private theorem takeWhile_ne_zero_of_pos :
    ∀ (l : List ℕ), (∀ n ∈ l, 0 < n) → l.takeWhile (· ≠ 0) = l
  | [], _ => rfl
  | a :: as, hpos => by
    have ha : a ≠ 0 := Nat.ne_of_gt (hpos a (by simp))
    have ih := takeWhile_ne_zero_of_pos as (fun n hn ↦ hpos n (by simp [hn]))
    simp only [List.takeWhile_cons, ne_eq, ha, not_false_eq_true, decide_true, ↓reduceIte, ih]

private theorem takeWhile_ne_zero_append_zero :
    ∀ (l rest : List ℕ), (∀ n ∈ l, 0 < n) → (l ++ 0 :: rest).takeWhile (· ≠ 0) = l
  | [], rest, _ => by simp
  | a :: as, rest, hpos => by
    have ha : a ≠ 0 := Nat.ne_of_gt (hpos a (by simp))
    have ih := takeWhile_ne_zero_append_zero as rest (fun n hn ↦ hpos n (by simp [hn]))
    simp only [List.cons_append, List.takeWhile_cons, ne_eq, ha, not_false_eq_true, decide_true,
      ↓reduceIte, ih]

private theorem takeWhile_encodeStringNat {maxLen : ℕ} {s : String}
    (hlen : s.toList.length ≤ maxLen) (hpos : ∀ c ∈ s.toList, 0 < c.toNat) :
    (((List.finRange maxLen).map (encodeStringNat maxLen s)).takeWhile (· ≠ 0)) =
      s.toList.map Char.toNat := by
  have hmap : (List.finRange maxLen).map (encodeStringNat maxLen s) =
      s.toList.map Char.toNat ++ List.replicate (maxLen - s.toList.length) 0 := by
    apply List.ext_getElem
    · simp [hlen]
    · intro k hk1 hk2
      rw [List.getElem_map, List.getElem_finRange]
      simp only [encodeStringNat_apply, Fin.val_cast]
      by_cases hk : k < s.toList.length
      · have hk' : k < (s.toList.map Char.toNat).length := by simpa using hk
        rw [List.getElem_append_left hk', List.getElem_map, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hk, Option.getD_some]
      · have hk' : ¬ k < (s.toList.map Char.toNat).length := by simpa using hk
        rw [List.getElem_append_right (Nat.le_of_not_lt hk'), List.getElem_replicate,
          List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hk), Option.getD_none]
        rfl
  rw [hmap]
  have hall : ∀ n ∈ s.toList.map Char.toNat, 0 < n := by
    intro n hn
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hn
    exact hpos c hc
  cases hdiff : maxLen - s.toList.length with
  | zero =>
    simp only [List.replicate_zero, List.append_nil]
    exact takeWhile_ne_zero_of_pos _ hall
  | succ m =>
    rw [List.replicate_succ]
    exact takeWhile_ne_zero_append_zero _ _ hall

/-- Exact BFV string round-trip theorem (`§6.3, paper.md:396-400`): every string of length at most
`maxLen` whose characters are non-null with code points strictly below the BFV plaintext modulus `t`
is recovered identically after encoding and decoding. -/
theorem decodeStringBFV_encodeStringBFV {maxLen t : ℕ} [NeZero t] {s : String}
    (hlen : s.toList.length ≤ maxLen)
    (hbounds : ∀ c ∈ s.toList, 0 < c.toNat ∧ c.toNat < t) :
    decodeStringBFV maxLen t (encodeStringBFV maxLen t s) = s := by
  unfold decodeStringBFV decodeStringNat
  have hvec : (fun i : Fin maxLen ↦ (encodeStringBFV maxLen t s i).val) =
      encodeStringNat maxLen s := by
    funext i
    simp only [encodeStringBFV_apply, encodeStringNat_apply]
    apply ZMod.val_natCast_of_lt
    by_cases hi : i.val < s.toList.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact (hbounds _ (List.getElem_mem hi)).2
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none]
      exact Nat.pos_of_ne_zero (NeZero.ne t)
  rw [hvec, takeWhile_encodeStringNat hlen (fun c hc ↦ (hbounds c hc).1)]
  rw [List.map_map]
  have hcomp : (Char.ofNat ∘ Char.toNat) = id := by
    funext c
    exact Char.ofNat_toNat c
  rw [hcomp, List.map_id, String.ofList_toList]

/-- Injectivity of `encodeStringBFV` on valid non-null strings of length `≤ maxLen` with codes
`< t`. -/
theorem encodeStringBFV_injOn (maxLen t : ℕ) [NeZero t] :
    Set.InjOn (encodeStringBFV maxLen t)
      {s : String | s.toList.length ≤ maxLen ∧ ∀ c ∈ s.toList, 0 < c.toNat ∧ c.toNat < t} := by
  intro s₁ hs₁ s₂ hs₂ heq
  have h1 := decodeStringBFV_encodeStringBFV (maxLen := maxLen) (t := t) hs₁.1 hs₁.2
  have h2 := decodeStringBFV_encodeStringBFV (maxLen := maxLen) (t := t) hs₂.1 hs₂.2
  rw [← h1, heq, h2]

/-- Sharpness witness (truncation at `max_length = 30`, `§6.3, paper.md:396-398`): two distinct
strings of length `31` sharing their first `30` characters produce identical BFV encodings for
every plaintext modulus `t`. -/
theorem encodeStringBFV_truncation_collision (t : ℕ) :
    ∃ s₁ s₂ : String, s₁ ≠ s₂ ∧
      encodeStringBFV paperBFVMaxLength t s₁ = encodeStringBFV paperBFVMaxLength t s₂ := by
  let p : String := "012345678901234567890123456789"
  refine ⟨p ++ "A", p ++ "B", by decide, ?_⟩
  funext i
  simp only [encodeStringBFV_apply]
  congr 1
  have hp : p.toList.length = 30 := by decide
  have hi : i.val < p.toList.length := by
    have hlt : i.val < 30 := i.isLt
    omega
  have h1 : (p ++ "A").toList = p.toList ++ "A".toList := String.toList_append
  have h2 : (p ++ "B").toList = p.toList ++ "B".toList := String.toList_append
  have hi1 : i.val < (p.toList ++ "A".toList).length := by simp; omega
  have hi2 : i.val < (p.toList ++ "B".toList).length := by simp; omega
  rw [h1, h2, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
    Option.getD_some, Option.getD_some,
    List.getElem_append_left hi, List.getElem_append_left hi]

/-- Sharpness witness (plaintext modulus wraparound): for `t = 64` (`≤ 127`), distinct printable
ASCII characters `'!'` (`33`) and `'a'` (`97`) collide under `encodeStringBFV`. -/
theorem encodeStringBFV_modulus_collision :
    "!" ≠ "a" ∧
      encodeStringBFV paperBFVMaxLength 64 "!" = encodeStringBFV paperBFVMaxLength 64 "a" := by
  refine ⟨by decide, ?_⟩
  funext i
  simp only [encodeStringBFV_apply]
  by_cases hi : i.val = 0
  · rw [hi]
    decide
  · have hlen1 : ("!".toList).length ≤ i.val := by
      have : ("!".toList).length = 1 := rfl
      omega
    have hlen2 : ("a".toList).length ≤ i.val := by
      have : ("a".toList).length = 1 := rfl
      omega
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none hlen1, List.getElem?_eq_none hlen2]

/-- Sharpness witness (embedded null character): `"A\x00B"` fails round-trip recovery under
`decodeStringBFV` because zero-padding terminates decoding at the first `0`. -/
theorem encodeStringBFV_null_collision :
    decodeStringBFV paperBFVMaxLength 257
      (encodeStringBFV paperBFVMaxLength 257 (String.ofList ['A', '\x00', 'B'])) ≠
      String.ofList ['A', '\x00', 'B'] := by
  have h0 : (encodeStringBFV 30 257 (String.ofList ['A', '\x00', 'B']) 0).val = 65 := by
    rw [encodeStringBFV_apply]
    decide
  have h1 : (encodeStringBFV 30 257 (String.ofList ['A', '\x00', 'B']) (Fin.succ 0)).val = 0 := by
    rw [encodeStringBFV_apply]
    decide
  have hdec : decodeStringBFV paperBFVMaxLength 257
      (encodeStringBFV paperBFVMaxLength 257 (String.ofList ['A', '\x00', 'B'])) =
      String.ofList ['A'] := by
    unfold decodeStringBFV decodeStringNat paperBFVMaxLength
    rw [List.finRange_succ, List.map_cons, List.takeWhile_cons, h0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, decide_true, ↓reduceIte,
      List.map_cons]
    rw [List.finRange_succ, List.map_cons, List.map_cons, List.takeWhile_cons, h1]
    simp only [not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
      List.map_nil]
  rw [hdec]
  decide

end Papers.arxiv_2505_02409
