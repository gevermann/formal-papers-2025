module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malte Hellmeier, Hendrik Norkowski,
   Ernst-Christoph Schrewe, Haydar Qarawlus, Falk Howar, "Innamark: A Whitespace Replacement
   Information-Hiding Method", arXiv:2502.12710, https://arxiv.org/abs/2502.12710, DOI:
   https://doi.org/10.1109/ACCESS.2025.3583591. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Primitives.ByteString
public import Papers.arxiv_2502_12710.Algorithm
public import Papers.arxiv_2502_12710.Alphabet
import Mathlib.Basic.Real.Basic
import Mathlib.Data.List.Count
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Capacity, Imperceptibility, and Robustness Analysis of Innamark

This module formalizes the mathematical properties underlying Section 4 of `arXiv:2502.12710`
(`main.tex`):

* **Section 4.2 (Capacity)**: exact maximum embeddable byte counts (`maxRawBytes`,
  `maxDefaultTaggedBytes`), exact recoverability characterizations, and bounded-capacity upper
  bounds using the bits-per-character metric (`main.tex:501-523`).
* **Section 4.3.1 (Jaro–Winkler Similarity)**: Winkler's Jaro similarity $\Phi$ (Equation (5),
  `main.tex:543-550`) and Jaro–Winkler similarity $\Phi_n$ (Equation (6), `main.tex:553`), general
  unit-interval bounds, and exact closed-form formulas for `insertCyclic` proving payload
  independence.
* **Section 4.3.3 (File Size)**: exact UTF-8 byte-length increase `2 * count(δ, CT)` under
  `innamarkAlphabet` (`main.tex:579-583`).
* **Section 4.3.4 (Caret Navigation)**: absence of zero-width characters and exact preservation of
  all non-space characters (`main.tex:590-614`, Table 4).
* **Section 4.4 (Robustness)**: modification robustness under arbitrary prefix/suffix cropping and
  block replacement (`main.tex:625-635`), formatting-attack invariance (`main.tex:642`), and
  retyping-attack vulnerability (`main.tex:640`).
* **End-to-End Intended-Domain Witness**: concrete verification on a multi-word `"Lorem ipsum..."`
  cover text and the paper's `"John"` secret message (`main.tex:408, 711-712`).

## Main definitions

* `Papers.arxiv_2502_12710.maxRawBytes`, `maxDefaultTaggedBytes`, `embeddingCapacityBitsPerChar`.
* `Papers.arxiv_2502_12710.utf8ByteLength`.
* `Papers.arxiv_2502_12710.jaroMatchWindow`, `jaroSimilarity`, `commonPrefixLen`,
  `jaroWinklerSimilarity`.
* `Papers.arxiv_2502_12710.retype`.

## Main results

* `embedRaw_recoverable_iff_le_maxRawBytes`,
  `embedDefault_recoverable_iff_le_maxDefaultTaggedBytes`, `embeddingCapacity_innamark_le`.
* `utf8ByteLength_insertCyclic_innamark`, `utf8Size_latin_g_vs_math_g`,
  `zeroWidthSpace_not_mem_insertCyclic_innamark`,
  `filter_not_unicodeSpaces_insertCyclic_innamark`.
* `jaroSimilarity_nonneg`, `jaroSimilarity_le_one`, `jaroSimilarity_self`,
  `jaroWinklerSimilarity_ge_jaro`, `jaroWinklerSimilarity_le_one`, `jaroSimilarity_insertCyclic`,
  `jaroWinklerSimilarity_insertCyclic`.
* `extractRawAligned_periodicFrame_of_ge`, `extractBytesAligned_sublist_of_count_ge`,
  `extractBytesAligned_block_replace_after_first_copy`,
  `extractBytesAligned_block_replace_before_suffix`, `extractBytesAligned_formatting_invariant`,
  `extractBytesAligned_retype_ne_some`.
* `innamark_lorem_john_end_to_end_witness`.
-/

public section

namespace Papers.arxiv_2502_12710

open Cslib.Crypto

/-! ### Section 4.2: Capacity and Bounded-Capacity Theorems (`main.tex:501-523`) -/

/-- Exact maximum number of raw (untagged) bytes embeddable in cover text `ct` under alphabet `A`
(accounting for the 1-space separator $\phi$). -/
def maxRawBytes (A : Alphabet) (ct : List Char) : ℕ :=
  (ct.count A.delta - 1) / digitsPerByte A.base

/-- Exact maximum number of payload bytes embeddable in cover text `ct` with the default 1-byte
`InnamarkTag`. -/
def maxDefaultTaggedBytes (A : Alphabet) (ct : List Char) : ℕ :=
  (ct.count A.delta - 1) / digitsPerByte A.base - 1

/-- Embedding capacity measured in bits per cover-text character (`main.tex:513`, following Rizzo
et al.): `embeddedBits / coverLen`. -/
noncomputable def embeddingCapacityBitsPerChar (embeddedBits coverLen : ℕ) : ℝ :=
  (embeddedBits : ℝ) / (coverLen : ℝ)

/-- Exact bounded-capacity characterization for raw embedding (Section 4.2, `main.tex:505-511`):
on any clean cover text `ct`, a nonempty byte sequence `bs` is faithfully recovered if and only
if `bs.length ≤ maxRawBytes A ct`. -/
theorem embedRaw_recoverable_iff_le_maxRawBytes {A : Alphabet} {ct : List Char} {bs : List Byte}
    (hclean : ∀ c ∈ ct, c ∉ A.fullSet) (hne : bs ≠ []) :
    extractBytesAligned A (embedRaw A ct bs) = some bs ↔ bs.length ≤ maxRawBytes A ct := by
  have hd : 0 < digitsPerByte A.base := digitsPerByte_pos A.two_le_base
  have hbs_pos : 0 < bs.length := List.length_pos_iff.mpr hne
  constructor
  · intro h
    have hsm_pay : ∀ c ∈ encodeBytes A bs, c ∈ A.payload :=
      fun _ hc ↦ mem_payload_of_mem_encodeBytes hc
    rw [extractBytesAligned_eq] at h
    have hlen := length_eq_of_decodeBytes_eq_some h
    rw [embedRaw_eq, extractRawAligned_insertCyclic hsm_pay hclean, List.length_take,
      length_encodeBytes] at hlen
    have hle : digitsPerByte A.base * bs.length ≤ ct.count A.delta - 1 := by omega
    rw [maxRawBytes]
    exact (Nat.le_div_iff_mul_le hd).mpr (by simpa [Nat.mul_comm] using hle)
  · intro hle
    rw [maxRawBytes, Nat.le_div_iff_mul_le hd] at hle
    have hmul : digitsPerByte A.base * bs.length ≤ ct.count A.delta - 1 := by
      simpa [Nat.mul_comm] using hle
    have hpos : 0 < digitsPerByte A.base * bs.length := Nat.mul_pos hd hbs_pos
    have hcap : digitsPerByte A.base * bs.length + 1 ≤ ct.count A.delta := by omega
    exact extractBytesAligned_embedRaw hclean hcap

/-- Exact bounded-capacity characterization for default-tagged embedding (`main.tex:408, 505`):
on any clean cover text `ct`, a byte sequence `bs` (including empty) is faithfully recovered
under `defaultTagCodec` if and only if `ct` has at least `digitsPerByte A.base + 1` spaces and
`bs.length ≤ maxDefaultTaggedBytes A ct`. -/
theorem embedDefault_recoverable_iff_le_maxDefaultTaggedBytes {A : Alphabet} {ct : List Char}
    {bs : List Byte} (hclean : ∀ c ∈ ct, c ∉ A.fullSet) :
    extractDefault A (embedDefault A ct bs) = some bs ↔
      digitsPerByte A.base + 1 ≤ ct.count A.delta ∧
        bs.length ≤ maxDefaultTaggedBytes A ct := by
  have hd : 0 < digitsPerByte A.base := digitsPerByte_pos A.two_le_base
  constructor
  · intro h
    have htagged_ne : defaultTagCodec.applyTag () bs ≠ [] := by
      rw [defaultTagCodec_apply]
      exact List.cons_ne_nil _ _
    have hraw : extractBytesAligned A
        (embedRaw A ct (defaultTagCodec.applyTag () bs)) =
        some (defaultTagCodec.applyTag () bs) := by
      rw [extractDefault_eq, embedDefault_eq] at h
      cases hraw : extractBytesAligned A (embedRaw A ct (defaultTagCodec.applyTag () bs)) with
      | none => simp [hraw] at h
      | some res =>
        simp only [hraw, Option.bind_some] at h
        cases res with
        | nil => simp at h
        | cons tag rest =>
          rw [defaultTagCodec_analyze_cons] at h
          split_ifs at h with htag
          simp only [Option.some.injEq] at h
          subst htag; subst h
          rw [defaultTagCodec_apply]
    have hle := (embedRaw_recoverable_iff_le_maxRawBytes hclean htagged_ne).mp hraw
    rw [length_defaultTagCodec_apply, maxRawBytes] at hle
    have hmul : digitsPerByte A.base * (bs.length + 1) ≤ ct.count A.delta - 1 := by
      have := (Nat.le_div_iff_mul_le hd).mp hle
      simpa [Nat.mul_comm] using this
    have hmul_ge : digitsPerByte A.base ≤ digitsPerByte A.base * (bs.length + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    refine ⟨by omega, ?_⟩
    rw [maxDefaultTaggedBytes]
    omega
  · rintro ⟨hmin, hle⟩
    rw [maxDefaultTaggedBytes] at hle
    have hdiv_pos : 1 ≤ (ct.count A.delta - 1) / digitsPerByte A.base :=
      Nat.div_pos (by omega) hd
    have hle' : bs.length + 1 ≤ (ct.count A.delta - 1) / digitsPerByte A.base := by omega
    have hmul : digitsPerByte A.base * (bs.length + 1) ≤ ct.count A.delta - 1 := by
      have := (Nat.le_div_iff_mul_le hd).mp hle'
      simpa [Nat.mul_comm] using this
    exact extractDefault_embedDefault hclean (by omega)

/-- For the default Innamark alphabet ($d = 4$, 8 bits/byte), the maximum number of embeddable
raw bits is at most $2 \cdot (\mathrm{count}(\delta, CT) - 1)$. -/
theorem maxRawBits_innamark_le (ct : List Char) :
    8 * maxRawBytes innamarkAlphabet ct ≤ 2 * (ct.count innamarkAlphabet.delta - 1) := by
  rw [maxRawBytes, innamarkAlphabet_base, digitsPerByte_four]
  omega

/-- Bounded-capacity upper bound (`main.tex:505-506, 513`): for any nonempty cover text `ct`,
Innamark's raw embedding capacity in bits per character is bounded by
$2 \cdot \mathrm{count}(\delta, CT) / |CT| \le 2$. -/
theorem embeddingCapacity_innamark_le {ct : List Char} (hne : ct ≠ []) :
    embeddingCapacityBitsPerChar (8 * maxRawBytes innamarkAlphabet ct) ct.length ≤
      2 * (ct.count innamarkAlphabet.delta : ℝ) / (ct.length : ℝ) ∧
    embeddingCapacityBitsPerChar (8 * maxRawBytes innamarkAlphabet ct) ct.length ≤ 2 := by
  have hlen_pos : (0 : ℝ) < (ct.length : ℝ) := by
    exact_mod_cast List.length_pos_iff.mpr hne
  have hbits : 8 * maxRawBytes innamarkAlphabet ct ≤ 2 * ct.count innamarkAlphabet.delta := by
    have h1 := maxRawBits_innamark_le ct
    omega
  have hbitsR : ((8 * maxRawBytes innamarkAlphabet ct : ℕ) : ℝ) ≤
      2 * (ct.count innamarkAlphabet.delta : ℝ) := by
    exact_mod_cast hbits
  have hcnt_le : (ct.count innamarkAlphabet.delta : ℝ) ≤ (ct.length : ℝ) := by
    exact_mod_cast List.count_le_length
  constructor
  · rw [embeddingCapacityBitsPerChar]
    exact div_le_div_of_nonneg_right hbitsR hlen_pos.le
  · rw [embeddingCapacityBitsPerChar, div_le_iff₀ hlen_pos]
    linarith

/-! ### Section 4.3.3 & 4.3.4: UTF-8 File Size and Caret Navigation (`main.tex:579-614`) -/

/-- Total UTF-8 byte length of a character list (`main.tex:579-583`). -/
def utf8ByteLength (s : List Char) : ℕ :=
  (s.map Char.utf8Size).sum

private theorem utf8ByteLength_insertCyclicAux_innamark {smH : List Char}
    (hsm : ∀ c ∈ smH, c ∈ innamarkAlphabet.payload) (k : ℕ) (ct : List Char) :
    utf8ByteLength (insertCyclicAux innamarkAlphabet smH k ct) =
      utf8ByteLength ct + 2 * ct.count innamarkAlphabet.delta := by
  induction ct generalizing k with
  | nil => simp [utf8ByteLength]
  | cons c cs ih =>
    simp only [List.count_cons, beq_iff_eq]
    by_cases hc : c = innamarkAlphabet.delta
    · subst hc
      rw [insertCyclicAux_cons_delta]
      have hfc_size : (frameChar innamarkAlphabet smH k).utf8Size = 3 :=
        utf8Size_of_mem_innamarkAlphabet_fullSet (frameChar_mem_fullSet hsm k)
      have hc_size : innamarkAlphabet.delta.utf8Size = 1 := utf8Size_classicSpace
      have hrec := ih (k + 1)
      simp only [utf8ByteLength, List.map_cons, List.sum_cons, hfc_size, hc_size, ↓reduceIte]
        at hrec ⊢
      omega
    · rw [insertCyclicAux_cons_ne_delta _ _ _ hc]
      have hrec := ih k
      simp only [utf8ByteLength, List.map_cons, List.sum_cons, hc, ↓reduceIte, Nat.add_zero]
        at hrec ⊢
      omega

/-- Exact UTF-8 file-size increase theorem (Section 4.3.3, `main.tex:579-583`): under
`innamarkAlphabet`, every 1-byte space `U+0020` is replaced by a 3-byte homoglyph space, so the
UTF-8 byte length increases by exactly `2 * ct.count innamarkAlphabet.delta` bytes, independent of
the secret message. -/
theorem utf8ByteLength_insertCyclic_innamark {smH : List Char}
    (hsm : ∀ c ∈ smH, c ∈ innamarkAlphabet.payload) (ct : List Char) :
    utf8ByteLength (insertCyclic innamarkAlphabet smH ct) =
      utf8ByteLength ct + 2 * ct.count innamarkAlphabet.delta := by
  rw [insertCyclic_eq_aux]
  exact utf8ByteLength_insertCyclicAux_innamark hsm 0 ct

/-- Verification of the paper's UTF-8 storage example (`main.tex:582`): small Latin `'g'`
(`U+0067`) requires 1 UTF-8 byte, whereas mathematical sans-serif small g (`U+1D5C0`) requires
4 UTF-8 bytes. -/
theorem utf8Size_latin_g_vs_math_g :
    ('g').utf8Size = 1 ∧ (Char.ofNat 0x1D5C0).utf8Size = 4 := by
  decide

/-- Caret navigation safety (Section 4.3.4, `main.tex:590-614`, Table 4): if the cover text
contains no zero-width space (`U+200B`), then `insertCyclic innamarkAlphabet` introduces no
zero-width space. -/
theorem zeroWidthSpace_not_mem_insertCyclic_innamark {smH : List Char}
    (hsm : ∀ c ∈ smH, c ∈ innamarkAlphabet.payload) {ct : List Char}
    (hct : zeroWidthSpace ∉ ct) :
    zeroWidthSpace ∉ insertCyclic innamarkAlphabet smH ct := by
  have haux : ∀ k l, zeroWidthSpace ∉ l →
      zeroWidthSpace ∉ insertCyclicAux innamarkAlphabet smH k l := by
    intro k l hl
    induction l generalizing k with
    | nil => simp
    | cons c cs ih =>
      simp only [List.mem_cons, not_or] at hl
      by_cases hc : c = innamarkAlphabet.delta
      · subst hc
        rw [insertCyclicAux_cons_delta, List.mem_cons, not_or]
        refine ⟨?_, ih (k + 1) hl.2⟩
        intro hEq
        have hmem : zeroWidthSpace ∈ unicodeSpaces :=
          (Finset.ssubset_iff_subset_ne.mp innamarkAlphabet_fullSet_ssubset_unicodeSpaces).1
            (hEq ▸ frameChar_mem_fullSet hsm k)
        exact zeroWidthSpace_not_mem_unicodeSpaces hmem
      · rw [insertCyclicAux_cons_ne_delta _ _ _ hc, List.mem_cons, not_or]
        exact ⟨hl.1, ih k hl.2⟩
  rw [insertCyclic_eq_aux]
  exact haux 0 ct hct

/-- Non-whitespace semantic preservation (`main.tex:120, 592, 611`): filtering out Unicode spaces
$\mathcal{S}$ produces the identical sequence of non-space characters before and after
`insertCyclic innamarkAlphabet`. -/
theorem filter_not_unicodeSpaces_insertCyclic_innamark {smH : List Char}
    (hsm : ∀ c ∈ smH, c ∈ innamarkAlphabet.payload) (ct : List Char) :
    (insertCyclic innamarkAlphabet smH ct).filter (fun c ↦ decide (c ∉ unicodeSpaces)) =
      ct.filter (fun c ↦ decide (c ∉ unicodeSpaces)) := by
  have haux : ∀ k l,
      (insertCyclicAux innamarkAlphabet smH k l).filter (fun c ↦ decide (c ∉ unicodeSpaces)) =
        l.filter (fun c ↦ decide (c ∉ unicodeSpaces)) := by
    intro k l
    induction l generalizing k with
    | nil => simp
    | cons c cs ih =>
      by_cases hc : c = innamarkAlphabet.delta
      · subst hc
        rw [insertCyclicAux_cons_delta]
        have hfc_mem : frameChar innamarkAlphabet smH k ∈ unicodeSpaces :=
          (Finset.ssubset_iff_subset_ne.mp innamarkAlphabet_fullSet_ssubset_unicodeSpaces).1
            (frameChar_mem_fullSet hsm k)
        have hc_mem : innamarkAlphabet.delta ∈ unicodeSpaces := classicSpace_mem_unicodeSpaces
        rw [List.filter_cons_of_neg (by simp [hfc_mem]),
          List.filter_cons_of_neg (by simp [hc_mem]), ih (k + 1)]
      · rw [insertCyclicAux_cons_ne_delta _ _ _ hc]
        by_cases hcS : c ∈ unicodeSpaces
        · rw [List.filter_cons_of_neg (by simp [hcS]),
            List.filter_cons_of_neg (by simp [hcS]), ih k]
        · rw [List.filter_cons_of_pos (by simp [hcS]),
            List.filter_cons_of_pos (by simp [hcS]), ih k]
  rw [insertCyclic_eq_aux]
  exact haux 0 ct

/-! ### Section 4.3.1: Jaro and Jaro–Winkler Similarity (Equations (5) & (6), `main.tex:541-555`) -/

/-- Standard Jaro matching window $\max(0, \lfloor \max(|s_1|, |s_2|)/2 \rfloor - 1)$
(Winkler 1990 / Apache Commons Text, `main.tex:542-557`). -/
def jaroMatchWindow (n₁ n₂ : ℕ) : ℕ :=
  max n₁ n₂ / 2 - 1

/-- Find the least unmatched index $j$ in `s₂` within window `w` of index `i` such that
`s₂[j] = c`. -/
def jaroFindMatch (s₂ : List Char) (w i : ℕ) (c : Char) (used : ℕ → Bool) : Option ℕ :=
  let lo := i - w
  let hi := min s₂.length (i + w + 1)
  (List.range' lo (hi - lo)).find? (fun j ↦
    if h : j < s₂.length then !used j && decide (s₂[j] = c) else false)

/-- Greedy left-to-right Jaro matching scan over the first `n` indices of `s₁`, returning the
updated `used` indicator on indices of `s₂` together with the matched subsequence of `s₁`. -/
def jaroScan (s₁ s₂ : List Char) (w : ℕ) : ℕ → (ℕ → Bool) × List Char
  | 0 => (fun _ ↦ false, [])
  | n + 1 =>
    let (used, m₁) := jaroScan s₁ s₂ w n
    if hn : n < s₁.length then
      match jaroFindMatch s₂ w n s₁[n] used with
      | none => (used, m₁)
      | some j => (fun k ↦ used k || decide (k = j), m₁ ++ [s₁[n]])
    else (used, m₁)

/-- Extract the matched subsequence of `s₂` in index order from the `used` indicator. -/
def jaroMatchedSecond (s₂ : List Char) (used : ℕ → Bool) : List Char :=
  (List.range s₂.length).filterMap (fun j ↦
    if h : j < s₂.length then if used j then some s₂[j] else none else none)

/-- Count positional mismatches between two matched subsequences (twice the number of Jaro
transpositions $\tau$). -/
def jaroMismatches (m₁ m₂ : List Char) : ℕ :=
  (m₁.zip m₂).countP (fun p ↦ decide (p.1 ≠ p.2))

/-- Jaro string comparator $\Phi(s_1, s_2)$ (Equation (5), `main.tex:543-550`, following
Winkler 1990). -/
noncomputable def jaroSimilarity (s₁ s₂ : List Char) : ℝ :=
  if s₁ = s₂ then 1
  else
    let w := jaroMatchWindow s₁.length s₂.length
    let (used, m₁) := jaroScan s₁ s₂ w s₁.length
    let m₂ := jaroMatchedSecond s₂ used
    let c := m₁.length
    if c = 0 then 0
    else
      let τ : ℝ := (jaroMismatches m₁ m₂ : ℝ) / 2
      (1 / 3 : ℝ) *
        ((c : ℝ) / (s₁.length : ℝ) + (c : ℝ) / (s₂.length : ℝ) + ((c : ℝ) - τ) / (c : ℝ))

/-- Length of the longest common prefix of two strings. -/
def commonPrefixLen : List Char → List Char → ℕ
  | [], _ => 0
  | _, [] => 0
  | a :: s₁, b :: s₂ => if a = b then 1 + commonPrefixLen s₁ s₂ else 0

/-- Winkler prefix length capped at 4 characters (`main.tex:553-555`, Winkler 1990). -/
def winklerPrefixLen (s₁ s₂ : List Char) : ℕ :=
  min 4 (commonPrefixLen s₁ s₂)

/-- Jaro–Winkler similarity $\Phi_n(s_1, s_2) = \Phi(s_1, s_2) + i \cdot 0.1 \cdot
(1 - \Phi(s_1, s_2))$ (Equation (6), `main.tex:553`, with scaling factor $0.1$ and Winkler prefix
length $i \le 4$). -/
noncomputable def jaroWinklerSimilarity (s₁ s₂ : List Char) : ℝ :=
  let Φ := jaroSimilarity s₁ s₂
  Φ + (winklerPrefixLen s₁ s₂ : ℝ) * (1 / 10 : ℝ) * (1 - Φ)

private theorem jaroFindMatch_spec {s₂ : List Char} {w i : ℕ} {c : Char} {used : ℕ → Bool}
    {j : ℕ} (h : jaroFindMatch s₂ w i c used = some j) :
    ∃ hj : j < s₂.length, used j = false ∧ s₂[j]'hj = c := by
  unfold jaroFindMatch at h
  have hpred := List.find?_some h
  split_ifs at hpred with hj
  · simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq] at hpred
    exact ⟨hj, hpred.1, hpred.2⟩

private theorem length_jaroMatchedSecond_update (s₂ : List Char) (used : ℕ → Bool) {j : ℕ}
    (hj : j < s₂.length) (hunused : used j = false) :
    (jaroMatchedSecond s₂ (fun k ↦ used k || decide (k = j))).length =
      (jaroMatchedSecond s₂ used).length + 1 := by
  set f₁ : ℕ → Option Char := fun k ↦
    if h : k < s₂.length then if used k || decide (k = j) then some s₂[k] else none else none
  set f₀ : ℕ → Option Char := fun k ↦
    if h : k < s₂.length then if used k then some s₂[k] else none else none
  have hgen : ∀ l : List ℕ, l.Nodup → (∀ k ∈ l, k < s₂.length) →
      (l.filterMap f₁).length = (l.filterMap f₀).length + (if j ∈ l then 1 else 0) := by
    intro l hnd hlt
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hnd
      have ha : a < s₂.length := hlt a (by simp)
      have ht : ∀ k ∈ t, k < s₂.length := fun k hk ↦ hlt k (by simp [hk])
      have hrec := ih hnd.2 ht
      by_cases haj : a = j
      · subst haj
        have hnot : a ∉ t := hnd.1
        have hf1 : f₁ a = some s₂[a] := by simp [f₁, ha, hunused]
        have hf0 : f₀ a = none := by simp [f₀, ha, hunused]
        rw [List.filterMap_cons, hf1, List.filterMap_cons, hf0]
        simp only [List.length_cons, List.mem_cons, true_or, ↓reduceIte, hnot] at hrec ⊢
        omega
      · have hmem : (j ∈ a :: t) ↔ j ∈ t := by simp [Ne.symm haj]
        cases hused : used a with
        | false =>
          have hf1 : f₁ a = none := by simp [f₁, ha, hused, haj]
          have hf0 : f₀ a = none := by simp [f₀, ha, hused]
          simp only [List.filterMap_cons, hf1, hf0, hmem]
          exact hrec
        | true =>
          have hf1 : f₁ a = some s₂[a] := by simp [f₁, ha, hused]
          have hf0 : f₀ a = some s₂[a] := by simp [f₀, ha, hused]
          simp only [List.filterMap_cons, hf1, hf0, hmem, List.length_cons]
          omega
  simpa [jaroMatchedSecond, f₁, f₀, List.mem_range, hj] using
    hgen (List.range s₂.length) List.nodup_range (fun k hk ↦ List.mem_range.mp hk)

private theorem jaroScan_invariants (s₁ s₂ : List Char) (w : ℕ) :
    ∀ n, (jaroScan s₁ s₂ w n).2.length =
        (jaroMatchedSecond s₂ (jaroScan s₁ s₂ w n).1).length ∧
      (jaroScan s₁ s₂ w n).2.length ≤ n := by
  intro n
  induction n with
  | zero =>
    have hempty : jaroMatchedSecond s₂ (fun _ ↦ false) = [] := by
      unfold jaroMatchedSecond
      have hgen : ∀ l : List ℕ,
          l.filterMap (fun j ↦ if h : j < s₂.length then
            if false then some s₂[j] else none else none) = [] := by
        intro l
        induction l with
        | nil => rfl
        | cons a t ih =>
          rw [List.filterMap_cons]
          by_cases ha : a < s₂.length
          · simp [ha]
          · simp [ha]
      exact hgen (List.range s₂.length)
    simp [jaroScan, hempty]
  | succ n ih =>
    simp only [jaroScan]
    by_cases hn : n < s₁.length
    · simp only [hn, ↓reduceDIte]
      cases hf : jaroFindMatch s₂ w n s₁[n] (jaroScan s₁ s₂ w n).1 with
      | none =>
        simp only
        exact ⟨ih.1, by omega⟩
      | some j =>
        obtain ⟨hj, hunused, _⟩ := jaroFindMatch_spec hf
        simp only [List.length_append, List.length_singleton]
        refine ⟨?_, by omega⟩
        rw [length_jaroMatchedSecond_update s₂ _ hj hunused, ih.1]
    · simp only [hn, ↓reduceDIte]
      exact ⟨ih.1, by omega⟩

private theorem length_jaroMatchedSecond_le (s₂ : List Char) (used : ℕ → Bool) :
    (jaroMatchedSecond s₂ used).length ≤ s₂.length := by
  unfold jaroMatchedSecond
  have hgen : ∀ l : List ℕ,
      (l.filterMap (fun j ↦ if h : j < s₂.length then
        if used j then some s₂[j] else none else none)).length ≤ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.filterMap_cons, List.length_cons]
      by_cases ha : a < s₂.length
      · cases used a <;> simp [ha] <;> omega
      · simp [ha]; omega
  simpa using hgen (List.range s₂.length)

private theorem jaroMismatches_le (m₁ m₂ : List Char) :
    jaroMismatches m₁ m₂ ≤ min m₁.length m₂.length := by
  rw [jaroMismatches]
  calc
    (m₁.zip m₂).countP (fun p ↦ decide (p.1 ≠ p.2)) ≤ (m₁.zip m₂).length :=
      List.countP_le_length
    _ = min m₁.length m₂.length := List.length_zip

/-- Jaro similarity of identical strings is `1` (Equation (5), `main.tex:546`). -/
@[simp] theorem jaroSimilarity_self (s : List Char) : jaroSimilarity s s = 1 := by
  simp [jaroSimilarity]

/-- Jaro similarity is always nonnegative (`0 ≤ Φ(s₁, s₂)`). -/
theorem jaroSimilarity_nonneg (s₁ s₂ : List Char) : 0 ≤ jaroSimilarity s₁ s₂ := by
  unfold jaroSimilarity
  by_cases heq : s₁ = s₂
  · simp [heq]
  · simp only [heq, ↓reduceIte]
    set w := jaroMatchWindow s₁.length s₂.length
    by_cases hc : (jaroScan s₁ s₂ w s₁.length).2.length = 0
    · simp [hc]
    · simp only [hc, ↓reduceIte]
      have hinv := jaroScan_invariants s₁ s₂ w s₁.length
      have hmis : jaroMismatches (jaroScan s₁ s₂ w s₁.length).2
          (jaroMatchedSecond s₂ (jaroScan s₁ s₂ w s₁.length).1) ≤
          (jaroScan s₁ s₂ w s₁.length).2.length := by
        have := jaroMismatches_le (jaroScan s₁ s₂ w s₁.length).2
          (jaroMatchedSecond s₂ (jaroScan s₁ s₂ w s₁.length).1)
        omega
      have hmisR : (jaroMismatches (jaroScan s₁ s₂ w s₁.length).2
          (jaroMatchedSecond s₂ (jaroScan s₁ s₂ w s₁.length).1) : ℝ) ≤
          ((jaroScan s₁ s₂ w s₁.length).2.length : ℝ) := by
        exact_mod_cast hmis
      have hterm1 : (0 : ℝ) ≤ ((jaroScan s₁ s₂ w s₁.length).2.length : ℝ) / (s₁.length : ℝ) := by
        positivity
      have hterm2 : (0 : ℝ) ≤ ((jaroScan s₁ s₂ w s₁.length).2.length : ℝ) / (s₂.length : ℝ) := by
        positivity
      have hterm3 : (0 : ℝ) ≤
          (((jaroScan s₁ s₂ w s₁.length).2.length : ℝ) -
            (jaroMismatches (jaroScan s₁ s₂ w s₁.length).2
              (jaroMatchedSecond s₂ (jaroScan s₁ s₂ w s₁.length).1) : ℝ) / 2) /
            ((jaroScan s₁ s₂ w s₁.length).2.length : ℝ) :=
        div_nonneg (by linarith) (by positivity)
      linarith

/-- Jaro similarity never exceeds `1` (`Φ(s₁, s₂) ≤ 1`). -/
theorem jaroSimilarity_le_one (s₁ s₂ : List Char) : jaroSimilarity s₁ s₂ ≤ 1 := by
  unfold jaroSimilarity
  by_cases heq : s₁ = s₂
  · simp [heq]
  · simp only [heq, ↓reduceIte]
    set w := jaroMatchWindow s₁.length s₂.length
    by_cases hc : (jaroScan s₁ s₂ w s₁.length).2.length = 0
    · simp [hc]
    · simp only [hc, ↓reduceIte]
      have hinv := jaroScan_invariants s₁ s₂ w s₁.length
      have hc_pos : (0 : ℝ) < ((jaroScan s₁ s₂ w s₁.length).2.length : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hc
      have hle1 : ((jaroScan s₁ s₂ w s₁.length).2.length : ℝ) ≤ (s₁.length : ℝ) := by
        exact_mod_cast hinv.2
      have hle2 : ((jaroScan s₁ s₂ w s₁.length).2.length : ℝ) ≤ (s₂.length : ℝ) := by
        have : (jaroScan s₁ s₂ w s₁.length).2.length ≤ s₂.length := by
          rw [hinv.1]
          exact length_jaroMatchedSecond_le s₂ _
        exact_mod_cast this
      have hdiv1 : ((jaroScan s₁ s₂ w s₁.length).2.length : ℝ) / (s₁.length : ℝ) ≤ 1 :=
        (div_le_one (by linarith)).mpr hle1
      have hdiv2 : ((jaroScan s₁ s₂ w s₁.length).2.length : ℝ) / (s₂.length : ℝ) ≤ 1 :=
        (div_le_one (by linarith)).mpr hle2
      have hmis_nonneg : (0 : ℝ) ≤
          (jaroMismatches (jaroScan s₁ s₂ w s₁.length).2
            (jaroMatchedSecond s₂ (jaroScan s₁ s₂ w s₁.length).1) : ℝ) := by positivity
      have hdiv3 : (((jaroScan s₁ s₂ w s₁.length).2.length : ℝ) -
          (jaroMismatches (jaroScan s₁ s₂ w s₁.length).2
            (jaroMatchedSecond s₂ (jaroScan s₁ s₂ w s₁.length).1) : ℝ) / 2) /
          ((jaroScan s₁ s₂ w s₁.length).2.length : ℝ) ≤ 1 :=
        (div_le_one hc_pos).mpr (by linarith)
      linarith

/-- Jaro–Winkler similarity of identical strings is `1` (Equation (6), `main.tex:553`). -/
@[simp] theorem jaroWinklerSimilarity_self (s : List Char) :
    jaroWinklerSimilarity s s = 1 := by
  simp [jaroWinklerSimilarity]

/-- Jaro–Winkler similarity always lies in `[Φ(s₁, s₂), 1]`. -/
theorem jaroWinklerSimilarity_bounds (s₁ s₂ : List Char) :
    jaroSimilarity s₁ s₂ ≤ jaroWinklerSimilarity s₁ s₂ ∧
      jaroWinklerSimilarity s₁ s₂ ≤ 1 := by
  have hle1 : jaroSimilarity s₁ s₂ ≤ 1 := jaroSimilarity_le_one s₁ s₂
  have hpref_le : (winklerPrefixLen s₁ s₂ : ℝ) ≤ 4 := by
    exact_mod_cast Nat.min_le_left 4 (commonPrefixLen s₁ s₂)
  have hpref_nonneg : (0 : ℝ) ≤ (winklerPrefixLen s₁ s₂ : ℝ) := by positivity
  rw [jaroWinklerSimilarity]
  constructor
  · nlinarith
  · nlinarith

/-! #### Exact Closed-Form Jaro & Jaro–Winkler Similarity for Innamark -/

private theorem find?_range'_eq_some_self (lo len n : ℕ) (p : ℕ → Bool)
    (hlo : lo ≤ n) (hhi : n < lo + len)
    (hbefore : ∀ j, lo ≤ j → j < n → p j = false) (hat : p n = true) :
    (List.range' lo len).find? p = some n := by
  induction len generalizing lo with
  | zero => omega
  | succ len ih =>
    rw [List.range'_succ, List.find?_cons]
    by_cases heq : lo = n
    · subst heq
      simp [hat]
    · have hlt : lo < n := by omega
      rw [hbefore lo le_rfl hlt]
      exact ih (lo + 1) (by omega) (by omega) (fun j hj1 hj2 ↦ hbefore j (by omega) hj2)

private theorem find?_range'_eq_none (lo len : ℕ) (p : ℕ → Bool)
    (hall : ∀ j, lo ≤ j → j < lo + len → p j = false) :
    (List.range' lo len).find? p = none := by
  induction len generalizing lo with
  | zero => rfl
  | succ len ih =>
    rw [List.range'_succ, List.find?_cons, hall lo le_rfl (by omega)]
    exact ih (lo + 1) (fun j hj1 hj2 ↦ hall j (by omega) (by omega))

private theorem jaroScan_insertCyclic {A : Alphabet} {smH ct : List Char}
    (hsm : ∀ c ∈ smH, c ∈ A.payload) (hclean : ∀ c ∈ ct, c ∉ A.fullSet) (w : ℕ) :
    ∀ n (hle : n ≤ ct.length),
      (∀ k, (jaroScan ct (insertCyclic A smH ct) w n).1 k = true ↔
          ∃ hk : k < n, ct[k]'(by omega) ≠ A.delta) ∧
        (jaroScan ct (insertCyclic A smH ct) w n).2 =
          (ct.take n).filter (fun c ↦ decide (c ≠ A.delta)) := by
  set ct_sm := insertCyclic A smH ct
  have hlen_sm : ct_sm.length = ct.length := length_insertCyclic A smH ct
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨fun k ↦ by simp [jaroScan], by simp [jaroScan]⟩
  | succ n ih =>
    intro hle
    have hn : n < ct.length := by omega
    obtain ⟨ih_used, ih_acc⟩ := ih (by omega)
    simp only [jaroScan, hn, ↓reduceDIte]
    by_cases hdelta : ct[n] = A.delta
    · have hnone : jaroFindMatch ct_sm w n ct[n] (jaroScan ct ct_sm w n).1 = none := by
        unfold jaroFindMatch
        apply find?_range'_eq_none
        intro j _ _
        split_ifs with hj
        · have hne : ct_sm[j] ≠ A.delta :=
            delta_not_mem_insertCyclic hsm ct ct_sm[j] (List.getElem_mem hj)
          have hdec : decide (ct_sm[j] = ct[n]) = false :=
            decide_eq_false (by rwa [hdelta])
          simp [hdec]
        · rfl
      rw [hnone]
      refine ⟨fun k ↦ ?_, ?_⟩
      · rw [ih_used k]
        constructor
        · rintro ⟨hk, hne⟩
          exact ⟨by omega, hne⟩
        · rintro ⟨hk, hne⟩
          have hkn : k ≠ n := fun hEq ↦ hne (hEq ▸ hdelta)
          exact ⟨by omega, hne⟩
      · rw [ih_acc, List.take_succ_eq_append_getElem hn, List.filter_append]
        simp [hdelta]
    · have hsome : jaroFindMatch ct_sm w n ct[n] (jaroScan ct ct_sm w n).1 = some n := by
        unfold jaroFindMatch
        have hlo : n - w ≤ n := Nat.sub_le n w
        have hhi : n < n - w + (min ct_sm.length (n + w + 1) - (n - w)) := by omega
        apply find?_range'_eq_some_self (n - w) (min ct_sm.length (n + w + 1) - (n - w)) n _
          hlo hhi
        · intro j _ hjn
          have hj_ct : j < ct.length := by omega
          have hj_sm : j < ct_sm.length := by omega
          simp only [hj_sm, ↓reduceDIte]
          by_cases hjd : ct[j] = A.delta
          · have hmem_full : ct_sm[j] ∈ A.fullSet :=
              getElem_insertCyclic_mem_fullSet_of_eq_delta hsm ct j hj_ct hjd
            have hnot_full : ct[n] ∉ A.fullSet := hclean ct[n] (List.getElem_mem hn)
            have hne_ch : ct_sm[j] ≠ ct[n] := fun hEq ↦ hnot_full (hEq ▸ hmem_full)
            simp [hne_ch]
          · have hused_j : (jaroScan ct ct_sm w n).1 j = true :=
              (ih_used j).mpr ⟨hjn, hjd⟩
            simp [hused_j]
        · have hn_sm : n < ct_sm.length := by omega
          have hunused_n : (jaroScan ct ct_sm w n).1 n = false := by
            cases hval : (jaroScan ct ct_sm w n).1 n with
            | false => rfl
            | true =>
              obtain ⟨hlt, _⟩ := (ih_used n).mp hval
              omega
          have hget : ct_sm[n] = ct[n] :=
            getElem_insertCyclic_of_ne_delta A smH ct n hn hdelta
          simp [hn_sm, hunused_n, hget]
      rw [hsome]
      refine ⟨fun k ↦ ?_, ?_⟩
      · simp only [Bool.or_eq_true, decide_eq_true_eq, ih_used k]
        constructor
        · rintro (⟨hk, hne⟩ | rfl)
          · exact ⟨by omega, hne⟩
          · exact ⟨by omega, hdelta⟩
        · rintro ⟨hk, hne⟩
          by_cases hkn : k = n
          · exact Or.inr hkn
          · exact Or.inl ⟨by omega, hne⟩
      · rw [ih_acc, List.take_succ_eq_append_getElem hn, List.filter_append]
        simp [hdelta]

private theorem jaroMatchedSecond_insertCyclic {A : Alphabet} {smH ct : List Char}
    (hsm : ∀ c ∈ smH, c ∈ A.payload) (hclean : ∀ c ∈ ct, c ∉ A.fullSet) (w : ℕ) :
    jaroMatchedSecond (insertCyclic A smH ct)
        (jaroScan ct (insertCyclic A smH ct) w ct.length).1 =
      ct.filter (fun c ↦ decide (c ≠ A.delta)) := by
  set ct_sm := insertCyclic A smH ct
  have hlen_sm : ct_sm.length = ct.length := length_insertCyclic A smH ct
  have hused := (jaroScan_insertCyclic hsm hclean w ct.length le_rfl).1
  unfold jaroMatchedSecond
  have hgen : ∀ n ≤ ct.length,
      (List.range n).filterMap (fun j ↦
        if h : j < ct_sm.length then
          if (jaroScan ct ct_sm w ct.length).1 j then some ct_sm[j] else none
        else none) = (ct.take n).filter (fun c ↦ decide (c ≠ A.delta)) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hle
      have hn : n < ct.length := by omega
      have hn_sm : n < ct_sm.length := by omega
      rw [List.range_succ, List.filterMap_append, ih (by omega),
        List.take_succ_eq_append_getElem hn, List.filter_append]
      congr 1
      simp only [List.filterMap_cons, List.filterMap_nil, hn_sm, ↓reduceDIte]
      by_cases hdelta : ct[n] = A.delta
      · have huf : (jaroScan ct ct_sm w ct.length).1 n = false := by
          cases hv : (jaroScan ct ct_sm w ct.length).1 n with
          | false => rfl
          | true =>
            obtain ⟨_, hne⟩ := (hused n).mp hv
            exact False.elim (hne hdelta)
        simp [huf, hdelta]
      · have hut : (jaroScan ct ct_sm w ct.length).1 n = true :=
          (hused n).mpr ⟨hn, hdelta⟩
        have hget : ct_sm[n] = ct[n] :=
          getElem_insertCyclic_of_ne_delta A smH ct n hn hdelta
        simp [hut, hdelta, hget]
  simpa [hlen_sm] using hgen ct.length le_rfl

private theorem jaroMismatches_self (l : List Char) : jaroMismatches l l = 0 := by
  unfold jaroMismatches
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.zip_cons_cons, List.countP_cons]
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact ih

private theorem length_filter_ne_eq_sub_count (ct : List Char) (d : Char) :
    (ct.filter (fun c ↦ decide (c ≠ d))).length + ct.count d = ct.length := by
  induction ct with
  | nil => simp
  | cons c cs ih =>
    simp only [List.count_cons, beq_iff_eq, List.length_cons]
    by_cases hc : c = d
    · rw [List.filter_cons_of_neg (by simp [hc])]
      simp only [hc, ↓reduceIte]
      omega
    · rw [List.filter_cons_of_pos (by simp [hc]), List.length_cons]
      simp only [hc, ↓reduceIte, Nat.add_zero]
      omega

/-- Exact closed-form Jaro similarity theorem (Section 4.3.1, Equation (5), `main.tex:543-557`):
for any clean cover text `ct` containing at least one non-space character (`ct.count A.delta <
ct.length`) and any payload sequence `smH`, the Jaro similarity between `ct` and
`insertCyclic A smH ct` has zero transpositions and equals
$$\Phi(CT, CT_{SM}) = 1 - \frac{2}{3} \cdot \frac{\mathrm{count}(\delta, CT)}{|CT|},$$
completely independent of the secret message `smH`. -/
theorem jaroSimilarity_insertCyclic {A : Alphabet} {smH ct : List Char}
    (hsm : ∀ c ∈ smH, c ∈ A.payload) (hclean : ∀ c ∈ ct, c ∉ A.fullSet)
    (hnonspace : ct.count A.delta < ct.length) :
    jaroSimilarity ct (insertCyclic A smH ct) =
      1 - (2 / 3 : ℝ) * (ct.count A.delta : ℝ) / (ct.length : ℝ) := by
  have hlen_pos : (0 : ℝ) < (ct.length : ℝ) := by exact_mod_cast (by omega : 0 < ct.length)
  unfold jaroSimilarity
  split_ifs with heq
  · have hnodelta : A.delta ∉ ct := by
      rw [heq]
      exact fun hx ↦ delta_not_mem_insertCyclic hsm ct A.delta hx rfl
    have hcnt0 : ct.count A.delta = 0 := List.count_eq_zero.mpr hnodelta
    simp [hcnt0]
  · set w := jaroMatchWindow ct.length (insertCyclic A smH ct).length
    have hm1 : (jaroScan ct (insertCyclic A smH ct) w ct.length).2 =
        ct.filter (fun c ↦ decide (c ≠ A.delta)) := by
      simpa using (jaroScan_insertCyclic hsm hclean w ct.length le_rfl).2
    have hm2 : jaroMatchedSecond (insertCyclic A smH ct)
        (jaroScan ct (insertCyclic A smH ct) w ct.length).1 =
        ct.filter (fun c ↦ decide (c ≠ A.delta)) :=
      jaroMatchedSecond_insertCyclic hsm hclean w
    have hcnt_sum := length_filter_ne_eq_sub_count ct A.delta
    have hc_pos_nat : 0 < (ct.filter (fun c ↦ decide (c ≠ A.delta))).length := by omega
    have hc_ne : (ct.filter (fun c ↦ decide (c ≠ A.delta))).length ≠ 0 := by omega
    simp only [hm1, hm2, hc_ne, ↓reduceIte, jaroMismatches_self, length_insertCyclic]
    have hc_pos : (0 : ℝ) < ((ct.filter (fun c ↦ decide (c ≠ A.delta))).length : ℝ) := by
      exact_mod_cast hc_pos_nat
    have hsumR : ((ct.filter (fun c ↦ decide (c ≠ A.delta))).length : ℝ) +
        (ct.count A.delta : ℝ) = (ct.length : ℝ) := by
      exact_mod_cast hcnt_sum
    have hcf : ((ct.filter (fun c ↦ decide (c ≠ A.delta))).length : ℝ) =
        (ct.length : ℝ) - (ct.count A.delta : ℝ) := by linarith
    rw [hcf]
    have hsub_ne : (ct.length : ℝ) - (ct.count A.delta : ℝ) ≠ 0 := by linarith
    field_simp [hlen_pos.ne', hsub_ne]
    ring

/-- Common prefix length between a clean cover text `ct` and `insertCyclic A smH ct` equals the
number of leading non-`A.delta` characters in `ct` (independent of `smH`). -/
theorem commonPrefixLen_insertCyclic {A : Alphabet} {smH ct : List Char}
    (hsm : ∀ c ∈ smH, c ∈ A.payload) :
    commonPrefixLen ct (insertCyclic A smH ct) =
      (ct.takeWhile (fun c ↦ decide (c ≠ A.delta))).length := by
  have haux : ∀ k l,
      commonPrefixLen l (insertCyclicAux A smH k l) =
        (l.takeWhile (fun c ↦ decide (c ≠ A.delta))).length := by
    intro k l
    induction l generalizing k with
    | nil => simp [commonPrefixLen]
    | cons c cs ih =>
      by_cases hc : c = A.delta
      · subst hc
        rw [insertCyclicAux_cons_delta]
        have hne : A.delta ≠ frameChar A smH k := (frameChar_ne_delta hsm k).symm
        simp only [commonPrefixLen, hne, ↓reduceIte]
        rw [List.takeWhile_cons_of_neg (by simp)]
        rfl
      · rw [insertCyclicAux_cons_ne_delta _ _ _ hc]
        simp only [commonPrefixLen, ↓reduceIte]
        rw [List.takeWhile_cons_of_pos (by simp [hc]), List.length_cons, ih k]
        omega
  rw [insertCyclic_eq_aux]
  exact haux 0 ct

/-- Exact closed-form Jaro–Winkler similarity theorem (Section 4.3.1, Equation (6),
`main.tex:553-557`): for any clean cover text `ct` with at least one non-space character,
$$\Phi_n(CT, CT_{SM}) = 1 - \frac{2}{3} \cdot (1 - 0.1 \cdot i) \cdot
  \frac{\mathrm{count}(\delta, CT)}{|CT|},$$
where $i = \min(4, |(CT).\mathrm{takeWhile}(\ne \delta)|)$ — proving complete independence from
the secret message `smH`. -/
theorem jaroWinklerSimilarity_insertCyclic {A : Alphabet} {smH ct : List Char}
    (hsm : ∀ c ∈ smH, c ∈ A.payload) (hclean : ∀ c ∈ ct, c ∉ A.fullSet)
    (hnonspace : ct.count A.delta < ct.length) :
    jaroWinklerSimilarity ct (insertCyclic A smH ct) =
      1 - (2 / 3 : ℝ) *
        (1 - ((min 4 (ct.takeWhile (fun c ↦ decide (c ≠ A.delta))).length : ℕ) : ℝ) *
          (1 / 10 : ℝ)) *
        (ct.count A.delta : ℝ) / (ct.length : ℝ) := by
  rw [jaroWinklerSimilarity, jaroSimilarity_insertCyclic hsm hclean hnonspace,
    winklerPrefixLen, commonPrefixLen_insertCyclic hsm]
  ring

/-! ### Section 4.4: Modification and Usage Robustness (`main.tex:617-670`) -/

private theorem length_filter_eq_countP_eval {α : Type*} (p : α → Bool) (l : List α) :
    (l.filter p).length = l.countP p := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases hp : p a
    · rw [List.filter_cons_of_neg (by simp [hp]), List.countP_cons, hp]
      simpa using ih
    · rw [List.filter_cons_of_pos hp, List.length_cons, List.countP_cons, hp]
      simpa using ih

/-- Pigeonhole extraction theorem for periodic frames: ANY contiguous window of length at least
`2 * (smH.length + 1) - 1` starting at ANY phase `k` of `periodicFrame A smH` contains a complete
aligned copy starting at its first separator $\phi$, so `extractRawAligned` recovers `smH`
identically. -/
theorem extractRawAligned_periodicFrame_of_ge {A : Alphabet} {smH : List Char}
    (hsm : ∀ c ∈ smH, c ∈ A.payload) (k m : ℕ)
    (hm : 2 * (smH.length + 1) - 1 ≤ m) :
    extractRawAligned A (periodicFrame A smH k m) = smH := by
  set p := smH.length + 1
  have hp : 0 < p := Nat.succ_pos _
  set r := (p - k % p) % p
  have hr_lt : r < p := Nat.mod_lt _ hp
  have hr_le_m : r ≤ m := by omega
  have hdvd : p ∣ k + r := by
    by_cases h0 : k % p = 0
    · have hr0 : r = 0 := by simp [r, h0]
      rw [hr0, Nat.add_zero]
      exact Nat.dvd_of_mod_eq_zero h0
    · have hmod_lt : k % p < p := Nat.mod_lt k hp
      have hsub_lt : p - k % p < p := by omega
      have hr_eq : r = p - k % p := Nat.mod_eq_of_lt hsub_lt
      rw [Nat.dvd_iff_mod_eq_zero, hr_eq]
      have hdiv := Nat.div_add_mod k p
      have : k + (p - k % p) = p * (k / p + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      rw [this, Nat.mul_mod_right]
  have hpre_ne_phi : ∀ c ∈ periodicFrame A smH k r, c ≠ A.phi := by
    intro c hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    rw [length_periodicFrame] at hj
    rw [getElem_periodicFrame]
    intro hEq
    have hjdvd : p ∣ k + j := (frameChar_eq_phi_iff hsm (k + j)).mp hEq
    by_cases h0 : k % p = 0
    · have hr0 : r = 0 := by simp [r, h0]
      omega
    · have hmod_lt : k % p < p := Nat.mod_lt k hp
      have hr_eq : r = p - k % p := Nat.mod_eq_of_lt (by omega)
      have hmod0 : (k + j) % p = 0 := Nat.mod_eq_zero_of_dvd hjdvd
      have hdiv := Nat.div_add_mod k p
      have hkj : k + j = p * (k / p) + (k % p + j) := by omega
      rw [hkj, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hmod0
      omega
  have hmem_full : ∀ k' m' c, c ∈ periodicFrame A smH k' m' → c ∈ A.fullSet := by
    intro k' m' c hc
    obtain ⟨i, _, rfl⟩ := List.getElem_of_mem hc
    rw [getElem_periodicFrame]
    exact frameChar_mem_fullSet hsm _
  have hfilt_self : (periodicFrame A smH k m).filter (fun c ↦ decide (c ∈ A.fullSet)) =
      periodicFrame A smH k r ++ periodicFrame A smH 0 (m - r) := by
    have h1 : (periodicFrame A smH k m).filter (fun c ↦ decide (c ∈ A.fullSet)) =
        periodicFrame A smH k m :=
      List.filter_eq_self.mpr (fun c hc ↦ decide_eq_true (hmem_full k m c hc))
    rw [h1]
    have hm_eq : m = r + (m - r) := by omega
    conv_lhs => rw [hm_eq, periodicFrame_add]
    rw [periodicFrame_shift_of_dvd A smH hdvd]
  have halign : extractRawAligned A (periodicFrame A smH k m) =
      extractRawAligned A (periodicFrame A smH 0 (m - r)) :=
    extractRawAligned_of_filter_append_ne_phi hfilt_self hpre_ne_phi (hmem_full 0 (m - r))
  rw [halign, extractRawAligned_periodicFrame hsm (m - r)]
  exact List.take_of_length_le (by omega)

/-- Prefix/suffix cropping modification robustness (Section 4.4.1, `main.tex:625-635`): for ANY
contiguous slice `sub` of `embedRaw A ct bs` (where `ct` is clean) containing at least
`2 * (digitsPerByte A.base * bs.length + 1) - 1` homoglyph characters, `extractBytesAligned A sub`
recovers `some bs` identically. -/
theorem extractBytesAligned_sublist_of_count_ge {A : Alphabet} {ct pre sub suf : List Char}
    {bs : List Byte} (hclean : ∀ c ∈ ct, c ∉ A.fullSet)
    (hslice : embedRaw A ct bs = pre ++ sub ++ suf)
    (hcount : 2 * (digitsPerByte A.base * bs.length + 1) - 1 ≤
      sub.countP (fun c ↦ decide (c ∈ A.fullSet))) :
    extractBytesAligned A sub = some bs := by
  set smH := encodeBytes A bs
  have hsm : ∀ c ∈ smH, c ∈ A.payload := fun _ hc ↦ mem_payload_of_mem_encodeBytes hc
  have hsm_len : smH.length = digitsPerByte A.base * bs.length := length_encodeBytes A bs
  have hfilt_all : (pre ++ sub ++ suf).filter (fun c ↦ decide (c ∈ A.fullSet)) =
      periodicFrame A smH 0 (ct.count A.delta) := by
    rw [← hslice, embedRaw_eq, filter_fullSet_insertCyclic hsm hclean]
  simp only [List.filter_append] at hfilt_all
  set fp := pre.filter (fun c ↦ decide (c ∈ A.fullSet))
  set fs := sub.filter (fun c ↦ decide (c ∈ A.fullSet))
  set fq := suf.filter (fun c ↦ decide (c ∈ A.fullSet))
  have hfs_eq : fs = periodicFrame A smH fp.length fs.length := by
    have hdrop := congrArg (List.drop fp.length) hfilt_all
    rw [List.append_assoc, List.drop_left, drop_periodicFrame, Nat.zero_add] at hdrop
    have htake := congrArg (List.take fs.length) hdrop
    rw [List.take_left, take_periodicFrame] at htake
    · exact htake
    · have hlen := congrArg List.length hfilt_all
      simp only [List.length_append, length_periodicFrame] at hlen
      omega
  have hfs_len : 2 * (smH.length + 1) - 1 ≤ fs.length := by
    rw [length_filter_eq_countP_eval]
    omega
  have hfilt_fs : fs.filter (fun c ↦ decide (c ∈ A.fullSet)) = fs := by
    rw [List.filter_eq_self]
    intro c hc
    exact (List.mem_filter.mp hc).2
  have hraw : extractRawAligned A sub = smH := by
    have h1 : extractRawAligned A sub = extractRawAligned A fs :=
      extractRawAligned_of_filter_eq (by exact hfilt_fs.symm)
    rw [h1, hfs_eq]
    exact extractRawAligned_periodicFrame_of_ge hsm fp.length fs.length hfs_len
  rw [extractBytesAligned_eq, hraw, decodeBytes_encodeBytes]

/-- Block-replacement robustness with intact terminated prefix (Section 4.4.1, `main.tex:626`):
if a tampering attack replaces `mid` by arbitrary text `rep` (even containing adversarial
homoglyph characters) after a prefix `pre` that contains a full copy plus the closing separator
$\phi$ (`digitsPerByte A.base * bs.length + 2 ≤ pre.countP (· ∈ A.fullSet)` for nonempty `bs`),
then BOTH `extractBytesAligned` and `extractBytesLiteral` recover `some bs`. -/
theorem extractBytesAligned_block_replace_after_first_copy {A : Alphabet}
    {ct pre mid suf rep : List Char} {bs : List Byte}
    (hclean : ∀ c ∈ ct, c ∉ A.fullSet) (hne : bs ≠ [])
    (hsplit : embedRaw A ct bs = pre ++ mid ++ suf)
    (hpre : digitsPerByte A.base * bs.length + 2 ≤
      pre.countP (fun c ↦ decide (c ∈ A.fullSet))) :
    extractBytesAligned A (pre ++ rep ++ suf) = some bs ∧
    extractBytesLiteral A (pre ++ rep ++ suf) = some bs := by
  set smH := encodeBytes A bs
  have hsm : ∀ c ∈ smH, c ∈ A.payload := fun _ hc ↦ mem_payload_of_mem_encodeBytes hc
  have hsm_len : smH.length = digitsPerByte A.base * bs.length := length_encodeBytes A bs
  have hsm_ne : smH ≠ [] := by simp [smH, hne]
  have hfilt_all : (pre ++ mid ++ suf).filter (fun c ↦ decide (c ∈ A.fullSet)) =
      periodicFrame A smH 0 (ct.count A.delta) := by
    rw [← hsplit, embedRaw_eq, filter_fullSet_insertCyclic hsm hclean]
  simp only [List.filter_append] at hfilt_all
  set fp := pre.filter (fun c ↦ decide (c ∈ A.fullSet))
  have hfp_len : smH.length + 2 ≤ fp.length := by
    rw [length_filter_eq_countP_eval]
    omega
  have hfp_eq : fp = periodicFrame A smH 0 fp.length := by
    have htake := congrArg (List.take fp.length) hfilt_all
    rw [List.append_assoc, List.take_left, take_periodicFrame] at htake
    · exact htake
    · have hlen := congrArg List.length hfilt_all
      simp only [List.length_append, length_periodicFrame] at hlen
      omega
  have hfc_close : frameChar A smH (smH.length + 1) = A.phi := by
    rw [frameChar_eq_phi_iff hsm]
  have hfp_split : fp = A.phi :: (smH ++ A.phi ::
      periodicFrame A smH (smH.length + 2) (fp.length - (smH.length + 2))) := by
    have hlen_eq : fp.length = 1 + (smH.length + (1 + (fp.length - (smH.length + 2)))) := by omega
    conv_lhs =>
      rw [hfp_eq, hlen_eq, periodicFrame_add, periodicFrame_succ, periodicFrame_zero,
        frameChar_zero, List.singleton_append, periodicFrame_add, periodicFrame_one_length]
    have hidx1 : 1 + smH.length = smH.length + 1 := by omega
    rw [hidx1, Nat.one_add, periodicFrame_succ, hfc_close]
  set tail_filt := periodicFrame A smH (smH.length + 2) (fp.length - (smH.length + 2)) ++
    (rep ++ suf).filter (fun c ↦ decide (c ∈ A.fullSet))
  have hfilt_tamp : (pre ++ rep ++ suf).filter (fun c ↦ decide (c ∈ A.fullSet)) =
      A.phi :: (smH ++ A.phi :: tail_filt) := by
    rw [List.append_assoc, List.filter_append]
    change fp ++ (rep ++ suf).filter (fun c ↦ decide (c ∈ A.fullSet)) = _
    rw [hfp_split, List.cons_append, List.append_assoc, List.cons_append]
  obtain ⟨hraw_a, hraw_l⟩ := extractRaw_of_filter_phi_payload_phi hsm hsm_ne hfilt_tamp
  refine ⟨?_, ?_⟩
  · rw [extractBytesAligned_eq, hraw_a, decodeBytes_encodeBytes]
  · rw [extractBytesLiteral_eq, hraw_l, decodeBytes_encodeBytes]

/-- Block-replacement robustness with intact suffix after leading block replacement
(Section 4.4.1, `main.tex:626`): if a tampering attack replaces a leading block `mid` (even
destroying the opening separator $\phi$) with clean text `rep` containing no characters from
`A.fullSet`, while the surviving suffix `suf` contains at least
`2 * (digitsPerByte A.base * bs.length + 1) - 1` homoglyph characters, then `extractBytesAligned`
still recovers `some bs`. -/
theorem extractBytesAligned_block_replace_before_suffix {A : Alphabet}
    {ct pre mid suf rep : List Char} {bs : List Byte}
    (hclean : ∀ c ∈ ct, c ∉ A.fullSet)
    (hsplit : embedRaw A ct bs = pre ++ mid ++ suf)
    (hpre_clean : ∀ c ∈ pre, c ∉ A.fullSet)
    (hrep_clean : ∀ c ∈ rep, c ∉ A.fullSet)
    (hsuf : 2 * (digitsPerByte A.base * bs.length + 1) - 1 ≤
      suf.countP (fun c ↦ decide (c ∈ A.fullSet))) :
    extractBytesAligned A (pre ++ rep ++ suf) = some bs := by
  have hfilt_pre : pre.filter (fun c ↦ decide (c ∈ A.fullSet)) = [] :=
    List.filter_eq_nil_iff.mpr (fun c hc ↦ by simp [hpre_clean c hc])
  have hfilt_rep : rep.filter (fun c ↦ decide (c ∈ A.fullSet)) = [] :=
    List.filter_eq_nil_iff.mpr (fun c hc ↦ by simp [hrep_clean c hc])
  have hfilt_eq : (pre ++ rep ++ suf).filter (fun c ↦ decide (c ∈ A.fullSet)) =
      suf.filter (fun c ↦ decide (c ∈ A.fullSet)) := by
    rw [List.filter_append, List.filter_append, hfilt_pre, hfilt_rep, List.nil_append,
      List.nil_append]
  have hsub : extractBytesAligned A suf = some bs :=
    extractBytesAligned_sublist_of_count_ge hclean
      (pre := pre ++ mid) (sub := suf) (suf := [])
      (by rw [hsplit, List.append_nil]) hsuf
  rw [extractBytesAligned_eq, extractRawAligned_of_filter_eq hfilt_eq, ← extractBytesAligned_eq]
  exact hsub

/-- Formatting-attack invariance (Section 4.4.2, `main.tex:642`): any transformation that adds,
edits, or removes only characters outside `A.fullSet` leaves `extractBytesAligned` and
`extractBytesLiteral` completely unchanged. -/
theorem extractBytesAligned_formatting_invariant {A : Alphabet} {ct₁ ct₂ : List Char}
    (hfilt : ct₁.filter (fun c ↦ decide (c ∈ A.fullSet)) =
      ct₂.filter (fun c ↦ decide (c ∈ A.fullSet))) :
    extractBytesAligned A ct₁ = extractBytesAligned A ct₂ ∧
    extractBytesLiteral A ct₁ = extractBytesLiteral A ct₂ := by
  constructor
  · rw [extractBytesAligned_eq, extractBytesAligned_eq, extractRawAligned_of_filter_eq hfilt]
  · rw [extractBytesLiteral_eq, extractBytesLiteral_eq, ← extractRawLiteral_filter_fullSet A ct₁,
      ← extractRawLiteral_filter_fullSet A ct₂, hfilt]

/-- Manual retyping attack (Section 4.4.2, `main.tex:640`): replaces every homoglyph character in
`A.fullSet` with the standard keyboard space `A.delta`. -/
def retype (A : Alphabet) (ct : List Char) : List Char :=
  ct.map (fun c ↦ if c ∈ A.fullSet then A.delta else c)

/-- Retyping leaves zero characters in `A.fullSet`. -/
theorem filter_fullSet_retype (A : Alphabet) (ct : List Char) :
    (retype A ct).filter (fun c ↦ decide (c ∈ A.fullSet)) = [] := by
  induction ct with
  | nil => rfl
  | cons c cs ih =>
    simp only [retype, List.map_cons]
    split_ifs with hc
    · rw [List.filter_cons_of_neg (by simp [A.delta_not_mem_fullSet])]
      exact ih
    · rw [List.filter_cons_of_neg (by simp [hc])]
      exact ih

/-- Retyping attack vulnerability (Section 4.4.2, `main.tex:640`): retyping destroys any nonempty
secret message (`extractBytesAligned` and `extractBytesLiteral` both return `some [] ≠ some bs`). -/
theorem extractBytesAligned_retype_ne_some {A : Alphabet} (ct : List Char) {bs : List Byte}
    (hne : bs ≠ []) :
    extractBytesAligned A (retype A ct) = some [] ∧
    extractBytesAligned A (retype A ct) ≠ some bs ∧
    extractBytesLiteral A (retype A ct) = some [] := by
  have h1 : extractRawAligned A (retype A ct) = [] := by
    have hfilt : (retype A ct).filter (fun c ↦ decide (c ∈ A.fullSet)) =
        ([] : List Char).filter (fun c ↦ decide (c ∈ A.fullSet)) := by
      rw [filter_fullSet_retype]; rfl
    rw [extractRawAligned_of_filter_eq hfilt, extractRawAligned_nil]
  have h2 : extractRawLiteral A (retype A ct) = [] := by
    rw [← extractRawLiteral_filter_fullSet, filter_fullSet_retype, extractRawLiteral_nil]
  refine ⟨?_, ?_, ?_⟩
  · rw [extractBytesAligned_eq, h1, decodeBytes_nil]
  · rw [extractBytesAligned_eq, h1, decodeBytes_nil]
    simp [hne.symm]
  · rw [extractBytesLiteral_eq, h2, decodeBytes_nil]

/-! ### Joint Intended-Domain Non-Vacuity Witness (`main.tex:408, 711-712`) -/

/-- The UTF-8 byte sequence `[74, 111, 104, 110]` representing the paper's short secret message
`"John"` (`main.tex:408, 711`). -/
def johnBytes : List Byte :=
  [⟨74, by decide⟩, ⟨111, by decide⟩, ⟨104, by decide⟩, ⟨110, by decide⟩]

private def loremSeg1 : List Char :=
  ['L', 'o', 'r', 'e', 'm', ' ', 'i', 'p', 's', 'u', 'm', ' ', 'd', 'o', 'l', 'o', 'r', ' ',
   's', 'i', 't', ' ', 'a', 'm', 'e', 't', ',', ' ', 'c', 'o', 'n', 's', 'e', 'c', 't']

private def loremSeg2 : List Char :=
  ['e', 't', 'u', 'r', ' ', 'a', 'd', 'i', 'p', 'i', 's', 'c', 'i', 'n', 'g', ' ', 'e', 'l',
   'i', 't', ',', ' ', 's', 'e', 'd', ' ', 'd', 'o', ' ', 'e', 'i', 'u', 's', 'm', 'o']

private def loremSeg3 : List Char :=
  ['d', ' ', 't', 'e', 'm', 'p', 'o', 'r', ' ', 'i', 'n', 'c', 'i', 'd', 'i', 'd', 'u', 'n',
   't', ' ', 'u', 't', ' ', 'l', 'a', 'b', 'o', 'r', 'e', ' ', 'e', 't', ' ', 'd', 'o']

private def loremSeg4 : List Char :=
  ['l', 'o', 'r', 'e', ' ', 'm', 'a', 'g', 'n', 'a', ' ', 'a', 'l', 'i', 'q', 'u', 'a', '.',
   ' ', 'U', 't', ' ', 'e', 'n', 'i', 'm', ' ', 'a', 'd', ' ', 'm', 'i', 'n', 'i', 'm']

private def loremSeg5 : List Char :=
  [' ', 'v', 'e', 'n', 'i', 'a', 'm', ',', ' ', 'q', 'u', 'i', 's', ' ', 'n', 'o', 's', 't',
   'r', 'u', 'd', ' ', 'e', 'x', 'e', 'r', 'c', 'i', 't', 'a', 't', 'i', 'o', 'n', '.']

/-- A concrete 175-character, 26-space `"Lorem ipsum..."` excerpt (`main.tex:408, 712`)
constructed as a concatenation of five 35-character segments. -/
def loremExcerpt : List Char :=
  loremSeg1 ++ loremSeg2 ++ loremSeg3 ++ loremSeg4 ++ loremSeg5

/-- End-to-end joint intended-domain non-vacuity witness (`main.tex:408, 711-712`): on
`loremExcerpt` (175 characters, 26 ASCII spaces, zero homoglyphs) and `johnBytes` (`"John"`, 4
bytes, requiring 21 spaces with the default 1-byte `InnamarkTag`), all core properties hold
simultaneously:
1. clean cover text (`∀ c ∈ loremExcerpt, c ∉ innamarkAlphabet.fullSet`),
2. exact character-count preservation (`|CT_SM| = 175`),
3. Equation (3) (`∀ c ∈ CT_SM, c ≠ δ`),
4. exact UTF-8 file-size increase (`+ 52` bytes),
5. exact closed-form Jaro similarity `1 - (2/3) * 26 / 175 = 473/525`,
6. exact round-trip extraction for both default-tagged and raw pipelines. -/
theorem innamark_lorem_john_end_to_end_witness :
    let ct := loremExcerpt
    let wm := embedDefault innamarkAlphabet ct johnBytes
    (∀ c ∈ ct, c ∉ innamarkAlphabet.fullSet) ∧
    wm.length = ct.length ∧
    (∀ x ∈ wm, x ≠ innamarkAlphabet.delta) ∧
    utf8ByteLength wm = utf8ByteLength ct + 52 ∧
    jaroSimilarity ct wm = (473 / 525 : ℝ) ∧
    extractDefault innamarkAlphabet wm = some johnBytes ∧
    extractBytesAligned innamarkAlphabet (embedRaw innamarkAlphabet ct johnBytes) =
      some johnBytes := by
  intro ct wm
  have hall : ct.all (fun ch ↦ decide (ch.toNat < 0x2004)) = true := by
    have h1 : loremSeg1.all (fun ch ↦ decide (ch.toNat < 0x2004)) = true := by decide
    have h2 : loremSeg2.all (fun ch ↦ decide (ch.toNat < 0x2004)) = true := by decide
    have h3 : loremSeg3.all (fun ch ↦ decide (ch.toNat < 0x2004)) = true := by decide
    have h4 : loremSeg4.all (fun ch ↦ decide (ch.toNat < 0x2004)) = true := by decide
    have h5 : loremSeg5.all (fun ch ↦ decide (ch.toNat < 0x2004)) = true := by decide
    simp only [ct, loremExcerpt, List.all_append, h1, h2, h3, h4, h5, Bool.and_self]
  have hclean : ∀ c ∈ ct, c ∉ innamarkAlphabet.fullSet := fun c hc ↦
    not_mem_innamarkAlphabet_fullSet_of_lt (of_decide_eq_true (List.all_eq_true.mp hall c hc))
  have hlen : ct.length = 175 := by
    have h1 : loremSeg1.length = 35 := by decide
    have h2 : loremSeg2.length = 35 := by decide
    have h3 : loremSeg3.length = 35 := by decide
    have h4 : loremSeg4.length = 35 := by decide
    have h5 : loremSeg5.length = 35 := by decide
    simp only [ct, loremExcerpt, List.length_append, h1, h2, h3, h4, h5]
  have hcnt : ct.count innamarkAlphabet.delta = 26 := by
    have h1 : loremSeg1.count innamarkAlphabet.delta = 5 := by decide
    have h2 : loremSeg2.count innamarkAlphabet.delta = 5 := by decide
    have h3 : loremSeg3.count innamarkAlphabet.delta = 6 := by decide
    have h4 : loremSeg4.count innamarkAlphabet.delta = 6 := by decide
    have h5 : loremSeg5.count innamarkAlphabet.delta = 4 := by decide
    simp only [ct, loremExcerpt, List.count_append, h1, h2, h3, h4, h5]
  have hwm_eq : wm =
      insertCyclic innamarkAlphabet
        (encodeBytes innamarkAlphabet (defaultTagCodec.applyTag () johnBytes)) ct := by
    rw [show wm = embedDefault innamarkAlphabet ct johnBytes from rfl, embedDefault_eq, embedRaw_eq]
  have hsm_pay : ∀ c ∈ encodeBytes innamarkAlphabet (defaultTagCodec.applyTag () johnBytes),
      c ∈ innamarkAlphabet.payload :=
    fun _ hc ↦ mem_payload_of_mem_encodeBytes hc
  have hcap_def : digitsPerByte innamarkAlphabet.base * (johnBytes.length + 1) + 1 ≤
      ct.count innamarkAlphabet.delta := by
    have hjl : johnBytes.length = 4 := rfl
    rw [innamarkAlphabet_base, digitsPerByte_four, hjl, hcnt]
    omega
  have hcap_raw : digitsPerByte innamarkAlphabet.base * johnBytes.length + 1 ≤
      ct.count innamarkAlphabet.delta := by
    have hjl : johnBytes.length = 4 := rfl
    rw [innamarkAlphabet_base, digitsPerByte_four, hjl, hcnt]
    omega
  refine ⟨hclean, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hwm_eq, length_insertCyclic]
  · rw [hwm_eq]
    exact delta_not_mem_insertCyclic hsm_pay ct
  · rw [hwm_eq, utf8ByteLength_insertCyclic_innamark hsm_pay ct, hcnt]
  · rw [hwm_eq, jaroSimilarity_insertCyclic hsm_pay hclean (by omega), hcnt, hlen]
    norm_num
  · exact extractDefault_embedDefault hclean hcap_def
  · exact extractBytesAligned_embedRaw hclean hcap_raw

end Papers.arxiv_2502_12710
