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
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Innamark Unicode Whitespace Alphabets and Base-$|\mathcal{A}_-|$ Byte Coding

This module formalizes Section 2.2 (Notation and Unicode Whitespace Characters, Table 1, Table 2)
and the base-$|\mathcal{A}_-|$ byte encoding and decoding steps of Algorithm 1 (`alg:emb`) and
Algorithm 2 (`alg:ext`), including Equations (1) and (4), from `arXiv:2502.12710`
(`main.tex`).

## Main definitions

* `Papers.arxiv_2502_12710.classicSpace`, `zeroWidthSpace`, `unicodeSpaces`: the classical
  space $\delta = \mathrm{U+0020}$, the excluded zero-width space $\mathrm{U+200B}$, and the set
  $\mathcal{S}$ of 17 positive-width Unicode 16.0.0 space characters (Section 2.2, Table 1).
* `Papers.arxiv_2502_12710.Alphabet`: a modular whitespace-replacement alphabet specifying
  $\delta$, separator $\phi$, and ordered payload alphabet $\mathcal{A}_-$ with
  $|\mathcal{A}_-| \ge 2$.
* `Papers.arxiv_2502_12710.innamarkAlphabet`: the curated five-character Innamark alphabet
  $\mathcal{A}_+ = \{\mathrm{U+2004}, \mathrm{U+2008}, \mathrm{U+2009}, \mathrm{U+202F},
  \mathrm{U+205F}\}$ with $\phi = \mathrm{U+2004}$ (Section 2.2, Section 3.1).
* `Papers.arxiv_2502_12710.digitsPerByteReal` and `digitsPerByte`: the step size
  $d = \lceil \log_2 2^8 / \log_2 |\mathcal{A}_-| \rceil$ and its exact natural-number form
  `Nat.clog k (2 ^ 8)` (Equations (1) and (4)).
* `Papers.arxiv_2502_12710.encodeByte`, `encodeBytes`, `decodeChunk`, `decodeBytes`:
  cascading base-$|\mathcal{A}_-|$ byte encoding (Algorithm 1, lines 4–12) and exact decoding
  (repaired Algorithm 2, lines 17–24).
* `Papers.arxiv_2502_12710.decodeChunkLiteral`: the literal Algorithm 2 line 22 formula using
  $d^y$ instead of $|\mathcal{A}_-|^y$.

## Main results

* `card_unicodeSpaces`, `zeroWidthSpace_not_mem_unicodeSpaces`,
  `innamarkAlphabet_fullSet_ssubset_unicodeSpaces`.
* `digitsPerByteReal_eq_digitsPerByte`, `digitsPerByte_four`, `digitsPerByteReal_four`,
  `digitsPerByte_eq_self_iff`.
* `decodeChunk_encodeByte`, `decodeBytes_encodeBytes`, `encodeBytes_injective`,
  `encodeByte_decodeChunk_of_base_four`.
* `decodeChunkLiteral_eq_decodeChunk_of_base_four` and `decodeChunkLiteral_counterexample_base_two`
  / `decodeChunkLiteral_counterexample_base_five` documenting the Algorithm 2 line 22 radix
  discrepancy for $|\mathcal{A}_-| \ne 4$.
-/

public section

namespace Papers.arxiv_2502_12710

open Cslib.Crypto

/-! ### Section 2.2: Unicode Whitespace Characters and Alphabets -/

/-- The classical Unicode space character $\delta = \mathrm{U+0020}$ (`main.tex:194, 204`). -/
@[expose] def classicSpace : Char := Char.ofNat 0x0020

/-- The Unicode zero-width space $\mathrm{U+200B}$, excluded from $\mathcal{S}$ (`main.tex:194`). -/
@[expose] def zeroWidthSpace : Char := Char.ofNat 0x200B

/-- Ordered list of the 17 positive-width Unicode 16.0.0 space characters $\mathcal{S}$ listed in
Table 1 (`main.tex:194, 204-220`). -/
@[expose] def unicodeSpaceList : List Char :=
  [ Char.ofNat 0x0020, Char.ofNat 0x00A0, Char.ofNat 0x1680, Char.ofNat 0x2000,
    Char.ofNat 0x2001, Char.ofNat 0x2002, Char.ofNat 0x2003, Char.ofNat 0x2004,
    Char.ofNat 0x2005, Char.ofNat 0x2006, Char.ofNat 0x2007, Char.ofNat 0x2008,
    Char.ofNat 0x2009, Char.ofNat 0x200A, Char.ofNat 0x202F, Char.ofNat 0x205F,
    Char.ofNat 0x3000 ]

/-- The finite set $\mathcal{S}$ of all 17 positive-width Unicode 16.0.0 space characters
(`main.tex:194`, Table 1). -/
@[expose] def unicodeSpaces : Finset Char := unicodeSpaceList.toFinset

/-- The list of 17 Unicode space characters has no duplicates. -/
theorem nodup_unicodeSpaceList : unicodeSpaceList.Nodup := by
  decide

/-- There are exactly 17 positive-width Unicode space characters in $\mathcal{S}$
(`main.tex:194`). -/
theorem card_unicodeSpaces : unicodeSpaces.card = 17 := by
  decide

/-- The classical space $\delta = \mathrm{U+0020}$ belongs to $\mathcal{S}$ (`main.tex:194`). -/
theorem classicSpace_mem_unicodeSpaces : classicSpace ∈ unicodeSpaces := by
  decide

/-- The zero-width space $\mathrm{U+200B}$ is not in $\mathcal{S}$ (`main.tex:194`). -/
theorem zeroWidthSpace_not_mem_unicodeSpaces : zeroWidthSpace ∉ unicodeSpaces := by
  decide

/-- A modular whitespace-replacement alphabet (`main.tex:230`, Table 2), consisting of:
* `delta`: the cover-text whitespace character $\delta$ to be replaced;
* `phi`: the separator character $\phi \in \mathcal{A}_+$;
* `payload`: the duplicate-free ordered encoding alphabet $\mathcal{A}_-$ of length $\ge 2$,
  disjoint from $\{\delta, \phi\}$. -/
@[ext] structure Alphabet where
  /-- The cover-text space character $\delta$ replaced during embedding. -/
  delta : Char
  /-- The separator character $\phi \in \mathcal{A}_+ \setminus \mathcal{A}_-$. -/
  phi : Char
  /-- The ordered encoding alphabet $\mathcal{A}_- = [a_1, \dots, a_k]$. -/
  payload : List Char
  /-- All symbols in $\mathcal{A}_-$ are pairwise distinct. -/
  payload_nodup : payload.Nodup
  /-- At least two payload symbols are needed for positional base-$|\mathcal{A}_-|$ encoding. -/
  two_le_length : 2 ≤ payload.length
  /-- The separator $\phi$ does not belong to $\mathcal{A}_-$. -/
  phi_not_mem_payload : phi ∉ payload
  /-- The replaced space $\delta$ differs from the separator $\phi$. -/
  delta_ne_phi : delta ≠ phi
  /-- The replaced space $\delta$ does not belong to $\mathcal{A}_-$. -/
  delta_not_mem_payload : delta ∉ payload

namespace Alphabet

/-- The cardinality $|\mathcal{A}_-|$ (the positional radix of the encoding). -/
abbrev base (A : Alphabet) : ℕ := A.payload.length

/-- The payload alphabet set $\mathcal{A}_-$. -/
def payloadSet (A : Alphabet) : Finset Char := A.payload.toFinset

/-- The full homoglyph alphabet $\mathcal{A}_+ = \mathcal{A}_- \cup \{\phi\}$. -/
def fullSet (A : Alphabet) : Finset Char := insert A.phi A.payloadSet

/-- The encoding base $|\mathcal{A}_-|$ is at least `2`. -/
theorem two_le_base (A : Alphabet) : 2 ≤ A.base := A.two_le_length

/-- The encoding base $|\mathcal{A}_-|$ is strictly greater than `1`. -/
theorem one_lt_base (A : Alphabet) : 1 < A.base := Nat.lt_of_lt_of_le (by decide) A.two_le_length

/-- The encoding base $|\mathcal{A}_-|$ is positive. -/
theorem base_pos (A : Alphabet) : 0 < A.base := Nat.lt_of_lt_of_le (by decide) A.two_le_length

/-- Membership in `A.payloadSet` is equivalent to membership in `A.payload`. -/
@[simp] theorem mem_payloadSet {A : Alphabet} {c : Char} : c ∈ A.payloadSet ↔ c ∈ A.payload := by
  simp [payloadSet]

/-- Membership in `A.fullSet` is equivalent to `c = A.phi ∨ c ∈ A.payload`. -/
@[simp] theorem mem_fullSet {A : Alphabet} {c : Char} :
    c ∈ A.fullSet ↔ c = A.phi ∨ c ∈ A.payload := by
  simp [fullSet, payloadSet]

/-- The separator $\phi$ belongs to $\mathcal{A}_+$. -/
theorem phi_mem_fullSet (A : Alphabet) : A.phi ∈ A.fullSet := by
  simp

/-- The separator $\phi$ does not belong to $\mathcal{A}_-$. -/
theorem phi_not_mem_payloadSet (A : Alphabet) : A.phi ∉ A.payloadSet := by
  simp [A.phi_not_mem_payload]

/-- Every element of $\mathcal{A}_-$ belongs to $\mathcal{A}_+$. -/
theorem mem_fullSet_of_mem_payload {A : Alphabet} {c : Char} (hc : c ∈ A.payload) :
    c ∈ A.fullSet :=
  mem_fullSet.mpr (Or.inr hc)

/-- The replaced space $\delta$ does not belong to $\mathcal{A}_+$. -/
theorem delta_not_mem_fullSet (A : Alphabet) : A.delta ∉ A.fullSet := by
  simp [A.delta_ne_phi, A.delta_not_mem_payload]

/-- Every element of $\mathcal{A}_+$ differs from $\delta$. -/
theorem ne_delta_of_mem_fullSet {A : Alphabet} {c : Char} (hc : c ∈ A.fullSet) : c ≠ A.delta :=
  fun h ↦ A.delta_not_mem_fullSet (h ▸ hc)

/-- The cardinality of $\mathcal{A}_-$ equals `A.base`. -/
@[simp] theorem card_payloadSet (A : Alphabet) : A.payloadSet.card = A.base := by
  rw [payloadSet, List.toFinset_card_of_nodup A.payload_nodup, base]

/-- The cardinality of $\mathcal{A}_+$ equals `A.base + 1`. -/
@[simp] theorem card_fullSet (A : Alphabet) : A.fullSet.card = A.base + 1 := by
  rw [fullSet, Finset.card_insert_of_notMem A.phi_not_mem_payloadSet, card_payloadSet]

/-- $\mathcal{A}_-$ is a proper subset of $\mathcal{A}_+$. -/
theorem payloadSet_ssubset_fullSet (A : Alphabet) : A.payloadSet ⊂ A.fullSet :=
  Finset.ssubset_insert A.phi_not_mem_payloadSet

/-- The `r`-th payload symbol $a_{r+1} \in \mathcal{A}_-$ (0-indexed in Lean, 1-indexed in the
paper). -/
def symbol (A : Alphabet) (r : Fin A.base) : Char :=
  A.payload[r.val]'r.isLt

/-- Every indexed payload symbol belongs to `A.payload`. -/
@[simp] theorem symbol_mem_payload (A : Alphabet) (r : Fin A.base) : A.symbol r ∈ A.payload :=
  List.getElem_mem r.isLt

/-- Every indexed payload symbol belongs to `A.fullSet`. -/
theorem symbol_mem_fullSet (A : Alphabet) (r : Fin A.base) : A.symbol r ∈ A.fullSet :=
  A.mem_fullSet_of_mem_payload (A.symbol_mem_payload r)

/-- Every indexed payload symbol differs from `A.phi`. -/
theorem symbol_ne_phi (A : Alphabet) (r : Fin A.base) : A.symbol r ≠ A.phi :=
  fun h ↦ A.phi_not_mem_payload (h ▸ A.symbol_mem_payload r)

/-- Every indexed payload symbol differs from `A.delta`. -/
theorem symbol_ne_delta (A : Alphabet) (r : Fin A.base) : A.symbol r ≠ A.delta :=
  fun h ↦ A.delta_not_mem_payload (h ▸ A.symbol_mem_payload r)

/-- `A.symbol` is injective because `A.payload` is duplicate-free. -/
theorem symbol_injective (A : Alphabet) : Function.Injective A.symbol := by
  intro i j hij
  exact Fin.ext ((List.Nodup.getElem_inj_iff A.payload_nodup).mp hij)

/-- Look up the 0-based index $r \in \{0, \dots, |\mathcal{A}_-|-1\}$ of a character in
`A.payload`. -/
def indexOf? (A : Alphabet) (c : Char) : Option (Fin A.base) :=
  A.payload.finIdxOf? c

/-- Looking up `A.symbol r` recovers `some r`. -/
@[simp] theorem indexOf?_symbol (A : Alphabet) (r : Fin A.base) :
    A.indexOf? (A.symbol r) = some r := by
  rw [indexOf?, symbol, List.finIdxOf?_eq_some_iff]
  refine ⟨rfl, fun j hj ↦ ?_⟩
  intro heq
  have h := (List.Nodup.getElem_inj_iff A.payload_nodup).mp heq
  omega

/-- `A.indexOf? c = some r` holds if and only if `A.symbol r = c`. -/
theorem indexOf?_eq_some_iff {A : Alphabet} {c : Char} {r : Fin A.base} :
    A.indexOf? c = some r ↔ A.symbol r = c := by
  constructor
  · intro h
    rw [indexOf?, List.finIdxOf?_eq_some_iff] at h
    exact h.1
  · rintro rfl
    exact A.indexOf?_symbol r

/-- `A.indexOf? c = none` holds if and only if `c ∉ A.payload`. -/
theorem indexOf?_eq_none_iff {A : Alphabet} {c : Char} :
    A.indexOf? c = none ↔ c ∉ A.payload := by
  rw [indexOf?, List.finIdxOf?_eq_none_iff]

/-- Every character in `A.payload` has a unique index `r` with `A.symbol r = c`. -/
theorem exists_symbol_eq_of_mem_payload {A : Alphabet} {c : Char} (hc : c ∈ A.payload) :
    ∃ r : Fin A.base, A.symbol r = c := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  exact ⟨⟨i, hi⟩, rfl⟩

end Alphabet

/-- The default Innamark whitespace homoglyph alphabet (`main.tex:230, 408`):
* $\delta = \mathrm{U+0020}$ (Space),
* $\phi = \mathrm{U+2004}$ (Three-per-Em Space),
* $\mathcal{A}_- = [\mathrm{U+2008}, \mathrm{U+2009}, \mathrm{U+202F}, \mathrm{U+205F}]$
  (Punctuation Space, Thin Space, Narrow No-Break Space, Medium Mathematical Space). -/
@[expose] def innamarkAlphabet : Alphabet where
  delta := classicSpace
  phi := Char.ofNat 0x2004
  payload := [Char.ofNat 0x2008, Char.ofNat 0x2009, Char.ofNat 0x202F, Char.ofNat 0x205F]
  payload_nodup := by decide
  two_le_length := by decide
  phi_not_mem_payload := by decide
  delta_ne_phi := by decide
  delta_not_mem_payload := by decide

/-- The Innamark payload alphabet $\mathcal{A}_-$ has cardinality 4 (`main.tex:230, 386`). -/
theorem innamarkAlphabet_base : innamarkAlphabet.base = 4 := rfl

/-- The full Innamark alphabet $\mathcal{A}_+$ has cardinality 5 (`main.tex:230`). -/
theorem card_innamarkAlphabet_fullSet : innamarkAlphabet.fullSet.card = 5 := by
  rw [Alphabet.card_fullSet, innamarkAlphabet_base]

/-- The Innamark payload alphabet $\mathcal{A}_-$ has cardinality 4 (`main.tex:230`). -/
theorem card_innamarkAlphabet_payloadSet : innamarkAlphabet.payloadSet.card = 4 := by
  rw [Alphabet.card_payloadSet, innamarkAlphabet_base]

/-- $\mathcal{A}_+ \subset \mathcal{S}$ for the default Innamark alphabet (`main.tex:230`). -/
theorem innamarkAlphabet_fullSet_ssubset_unicodeSpaces :
    innamarkAlphabet.fullSet ⊂ unicodeSpaces := by
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro c hc
    rw [Alphabet.mem_fullSet] at hc
    rcases hc with rfl | hc
    · decide
    · simp only [innamarkAlphabet, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> decide
  · intro heq
    have hcard := congrArg Finset.card heq
    rw [card_innamarkAlphabet_fullSet, card_unicodeSpaces] at hcard
    omega

/-- The classical space $\delta = \mathrm{U+0020}$ requires 1 byte in UTF-8 (`main.tex:582`). -/
theorem utf8Size_classicSpace : classicSpace.utf8Size = 1 := by
  decide

/-- Every character in the Innamark homoglyph alphabet $\mathcal{A}_+$ requires 3 bytes in UTF-8
(since all five codepoints lie in `U+2004..U+205F`). -/
theorem utf8Size_of_mem_innamarkAlphabet_fullSet {c : Char}
    (hc : c ∈ innamarkAlphabet.fullSet) : c.utf8Size = 3 := by
  rw [Alphabet.mem_fullSet] at hc
  rcases hc with rfl | hc
  · decide
  · simp only [innamarkAlphabet, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> decide

/-- Every character with Unicode scalar value strictly below `0x2004` (in particular, every ASCII
character) lies outside `innamarkAlphabet.fullSet`. -/
theorem not_mem_innamarkAlphabet_fullSet_of_lt {c : Char} (hlt : c.toNat < 0x2004) :
    c ∉ innamarkAlphabet.fullSet := by
  intro hmem
  rw [Alphabet.mem_fullSet] at hmem
  rcases hmem with rfl | hpay
  · exact absurd hlt (by decide)
  · simp only [innamarkAlphabet, List.mem_cons, List.not_mem_nil, or_false] at hpay
    rcases hpay with rfl | rfl | rfl | rfl <;> exact absurd hlt (by decide)

/-! ### Equations (1) and (4): Step Size $d = \lceil \log_2 2^8 / \log_2 |\mathcal{A}_-| \rceil$ -/

/-- Exact real-logarithm formula for the number of alphabet symbols per byte from Algorithm 1
line 4, Equation (1), Equation (4), and Algorithm 2 line 18 (`main.tex:345, 388, 425, 456`):
$$d = \left\lceil \frac{\log_2 2^8}{\log_2 |\mathcal{A}_-|} \right\rceil.$$ -/
noncomputable def digitsPerByteReal (k : ℕ) : ℕ :=
  ⌈Real.logb 2 ((2 ^ 8 : ℕ) : ℝ) / Real.logb 2 (k : ℝ)⌉₊

/-- Computable natural-number step size `Nat.clog k (2 ^ 8)` equal to `digitsPerByteReal k` for
every alphabet size $k \ge 2$. -/
@[expose] def digitsPerByte (k : ℕ) : ℕ := Nat.clog k (2 ^ 8)

/-- For every alphabet size $k \ge 2$, the paper's real-logarithm formula (Equations (1) and (4))
equals `Nat.clog k (2 ^ 8)`. -/
theorem digitsPerByteReal_eq_digitsPerByte {k : ℕ} (hk : 2 ≤ k) :
    digitsPerByteReal k = digitsPerByte k := by
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos hk1
  have hlogb_k_pos : 0 < Real.logb 2 (k : ℝ) := by
    rw [Real.logb]
    exact div_pos hlogk_pos hlog2_pos
  have hratio : Real.logb 2 ((2 ^ 8 : ℕ) : ℝ) / Real.logb 2 (k : ℝ) =
      Real.log ((2 ^ 8 : ℕ) : ℝ) / Real.log (k : ℝ) := by
    simp only [Real.logb]
    field_simp [hlog2_pos.ne', hlogk_pos.ne']
  apply le_antisymm
  · rw [digitsPerByteReal, Nat.ceil_le, hratio, div_le_iff₀ hlogk_pos]
    have hpow : (2 ^ 8 : ℕ) ≤ k ^ digitsPerByte k := Nat.le_pow_clog (by omega) (2 ^ 8)
    have hpowR : ((2 ^ 8 : ℕ) : ℝ) ≤ (k : ℝ) ^ digitsPerByte k := by exact_mod_cast hpow
    calc
      Real.log ((2 ^ 8 : ℕ) : ℝ) ≤ Real.log ((k : ℝ) ^ digitsPerByte k) :=
        Real.log_le_log (by positivity) hpowR
      _ = (digitsPerByte k : ℝ) * Real.log (k : ℝ) := Real.log_pow (k : ℝ) (digitsPerByte k)
  · rw [digitsPerByte, Nat.clog_le_iff_le_pow (by omega)]
    have hceil : Real.log ((2 ^ 8 : ℕ) : ℝ) / Real.log (k : ℝ) ≤
        (digitsPerByteReal k : ℝ) := by
      rw [← hratio]
      exact Nat.le_ceil _
    rw [div_le_iff₀ hlogk_pos, ← Real.log_pow] at hceil
    have hleR : ((2 ^ 8 : ℕ) : ℝ) ≤ (k : ℝ) ^ digitsPerByteReal k :=
      (Real.log_le_log_iff (by positivity) (pow_pos hk0 _)).mp hceil
    exact_mod_cast hleR

/-- Equation (1) and Equation (4) (`main.tex:388, 425-427`): for $|\mathcal{A}_-| = 4$, each byte
is encoded by exactly $d = 4$ symbols. -/
theorem digitsPerByte_four : digitsPerByte 4 = 4 := by
  decide

/-- Real-logarithm form of Equation (1) (`main.tex:388`):
$\lceil \log_2 2^8 / \log_2 4 \rceil = 4$. -/
theorem digitsPerByteReal_four : digitsPerByteReal 4 = 4 := by
  rw [digitsPerByteReal_eq_digitsPerByte (by omega), digitsPerByte_four]

/-- Minimality characterization: `digitsPerByte k` is the least number of base-`k` digits that
can represent all 256 byte values. -/
theorem digitsPerByte_le_iff {k d : ℕ} (hk : 2 ≤ k) :
    digitsPerByte k ≤ d ↔ 2 ^ 8 ≤ k ^ d :=
  Nat.clog_le_iff_le_pow (by omega)

/-- For any alphabet size $k \ge 2$, `digitsPerByte k` is strictly positive. -/
theorem digitsPerByte_pos {k : ℕ} (hk : 2 ≤ k) : 0 < digitsPerByte k :=
  Nat.clog_pos (by omega) (by decide)

/-- Every byte $q \in \{0, \dots, 255\}$ lies strictly below $k^{\mathrm{digitsPerByte}\,k}$. -/
theorem lt_base_pow_digitsPerByte {k : ℕ} (hk : 2 ≤ k) (q : Byte) :
    q.val < k ^ digitsPerByte k :=
  Nat.lt_of_lt_of_le q.isLt (Nat.le_pow_clog (by omega) (2 ^ 8))

/-- Uniqueness of base 4: among all alphabet sizes $k \ge 2$, the step size $d$ equals the
alphabet size $k$ if and only if $k = 4$. This explains why the literal radix $d^y$ written in
Algorithm 2 line 22 (`main.tex:460`) coincides with $|\mathcal{A}_-|^y$ if and only if
$|\mathcal{A}_-| = 4$. -/
theorem digitsPerByte_eq_self_iff {k : ℕ} (hk : 2 ≤ k) :
    digitsPerByte k = k ↔ k = 4 := by
  constructor
  · intro heq
    by_cases h5 : 5 ≤ k
    · have hle4 : digitsPerByte k ≤ 4 := by
        rw [digitsPerByte_le_iff hk]
        have hpow : 5 ^ 4 ≤ k ^ 4 := Nat.pow_le_pow_left h5 4
        omega
      omega
    · interval_cases k
      · exfalso; revert heq; decide
      · exfalso; revert heq; decide
      · rfl
  · rintro rfl
    exact digitsPerByte_four

/-! ### Algorithm 1 (lines 4–12) & Algorithm 2 (lines 17–24): Byte Encoding and Decoding -/

/-- The inner `for i ← 1 to d` modulo-division loop of Algorithm 1 (`main.tex:347-351`), emitting
`n` base-`A.base` symbols least-significant digit first. -/
def encodeByteLoop (A : Alphabet) : ℕ → ℕ → List Char
  | 0, _ => []
  | n + 1, q =>
    A.symbol ⟨q % A.base, Nat.mod_lt q A.base_pos⟩ :: encodeByteLoop A n (q / A.base)

/-- Length of `encodeByteLoop A n q` is always `n`. -/
@[simp] theorem length_encodeByteLoop (A : Alphabet) (n q : ℕ) :
    (encodeByteLoop A n q).length = n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => simp [encodeByteLoop, ih]

/-- Every character emitted by `encodeByteLoop` belongs to `A.payload`. -/
theorem mem_payload_of_mem_encodeByteLoop {A : Alphabet} {n q : ℕ} {c : Char}
    (hc : c ∈ encodeByteLoop A n q) : c ∈ A.payload := by
  induction n generalizing q with
  | zero => cases hc
  | succ n ih =>
    simp only [encodeByteLoop, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact A.symbol_mem_payload _
    · exact ih hc

/-- Auxiliary digit-extraction loop corresponding to `encodeByteLoop`. -/
private def natDigitsFixed (b : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, q => (q % b) :: natDigitsFixed b n (q / b)

private theorem length_natDigitsFixed (b n q : ℕ) : (natDigitsFixed b n q).length = n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => simp [natDigitsFixed, ih]

private theorem lt_of_mem_natDigitsFixed {b : ℕ} (hb : 0 < b) {n q x : ℕ}
    (hx : x ∈ natDigitsFixed b n q) : x < b := by
  induction n generalizing q with
  | zero => cases hx
  | succ n ih =>
    simp only [natDigitsFixed, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.mod_lt q hb
    · exact ih hx

private theorem ofDigits_natDigitsFixed {b : ℕ} (hb : 0 < b) (n q : ℕ) (hq : q < b ^ n) :
    Nat.ofDigits b (natDigitsFixed b n q) = q := by
  induction n generalizing q with
  | zero =>
    have hq0 : q = 0 := by simpa using hq
    subst hq0
    simp [natDigitsFixed]
  | succ n ih =>
    have hdiv : q / b < b ^ n := by
      rw [Nat.div_lt_iff_lt_mul hb]
      simpa [Nat.pow_succ] using hq
    rw [natDigitsFixed, Nat.ofDigits_cons, ih (q / b) hdiv, Nat.mod_add_div]

private theorem natDigitsFixed_eq_digitsAppend {b : ℕ} (hb : 1 < b) (n q : ℕ) (hq : q < b ^ n) :
    natDigitsFixed b n q = Nat.digitsAppend b n q := by
  have h1 := (Nat.setInvOn_digitsAppend_ofDigits hb n).1
    ⟨length_natDigitsFixed b n q, fun _ hx ↦ lt_of_mem_natDigitsFixed (by omega) hx⟩
  rw [ofDigits_natDigitsFixed (by omega) n q hq] at h1
  exact h1.symm

private theorem map_indexOf?_encodeByteLoop (A : Alphabet) (n q : ℕ) :
    (encodeByteLoop A n q).map (fun c ↦ (A.indexOf? c).map Fin.val) =
      (natDigitsFixed A.base n q).map some := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    simp [encodeByteLoop, natDigitsFixed, ih]

/-- Encode a single byte $q \in \{0, \dots, 255\}$ into
$d = \mathrm{digitsPerByte}\,|\mathcal{A}_-|$ whitespace characters from $\mathcal{A}_-$
(Algorithm 1, lines 6–11, `main.tex:346-352`). -/
def encodeByte (A : Alphabet) (q : Byte) : List Char :=
  encodeByteLoop A (digitsPerByte A.base) q.val

/-- Encode a byte sequence $SM_{bytes}$ into its hidden whitespace sequence $SM_H$
(Algorithm 1, lines 5–12, `main.tex:346-352`). -/
def encodeBytes (A : Alphabet) (bs : List Byte) : List Char :=
  bs.flatMap (encodeByte A)

/-- Each encoded byte has length `digitsPerByte A.base`. -/
@[simp] theorem length_encodeByte (A : Alphabet) (q : Byte) :
    (encodeByte A q).length = digitsPerByte A.base :=
  length_encodeByteLoop A (digitsPerByte A.base) q.val

/-- Encoding a list of bytes multiplies its length by `digitsPerByte A.base`. -/
@[simp] theorem length_encodeBytes (A : Alphabet) (bs : List Byte) :
    (encodeBytes A bs).length = digitsPerByte A.base * bs.length := by
  induction bs with
  | nil => simp [encodeBytes]
  | cons q rest ih =>
    simp only [encodeBytes, List.flatMap_cons, List.length_append, length_encodeByte,
      List.length_cons]
    change digitsPerByte A.base + (encodeBytes A rest).length =
      digitsPerByte A.base * (rest.length + 1)
    rw [ih]
    ring

/-- Every symbol in `encodeByte A q` lies in `A.payload`. -/
theorem mem_payload_of_mem_encodeByte {A : Alphabet} {q : Byte} {c : Char}
    (hc : c ∈ encodeByte A q) : c ∈ A.payload :=
  mem_payload_of_mem_encodeByteLoop hc

/-- Every symbol in `encodeBytes A bs` lies in `A.payload`. -/
theorem mem_payload_of_mem_encodeBytes {A : Alphabet} {bs : List Byte} {c : Char}
    (hc : c ∈ encodeBytes A bs) : c ∈ A.payload := by
  rw [encodeBytes, List.mem_flatMap] at hc
  obtain ⟨q, _, hq⟩ := hc
  exact mem_payload_of_mem_encodeByte hq

/-- `encodeBytes A bs` is empty if and only if `bs` is empty. -/
@[simp] theorem encodeBytes_eq_nil_iff {A : Alphabet} {bs : List Byte} :
    encodeBytes A bs = [] ↔ bs = [] := by
  constructor
  · intro h
    have hlen := congrArg List.length h
    rw [length_encodeBytes, List.length_nil] at hlen
    have hpos : 0 < digitsPerByte A.base := digitsPerByte_pos A.two_le_base
    have hbs : bs.length = 0 := by
      rcases Nat.mul_eq_zero.mp hlen with h0 | h0
      · omega
      · exact h0
    exact List.eq_nil_of_length_eq_zero hbs
  · rintro rfl
    rfl

/-- Connection to Mathlib's `Nat.digitsAppend`: the digit indices of `encodeByte A q` coincide
identically with `Nat.digitsAppend A.base (digitsPerByte A.base) q.val`. -/
theorem encodeByte_digits_eq_digitsAppend (A : Alphabet) (q : Byte) :
    (encodeByte A q).map (fun c ↦ (A.indexOf? c).map Fin.val) =
      (Nat.digitsAppend A.base (digitsPerByte A.base) q.val).map some := by
  rw [encodeByte, map_indexOf?_encodeByteLoop,
    natDigitsFixed_eq_digitsAppend A.one_lt_base _ _ (lt_base_pow_digitsPerByte A.two_le_base q)]

/-- Decode a chunk of `digitsPerByte A.base` whitespace characters in base `A.base` (repaired
Algorithm 2 lines 19–23, using radix $|\mathcal{A}_-|^y$). Returns `none` if the chunk has the
wrong length, contains a character outside `A.payload`, or evaluates to $\ge 256$. -/
def decodeChunk (A : Alphabet) (chunk : List Char) : Option Byte :=
  if chunk.length = digitsPerByte A.base then
    match chunk.mapM (fun c ↦ (A.indexOf? c).map Fin.val) with
    | none => none
    | some rs =>
      let b := Nat.ofDigits A.base rs
      if h : b < 2 ^ 8 then some ⟨b, h⟩ else none
  else none

/-- Literal Algorithm 2 line 22 chunk decoder (`main.tex:460`), computing
$\sum_{y=0}^{d-1} r_y \cdot d^y$ with $d = \mathrm{digitsPerByte}\,|\mathcal{A}_-|$ instead of
$|\mathcal{A}_-|^y$. -/
def decodeChunkLiteral (A : Alphabet) (chunk : List Char) : Option Byte :=
  let d := digitsPerByte A.base
  if chunk.length = d then
    match chunk.mapM (fun c ↦ (A.indexOf? c).map Fin.val) with
    | none => none
    | some rs =>
      let b := Nat.ofDigits d rs
      if h : b < 2 ^ 8 then some ⟨b, h⟩ else none
  else none

private theorem mapM_some_eq {α : Type*} (l : List α) :
    l.mapM (some : α → Option α) = some l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.mapM_cons, ih]

private theorem mapM_eq_some_of_map_eq {α β : Type*} (f : α → Option β) (l : List α)
    (rs : List β) (h : l.map f = rs.map some) : l.mapM f = some rs := by
  induction l generalizing rs with
  | nil =>
    cases rs with
    | nil => rfl
    | cons _ _ => simp at h
  | cons a t ih =>
    cases rs with
    | nil => simp at h
    | cons r rest =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp [List.mapM_cons, h.1, ih rest h.2]

/-- Single-byte round-trip: `decodeChunk A (encodeByte A q) = some q` for every alphabet `A` and
every byte `q`. -/
@[simp] theorem decodeChunk_encodeByte (A : Alphabet) (q : Byte) :
    decodeChunk A (encodeByte A q) = some q := by
  have hmap : (encodeByte A q).mapM (fun c ↦ (A.indexOf? c).map Fin.val) =
      some (natDigitsFixed A.base (digitsPerByte A.base) q.val) :=
    mapM_eq_some_of_map_eq _ _ _ (map_indexOf?_encodeByteLoop A (digitsPerByte A.base) q.val)
  have hval : Nat.ofDigits A.base (natDigitsFixed A.base (digitsPerByte A.base) q.val) = q.val :=
    ofDigits_natDigitsFixed A.base_pos _ _ (lt_base_pow_digitsPerByte A.two_le_base q)
  simp only [decodeChunk, length_encodeByte, ↓reduceIte, hmap, hval, q.isLt, ↓reduceDIte, Fin.eta]

/-- Helper splitting a list into consecutive fixed-size chunks of positive length `d`. -/
private def decodeBytesAux (A : Alphabet) (d : ℕ) (hd : 0 < d) : List Char → Option (List Byte)
  | [] => some []
  | c :: cs =>
    let ws := c :: cs
    if d ≤ ws.length then
      match decodeChunk A (ws.take d) with
      | none => none
      | some b =>
        match decodeBytesAux A d hd (ws.drop d) with
        | none => none
        | some rest => some (b :: rest)
    else none
termination_by ws => ws.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

/-- Decode a whitespace sequence $SM_H$ into bytes by slicing it into blocks of length
$d = \mathrm{digitsPerByte}\,|\mathcal{A}_-|$ and applying `decodeChunk`
(Algorithm 2, lines 17–24, `main.tex:455-464`). -/
def decodeBytes (A : Alphabet) (ws : List Char) : Option (List Byte) :=
  decodeBytesAux A (digitsPerByte A.base) (digitsPerByte_pos A.two_le_base) ws

/-- Decoding the empty whitespace sequence yields `some []`. -/
@[simp] theorem decodeBytes_nil (A : Alphabet) : decodeBytes A [] = some [] := by
  simp [decodeBytes, decodeBytesAux]

/-- Prepending a chunk of length `digitsPerByte A.base` to a whitespace sequence decodes the chunk
and recurses on the tail. -/
theorem decodeBytes_append_chunk (A : Alphabet) (chunk rest : List Char)
    (hchunk : chunk.length = digitsPerByte A.base) :
    decodeBytes A (chunk ++ rest) =
      match decodeChunk A chunk, decodeBytes A rest with
      | some b, some bs => some (b :: bs)
      | _, _ => none := by
  have hd : 0 < digitsPerByte A.base := digitsPerByte_pos A.two_le_base
  cases hch : chunk with
  | nil =>
    rw [hch, List.length_nil] at hchunk
    omega
  | cons c cs =>
    have hlen : digitsPerByte A.base ≤ (c :: (cs ++ rest)).length := by
      have : (c :: cs).length = digitsPerByte A.base := hch ▸ hchunk
      simp only [List.length_cons, List.length_append] at this ⊢
      omega
    have htake : (c :: (cs ++ rest)).take (digitsPerByte A.base) = c :: cs := by
      have h1 : (c :: cs).length = digitsPerByte A.base := hch ▸ hchunk
      simpa [List.cons_append, h1] using List.take_left (l₁ := c :: cs) (l₂ := rest)
    have hdrop : (c :: (cs ++ rest)).drop (digitsPerByte A.base) = rest := by
      have h1 : (c :: cs).length = digitsPerByte A.base := hch ▸ hchunk
      simpa [List.cons_append, h1] using List.drop_left (l₁ := c :: cs) (l₂ := rest)
    rw [decodeBytes, List.cons_append, decodeBytesAux]
    simp only [hlen, ↓reduceIte, htake, hdrop]
    change (match decodeChunk A (c :: cs) with
      | none => none
      | some b =>
        match decodeBytes A rest with
        | none => none
        | some bs => some (b :: bs)) = _
    cases decodeChunk A (c :: cs) <;> cases decodeBytes A rest <;> rfl

/-- Multi-byte round-trip: `decodeBytes A (encodeBytes A bs) = some bs` for every alphabet `A`
and every byte sequence `bs`. -/
@[simp] theorem decodeBytes_encodeBytes (A : Alphabet) (bs : List Byte) :
    decodeBytes A (encodeBytes A bs) = some bs := by
  induction bs with
  | nil => simp [encodeBytes]
  | cons q rest ih =>
    rw [encodeBytes, List.flatMap_cons]
    change decodeBytes A (encodeByte A q ++ encodeBytes A rest) = some (q :: rest)
    rw [decodeBytes_append_chunk A (encodeByte A q) (encodeBytes A rest) (length_encodeByte A q),
      decodeChunk_encodeByte, ih]

/-- Byte-to-whitespace encoding is injective for every alphabet `A`. -/
theorem encodeBytes_injective (A : Alphabet) : Function.Injective (encodeBytes A) := by
  intro bs₁ bs₂ h
  have hdec := congrArg (decodeBytes A) h
  rw [decodeBytes_encodeBytes, decodeBytes_encodeBytes] at hdec
  exact Option.some.inj hdec

private theorem length_eq_of_decodeBytesAux_eq_some {A : Alphabet} {d : ℕ} (hd : 0 < d) :
    ∀ n {ws : List Char} {bs : List Byte},
      ws.length = n → decodeBytesAux A d hd ws = some bs → ws.length = d * bs.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ws bs hn h
    cases ws with
    | nil =>
      simp only [decodeBytesAux, Option.some.injEq] at h
      subst h
      simp
    | cons c cs =>
      rw [decodeBytesAux] at h
      split_ifs at h with hlen
      cases hch : decodeChunk A ((c :: cs).take d) with
      | none => simp [hch] at h
      | some b =>
        simp only [hch] at h
        cases hrest : decodeBytesAux A d hd ((c :: cs).drop d) with
        | none => simp [hrest] at h
        | some rest =>
          simp only [hrest, Option.some.injEq] at h
          subst h
          have hdrop_lt : ((c :: cs).drop d).length < n := by
            rw [← hn, List.length_drop, List.length_cons]
            omega
          have hrec := ih _ hdrop_lt rfl hrest
          rw [List.length_drop] at hrec
          simp only [List.length_cons, Nat.mul_add, Nat.mul_one] at hlen hrec ⊢
          omega

/-- If `decodeBytes A ws = some bs`, then `ws.length = digitsPerByte A.base * bs.length`. -/
theorem length_eq_of_decodeBytes_eq_some {A : Alphabet} {ws : List Char} {bs : List Byte}
    (h : decodeBytes A ws = some bs) :
    ws.length = digitsPerByte A.base * bs.length :=
  length_eq_of_decodeBytesAux_eq_some (digitsPerByte_pos A.two_le_base) ws.length rfl h

/-- When `A.base = 4` (including the default Innamark alphabet), `4 ^ 4 = 256`, so EVERY
4-character sequence from `A.payload` decodes to a valid byte and round-trips back to itself
under `encodeByte A`. -/
theorem encodeByte_decodeChunk_of_base_four {A : Alphabet} (h4 : A.base = 4) {chunk : List Char}
    (hlen : chunk.length = 4) (hmem : ∀ c ∈ chunk, c ∈ A.payload) :
    ∃ q : Byte, decodeChunk A chunk = some q ∧ encodeByte A q = chunk := by
  have hd : digitsPerByte A.base = 4 := by rw [h4, digitsPerByte_four]
  have hmap : ∃ rs : List ℕ, chunk.map (fun c ↦ (A.indexOf? c).map Fin.val) = rs.map some ∧
      ∀ r ∈ rs, r < A.base := by
    clear hlen
    induction chunk with
    | nil => exact ⟨[], rfl, fun _ hr ↦ by cases hr⟩
    | cons c cs ih =>
      obtain ⟨r, hr⟩ := A.exists_symbol_eq_of_mem_payload (hmem c (by simp))
      have hidx : A.indexOf? c = some r := A.indexOf?_eq_some_iff.mpr hr
      obtain ⟨rs, hmap, hlt⟩ := ih (fun x hx ↦ hmem x (by simp [hx]))
      refine ⟨r.val :: rs, by simp [hidx, hmap], ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact r.isLt
      · exact hlt x hx
  obtain ⟨rs, hmap, hlt⟩ := hmap
  have hrs_len : rs.length = 4 := by
    have h1 := congrArg List.length hmap
    simp only [List.length_map] at h1
    omega
  have hmapM : chunk.mapM (fun c ↦ (A.indexOf? c).map Fin.val) = some rs :=
    mapM_eq_some_of_map_eq _ _ _ hmap
  have hlt256 : Nat.ofDigits A.base rs < 2 ^ 8 := by
    have hlt_pow := Nat.ofDigits_lt_base_pow_length A.one_lt_base hlt
    rw [h4, hrs_len] at hlt_pow
    simpa [h4] using hlt_pow
  let q : Byte := ⟨Nat.ofDigits A.base rs, hlt256⟩
  refine ⟨q, ?_, ?_⟩
  · simp only [decodeChunk, hd, hlen, ↓reduceIte, hmapM, q, hlt256, ↓reduceDIte]
  · have hdig_enc : (encodeByte A q).map (fun c ↦ (A.indexOf? c).map Fin.val) =
        (Nat.digitsAppend A.base 4 q.val).map some := by
      rw [← hd]
      exact encodeByte_digits_eq_digitsAppend A q
    have hdig_rs : Nat.digitsAppend A.base 4 q.val = rs :=
      (Nat.setInvOn_digitsAppend_ofDigits A.one_lt_base 4).1 ⟨hrs_len, hlt⟩
    rw [hdig_rs, ← hmap] at hdig_enc
    have hlen_enc : (encodeByte A q).length = chunk.length := by
      rw [length_encodeByte, hd, hlen]
    apply List.ext_getElem hlen_enc
    intro i hi₁ hi₂
    have hget := congrArg (fun l ↦ l[i]?) hdig_enc
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂,
      Option.map_some, Option.some.injEq] at hget
    obtain ⟨r₁, hr₁⟩ := A.exists_symbol_eq_of_mem_payload
      (mem_payload_of_mem_encodeByte (List.getElem_mem hi₁))
    obtain ⟨r₂, hr₂⟩ := A.exists_symbol_eq_of_mem_payload (hmem chunk[i] (List.getElem_mem hi₂))
    have hi1 : A.indexOf? (encodeByte A q)[i] = some r₁ := A.indexOf?_eq_some_iff.mpr hr₁
    have hi2 : A.indexOf? chunk[i] = some r₂ := A.indexOf?_eq_some_iff.mpr hr₂
    rw [hi1, hi2] at hget
    simp only [Option.map_some, Option.some.injEq] at hget
    have hr_eq : r₁ = r₂ := Fin.ext hget
    rw [← hr₁, ← hr₂, hr_eq]

/-! ### Formalization Note: Algorithm 2 Line 22 Radix Discrepancy ($d^y$ vs $|\mathcal{A}_-|^y$) -/

/-- For any alphabet with $|\mathcal{A}_-| = 4$ (including the default `innamarkAlphabet`), the
literal Algorithm 2 line 22 formula `decodeChunkLiteral` coincides with `decodeChunk` because
$d = |\mathcal{A}_-| = 4$. -/
theorem decodeChunkLiteral_eq_decodeChunk_of_base_four {A : Alphabet} (h4 : A.base = 4)
    (chunk : List Char) : decodeChunkLiteral A chunk = decodeChunk A chunk := by
  have hd : digitsPerByte A.base = A.base := by rw [h4, digitsPerByte_four]
  simp only [decodeChunkLiteral, decodeChunk, hd]

/-- A concrete two-symbol whitespace alphabet ($|\mathcal{A}_-| = 2$, $d = 8$) built from
$\mathcal{S}$, illustrating the modular alphabet flexibility stated in `main.tex:230`. -/
def binaryWhitespaceAlphabet : Alphabet where
  delta := classicSpace
  phi := Char.ofNat 0x2004
  payload := [Char.ofNat 0x2008, Char.ofNat 0x2009]
  payload_nodup := by decide
  two_le_length := by decide
  phi_not_mem_payload := by decide
  delta_ne_phi := by decide
  delta_not_mem_payload := by decide

/-- A concrete five-symbol whitespace alphabet ($|\mathcal{A}_-| = 5$, $d = 4$) built from
$\mathcal{S}$. -/
def quinaryWhitespaceAlphabet : Alphabet where
  delta := classicSpace
  phi := Char.ofNat 0x2004
  payload :=
    [Char.ofNat 0x2008, Char.ofNat 0x2009, Char.ofNat 0x202F, Char.ofNat 0x205F, Char.ofNat 0x2006]
  payload_nodup := by decide
  two_le_length := by decide
  phi_not_mem_payload := by decide
  delta_ne_phi := by decide
  delta_not_mem_payload := by decide

/-- Counterexample to literal Algorithm 2 line 22 (`main.tex:460`) for $|\mathcal{A}_-| = 2$:
encoding byte `2` produces base-2 digits `[0, 1, 0, 0, 0, 0, 0, 0]`, which `decodeChunkLiteral`
evaluates with radix $d = 8$ as $1 \cdot 8^1 = 8 \ne 2$, whereas `decodeChunk` recovers `2`. -/
theorem decodeChunkLiteral_counterexample_base_two :
    decodeChunkLiteral binaryWhitespaceAlphabet
      (encodeByte binaryWhitespaceAlphabet ⟨2, by decide⟩) = some ⟨8, by decide⟩ ∧
    decodeChunk binaryWhitespaceAlphabet
      (encodeByte binaryWhitespaceAlphabet ⟨2, by decide⟩) = some ⟨2, by decide⟩ := by
  decide

/-- Counterexample to literal Algorithm 2 line 22 (`main.tex:460`) for $|\mathcal{A}_-| = 5$:
encoding byte `5` produces base-5 digits `[0, 1, 0, 0]`, which `decodeChunkLiteral` evaluates
with radix $d = 4$ as $1 \cdot 4^1 = 4 \ne 5$, whereas `decodeChunk` recovers `5`. -/
theorem decodeChunkLiteral_counterexample_base_five :
    decodeChunkLiteral quinaryWhitespaceAlphabet
      (encodeByte quinaryWhitespaceAlphabet ⟨5, by decide⟩) = some ⟨4, by decide⟩ ∧
    decodeChunk quinaryWhitespaceAlphabet
      (encodeByte quinaryWhitespaceAlphabet ⟨5, by decide⟩) = some ⟨5, by decide⟩ := by
  decide

/-! ### Concrete Paper Example: Encoding `'J'` (`0x4A = 74`, `main.tex:408`) -/

/-- The UTF-8 byte `0x4A = 74` for `'J'` in the paper's `"John"` example (`main.tex:408`) encodes
under `innamarkAlphabet` into the four base-4 whitespace digits `[2, 2, 0, 1]`
($2 \cdot 4^0 + 2 \cdot 4^1 + 0 \cdot 4^2 + 1 \cdot 4^3 = 74$) and decodes back to `74`. -/
theorem encodeByte_example_J :
    encodeByte innamarkAlphabet ⟨74, by decide⟩ =
      [Char.ofNat 0x202F, Char.ofNat 0x202F, Char.ofNat 0x2008, Char.ofNat 0x2009] ∧
    decodeChunk innamarkAlphabet
      (encodeByte innamarkAlphabet ⟨74, by decide⟩) = some ⟨74, by decide⟩ := by
  decide

end Papers.arxiv_2502_12710
