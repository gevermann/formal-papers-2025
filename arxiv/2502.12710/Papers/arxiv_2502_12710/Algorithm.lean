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
public import Papers.arxiv_2502_12710.Alphabet
import Mathlib.Data.List.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Innamark Embedding, Extraction, and Tag Structure

This module formalizes Algorithm 1 (`alg:emb`, `main.tex:330-374`), Algorithm 2 (`alg:ext`,
`main.tex:429-466`), Equations (2) and (3) (`main.tex:390-398`), the 1-byte `InnamarkTag` header
structure (`main.tex:376-384`), blindness (`main.tex:186, 189`), and three formalization-note
counterexamples with their sharp repairs under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2502_12710.InnamarkTagFlags`: 1-byte (8-bit) option bitfield for the
  `InnamarkTag` header (`main.tex:376-384`), with bijection to `Cslib.Crypto.Byte`.
* `Papers.arxiv_2502_12710.TagCodec`: modular `applyTag` / `analyzeTag` interface with concrete
  instances `rawTagCodec` (Section 4.1 benchmark mode), `defaultTagCodec` (Section 3.1 default
  1-byte `0x00` tag), and `checksumTagCodec` (1-byte tag + 1-byte checksum prefix).
* `Papers.arxiv_2502_12710.insertCyclic` and `insertLiteral`: repaired 1-to-1 cyclic embedding
  and literal Algorithm 1 lines 14–31 embedding (`main.tex:354-371`).
* `Papers.arxiv_2502_12710.extractRawAligned` and `extractRawLiteral`: prose-aligned
  (`main.tex:419`) and literal Algorithm 2 lines 2–10 (`main.tex:439-447`) homoglyph extraction.
* `Papers.arxiv_2502_12710.embedRaw`, `extractBytesAligned`, `extractBytesLiteral`,
  `embedWithTag`, `extractWithTag`, `embedDefault`, `extractDefault`: end-to-end byte pipelines.

## Main results

* `delta_not_mem_insertCyclic`, `delta_not_mem_insertLiteral`: Equation (3) (`main.tex:397`).
* `insertCyclic_insertCyclic`, `insertLiteral_insertLiteral`: re-embedding idempotence
  (`main.tex:395`).
* `length_insertCyclic`, `getElem_insertCyclic_of_ne_delta`: exact character-count and non-space
  character preservation (`main.tex:120, 571, 611`).
* `filter_fullSet_insertCyclic`: homoglyph projection equals the periodic repetition of
  `A.phi :: smH`.
* `extractRawAligned_insertCyclic_eq_iff`, `extractBytesAligned_embedRaw`,
  `extractBytesLiteral_embedRaw`, `extractWithTag_embedWithTag`, `extractBytesAligned_blind`:
  sharp capacity characterization, exact round-trip correctness, and blindness.
* `length_insertLiteral`, `insertLiteral_length_lt_counterexample`,
  `eq2_insufficient_counterexample`, `extractRawLiteral_prefix_crop_counterexample`: verified
  counterexamples for the three compiled-source discrepancies.
-/

public section

namespace Papers.arxiv_2502_12710

open Cslib.Crypto

/-! ### Section 3.1: One-Byte `InnamarkTag` Bitfield and Modular `TagCodec` -/

/-- The 1-byte (8-bit) option bitfield of an `InnamarkTag` header (`main.tex:376-384`), where
each bit indicates whether an optional feature (such as compression, hashing, encryption, or
CRC32 error checking) is enabled (`true`) or disabled (`false`). Following `main.tex:376`, bit 1
(second bit) encodes compression and bit 3 (fourth bit) encodes CRC32. -/
@[ext] structure InnamarkTagFlags where
  /-- Bit 0 (1st bit): encryption option flag. -/
  encryption : Bool := false
  /-- Bit 1 (2nd bit): compression option flag (`main.tex:376`). -/
  compression : Bool := false
  /-- Bit 2 (3rd bit): hashing option flag. -/
  hashing : Bool := false
  /-- Bit 3 (4th bit): CRC32 error-check option flag (`main.tex:376`). -/
  crc32 : Bool := false
  /-- Bit 4 (5th bit): reserved extension flag. -/
  ext4 : Bool := false
  /-- Bit 5 (6th bit): reserved extension flag. -/
  ext5 : Bool := false
  /-- Bit 6 (7th bit): reserved extension flag. -/
  ext6 : Bool := false
  /-- Bit 7 (8th bit): reserved extension flag. -/
  ext7 : Bool := false
  deriving DecidableEq

namespace InnamarkTagFlags

/-- The default `InnamarkTag` configuration with all optional features disabled
(`main.tex:408`). -/
@[expose] def default : InnamarkTagFlags := {}

/-- The example `InnamarkTag` from `main.tex:376` with the second bit (compression) and fourth
bit (CRC32) enabled. -/
@[expose] def exampleCompressionCrc32 : InnamarkTagFlags :=
  { compression := true, crc32 := true }

/-- Serialize the 8 tag flags to a big-endian 8-bit list (bit 0 = first/most-significant bit,
matching `main.tex:376` "second compression bit ... fourth CRC32 bit"). -/
@[expose] def toBits (t : InnamarkTagFlags) : List Bool :=
  [t.encryption, t.compression, t.hashing, t.crc32, t.ext4, t.ext5, t.ext6, t.ext7]

/-- Encode an `InnamarkTagFlags` structure into its 1-byte `Cslib.Crypto.Byte` representation
using `Cslib.Crypto.byteOfBitsBE`. -/
def toByte (t : InnamarkTagFlags) : Byte :=
  byteOfBitsBE t.toBits

/-- Decode a 1-byte `Cslib.Crypto.Byte` into an `InnamarkTagFlags` structure via
`Cslib.Crypto.byteBitsBE`. -/
def ofByte (b : Byte) : InnamarkTagFlags :=
  match byteBitsBE b with
  | [b0, b1, b2, b3, b4, b5, b6, b7] =>
    { encryption := b0, compression := b1, hashing := b2, crc32 := b3,
      ext4 := b4, ext5 := b5, ext6 := b6, ext7 := b7 }
  | _ => default

/-- Every `InnamarkTagFlags` has exactly 8 bits. -/
@[simp] theorem length_toBits (t : InnamarkTagFlags) : t.toBits.length = 8 := rfl

/-- Converting `InnamarkTagFlags` to a byte and back recovers the flags identically. -/
@[simp] theorem ofByte_toByte (t : InnamarkTagFlags) : ofByte (toByte t) = t := by
  rw [ofByte, toByte, byteBitsBE_byteOfBitsBE _ (length_toBits t)]
  rfl

/-- Converting any byte to `InnamarkTagFlags` and back recovers the byte identically. -/
@[simp] theorem toByte_ofByte (b : Byte) : toByte (ofByte b) = b := by
  have hlen : (byteBitsBE b).length = 8 := by
    simpa [byteBitsBE] using Cslib.BitString.length_binaryWord b.isLt
  rcases hbits : byteBitsBE b with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5,
      _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
  · simp [hbits] at hlen
  · simp [hbits] at hlen
  · simp [hbits] at hlen
  · simp [hbits] at hlen
  · simp [hbits] at hlen
  · simp [hbits] at hlen
  · simp [hbits] at hlen
  · simp [hbits] at hlen
  · simp only [ofByte, hbits, toByte, toBits]
    simpa [hbits] using byteOfBitsBE_byteBitsBE b
  · simp [hbits] at hlen

/-- The default `InnamarkTag` encodes to byte `0x00` (`main.tex:408`). -/
theorem toByte_default : default.toByte = ⟨0, by decide⟩ := by
  apply Function.LeftInverse.injective byteOfBitsBE_byteBitsBE
  rw [toByte, byteBitsBE_byteOfBitsBE _ (length_toBits default)]
  decide

/-- The example tag with compression (2nd bit) and CRC32 (4th bit) set encodes to `0x50 = 80`
(binary `01010000`, `main.tex:376`). -/
theorem toByte_exampleCompressionCrc32 :
    exampleCompressionCrc32.toByte = ⟨0x50, by decide⟩ := by
  apply Function.LeftInverse.injective byteOfBitsBE_byteBitsBE
  rw [toByte, byteBitsBE_byteOfBitsBE _ (length_toBits exampleCompressionCrc32)]
  decide

end InnamarkTagFlags

/-- A modular tag transformation pair `(applyTag, analyzeTag)` modeling the upstream tag/prefix
layer of Algorithm 1 line 2 and Algorithm 2 line 14 (`main.tex:342, 421, 450`). -/
structure TagCodec (Θ : Type*) where
  /-- Prepend tag/prefix and apply configured byte-level transformations. -/
  applyTag : Θ → List Byte → List Byte
  /-- Verify tag/prefix and invert byte-level transformations, returning `none` on error. -/
  analyzeTag : List Byte → Option (List Byte)
  /-- Valid tagged byte sequences round-trip without error. -/
  analyze_apply : ∀ θ bs, analyzeTag (applyTag θ bs) = some bs

/-- Raw untagged mode (`applyTag = id`, `analyzeTag = some`), matching the uniform benchmark
evaluation in Section 4.1 (`main.tex:490`) where optional tag functionalities are excluded. -/
def rawTagCodec : TagCodec Unit where
  applyTag _ bs := bs
  analyzeTag bs := some bs
  analyze_apply _ _ := rfl

/-- Default `InnamarkTag` codec (`main.tex:384, 408`): prepends the 1-byte default tag `0x00`
with empty prefix, and verifies and strips that tag on extraction. -/
def defaultTagCodec : TagCodec Unit where
  applyTag _ bs := InnamarkTagFlags.default.toByte :: bs
  analyzeTag
    | [] => none
    | tag :: rest => if tag = InnamarkTagFlags.default.toByte then some rest else none
  analyze_apply _ _ := by simp

/-- Applying `defaultTagCodec` prepends the 1-byte default tag `0x00`. -/
theorem defaultTagCodec_apply (bs : List Byte) :
    defaultTagCodec.applyTag () bs = InnamarkTagFlags.default.toByte :: bs := by rfl

/-- Analyzing `[]` with `defaultTagCodec` returns `none`. -/
@[simp] theorem defaultTagCodec_analyze_nil : defaultTagCodec.analyzeTag [] = none := by rfl

/-- Analyzing `tag :: rest` with `defaultTagCodec` succeeds iff `tag = 0x00`. -/
theorem defaultTagCodec_analyze_cons (tag : Byte) (rest : List Byte) :
    defaultTagCodec.analyzeTag (tag :: rest) =
      if tag = InnamarkTagFlags.default.toByte then some rest else none := by rfl

/-- Applying `defaultTagCodec` always produces a nonempty byte list of length `bs.length + 1`. -/
@[simp] theorem length_defaultTagCodec_apply (bs : List Byte) :
    (defaultTagCodec.applyTag () bs).length = bs.length + 1 := by
  simp [defaultTagCodec]

/-- Additive mod-256 byte checksum used in `checksumTagCodec`. -/
def byteChecksum (bs : List Byte) : Byte :=
  ⟨(bs.map Fin.val).sum % 256, Nat.mod_lt _ (by decide)⟩

/-- Concrete checksum-verifying `InnamarkTag` codec (tag byte `0x20` = hashing bit set, followed
by a 1-byte checksum prefix, then the payload), demonstrating error detection in `analyzeTag`
(`main.tex:421`). -/
def checksumTagCodec : TagCodec Unit where
  applyTag _ bs :=
    ({ hashing := true } : InnamarkTagFlags).toByte :: byteChecksum bs :: bs
  analyzeTag
    | tag :: chk :: rest =>
      if tag = ({ hashing := true } : InnamarkTagFlags).toByte ∧ chk = byteChecksum rest then
        some rest
      else
        none
    | _ => none
  analyze_apply _ _ := by simp

/-- Corrupting any single payload byte causes `checksumTagCodec.analyzeTag` to detect an error
(`none`, `main.tex:421`). -/
theorem checksumTagCodec_detects_single_byte_change (pre suf : List Byte) (b b' : Byte)
    (hne : b ≠ b') :
    checksumTagCodec.analyzeTag
      (({ hashing := true } : InnamarkTagFlags).toByte ::
        byteChecksum (pre ++ b :: suf) :: (pre ++ b' :: suf)) = none := by
  simp only [checksumTagCodec, true_and, ite_eq_right_iff, reduceCtorEq, imp_false]
  intro hchk
  have hval := congrArg Fin.val hchk
  simp only [byteChecksum, List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hval
  have hlt1 : b.val < 256 := b.isLt
  have hlt2 : b'.val < 256 := b'.isLt
  have hne_val : b.val ≠ b'.val := fun h ↦ hne (Fin.ext h)
  omega

/-! ### Periodic Frame and Cyclic vs Literal Insertion (Algorithm 1, `main.tex:354-372`) -/

/-- The `k`-th symbol emitted by cyclic repetition of the frame `A.phi :: smH` (period
`smH.length + 1`). -/
def frameChar (A : Alphabet) (smH : List Char) (k : ℕ) : Char :=
  (A.phi :: smH)[k % (smH.length + 1)]'(Nat.mod_lt k (Nat.succ_pos _))

/-- At index `0`, `frameChar` emits the separator $\phi$. -/
@[simp] theorem frameChar_zero (A : Alphabet) (smH : List Char) :
    frameChar A smH 0 = A.phi := by
  simp [frameChar]

/-- For `1 ≤ k ≤ smH.length`, `frameChar A smH k` equals `smH[k - 1]`. -/
theorem frameChar_of_pos_of_le (A : Alphabet) (smH : List Char) {k : ℕ} (hk0 : 0 < k)
    (hk : k ≤ smH.length) :
    frameChar A smH k = smH[k - 1]'(by omega) := by
  have hmod : k % (smH.length + 1) = k := Nat.mod_eq_of_lt (by omega)
  simp only [frameChar, hmod]
  cases k with
  | zero => omega
  | succ j => rfl

/-- `frameChar A smH k` is periodic with period `smH.length + 1`. -/
theorem frameChar_add_period (A : Alphabet) (smH : List Char) (k : ℕ) :
    frameChar A smH (k + (smH.length + 1)) = frameChar A smH k := by
  simp [frameChar]

/-- Adding any multiple of the period `smH.length + 1` leaves `frameChar` unchanged. -/
theorem frameChar_of_dvd_add (A : Alphabet) (smH : List Char) {k : ℕ}
    (hdvd : smH.length + 1 ∣ k) (i : ℕ) :
    frameChar A smH (k + i) = frameChar A smH i := by
  obtain ⟨q, rfl⟩ := hdvd
  simp only [frameChar, Nat.mul_add_mod]

/-- `frameChar A smH k = A.phi` if and only if `smH.length + 1 ∣ k`, assuming `smH` lies in
`A.payload`. -/
theorem frameChar_eq_phi_iff {A : Alphabet} {smH : List Char}
    (hsm : ∀ c ∈ smH, c ∈ A.payload) (k : ℕ) :
    frameChar A smH k = A.phi ↔ smH.length + 1 ∣ k := by
  have hmod_lt : k % (smH.length + 1) < smH.length + 1 := Nat.mod_lt k (Nat.succ_pos _)
  constructor
  · intro h
    by_cases h0 : k % (smH.length + 1) = 0
    · exact Nat.dvd_of_mod_eq_zero h0
    · have hmem : frameChar A smH k ∈ smH := by
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
        simp only [frameChar, hj, List.getElem_cons_succ]
        exact List.getElem_mem (by omega)
      exact False.elim (A.phi_not_mem_payload (h ▸ hsm _ hmem))
  · intro hdvd
    have h0 : k % (smH.length + 1) = 0 := Nat.mod_eq_zero_of_dvd hdvd
    simp [frameChar, h0]

/-- Every symbol of `frameChar A smH k` lies in `A.fullSet` whenever `smH` lies in `A.payload`. -/
theorem frameChar_mem_fullSet {A : Alphabet} {smH : List Char}
    (hsm : ∀ c ∈ smH, c ∈ A.payload) (k : ℕ) :
    frameChar A smH k ∈ A.fullSet := by
  have hmem : frameChar A smH k ∈ A.phi :: smH := List.getElem_mem _
  rcases List.mem_cons.mp hmem with h | h
  · rw [h]; exact A.phi_mem_fullSet
  · exact A.mem_fullSet_of_mem_payload (hsm _ h)

/-- Every symbol of `frameChar A smH k` differs from `A.delta` whenever `smH` lies in
`A.payload`. -/
theorem frameChar_ne_delta {A : Alphabet} {smH : List Char}
    (hsm : ∀ c ∈ smH, c ∈ A.payload) (k : ℕ) :
    frameChar A smH k ≠ A.delta :=
  A.ne_delta_of_mem_fullSet (frameChar_mem_fullSet hsm k)

/-- The slice of length `m` starting at phase `k` of the periodic repetition of `A.phi :: smH`. -/
def periodicFrame (A : Alphabet) (smH : List Char) : ℕ → ℕ → List Char
  | _, 0 => []
  | k, m + 1 => frameChar A smH k :: periodicFrame A smH (k + 1) m

/-- Length of `periodicFrame A smH k m` is `m`. -/
@[simp] theorem length_periodicFrame (A : Alphabet) (smH : List Char) (k m : ℕ) :
    (periodicFrame A smH k m).length = m := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih => simp [periodicFrame, ih]

/-- Empty periodic frame. -/
@[simp] theorem periodicFrame_zero (A : Alphabet) (smH : List Char) (k : ℕ) :
    periodicFrame A smH k 0 = [] := by rfl

/-- Step equation for `periodicFrame`. -/
theorem periodicFrame_succ (A : Alphabet) (smH : List Char) (k m : ℕ) :
    periodicFrame A smH k (m + 1) = frameChar A smH k :: periodicFrame A smH (k + 1) m := by rfl

/-- Indexing into `periodicFrame A smH k m`. -/
@[simp] theorem getElem_periodicFrame (A : Alphabet) (smH : List Char) (k m i : ℕ)
    (hi : i < (periodicFrame A smH k m).length) :
    (periodicFrame A smH k m)[i] = frameChar A smH (k + i) := by
  induction m generalizing k i with
  | zero => simp at hi
  | succ m ih =>
    cases i with
    | zero => simp [periodicFrame]
    | succ i =>
      simp only [periodicFrame, List.getElem_cons_succ]
      rw [ih (k + 1) i (by simp only [length_periodicFrame] at hi ⊢; omega)]
      congr 1
      omega

/-- Shifting a periodic frame by a multiple of the period leaves it unchanged. -/
theorem periodicFrame_shift_of_dvd (A : Alphabet) (smH : List Char) {k m : ℕ}
    (hdvd : smH.length + 1 ∣ k) :
    periodicFrame A smH k m = periodicFrame A smH 0 m := by
  apply List.ext_getElem (by simp)
  intro i hi₁ hi₂
  rw [getElem_periodicFrame, getElem_periodicFrame, Nat.zero_add,
    frameChar_of_dvd_add A smH hdvd i]

/-- Splitting a `periodicFrame` across an addition of lengths. -/
theorem periodicFrame_add (A : Alphabet) (smH : List Char) (k m₁ m₂ : ℕ) :
    periodicFrame A smH k (m₁ + m₂) =
      periodicFrame A smH k m₁ ++ periodicFrame A smH (k + m₁) m₂ := by
  induction m₁ generalizing k with
  | zero => simp [periodicFrame]
  | succ m₁ ih =>
    rw [Nat.succ_add, periodicFrame, periodicFrame, List.cons_append, ih (k + 1)]
    have hidx : k + 1 + m₁ = k + (m₁ + 1) := by omega
    rw [hidx]

/-- `periodicFrame A smH 1 smH.length` recovers `smH` identically. -/
theorem periodicFrame_one_length (A : Alphabet) (smH : List Char) :
    periodicFrame A smH 1 smH.length = smH := by
  apply List.ext_getElem (by simp)
  intro i hi₁ hi₂
  rw [getElem_periodicFrame]
  have h1 : 0 < 1 + i := by omega
  have h2 : 1 + i ≤ smH.length := by omega
  simpa using frameChar_of_pos_of_le A smH h1 h2

/-- Taking a prefix of length `r ≤ m` from `periodicFrame A smH k m` yields
`periodicFrame A smH k r`. -/
theorem take_periodicFrame (A : Alphabet) (smH : List Char) (k m r : ℕ) (hrm : r ≤ m) :
    (periodicFrame A smH k m).take r = periodicFrame A smH k r := by
  have hm : m = r + (m - r) := by omega
  rw [hm, periodicFrame_add, List.take_left' (length_periodicFrame A smH k r)]

/-- Dropping `r` elements from `periodicFrame A smH k m` yields
`periodicFrame A smH (k + r) (m - r)`. -/
theorem drop_periodicFrame (A : Alphabet) (smH : List Char) (k m r : ℕ) :
    (periodicFrame A smH k m).drop r = periodicFrame A smH (k + r) (m - r) := by
  by_cases hrm : r ≤ m
  · have hm : m = r + (m - r) := by omega
    conv_lhs => rw [hm, periodicFrame_add]
    rw [List.drop_left' (length_periodicFrame A smH k r)]
  · have hsub : m - r = 0 := by omega
    rw [hsub, periodicFrame, List.drop_eq_nil_iff, length_periodicFrame]
    omega

/-- Helper for repaired 1-to-1 cyclic embedding starting at space counter `k`. -/
def insertCyclicAux (A : Alphabet) (smH : List Char) : ℕ → List Char → List Char
  | _, [] => []
  | k, c :: cs =>
    if c = A.delta then
      frameChar A smH k :: insertCyclicAux A smH (k + 1) cs
    else
      c :: insertCyclicAux A smH k cs

/-- Repaired 1-to-1 cyclic embedding (Algorithm 1 lines 14–31 with the `else` branch emitting
`A.phi` and advancing to `i ← 1` rather than dropping `δ`). Replaces the `k`-th occurrence of
`A.delta` in `ct` by `frameChar A smH k` and leaves every other character unchanged. -/
def insertCyclic (A : Alphabet) (smH ct : List Char) : List Char :=
  insertCyclicAux A smH 0 ct

/-- Equation relating `insertCyclic` to `insertCyclicAux` at initial counter `0`. -/
theorem insertCyclic_eq_aux (A : Alphabet) (smH ct : List Char) :
    insertCyclic A smH ct = insertCyclicAux A smH 0 ct := by rfl

/-- `insertCyclicAux` on the empty list is empty. -/
@[simp] theorem insertCyclicAux_nil (A : Alphabet) (smH : List Char) (k : ℕ) :
    insertCyclicAux A smH k [] = [] := by rfl

/-- `insertCyclicAux` on `A.delta :: cs` emits `frameChar A smH k` and increments the counter. -/
theorem insertCyclicAux_cons_delta (A : Alphabet) (smH : List Char) (k : ℕ) (cs : List Char) :
    insertCyclicAux A smH k (A.delta :: cs) =
      frameChar A smH k :: insertCyclicAux A smH (k + 1) cs := by
  simp [insertCyclicAux]

/-- `insertCyclicAux` on `c :: cs` with `c ≠ A.delta` preserves `c` and the counter. -/
theorem insertCyclicAux_cons_ne_delta (A : Alphabet) (smH : List Char) (k : ℕ) {c : Char}
    (hc : c ≠ A.delta) (cs : List Char) :
    insertCyclicAux A smH k (c :: cs) = c :: insertCyclicAux A smH k cs := by
  simp [insertCyclicAux, hc]

/-- Helper for literal Algorithm 1 lines 14–31 (`main.tex:355-371`), where the `else` branch at
line 366 resets `i ← 0` without emitting a character into `CT_SM`. -/
def insertLiteralAux (A : Alphabet) (smH : List Char) : ℕ → List Char → List Char
  | _, [] => []
  | i, c :: cs =>
    if c = A.delta then
      if h0 : i = 0 then
        A.phi :: insertLiteralAux A smH 1 cs
      else if hi : i ≤ smH.length then
        smH[i - 1]'(by omega) :: insertLiteralAux A smH (i + 1) cs
      else
        insertLiteralAux A smH 0 cs
    else
      c :: insertLiteralAux A smH i cs

/-- Literal Algorithm 1 lines 14–31 insertion (`main.tex:355-371`). -/
def insertLiteral (A : Alphabet) (smH ct : List Char) : List Char :=
  insertLiteralAux A smH 0 ct

/-! ### Structural Properties of `insertCyclic` and `insertLiteral` -/

/-- Repaired cyclic embedding preserves character count exactly (`Δ = 0`, `main.tex:120, 571`). -/
@[simp] theorem length_insertCyclicAux (A : Alphabet) (smH : List Char) (k : ℕ) (ct : List Char) :
    (insertCyclicAux A smH k ct).length = ct.length := by
  induction ct generalizing k with
  | nil => rfl
  | cons c cs ih =>
    simp only [insertCyclicAux]
    split_ifs <;> simp [ih]

/-- Repaired cyclic embedding preserves the exact length of the cover text
(`|CT_SM| = |CT|`, `main.tex:120, 571, 611`). -/
@[simp] theorem length_insertCyclic (A : Alphabet) (smH ct : List Char) :
    (insertCyclic A smH ct).length = ct.length :=
  length_insertCyclicAux A smH 0 ct

/-- `insertCyclicAux` distributes over list concatenation by shifting the space counter. -/
theorem insertCyclicAux_append (A : Alphabet) (smH : List Char) (k : ℕ)
    (ct₁ ct₂ : List Char) :
    insertCyclicAux A smH k (ct₁ ++ ct₂) =
      insertCyclicAux A smH k ct₁ ++ insertCyclicAux A smH (k + ct₁.count A.delta) ct₂ := by
  induction ct₁ generalizing k with
  | nil => simp [insertCyclicAux]
  | cons c cs ih =>
    simp only [List.cons_append, insertCyclicAux, List.count_cons, beq_iff_eq]
    split_ifs with h
    · rw [List.cons_append, ih (k + 1)]
      have hidx : k + 1 + cs.count A.delta = k + (cs.count A.delta + 1) := by omega
      rw [hidx]
    · rw [List.cons_append, ih k]
      simp

/-- Equation (3) (`main.tex:397`): repaired cyclic embedding eliminates every occurrence of
`A.delta`. -/
theorem delta_not_mem_insertCyclicAux {A : Alphabet} {smH : List Char}
    (hsm : ∀ c ∈ smH, c ∈ A.payload) (k : ℕ) (ct : List Char) :
    A.delta ∉ insertCyclicAux A smH k ct := by
  induction ct generalizing k with
  | nil => simp [insertCyclicAux]
  | cons c cs ih =>
    simp only [insertCyclicAux]
    split_ifs with h
    · simp only [List.mem_cons, not_or]
      exact ⟨(frameChar_ne_delta hsm k).symm, ih (k + 1)⟩
    · simp only [List.mem_cons, not_or]
      exact ⟨Ne.symm h, ih k⟩

/-- Equation (3) (`main.tex:397`): $\forall x \in CT_{SM},\; x \ne \delta$. -/
theorem delta_not_mem_insertCyclic {A : Alphabet} {smH : List Char}
    (hsm : ∀ c ∈ smH, c ∈ A.payload) (ct : List Char) :
    ∀ x ∈ insertCyclic A smH ct, x ≠ A.delta :=
  fun _ hx hEq ↦ delta_not_mem_insertCyclicAux hsm 0 ct (hEq ▸ hx)

/-- Equation (3) (`main.tex:397`) also holds for literal Algorithm 1 (`insertLiteral`). -/
theorem delta_not_mem_insertLiteralAux {A : Alphabet} {smH : List Char}
    (hsm : ∀ c ∈ smH, c ∈ A.payload) (i : ℕ) (ct : List Char) :
    A.delta ∉ insertLiteralAux A smH i ct := by
  induction ct generalizing i with
  | nil => simp [insertLiteralAux]
  | cons c cs ih =>
    simp only [insertLiteralAux]
    split_ifs with h h0 hle
    · simp only [List.mem_cons, not_or]
      exact ⟨A.delta_ne_phi, ih 1⟩
    · simp only [List.mem_cons, not_or]
      have hmem : smH[i - 1]'(by omega) ∈ A.payload := hsm _ (List.getElem_mem _)
      exact ⟨fun hEq ↦ A.delta_not_mem_payload (hEq ▸ hmem), ih (i + 1)⟩
    · exact ih 0
    · simp only [List.mem_cons, not_or]
      exact ⟨Ne.symm h, ih i⟩

/-- Equation (3) (`main.tex:397`) for literal Algorithm 1:
$\forall x \in CT_{SM},\; x \ne \delta$. -/
theorem delta_not_mem_insertLiteral {A : Alphabet} {smH : List Char}
    (hsm : ∀ c ∈ smH, c ∈ A.payload) (ct : List Char) :
    ∀ x ∈ insertLiteral A smH ct, x ≠ A.delta :=
  fun _ hx hEq ↦ delta_not_mem_insertLiteralAux hsm 0 ct (hEq ▸ hx)

/-- If a cover text contains no `A.delta`, `insertCyclicAux` leaves it unchanged
(`main.tex:395`). -/
theorem insertCyclicAux_of_delta_not_mem (A : Alphabet) (smH : List Char) (k : ℕ)
    {ct : List Char} (h : A.delta ∉ ct) :
    insertCyclicAux A smH k ct = ct := by
  induction ct generalizing k with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [insertCyclicAux, Ne.symm h.1, ↓reduceIte, ih k h.2]

/-- If a cover text contains no `A.delta`, `insertLiteralAux` leaves it unchanged
(`main.tex:395`). -/
theorem insertLiteralAux_of_delta_not_mem (A : Alphabet) (smH : List Char) (i : ℕ)
    {ct : List Char} (h : A.delta ∉ ct) :
    insertLiteralAux A smH i ct = ct := by
  induction ct generalizing i with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [insertLiteralAux, Ne.symm h.1, ↓reduceIte, ih i h.2]

/-- Re-embedding into an already watermarked text is a no-op (`main.tex:395`): no `A.delta`
remains to replace. -/
theorem insertCyclic_insertCyclic {A : Alphabet} {smH₁ : List Char}
    (hsm₁ : ∀ c ∈ smH₁, c ∈ A.payload) (smH₂ ct : List Char) :
    insertCyclic A smH₂ (insertCyclic A smH₁ ct) = insertCyclic A smH₁ ct :=
  insertCyclicAux_of_delta_not_mem A smH₂ 0 (delta_not_mem_insertCyclicAux hsm₁ 0 ct)

/-- Re-embedding into an already watermarked text is also a no-op under `insertLiteral`. -/
theorem insertLiteral_insertLiteral {A : Alphabet} {smH₁ : List Char}
    (hsm₁ : ∀ c ∈ smH₁, c ∈ A.payload) (smH₂ ct : List Char) :
    insertLiteral A smH₂ (insertLiteral A smH₁ ct) = insertLiteral A smH₁ ct :=
  insertLiteralAux_of_delta_not_mem A smH₂ 0 (delta_not_mem_insertLiteralAux hsm₁ 0 ct)

/-- Pointwise indexing into `insertCyclicAux` at a non-`A.delta` position preserves the original
character in place. -/
theorem getElem_insertCyclicAux_of_ne_delta (A : Alphabet) (smH : List Char) (k : ℕ)
    (ct : List Char) (j : ℕ) (hj : j < ct.length) (hne : ct[j] ≠ A.delta) :
    (insertCyclicAux A smH k ct)[j]'(by simpa using hj) = ct[j] := by
  induction ct generalizing k j with
  | nil => simp at hj
  | cons c cs ih =>
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at hne ⊢
      simp [insertCyclicAux, hne]
    | succ j =>
      simp only [List.getElem_cons_succ] at hne ⊢
      simp only [insertCyclicAux]
      split_ifs
      · exact ih (k + 1) j (by simpa using hj) hne
      · exact ih k j (by simpa using hj) hne

/-- Pointwise indexing into `insertCyclic` at any non-`A.delta` position leaves the cover text
character untouched (`main.tex:120, 571, 611`). -/
theorem getElem_insertCyclic_of_ne_delta (A : Alphabet) (smH ct : List Char) (j : ℕ)
    (hj : j < ct.length) (hne : ct[j] ≠ A.delta) :
    (insertCyclic A smH ct)[j]'(by simpa using hj) = ct[j] :=
  getElem_insertCyclicAux_of_ne_delta A smH 0 ct j hj hne

/-- Pointwise indexing into `insertCyclicAux` at an `A.delta` position yields the corresponding
`frameChar`. -/
theorem getElem_insertCyclicAux_of_eq_delta (A : Alphabet) (smH : List Char) (k : ℕ)
    (ct : List Char) (j : ℕ) (hj : j < ct.length) (heq : ct[j] = A.delta) :
    (insertCyclicAux A smH k ct)[j]'(by simpa using hj) =
      frameChar A smH (k + (ct.take j).count A.delta) := by
  induction ct generalizing k j with
  | nil => simp at hj
  | cons c cs ih =>
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at heq
      simp [insertCyclicAux, heq]
    | succ j =>
      simp only [List.getElem_cons_succ] at heq
      simp only [insertCyclicAux, List.take_succ_cons, List.count_cons, beq_iff_eq]
      split_ifs with hc
      · rw [List.getElem_cons_succ, ih (k + 1) j (by simpa using hj) heq]
        congr 1
        omega
      · rw [List.getElem_cons_succ, ih k j (by simpa using hj) heq]
        simp

/-- Every `A.delta` position in `insertCyclic` becomes an element of `A.fullSet`. -/
theorem getElem_insertCyclic_mem_fullSet_of_eq_delta {A : Alphabet} {smH : List Char}
    (hsm : ∀ c ∈ smH, c ∈ A.payload) (ct : List Char) (j : ℕ) (hj : j < ct.length)
    (heq : ct[j] = A.delta) :
    (insertCyclic A smH ct)[j]'(by simpa using hj) ∈ A.fullSet := by
  have h := getElem_insertCyclicAux_of_eq_delta A smH 0 ct j hj heq
  simpa [insertCyclic, h] using frameChar_mem_fullSet hsm (0 + (ct.take j).count A.delta)

/-- Filtering `insertCyclicAux` to `A.fullSet` on a clean cover text yields the exact periodic
frame of length `ct.count A.delta`. -/
theorem filter_fullSet_insertCyclicAux {A : Alphabet} {smH : List Char}
    (hsm : ∀ c ∈ smH, c ∈ A.payload) (k : ℕ) {ct : List Char}
    (hclean : ∀ c ∈ ct, c ∉ A.fullSet) :
    (insertCyclicAux A smH k ct).filter (fun c ↦ decide (c ∈ A.fullSet)) =
      periodicFrame A smH k (ct.count A.delta) := by
  induction ct generalizing k with
  | nil => simp [insertCyclicAux]
  | cons c cs ih =>
    have hc_not : c ∉ A.fullSet := hclean c (by simp)
    have hcs_clean : ∀ x ∈ cs, x ∉ A.fullSet := fun x hx ↦ hclean x (by simp [hx])
    simp only [insertCyclicAux, List.count_cons, beq_iff_eq]
    split_ifs with hc
    · rw [List.filter_cons_of_pos (by simp [frameChar_mem_fullSet hsm k]), ih (k + 1) hcs_clean]
      simp [periodicFrame]
    · rw [List.filter_cons_of_neg (by simp [hc_not]), ih k hcs_clean]
      simp

/-- Homoglyph projection theorem: on any clean cover text (`∀ c ∈ ct, c ∉ A.fullSet`), filtering
`insertCyclic A smH ct` to `A.fullSet` yields `periodicFrame A smH 0 (ct.count A.delta)`. -/
theorem filter_fullSet_insertCyclic {A : Alphabet} {smH : List Char}
    (hsm : ∀ c ∈ smH, c ∈ A.payload) {ct : List Char} (hclean : ∀ c ∈ ct, c ∉ A.fullSet) :
    (insertCyclic A smH ct).filter (fun c ↦ decide (c ∈ A.fullSet)) =
      periodicFrame A smH 0 (ct.count A.delta) :=
  filter_fullSet_insertCyclicAux hsm 0 hclean

/-! ### Discrepancy #1: Exact Length Drop of Literal Algorithm 1 (`main.tex:365-366`) -/

private theorem length_insertLiteralAux (A : Alphabet) (smH : List Char) :
    ∀ (ct : List Char) (i : ℕ), i ≤ smH.length + 1 →
      (insertLiteralAux A smH i ct).length + (i + ct.count A.delta) / (smH.length + 2) =
        ct.length := by
  intro ct
  induction ct with
  | nil =>
    intro i hi
    have hdiv : i / (smH.length + 2) = 0 := Nat.div_eq_of_lt (by omega)
    simp [insertLiteralAux, hdiv]
  | cons c cs ih =>
    intro i hi
    simp only [insertLiteralAux, List.count_cons, beq_iff_eq, List.length_cons]
    split_ifs with hc h0 hle
    · have hrec := ih 1 (by omega)
      simp only [List.length_cons]
      have harg : i + (cs.count A.delta + 1) = 1 + cs.count A.delta := by omega
      rw [harg]
      omega
    · have hrec := ih (i + 1) (by omega)
      simp only [List.length_cons]
      have harg : i + (cs.count A.delta + 1) = i + 1 + cs.count A.delta := by omega
      rw [harg]
      omega
    · have hi_eq : i = smH.length + 1 := by omega
      have hrec := ih 0 (by omega)
      have hdiv : (i + (cs.count A.delta + 1)) / (smH.length + 2) =
          1 + cs.count A.delta / (smH.length + 2) := by
        have harg : i + (cs.count A.delta + 1) = (smH.length + 2) + cs.count A.delta := by omega
        rw [harg, Nat.add_div_left _ (by omega), Nat.add_comm]
      rw [hdiv]
      simp only [Nat.zero_add] at hrec
      omega
    · have hrec := ih i hi
      simp only [List.length_cons, Nat.add_zero]
      omega

/-- Exact character-count formula for literal Algorithm 1 (`main.tex:355-371`): because the `else`
branch at line 366 resets `i ← 0` without emitting a character, literal Algorithm 1 drops
`⌊count(δ, ct) / (|smH| + 2)⌋` characters from `ct`. -/
theorem length_insertLiteral (A : Alphabet) (smH ct : List Char) :
    (insertLiteral A smH ct).length + ct.count A.delta / (smH.length + 2) = ct.length := by
  simpa [insertLiteral] using length_insertLiteralAux A smH ct 0 (by omega)

/-- Literal Algorithm 1 strictly shrinks the cover text whenever `count(δ, ct) ≥ |smH| + 2`. -/
theorem length_insertLiteral_lt {A : Alphabet} {smH ct : List Char}
    (h : smH.length + 2 ≤ ct.count A.delta) :
    (insertLiteral A smH ct).length < ct.length := by
  have hlen := length_insertLiteral A smH ct
  have hpos : 0 < ct.count A.delta / (smH.length + 2) :=
    Nat.div_pos h (by omega)
  omega

/-- Up to the end of the first copy (`count(δ, ct) ≤ |smH| + 1`), literal Algorithm 1 and repaired
cyclic Algorithm 1 coincide identically. -/
theorem insertLiteralAux_eq_insertCyclicAux (A : Alphabet) (smH : List Char) :
    ∀ (ct : List Char) (i : ℕ), i + ct.count A.delta ≤ smH.length + 1 →
      insertLiteralAux A smH i ct = insertCyclicAux A smH i ct := by
  intro ct
  induction ct with
  | nil => intro _ _; rfl
  | cons c cs ih =>
    intro i hi
    simp only [List.count_cons, beq_iff_eq] at hi
    simp only [insertLiteralAux, insertCyclicAux]
    split_ifs with hc h0 hle
    · subst h0
      simp only [hc, ↓reduceIte] at hi
      rw [frameChar_zero, ih 1 (by omega)]
    · simp only [hc, ↓reduceIte] at hi
      rw [frameChar_of_pos_of_le A smH (by omega) hle, ih (i + 1) (by omega)]
    · simp only [hc, ↓reduceIte] at hi
      omega
    · simp only [hc, ↓reduceIte] at hi
      rw [ih i (by omega)]

/-- Whenever `count(δ, ct) ≤ |smH| + 1`, `insertLiteral A smH ct = insertCyclic A smH ct`. -/
theorem insertLiteral_eq_insertCyclic_of_count_le {A : Alphabet} {smH ct : List Char}
    (h : ct.count A.delta ≤ smH.length + 1) :
    insertLiteral A smH ct = insertCyclic A smH ct :=
  insertLiteralAux_eq_insertCyclicAux A smH ct 0 (by simpa using h)

/-! ### Extraction Algorithms (Algorithm 2 lines 2–10, `main.tex:419, 439-447`) -/

/-- Literal Algorithm 2 lines 2–10 (`main.tex:439-447`), accumulating payload characters into `acc`
and breaking on `A.phi` once `acc` is nonempty. -/
def extractRawLiteralAux (A : Alphabet) (acc : List Char) : List Char → List Char
  | [] => acc.reverse
  | c :: cs =>
    if c ∈ A.fullSet then
      if c = A.phi ∧ !acc.isEmpty then
        acc.reverse
      else if c ∈ A.payload then
        extractRawLiteralAux A (c :: acc) cs
      else
        extractRawLiteralAux A acc cs
    else
      extractRawLiteralAux A acc cs

/-- Literal Algorithm 2 homoglyph extraction (`main.tex:439-447`). -/
def extractRawLiteral (A : Alphabet) (ct : List Char) : List Char :=
  extractRawLiteralAux A [] ct

/-- Prose-aligned Algorithm 2 homoglyph extraction (`main.tex:419`): filters `ct` to `A.fullSet`,
skips until the first occurrence of separator $\phi$, and collects payload characters until the
next occurrence of $\phi$ (or end of string). -/
def extractRawAligned (A : Alphabet) (ct : List Char) : List Char :=
  match (ct.filter (fun c ↦ decide (c ∈ A.fullSet))).dropWhile (· ≠ A.phi) with
  | [] => []
  | _ :: rest => rest.takeWhile (· ≠ A.phi)

/-- `extractRawLiteralAux` depends only on the `A.fullSet`-filtered projection of the input. -/
theorem extractRawLiteralAux_filter_fullSet (A : Alphabet) (acc ct : List Char) :
    extractRawLiteralAux A acc (ct.filter (fun c ↦ decide (c ∈ A.fullSet))) =
      extractRawLiteralAux A acc ct := by
  induction ct generalizing acc with
  | nil => rfl
  | cons c cs ih =>
    by_cases hc : c ∈ A.fullSet
    · rw [List.filter_cons_of_pos (by simp [hc])]
      simp only [extractRawLiteralAux, hc, ↓reduceIte]
      split_ifs
      · rfl
      · exact ih (c :: acc)
      · exact ih acc
    · rw [List.filter_cons_of_neg (by simp [hc])]
      simp only [extractRawLiteralAux, hc, ↓reduceIte]
      exact ih acc

/-- `extractRawLiteral` depends only on the `A.fullSet`-filtered projection of the input. -/
theorem extractRawLiteral_filter_fullSet (A : Alphabet) (ct : List Char) :
    extractRawLiteral A (ct.filter (fun c ↦ decide (c ∈ A.fullSet))) =
      extractRawLiteral A ct :=
  extractRawLiteralAux_filter_fullSet A [] ct

private theorem extractRawLiteralAux_payload_append {A : Alphabet} (acc pre rest : List Char)
    (hpre : ∀ c ∈ pre, c ∈ A.payload) :
    extractRawLiteralAux A acc (pre ++ rest) =
      extractRawLiteralAux A (pre.reverse ++ acc) rest := by
  induction pre generalizing acc with
  | nil => simp
  | cons c cs ih =>
    have hc_pay : c ∈ A.payload := hpre c (by simp)
    have hc_full : c ∈ A.fullSet := A.mem_fullSet_of_mem_payload hc_pay
    have hc_ne_phi : c ≠ A.phi := fun h ↦ A.phi_not_mem_payload (h ▸ hc_pay)
    simp only [List.cons_append, extractRawLiteralAux, hc_full, hc_ne_phi, false_and, ↓reduceIte,
      hc_pay]
    rw [ih (c :: acc) (fun x hx ↦ hpre x (by simp [hx]))]
    simp

/-- Evaluating `extractRawLiteral` on `periodicFrame A smH 0 m`. -/
theorem extractRawLiteral_periodicFrame {A : Alphabet} {smH : List Char}
    (hsm : ∀ c ∈ smH, c ∈ A.payload) (m : ℕ) :
    extractRawLiteral A (periodicFrame A smH 0 m) = smH.take (m - 1) := by
  cases m with
  | zero =>
    simp [extractRawLiteral, extractRawLiteralAux, periodicFrame]
  | succ m =>
    rw [periodicFrame, frameChar_zero]
    simp only [extractRawLiteral, extractRawLiteralAux, A.phi_mem_fullSet, A.phi_not_mem_payload,
      List.isEmpty_nil, Bool.not_true, ↓reduceIte, Nat.add_sub_cancel]
    by_cases hsm_nil : smH = []
    · subst hsm_nil
      rw [List.take_nil]
      have hphi_only : ∀ k r,
          extractRawLiteralAux A [] (periodicFrame A [] k r) = [] := by
        intro k r
        induction r generalizing k with
        | zero => rfl
        | succ r ih =>
          have hfc : frameChar A [] k = A.phi := by simp [frameChar]
          simp only [periodicFrame, hfc, extractRawLiteralAux, A.phi_mem_fullSet,
            A.phi_not_mem_payload, List.isEmpty_nil, Bool.not_true, ↓reduceIte]
          exact ih (k + 1)
      exact hphi_only 1 m
    · by_cases hm : smH.length ≤ m
      · have hsplit : m = smH.length + (m - smH.length) := by omega
        rw [hsplit, periodicFrame_add, periodicFrame_one_length]
        rw [extractRawLiteralAux_payload_append [] smH _ hsm]
        simp only [List.append_nil]
        have htake : smH.take (smH.length + (m - smH.length)) = smH :=
          List.take_of_length_le (by omega)
        rw [htake]
        cases hrem : m - smH.length with
        | zero => simp [periodicFrame, extractRawLiteralAux]
        | succ r =>
          have hfc : frameChar A smH (1 + smH.length) = A.phi := by
            rw [frameChar_eq_phi_iff hsm]
            exact ⟨1, by omega⟩
          simp [periodicFrame, hfc, extractRawLiteralAux, A.phi_mem_fullSet, hsm_nil]
      · have hle : m ≤ smH.length := by omega
        have hper : periodicFrame A smH 1 m = smH.take m := by
          conv_rhs => rw [← periodicFrame_one_length A smH]
          exact (take_periodicFrame A smH 1 smH.length m hle).symm
        rw [hper]
        have htake_pay : ∀ c ∈ smH.take m, c ∈ A.payload :=
          fun c hc ↦ hsm c (List.mem_of_mem_take hc)
        simpa [extractRawLiteralAux] using
          extractRawLiteralAux_payload_append [] (smH.take m) [] htake_pay

private theorem takeWhile_eq_self_of_forall {α : Type*} (p : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, p x = true) → l.takeWhile p = l
  | [], _ => rfl
  | a :: t, h => by
    rw [List.takeWhile_cons_of_pos (h a (by simp)),
      takeWhile_eq_self_of_forall p t (fun x hx ↦ h x (by simp [hx]))]

private theorem takeWhile_append_of_forall {α : Type*} (p : α → Bool) :
    ∀ (l₁ l₂ : List α), (∀ x ∈ l₁, p x = true) →
      (l₁ ++ l₂).takeWhile p = l₁ ++ l₂.takeWhile p
  | [], _, _ => rfl
  | a :: t, l₂, h => by
    rw [List.cons_append, List.takeWhile_cons_of_pos (h a (by simp)),
      takeWhile_append_of_forall p t l₂ (fun x hx ↦ h x (by simp [hx])), List.cons_append]

/-- Evaluating `extractRawAligned` on `periodicFrame A smH 0 m`. -/
theorem extractRawAligned_periodicFrame {A : Alphabet} {smH : List Char}
    (hsm : ∀ c ∈ smH, c ∈ A.payload) (m : ℕ) :
    extractRawAligned A (periodicFrame A smH 0 m) = smH.take (m - 1) := by
  have hfilt : (periodicFrame A smH 0 m).filter (fun c ↦ decide (c ∈ A.fullSet)) =
      periodicFrame A smH 0 m := by
    rw [List.filter_eq_self]
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    rw [getElem_periodicFrame]
    simp [frameChar_mem_fullSet hsm]
  rw [extractRawAligned, hfilt]
  cases m with
  | zero => simp [periodicFrame]
  | succ m =>
    rw [periodicFrame, frameChar_zero, List.dropWhile_cons_of_neg (by simp)]
    simp only [Nat.add_sub_cancel]
    by_cases hm : smH.length ≤ m
    · have hsplit : m = smH.length + (m - smH.length) := by omega
      rw [hsplit, periodicFrame_add, periodicFrame_one_length]
      have htake_sm : smH.take (smH.length + (m - smH.length)) = smH :=
        List.take_of_length_le (by omega)
      rw [htake_sm]
      have hne : ∀ c ∈ smH, decide (c ≠ A.phi) = true := by
        intro c hc
        rw [decide_eq_true_iff]
        intro hEq
        exact A.phi_not_mem_payload (hEq ▸ hsm c hc)
      cases hrem : m - smH.length with
      | zero =>
        simp only [periodicFrame, List.append_nil]
        exact takeWhile_eq_self_of_forall _ smH hne
      | succ r =>
        have hfc : frameChar A smH (1 + smH.length) = A.phi := by
          rw [frameChar_eq_phi_iff hsm]
          exact ⟨1, by omega⟩
        rw [periodicFrame, hfc, takeWhile_append_of_forall _ smH _ hne]
        simp
    · have hle : m ≤ smH.length := by omega
      have hper : periodicFrame A smH 1 m = smH.take m := by
        conv_rhs => rw [← periodicFrame_one_length A smH]
        exact (take_periodicFrame A smH 1 smH.length m hle).symm
      rw [hper]
      apply takeWhile_eq_self_of_forall
      intro c hc
      rw [decide_eq_true_iff]
      intro hEq
      exact A.phi_not_mem_payload (hEq ▸ hsm c (List.mem_of_mem_take hc))

/-- Exact formula for `extractRawLiteral` after cyclic embedding into a clean cover text. -/
theorem extractRawLiteral_insertCyclic {A : Alphabet} {smH : List Char}
    (hsm : ∀ c ∈ smH, c ∈ A.payload) {ct : List Char} (hclean : ∀ c ∈ ct, c ∉ A.fullSet) :
    extractRawLiteral A (insertCyclic A smH ct) = smH.take (ct.count A.delta - 1) := by
  rw [← extractRawLiteral_filter_fullSet, filter_fullSet_insertCyclic hsm hclean]
  exact extractRawLiteral_periodicFrame hsm (ct.count A.delta)

/-- Exact formula for `extractRawAligned` after cyclic embedding into a clean cover text. -/
theorem extractRawAligned_insertCyclic {A : Alphabet} {smH : List Char}
    (hsm : ∀ c ∈ smH, c ∈ A.payload) {ct : List Char} (hclean : ∀ c ∈ ct, c ∉ A.fullSet) :
    extractRawAligned A (insertCyclic A smH ct) = smH.take (ct.count A.delta - 1) := by
  have hfilt : (insertCyclic A smH ct).filter (fun c ↦ decide (c ∈ A.fullSet)) =
      periodicFrame A smH 0 (ct.count A.delta) :=
    filter_fullSet_insertCyclic hsm hclean
  have hfilt2 : (periodicFrame A smH 0 (ct.count A.delta)).filter
      (fun c ↦ decide (c ∈ A.fullSet)) = periodicFrame A smH 0 (ct.count A.delta) := by
    rw [List.filter_eq_self]
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    rw [getElem_periodicFrame]
    simp [frameChar_mem_fullSet hsm]
  calc
    extractRawAligned A (insertCyclic A smH ct)
      = extractRawAligned A (periodicFrame A smH 0 (ct.count A.delta)) := by
        simp only [extractRawAligned, hfilt, hfilt2]
    _ = smH.take (ct.count A.delta - 1) := extractRawAligned_periodicFrame hsm (ct.count A.delta)

/-- Sharp capacity threshold (repair of Equation (2), `main.tex:392`): for any clean cover text
`ct` and any nonempty encoded message `smH`, exact homoglyph recovery holds if and only if
`smH.length + 1 ≤ ct.count A.delta`. -/
theorem extractRawAligned_insertCyclic_eq_iff {A : Alphabet} {smH : List Char}
    (hsm : ∀ c ∈ smH, c ∈ A.payload) (hne : smH ≠ []) {ct : List Char}
    (hclean : ∀ c ∈ ct, c ∉ A.fullSet) :
    extractRawAligned A (insertCyclic A smH ct) = smH ↔
      smH.length + 1 ≤ ct.count A.delta := by
  rw [extractRawAligned_insertCyclic hsm hclean, List.take_eq_self_iff]
  have hpos : 0 < smH.length := List.length_pos_iff.mpr hne
  omega

/-- Identical sharp capacity threshold for `extractRawLiteral` on unmodified embedded text. -/
theorem extractRawLiteral_insertCyclic_eq_iff {A : Alphabet} {smH : List Char}
    (hsm : ∀ c ∈ smH, c ∈ A.payload) (hne : smH ≠ []) {ct : List Char}
    (hclean : ∀ c ∈ ct, c ∉ A.fullSet) :
    extractRawLiteral A (insertCyclic A smH ct) = smH ↔
      smH.length + 1 ≤ ct.count A.delta := by
  rw [extractRawLiteral_insertCyclic hsm hclean, List.take_eq_self_iff]
  have hpos : 0 < smH.length := List.length_pos_iff.mpr hne
  omega

/-! ### End-to-End Byte-Level Embedding and Extraction Pipelines -/

/-- `extractRawLiteral` on `[]` is `[]`. -/
@[simp] theorem extractRawLiteral_nil (A : Alphabet) : extractRawLiteral A [] = [] := by rfl

/-- `extractRawAligned` on `[]` is `[]`. -/
@[simp] theorem extractRawAligned_nil (A : Alphabet) : extractRawAligned A [] = [] := by rfl

/-- `extractRawAligned` depends only on the `A.fullSet`-filtered projection of the input. -/
theorem extractRawAligned_of_filter_eq {A : Alphabet} {ct₁ ct₂ : List Char}
    (hfilt : ct₁.filter (fun c ↦ decide (c ∈ A.fullSet)) =
      ct₂.filter (fun c ↦ decide (c ∈ A.fullSet))) :
    extractRawAligned A ct₁ = extractRawAligned A ct₂ := by
  simp only [extractRawAligned, hfilt]

/-- `extractRawAligned` skips any prefix whose `A.fullSet`-filtered characters are all `≠ A.phi`. -/
theorem extractRawAligned_of_filter_append_ne_phi {A : Alphabet} {ct pre suf : List Char}
    (hfilt : ct.filter (fun c ↦ decide (c ∈ A.fullSet)) = pre ++ suf)
    (hpre : ∀ c ∈ pre, c ≠ A.phi)
    (hsuf : ∀ c ∈ suf, c ∈ A.fullSet) :
    extractRawAligned A ct = extractRawAligned A suf := by
  have hdw : ∀ l₁ l₂ : List Char, (∀ c ∈ l₁, c ≠ A.phi) →
      (l₁ ++ l₂).dropWhile (· ≠ A.phi) = l₂.dropWhile (· ≠ A.phi) := by
    intro l₁ l₂ h1
    induction l₁ with
    | nil => rfl
    | cons a t ih =>
      have ha : decide (a ≠ A.phi) = true := decide_eq_true (h1 a (by simp))
      rw [List.cons_append, List.dropWhile_cons, ha]
      exact ih (fun x hx ↦ h1 x (by simp [hx]))
  have hfilt_suf : suf.filter (fun c ↦ decide (c ∈ A.fullSet)) = suf :=
    List.filter_eq_self.mpr (fun c hc ↦ decide_eq_true (hsuf c hc))
  simp only [extractRawAligned, hfilt, hdw pre suf hpre, hfilt_suf]

/-- If the `A.fullSet`-filtered projection of `ct` starts with `A.phi :: (smH ++ A.phi :: tail)`
for nonempty `smH` in `A.payload`, then BOTH `extractRawAligned` and `extractRawLiteral` return
`smH` regardless of `tail`. -/
theorem extractRaw_of_filter_phi_payload_phi {A : Alphabet} {ct smH tail : List Char}
    (hsm : ∀ c ∈ smH, c ∈ A.payload) (hne : smH ≠ [])
    (hfilt : ct.filter (fun c ↦ decide (c ∈ A.fullSet)) = A.phi :: (smH ++ A.phi :: tail)) :
    extractRawAligned A ct = smH ∧ extractRawLiteral A ct = smH := by
  have hne_phi : ∀ c ∈ smH, decide (c ≠ A.phi) = true := by
    intro c hc
    rw [decide_eq_true_iff]
    intro hEq
    exact A.phi_not_mem_payload (hEq ▸ hsm c hc)
  constructor
  · simp only [extractRawAligned, hfilt]
    rw [List.dropWhile_cons]
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [takeWhile_append_of_forall _ smH _ hne_phi]
    simp
  · rw [← extractRawLiteral_filter_fullSet, hfilt, extractRawLiteral, extractRawLiteralAux]
    simp only [A.phi_mem_fullSet, A.phi_not_mem_payload, List.isEmpty_nil, Bool.not_true,
      ↓reduceIte]
    rw [extractRawLiteralAux_payload_append [] smH _ hsm, List.append_nil]
    simp [extractRawLiteralAux, A.phi_mem_fullSet, hne]

/-- End-to-end raw (untagged) embedding `Emb(CT, SM_bytes)` using repaired 1-to-1 cyclic
insertion (Algorithm 1 without tag overhead, matching Section 4.1 `main.tex:490`). -/
def embedRaw (A : Alphabet) (ct : List Char) (bs : List Byte) : List Char :=
  insertCyclic A (encodeBytes A bs) ct

/-- Equation for `embedRaw`. -/
theorem embedRaw_eq (A : Alphabet) (ct : List Char) (bs : List Byte) :
    embedRaw A ct bs = insertCyclic A (encodeBytes A bs) ct := by rfl

/-- End-to-end raw extraction using prose-aligned homoglyph extraction and repaired
base-$|\mathcal{A}_-|$ decoding (Algorithm 2). -/
def extractBytesAligned (A : Alphabet) (ct : List Char) : Option (List Byte) :=
  decodeBytes A (extractRawAligned A ct)

/-- Equation for `extractBytesAligned`. -/
theorem extractBytesAligned_eq (A : Alphabet) (ct : List Char) :
    extractBytesAligned A ct = decodeBytes A (extractRawAligned A ct) := by rfl

/-- End-to-end raw extraction using literal Algorithm 2 lines 2–10 homoglyph extraction and
repaired base-$|\mathcal{A}_-|$ decoding. -/
def extractBytesLiteral (A : Alphabet) (ct : List Char) : Option (List Byte) :=
  decodeBytes A (extractRawLiteral A ct)

/-- Equation for `extractBytesLiteral`. -/
theorem extractBytesLiteral_eq (A : Alphabet) (ct : List Char) :
    extractBytesLiteral A ct = decodeBytes A (extractRawLiteral A ct) := by rfl

/-- End-to-end tagged embedding `Emb(CT, SM_bytes, θ)` using a modular `TagCodec`
(Algorithm 1, `main.tex:330-374`). -/
def embedWithTag {Θ : Type*} (A : Alphabet) (tc : TagCodec Θ) (ct : List Char) (bs : List Byte)
    (θ : Θ) : List Char :=
  embedRaw A ct (tc.applyTag θ bs)

/-- Equation for `embedWithTag`. -/
theorem embedWithTag_eq {Θ : Type*} (A : Alphabet) (tc : TagCodec Θ) (ct : List Char)
    (bs : List Byte) (θ : Θ) :
    embedWithTag A tc ct bs θ = embedRaw A ct (tc.applyTag θ bs) := by rfl

/-- End-to-end tagged extraction `Ext(CT_SM)` using a modular `TagCodec`
(Algorithm 2, `main.tex:429-466`). -/
def extractWithTag {Θ : Type*} (A : Alphabet) (tc : TagCodec Θ) (ct : List Char) :
    Option (List Byte) :=
  (extractBytesAligned A ct).bind tc.analyzeTag

/-- Equation for `extractWithTag`. -/
theorem extractWithTag_eq {Θ : Type*} (A : Alphabet) (tc : TagCodec Θ) (ct : List Char) :
    extractWithTag A tc ct = (extractBytesAligned A ct).bind tc.analyzeTag := by rfl

/-- End-to-end embedding with the default 1-byte `InnamarkTag` (`main.tex:408`). -/
def embedDefault (A : Alphabet) (ct : List Char) (bs : List Byte) : List Char :=
  embedWithTag A defaultTagCodec ct bs ()

/-- Equation for `embedDefault`. -/
theorem embedDefault_eq (A : Alphabet) (ct : List Char) (bs : List Byte) :
    embedDefault A ct bs = embedRaw A ct (defaultTagCodec.applyTag () bs) := by rfl

/-- End-to-end extraction with the default 1-byte `InnamarkTag` (`main.tex:408`). -/
def extractDefault (A : Alphabet) (ct : List Char) : Option (List Byte) :=
  extractWithTag A defaultTagCodec ct

/-- Equation for `extractDefault`. -/
theorem extractDefault_eq (A : Alphabet) (ct : List Char) :
    extractDefault A ct = (extractBytesAligned A ct).bind defaultTagCodec.analyzeTag := by rfl

/-- Main raw round-trip correctness theorem: for any clean cover text `ct` with at least
`digitsPerByte A.base * bs.length + 1` occurrences of `A.delta`, `extractBytesAligned` recovers
`some bs` identically. -/
theorem extractBytesAligned_embedRaw {A : Alphabet} {ct : List Char} {bs : List Byte}
    (hclean : ∀ c ∈ ct, c ∉ A.fullSet)
    (hcap : digitsPerByte A.base * bs.length + 1 ≤ ct.count A.delta) :
    extractBytesAligned A (embedRaw A ct bs) = some bs := by
  have hsm : ∀ c ∈ encodeBytes A bs, c ∈ A.payload :=
    fun _ hc ↦ mem_payload_of_mem_encodeBytes hc
  rw [extractBytesAligned, embedRaw, extractRawAligned_insertCyclic hsm hclean]
  have htake : (encodeBytes A bs).take (ct.count A.delta - 1) = encodeBytes A bs := by
    apply List.take_of_length_le
    rw [length_encodeBytes]
    omega
  rw [htake, decodeBytes_encodeBytes]

/-- Exact raw round-trip correctness also holds for `extractBytesLiteral` on unmodified text. -/
theorem extractBytesLiteral_embedRaw {A : Alphabet} {ct : List Char} {bs : List Byte}
    (hclean : ∀ c ∈ ct, c ∉ A.fullSet)
    (hcap : digitsPerByte A.base * bs.length + 1 ≤ ct.count A.delta) :
    extractBytesLiteral A (embedRaw A ct bs) = some bs := by
  have hsm : ∀ c ∈ encodeBytes A bs, c ∈ A.payload :=
    fun _ hc ↦ mem_payload_of_mem_encodeBytes hc
  rw [extractBytesLiteral, embedRaw, extractRawLiteral_insertCyclic hsm hclean]
  have htake : (encodeBytes A bs).take (ct.count A.delta - 1) = encodeBytes A bs := by
    apply List.take_of_length_le
    rw [length_encodeBytes]
    omega
  rw [htake, decodeBytes_encodeBytes]

/-- Main tagged round-trip correctness theorem (`Ext(Emb(CT, SM_bytes, θ)) = some SM_bytes`):
holds for any modular `TagCodec` whenever `ct` is clean and contains at least
`digitsPerByte A.base * (tc.applyTag θ bs).length + 1` spaces. -/
theorem extractWithTag_embedWithTag {Θ : Type*} {A : Alphabet} (tc : TagCodec Θ)
    {ct : List Char} {bs : List Byte} {θ : Θ}
    (hclean : ∀ c ∈ ct, c ∉ A.fullSet)
    (hcap : digitsPerByte A.base * (tc.applyTag θ bs).length + 1 ≤ ct.count A.delta) :
    extractWithTag A tc (embedWithTag A tc ct bs θ) = some bs := by
  rw [extractWithTag, embedWithTag, extractBytesAligned_embedRaw hclean hcap]
  exact tc.analyze_apply θ bs

/-- Specialization of round-trip correctness to the default 1-byte `InnamarkTag`
(`main.tex:408`): requires `digitsPerByte A.base * (bs.length + 1) + 1 ≤ ct.count A.delta`
(i.e. `4 * bs.length + 5` spaces for `innamarkAlphabet`). -/
theorem extractDefault_embedDefault {A : Alphabet} {ct : List Char} {bs : List Byte}
    (hclean : ∀ c ∈ ct, c ∉ A.fullSet)
    (hcap : digitsPerByte A.base * (bs.length + 1) + 1 ≤ ct.count A.delta) :
    extractDefault A (embedDefault A ct bs) = some bs :=
  extractWithTag_embedWithTag defaultTagCodec hclean hcap

/-- Blindness property (`main.tex:186, 189`): extraction depends solely on the watermarked text
and requires no knowledge of the original cover text; embedding the same message into any two
sufficiently long clean cover texts produces identical extraction outputs. -/
theorem extractBytesAligned_blind {A : Alphabet} {ct₁ ct₂ : List Char} {bs : List Byte}
    (hclean₁ : ∀ c ∈ ct₁, c ∉ A.fullSet) (hclean₂ : ∀ c ∈ ct₂, c ∉ A.fullSet)
    (hcap₁ : digitsPerByte A.base * bs.length + 1 ≤ ct₁.count A.delta)
    (hcap₂ : digitsPerByte A.base * bs.length + 1 ≤ ct₂.count A.delta) :
    extractBytesAligned A (embedRaw A ct₁ bs) = extractBytesAligned A (embedRaw A ct₂ bs) := by
  rw [extractBytesAligned_embedRaw hclean₁ hcap₁, extractBytesAligned_embedRaw hclean₂ hcap₂]

/-! ### Formalization-Note Concrete Counterexamples -/

/-- Counterexample for Discrepancy #1 (`main.tex:365-366` vs `main.tex:120, 571, 611`): on the
13-character clean cover text `['a', ' ', 'b', ' ', 'c', ' ', 'd', ' ', 'e', ' ', 'f', ' ', 'g']`
(6 spaces) and the 1-byte secret message `"J"` (`0x4A = 74`, `|SM_H| = 4`), literal Algorithm 1
drops the 6th space and outputs 12 characters (`12 < 13`), whereas repaired `insertCyclic`
preserves all 13 characters. -/
theorem insertLiteral_length_lt_counterexample :
    let ct : List Char := ['a', ' ', 'b', ' ', 'c', ' ', 'd', ' ', 'e', ' ', 'f', ' ', 'g']
    let smH := encodeBytes innamarkAlphabet [⟨74, by decide⟩]
    (insertLiteral innamarkAlphabet smH ct).length = 12 ∧
    (insertLiteral innamarkAlphabet smH ct).length < ct.length ∧
    (insertCyclic innamarkAlphabet smH ct).length = ct.length := by
  intro ct smH
  have hsm_len : smH.length = 4 := by
    simp [smH, length_encodeBytes, innamarkAlphabet_base, digitsPerByte_four]
  have hct_len : ct.length = 13 := rfl
  have hcnt : ct.count innamarkAlphabet.delta = 6 := by decide
  have hlit := length_insertLiteral innamarkAlphabet smH ct
  rw [hsm_len, hct_len, hcnt] at hlit
  refine ⟨by omega, by omega, length_insertCyclic innamarkAlphabet smH ct⟩

/-- Counterexample for Discrepancy #2 (Equation (2) off-by-one, `main.tex:392`): on the clean
cover text `['a', ' ', 'b', ' ', 'c', ' ', 'd', ' ', 'e']` with 4 spaces and 1-byte secret
message `"J"` (`|SM_H| = 4`), Equation (2) is satisfied (`count(δ, ct) = 4 ≥ 4 = |SM_H|`), yet
BOTH literal Algorithm 1 and repaired cyclic Algorithm 1 embed only $\phi$ plus the first 3 of 4
payload symbols, so extraction fails (`none`). -/
theorem eq2_insufficient_counterexample :
    let ct : List Char := ['a', ' ', 'b', ' ', 'c', ' ', 'd', ' ', 'e']
    let bs : List Byte := [⟨74, by decide⟩]
    let smH := encodeBytes innamarkAlphabet bs
    ct.count innamarkAlphabet.delta ≥ smH.length ∧
    extractBytesLiteral innamarkAlphabet (insertLiteral innamarkAlphabet smH ct) = none ∧
    extractBytesAligned innamarkAlphabet (embedRaw innamarkAlphabet ct bs) = none := by
  intro ct bs smH
  have hsm_len : smH.length = 4 := by
    simp [smH, bs, length_encodeBytes, innamarkAlphabet_base, digitsPerByte_four]
  have hcnt : ct.count innamarkAlphabet.delta = 4 := by decide
  have hclean : ∀ c ∈ ct, c ∉ innamarkAlphabet.fullSet := by
    intro c hc
    apply not_mem_innamarkAlphabet_fullSet_of_lt
    have hall : ct.all (fun ch ↦ decide (ch.toNat < 0x2004)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hall c hc)
  have hsm_pay : ∀ c ∈ smH, c ∈ innamarkAlphabet.payload :=
    fun _ hc ↦ mem_payload_of_mem_encodeBytes hc
  have hlit_eq : insertLiteral innamarkAlphabet smH ct = insertCyclic innamarkAlphabet smH ct :=
    insertLiteral_eq_insertCyclic_of_count_le (by omega)
  have hnot_some : ∀ {ws : List Char}, ws.length = 3 →
      decodeBytes innamarkAlphabet ws = none := by
    intro ws hws
    cases h : decodeBytes innamarkAlphabet ws with
    | none => rfl
    | some res =>
      have hlen := length_eq_of_decodeBytes_eq_some h
      rw [innamarkAlphabet_base, digitsPerByte_four] at hlen
      omega
  refine ⟨by omega, ?_, ?_⟩
  · rw [extractBytesLiteral, hlit_eq, extractRawLiteral_insertCyclic hsm_pay hclean]
    apply hnot_some
    rw [List.length_take, hcnt, hsm_len]
    decide
  · rw [extractBytesAligned, embedRaw, extractRawAligned_insertCyclic hsm_pay hclean]
    apply hnot_some
    rw [List.length_take, hcnt, hsm_len]
    decide

/-- Counterexample for Discrepancy #3 (Algorithm 2 start-alignment, `main.tex:419` vs
`main.tex:439-447`): embedding `"J"` (`0x4A = 74`) twice into
`['a', ' ', 'b', ' ', 'c', ' ', 'd', ' ', 'e', ' ', 'f', ' ', 'g', ' ', 'h', ' ', 'i', ' ', 'j',
' ', 'k']` (10 spaces) and deleting the opening prefix `['a', ' ', 'b']` (which removes the first
separator $\phi$) leaves the second copy completely intact; `extractBytesAligned` recovers
`some [74]` from copy 2, whereas literal `extractBytesLiteral` stops at copy 2's opening $\phi$
and returns `none` (having collected only the 4-character or 3-character tail of copy 1). -/
theorem extractRawLiteral_prefix_crop_counterexample :
    let ct : List Char :=
      ['a', ' ', 'b', ' ', 'c', ' ', 'd', ' ', 'e', ' ', 'f', ' ', 'g', ' ', 'h', ' ', 'i', ' ',
       'j', ' ', 'k']
    let bs : List Byte := [⟨74, by decide⟩]
    let cropped := (embedRaw innamarkAlphabet ct bs).drop 4
    extractBytesAligned innamarkAlphabet cropped = some bs ∧
    extractBytesLiteral innamarkAlphabet cropped = none := by
  intro ct bs cropped
  have hsm_pay : ∀ c ∈ encodeBytes innamarkAlphabet bs, c ∈ innamarkAlphabet.payload :=
    fun _ hc ↦ mem_payload_of_mem_encodeBytes hc
  have hsm_len : (encodeBytes innamarkAlphabet bs).length = 4 := by
    simp [bs, length_encodeBytes, innamarkAlphabet_base, digitsPerByte_four]
  have hsplit : ct = ['a', ' ', 'b', ' '] ++
      ['c', ' ', 'd', ' ', 'e', ' ', 'f', ' ', 'g', ' ', 'h', ' ', 'i', ' ', 'j', ' ', 'k'] := rfl
  set suf : List Char :=
    ['c', ' ', 'd', ' ', 'e', ' ', 'f', ' ', 'g', ' ', 'h', ' ', 'i', ' ', 'j', ' ', 'k']
  have hcnt_pre : (['a', ' ', 'b', ' '] : List Char).count innamarkAlphabet.delta = 2 := by decide
  have hcnt_suf : suf.count innamarkAlphabet.delta = 8 := by decide
  have hsuf_clean : ∀ c ∈ suf, c ∉ innamarkAlphabet.fullSet := by
    intro c hc
    apply not_mem_innamarkAlphabet_fullSet_of_lt
    have hall : suf.all (fun ch ↦ decide (ch.toNat < 0x2004)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hall c hc)
  have hcrop_eq :
      cropped = insertCyclicAux innamarkAlphabet (encodeBytes innamarkAlphabet bs) 2 suf := by
    dsimp only [cropped, embedRaw, insertCyclic]
    rw [hsplit, insertCyclicAux_append, List.drop_left' (by simp [length_insertCyclicAux]),
      Nat.zero_add, hcnt_pre]
  have hfilt : cropped.filter (fun c ↦ decide (c ∈ innamarkAlphabet.fullSet)) =
      periodicFrame innamarkAlphabet (encodeBytes innamarkAlphabet bs) 2 8 := by
    rw [hcrop_eq, filter_fullSet_insertCyclicAux hsm_pay 2 hsuf_clean, hcnt_suf]
  have hper_split : periodicFrame innamarkAlphabet (encodeBytes innamarkAlphabet bs) 2 8 =
      (encodeBytes innamarkAlphabet bs).drop 1 ++
        periodicFrame innamarkAlphabet (encodeBytes innamarkAlphabet bs) 5 5 := by
    have h8 : (8 : ℕ) = 3 + 5 := rfl
    rw [h8, periodicFrame_add]
    congr 1
    have h3 : (3 : ℕ) = (encodeBytes innamarkAlphabet bs).length - 1 := by omega
    rw [h3, ← drop_periodicFrame innamarkAlphabet (encodeBytes innamarkAlphabet bs) 1
      (encodeBytes innamarkAlphabet bs).length 1, periodicFrame_one_length]
  have hper5 : periodicFrame innamarkAlphabet (encodeBytes innamarkAlphabet bs) 5 5 =
      periodicFrame innamarkAlphabet (encodeBytes innamarkAlphabet bs) 0 5 := by
    apply List.ext_getElem (by simp)
    intro i hi₁ hi₂
    rw [getElem_periodicFrame, getElem_periodicFrame]
    have hmod : (5 + i) % ((encodeBytes innamarkAlphabet bs).length + 1) =
        (0 + i) % ((encodeBytes innamarkAlphabet bs).length + 1) := by
      rw [hsm_len]; omega
    simp only [frameChar, hmod]
  have htail_pay : ∀ c ∈ (encodeBytes innamarkAlphabet bs).drop 1,
      c ∈ innamarkAlphabet.payload :=
    fun c hc ↦ hsm_pay c (List.mem_of_mem_drop hc)
  have htail_ne_phi : ∀ c ∈ (encodeBytes innamarkAlphabet bs).drop 1,
      decide (c ≠ innamarkAlphabet.phi) = true := by
    intro c hc
    rw [decide_eq_true_iff]
    intro hEq
    exact innamarkAlphabet.phi_not_mem_payload (hEq ▸ htail_pay c hc)
  have hdrop_tail :
      ((encodeBytes innamarkAlphabet bs).drop 1 ++
          periodicFrame innamarkAlphabet (encodeBytes innamarkAlphabet bs) 0 5).dropWhile
        (· ≠ innamarkAlphabet.phi) =
      (periodicFrame innamarkAlphabet (encodeBytes innamarkAlphabet bs) 0 5).dropWhile
        (· ≠ innamarkAlphabet.phi) := by
    have hdw : ∀ l₁ l₂ : List Char,
        (∀ c ∈ l₁, decide (c ≠ innamarkAlphabet.phi) = true) →
        (l₁ ++ l₂).dropWhile (· ≠ innamarkAlphabet.phi) =
          l₂.dropWhile (· ≠ innamarkAlphabet.phi) := by
      intro l₁ l₂ h1
      induction l₁ with
      | nil => rfl
      | cons a t ih =>
        rw [List.cons_append, List.dropWhile_cons, h1 a (by simp)]
        exact ih (fun x hx ↦ h1 x (by simp [hx]))
    exact hdw _ _ htail_ne_phi
  constructor
  · rw [extractBytesAligned]
    have hraw : extractRawAligned innamarkAlphabet cropped = encodeBytes innamarkAlphabet bs := by
      have hfilt5 : (periodicFrame innamarkAlphabet (encodeBytes innamarkAlphabet bs) 0 5).filter
          (fun c ↦ decide (c ∈ innamarkAlphabet.fullSet)) =
          periodicFrame innamarkAlphabet (encodeBytes innamarkAlphabet bs) 0 5 := by
        rw [List.filter_eq_self]
        intro c hc
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
        rw [getElem_periodicFrame]
        simp [frameChar_mem_fullSet hsm_pay]
      have halign : extractRawAligned innamarkAlphabet cropped =
          extractRawAligned innamarkAlphabet
            (periodicFrame innamarkAlphabet (encodeBytes innamarkAlphabet bs) 0 5) := by
        simp only [extractRawAligned, hfilt, hper_split, hper5, hdrop_tail, hfilt5]
      rw [halign, extractRawAligned_periodicFrame hsm_pay 5]
      exact List.take_of_length_le (by omega)
    rw [hraw, decodeBytes_encodeBytes]
  · rw [extractBytesLiteral]
    have hraw_lit : extractRawLiteral innamarkAlphabet cropped =
        (encodeBytes innamarkAlphabet bs).drop 1 := by
      rw [← extractRawLiteral_filter_fullSet, hfilt, hper_split, hper5, extractRawLiteral,
        extractRawLiteralAux_payload_append [] _ _ htail_pay, List.append_nil]
      have hne_tail : (encodeBytes innamarkAlphabet bs).tail ≠ [] := by
        intro hnil
        have hlen_t := congrArg List.length hnil
        rw [List.length_tail, hsm_len, List.length_nil] at hlen_t
        omega
      rw [periodicFrame, frameChar_zero]
      simp [extractRawLiteralAux, innamarkAlphabet.phi_mem_fullSet, hne_tail]
    rw [hraw_lit]
    cases h : decodeBytes innamarkAlphabet ((encodeBytes innamarkAlphabet bs).drop 1) with
    | none => rfl
    | some res =>
      have hlen := length_eq_of_decodeBytes_eq_some h
      rw [List.length_drop, hsm_len, innamarkAlphabet_base, digitsPerByte_four] at hlen
      omega

end Papers.arxiv_2502_12710
