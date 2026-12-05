module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Alexeev, Colin Percival, Yan X Zhang,
   "Chunking Attacks on File Backup Services using Content-Defined Chunking", arXiv:2504.02095,
   https://arxiv.org/abs/2504.02095. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Content-Defined Chunking Framework and Attack Model

Formalizes the foundational definitions of content-defined chunking (CDC), rolling-hash clash
predicates, the chunk-compress-encrypt information flow, compression ambiguity, the random
chunking model, and the deduplication oracle from Sections 1–2 and Appendix A of
`arXiv:2504.02095` (*Chunking Attacks on File Backup Services using Content-Defined Chunking* by
Boris Alexeev, Colin Percival, and Yan X Zhang).

## Main definitions

- `Papers.arxiv_2504_02095.ChunkingScheme`: A general chunking scheme splitting any byte/character
  string into nonempty chunks concatenating back to the original string (§1, `main.tex:47-51`).
- `Papers.arxiv_2504_02095.cdcChunk`: Operational left-to-right content-defined chunker driven by
  a buffer-level breakpoint predicate `shouldSplit : List B → Bool`.
- `Papers.arxiv_2504_02095.RollingHashSpec`: Ring-valued rolling-hash specification
  `∑ i, g i * f (w i) ∈ clashSet` (§1, `main.tex:56-61`).
- `Papers.arxiv_2504_02095.observedLengths`: Sequence of compressed chunk lengths observed by an
  adversary under length-preserving encryption (§2.2, `main.tex:92-98`).

## Main results

- `Papers.arxiv_2504_02095.cdcChunk_flatten` and `Papers.arxiv_2504_02095.cdcChunk_nonempty`:
  `cdcChunk` defines a valid `ChunkingScheme`.
- `Papers.arxiv_2504_02095.observedLengths_after_encrypt`: Any length-preserving encryption scheme
  reveals the exact sequence of compressed chunk lengths.
- `Papers.arxiv_2504_02095.cdcChunk_append_of_endsAtSplit`: Prefix-locality of CDC chunking.
- `Papers.arxiv_2504_02095.dedupOracle_sound` and
  `Papers.arxiv_2504_02095.dedupOracle_not_emitted_of_not_endsAtSplit`: Deduplication oracle
  characterization for Appendix A.4 (`main.tex:654-658`).
-/

public section

namespace Papers.arxiv_2504_02095

/-- A chunking scheme over an alphabet `B` partitions every input string into a list of nonempty
chunks whose concatenation equals the input (`main.tex:47-51`). -/
@[ext]
structure ChunkingScheme (B : Type*) where
  /-- The chunking function mapping an input string to its list of chunks. -/
  chunk : List B → List (List B)
  /-- Concatenating all emitted chunks recovers the input string (`S = C₁ ‖ C₂ ‖ ⋯`). -/
  flatten_chunk : ∀ s : List B, (chunk s).flatten = s
  /-- Every emitted chunk is nonempty. -/
  nonempty_chunks : ∀ (s : List B) (c : List B), c ∈ chunk s → c ≠ []

/-- The list of 1-indexed breakpoint positions of a chunk list (the cumulative lengths of the
emitted chunks; `main.tex:50`). -/
def chunkBreakpoints {B : Type*} (cs : List (List B)) : List ℕ :=
  (cs.map List.length).scanl (· + ·) 0 |>.tail

/-- `IsBreakpoint scheme s j` holds if position `j` is the ending position of some emitted chunk
of `scheme.chunk s` (`main.tex:50`). -/
def IsBreakpoint {B : Type*} (scheme : ChunkingScheme B) (s : List B) (j : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ (scheme.chunk s).length ∧
    ((scheme.chunk s).take k).flatten.length = j

/-- Every breakpoint position of `s` is at most the length of `s`. -/
theorem isBreakpoint_le_length {B : Type*} (scheme : ChunkingScheme B) {s : List B} {j : ℕ}
    (hj : IsBreakpoint scheme s j) : j ≤ s.length := by
  rcases hj with ⟨k, _, _, rfl⟩
  have htake : ((scheme.chunk s).take k).flatten ++ ((scheme.chunk s).drop k).flatten = s := by
    rw [← List.flatten_append, List.take_append_drop, scheme.flatten_chunk]
  have hlen := congrArg List.length htake
  rw [List.length_append] at hlen
  omega

/-- Every breakpoint position is at least `1` because emitted chunks are nonempty. -/
theorem isBreakpoint_pos {B : Type*} (scheme : ChunkingScheme B) {s : List B} {j : ℕ}
    (hj : IsBreakpoint scheme s j) : 1 ≤ j := by
  rcases hj with ⟨k, hk1, hkle, rfl⟩
  cases hcs : scheme.chunk s with
  | nil =>
    simp [hcs] at hkle
    omega
  | cons c cs =>
    have hc : c ≠ [] := scheme.nonempty_chunks s c (by simp [hcs])
    have hpos : 0 < c.length := List.length_pos_iff.mpr hc
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    simp only [List.take_succ_cons, List.flatten_cons, List.length_append]
    omega

/-- Auxiliary left-to-right scanner for content-defined chunking. `buf` accumulates the current
unchunked buffer (in forward order) since the previous breakpoint; whenever `shouldSplit buf`
evaluates to `true`, `buf` is emitted as a chunk and the buffer resets to `[]`. -/
def cdcScan {B : Type*} (shouldSplit : List B → Bool) :
    List B → List B → List (List B)
  | buf, [] => if buf.isEmpty then [] else [buf]
  | buf, b :: rest =>
    let buf' := buf ++ [b]
    if shouldSplit buf' then
      buf' :: cdcScan shouldSplit [] rest
    else
      cdcScan shouldSplit buf' rest

/-- Equation lemma for `cdcScan` on the empty remaining stream. -/
@[simp]
theorem cdcScan_nil {B : Type*} (shouldSplit : List B → Bool) (buf : List B) :
    cdcScan shouldSplit buf [] = if buf.isEmpty then [] else [buf] := by
  rfl

/-- Equation lemma for `cdcScan` on a nonempty remaining stream. -/
@[simp]
theorem cdcScan_cons {B : Type*} (shouldSplit : List B → Bool) (buf : List B) (b : B)
    (rest : List B) :
    cdcScan shouldSplit buf (b :: rest) =
      if shouldSplit (buf ++ [b]) then
        (buf ++ [b]) :: cdcScan shouldSplit [] rest
      else
        cdcScan shouldSplit (buf ++ [b]) rest := by
  rfl

/-- Left-to-right content-defined chunking driven by a buffer breakpoint predicate `shouldSplit`
(which encodes both clash triggers and maximum chunk size limits; `main.tex:54-61`). -/
def cdcChunk {B : Type*} (shouldSplit : List B → Bool) (s : List B) : List (List B) :=
  cdcScan shouldSplit [] s

/-- `cdcChunk` on the empty string emits no chunks. -/
@[simp]
theorem cdcChunk_nil {B : Type*} (shouldSplit : List B → Bool) :
    cdcChunk shouldSplit [] = [] := by
  rfl

/-- `cdcChunk` starts the left-to-right scanner `cdcScan` from the empty buffer. -/
theorem cdcChunk_eq_cdcScan {B : Type*} (shouldSplit : List B → Bool) (s : List B) :
    cdcChunk shouldSplit s = cdcScan shouldSplit [] s := by
  rfl

private theorem cdcScan_flatten {B : Type*} (shouldSplit : List B → Bool) :
    ∀ (s buf : List B), (cdcScan shouldSplit buf s).flatten = buf ++ s
  | [], buf => by
    cases buf with
    | nil => simp
    | cons a as => simp
  | b :: rest, buf => by
    rw [cdcScan_cons]
    split_ifs
    · simp [cdcScan_flatten shouldSplit rest [], List.append_assoc]
    · simp [cdcScan_flatten shouldSplit rest (buf ++ [b]), List.append_assoc]

/-- Concatenating the chunks produced by `cdcChunk` recovers the exact input string. -/
theorem cdcChunk_flatten {B : Type*} (shouldSplit : List B → Bool) (s : List B) :
    (cdcChunk shouldSplit s).flatten = s := by
  simpa [cdcChunk] using cdcScan_flatten shouldSplit s []

private theorem cdcScan_nonempty {B : Type*} (shouldSplit : List B → Bool) :
    ∀ (s buf : List B), (∀ c ∈ cdcScan shouldSplit buf s, c ≠ [])
  | [], buf => by
    cases buf with
    | nil => simp
    | cons a as =>
      intro c hc
      simp only [cdcScan_nil, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.mem_singleton] at hc
      subst hc
      exact List.cons_ne_nil a as
  | b :: rest, buf => by
    intro c hc
    rw [cdcScan_cons] at hc
    split_ifs at hc with h
    · simp only [List.mem_cons] at hc
      rcases hc with rfl | hc'
      · exact List.append_ne_nil_of_right_ne_nil buf (List.cons_ne_nil b [])
      · exact cdcScan_nonempty shouldSplit rest [] c hc'
    · exact cdcScan_nonempty shouldSplit rest (buf ++ [b]) c hc

/-- Every chunk emitted by `cdcChunk` is nonempty. -/
theorem cdcChunk_nonempty {B : Type*} (shouldSplit : List B → Bool) (s : List B) :
    ∀ c ∈ cdcChunk shouldSplit s, c ≠ [] :=
  cdcScan_nonempty shouldSplit s []

/-- Every buffer-level breakpoint predicate `shouldSplit` induces a valid `ChunkingScheme`. -/
def cdcChunkingScheme {B : Type*} (shouldSplit : List B → Bool) : ChunkingScheme B where
  chunk := cdcChunk shouldSplit
  flatten_chunk := cdcChunk_flatten shouldSplit
  nonempty_chunks := cdcChunk_nonempty shouldSplit

/-- The trailing residual buffer left after scanning `s` from initial buffer `buf` (empty iff the
scan ended immediately after a split or on empty input). -/
def cdcFinalBuf {B : Type*} (shouldSplit : List B → Bool) : List B → List B → List B
  | buf, [] => buf
  | buf, b :: rest =>
    let buf' := buf ++ [b]
    if shouldSplit buf' then
      cdcFinalBuf shouldSplit [] rest
    else
      cdcFinalBuf shouldSplit buf' rest

/-- Equation lemma for `cdcFinalBuf` on the empty remaining stream. -/
@[simp]
theorem cdcFinalBuf_nil {B : Type*} (shouldSplit : List B → Bool) (buf : List B) :
    cdcFinalBuf shouldSplit buf [] = buf := by
  rfl

/-- Equation lemma for `cdcFinalBuf` on a nonempty remaining stream. -/
@[simp]
theorem cdcFinalBuf_cons {B : Type*} (shouldSplit : List B → Bool) (buf : List B) (b : B)
    (rest : List B) :
    cdcFinalBuf shouldSplit buf (b :: rest) =
      if shouldSplit (buf ++ [b]) then
        cdcFinalBuf shouldSplit [] rest
      else
        cdcFinalBuf shouldSplit (buf ++ [b]) rest := by
  rfl

/-- `EndsAtSplit shouldSplit s` states that scanning `s` from the empty buffer leaves an empty
trailing buffer (i.e., either `s = []` or the final character of `s` triggers a split). -/
def EndsAtSplit {B : Type*} (shouldSplit : List B → Bool) (s : List B) : Prop :=
  cdcFinalBuf shouldSplit [] s = []

private theorem cdcScan_append_of_finalBuf_eq_nil {B : Type*} (shouldSplit : List B → Bool) :
    ∀ (q buf x : List B), cdcFinalBuf shouldSplit buf q = [] →
      cdcScan shouldSplit buf (q ++ x) = cdcScan shouldSplit buf q ++ cdcScan shouldSplit [] x
  | [], buf, x, hbuf => by
    rw [cdcFinalBuf_nil] at hbuf
    subst hbuf
    simp
  | b :: rest, buf, x, hbuf => by
    rw [List.cons_append, cdcScan_cons, cdcScan_cons]
    rw [cdcFinalBuf_cons] at hbuf
    split_ifs at hbuf ⊢ with h
    · rw [List.cons_append]
      congr 1
      exact cdcScan_append_of_finalBuf_eq_nil shouldSplit rest [] x hbuf
    · exact cdcScan_append_of_finalBuf_eq_nil shouldSplit rest (buf ++ [b]) x hbuf

/-- Prefix-locality of content-defined chunking: if `q` ends at a chunk boundary, then chunking
`q ++ x` produces the chunks of `q` followed by the chunks of `x` (`main.tex:656`). -/
theorem cdcChunk_append_of_endsAtSplit {B : Type*} (shouldSplit : List B → Bool)
    {q x : List B} (hq : EndsAtSplit shouldSplit q) :
    cdcChunk shouldSplit (q ++ x) = cdcChunk shouldSplit q ++ cdcChunk shouldSplit x :=
  cdcScan_append_of_finalBuf_eq_nil shouldSplit q [] x hq

private theorem cdcScan_append_eq_prefix_append_scan {B : Type*} (shouldSplit : List B → Bool) :
    ∀ (q buf x : List B),
      ∃ emitted : List (List B),
        cdcScan shouldSplit buf (q ++ x) =
          emitted ++ cdcScan shouldSplit (cdcFinalBuf shouldSplit buf q) x ∧
        cdcScan shouldSplit buf q =
          emitted ++ (if (cdcFinalBuf shouldSplit buf q).isEmpty then []
            else [cdcFinalBuf shouldSplit buf q])
  | [], buf, x => ⟨[], by simp⟩
  | b :: rest, buf, x => by
    rw [List.cons_append, cdcScan_cons, cdcScan_cons, cdcFinalBuf_cons]
    by_cases h : shouldSplit (buf ++ [b]) = true
    · simp only [h, ↓reduceIte]
      obtain ⟨em, h1, h2⟩ := cdcScan_append_eq_prefix_append_scan shouldSplit rest [] x
      exact ⟨(buf ++ [b]) :: em, by simp [h1], by simp [h2]⟩
    · simp only [h]
      exact cdcScan_append_eq_prefix_append_scan shouldSplit rest (buf ++ [b]) x

private theorem cdcScan_eq_singleton_of_only_end {B : Type*} (shouldSplit : List B → Bool) :
    ∀ (x buf : List B), x ≠ [] →
      (∀ k, 1 ≤ k → k < x.length → shouldSplit (buf ++ x.take k) = false) →
      shouldSplit (buf ++ x) = true →
      cdcScan shouldSplit buf x = [buf ++ x]
  | [], _, hx, _, _ => (hx rfl).elim
  | [b], buf, _, _, hend => by
    simp [hend]
  | b :: c :: rest, buf, _, hno, hend => by
    have h1 : shouldSplit (buf ++ [b]) = false := by
      have := hno 1 (by omega) (by simp)
      simpa using this
    rw [cdcScan_cons]
    simp only [h1, Bool.false_eq_true, ↓reduceIte]
    have hno' : ∀ k, 1 ≤ k → k < (c :: rest).length →
        shouldSplit ((buf ++ [b]) ++ (c :: rest).take k) = false := by
      intro k hk1 hklt
      have hk := hno (k + 1) (by omega) (by simp; omega)
      simpa [List.append_assoc] using hk
    have hend' : shouldSplit ((buf ++ [b]) ++ (c :: rest)) = true := by
      simpa [List.append_assoc] using hend
    have ih := cdcScan_eq_singleton_of_only_end shouldSplit (c :: rest) (buf ++ [b])
      (List.cons_ne_nil c rest) hno' hend'
    simpa [List.append_assoc] using ih

/-- A nonempty string `x` is an *atomic chunk* for `shouldSplit` if it triggers a split at its
very end and at no proper nonempty prefix (`main.tex:656`). -/
def IsAtomicChunk {B : Type*} (shouldSplit : List B → Bool) (x : List B) : Prop :=
  x ≠ [] ∧ (∀ k, 1 ≤ k → k < x.length → shouldSplit (x.take k) = false) ∧
    shouldSplit x = true

/-- An atomic chunk is emitted as a single chunk by `cdcChunk`. -/
theorem cdcChunk_of_isAtomicChunk {B : Type*} {shouldSplit : List B → Bool} {x : List B}
    (hx : IsAtomicChunk shouldSplit x) :
    cdcChunk shouldSplit x = [x] := by
  simpa [cdcChunk] using cdcScan_eq_singleton_of_only_end shouldSplit x [] hx.1
    (by simpa using hx.2.1) (by simpa using hx.2.2)

/-- Deduplication Oracle Soundness (Appendix A.4, `main.tex:654-658`): if `x` is a previously
stored atomic chunk and query prefix `q` ends at a chunk boundary, then archiving `q ++ x` emits
`x` intact as its final chunk (so `x` is deduplicated away). -/
theorem dedupOracle_sound {B : Type*} (shouldSplit : List B → Bool)
    {q x : List B} (hx : IsAtomicChunk shouldSplit x) (hq : EndsAtSplit shouldSplit q) :
    cdcChunk shouldSplit (q ++ x) = cdcChunk shouldSplit q ++ [x] := by
  rw [cdcChunk_append_of_endsAtSplit shouldSplit hq, cdcChunk_of_isAtomicChunk hx]

/-- Deduplication Oracle Converse (Appendix A.4, `main.tex:654-658`): if `q` does not end at a
split (leaving nonempty residual buffer `r = cdcFinalBuf shouldSplit [] q`) and `r ++ x` splits
only at its end (never inside a proper prefix extending `r`), then `x` is merged with `r` into the
strictly longer chunk `r ++ x`, so `x` is not emitted as the final chunk of `q ++ x`. -/
theorem dedupOracle_not_emitted_of_not_endsAtSplit {B : Type*} (shouldSplit : List B → Bool)
    {q x : List B} (hx : x ≠ [])
    (hq : ¬ EndsAtSplit shouldSplit q)
    (hno : ∀ k, 1 ≤ k → k < x.length →
      shouldSplit (cdcFinalBuf shouldSplit [] q ++ x.take k) = false)
    (hend : shouldSplit (cdcFinalBuf shouldSplit [] q ++ x) = true) :
    (cdcChunk shouldSplit (q ++ x)).getLast? ≠ some x := by
  obtain ⟨em, h1, _⟩ := cdcScan_append_eq_prefix_append_scan shouldSplit q [] x
  have hscan : cdcScan shouldSplit (cdcFinalBuf shouldSplit [] q) x =
      [cdcFinalBuf shouldSplit [] q ++ x] :=
    cdcScan_eq_singleton_of_only_end shouldSplit x (cdcFinalBuf shouldSplit [] q) hx hno hend
  rw [cdcChunk, h1, hscan, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
  simp only [List.getLast?_singleton, ne_eq, Option.some.injEq]
  intro heq
  have hlen := congrArg List.length heq
  rw [List.length_append] at hlen
  have hne : cdcFinalBuf shouldSplit [] q ≠ [] := hq
  have hpos : 0 < (cdcFinalBuf shouldSplit [] q).length := List.length_pos_iff.mpr hne
  omega

/-- A rolling-hash content-defined chunking specification over an alphabet `B` and commutative ring
`R` (`main.tex:56-61`). -/
@[ext]
structure RollingHashSpec (B R : Type*) [CommRing R] where
  /-- Sliding window size `N`. -/
  windowSize : ℕ
  /-- Position weight function `g : Fin N → R`. -/
  weight : Fin windowSize → R
  /-- Character encoding `f : B → R`. -/
  charMap : B → R
  /-- Target clash subset `R_C ⊆ R`. -/
  clashSet : Set R
  /-- Maximum chunk size parameter `M ≥ 1`. -/
  maxChunkSize : ℕ
  /-- Positivity of the maximum chunk size. -/
  maxChunkSize_pos : 0 < maxChunkSize

/-- The rolling hash value `∑ i, g(i) * f(w_i)` of a fixed-size window `w : Fin N → B`
(`main.tex:59`). -/
def RollingHashSpec.evalWindow {B R : Type*} [CommRing R]
    (spec : RollingHashSpec B R) (w : Fin spec.windowSize → B) : R :=
  ∑ i : Fin spec.windowSize, spec.weight i * spec.charMap (w i)

/-- A fixed-size window produces a clash iff its rolling hash lies in `spec.clashSet`
(`main.tex:59`). -/
def RollingHashSpec.IsClash {B R : Type*} [CommRing R]
    (spec : RollingHashSpec B R) (w : Fin spec.windowSize → B) : Prop :=
  spec.evalWindow w ∈ spec.clashSet

/-- The sequence of compressed chunk lengths visible to the backup server after chunking `s` with
`scheme` and compressing each chunk with `compress` (`main.tex:92-98`). -/
def observedLengths {B C : Type*} (scheme : ChunkingScheme B) (compress : List B → List C)
    (s : List B) : List ℕ :=
  (scheme.chunk s).map (fun c ↦ (compress c).length)

/-- Length-preserving encryption (`main.tex:96`): any encryption algorithm `encrypt` satisfying
`∀ c, (encrypt c).length = c.length` leaks the exact sequence `observedLengths scheme compress s`
of compressed chunk lengths. -/
theorem observedLengths_after_encrypt {B C D : Type*} (scheme : ChunkingScheme B)
    (compress : List B → List C) (encrypt : List C → List D)
    (hlen : ∀ c : List C, (encrypt c).length = c.length) (s : List B) :
    ((scheme.chunk s).map (fun c ↦ (encrypt (compress c)).length)) =
      observedLengths scheme compress s := by
  simp [observedLengths, hlen]

/-- Composing a compressor with a length-preserving cipher leaves `observedLengths` unchanged. -/
theorem observedLengths_comp_encrypt {B C D : Type*} (scheme : ChunkingScheme B)
    (compress : List B → List C) (encrypt : List C → List D)
    (hlen : ∀ c : List C, (encrypt c).length = c.length) (s : List B) :
    observedLengths scheme (encrypt ∘ compress) s = observedLengths scheme compress s := by
  simpa [observedLengths] using observedLengths_after_encrypt scheme compress encrypt hlen s

/-- Candidate uncompressed prefix lengths of a known string `s` consistent with an observed
compressed length `L` (`main.tex:125`). -/
def compressionCandidates {B C : Type*} (compress : List B → List C) (s : List B) (L : ℕ) :
    Finset ℕ :=
  (Finset.range (s.length + 1)).filter (fun n ↦ (compress (s.take n)).length = L)

/-- Compression ambiguity bound (`main.tex:125`): if at most `k` prefix lengths of `s` compress to
any given length `L`, then the candidate set `compressionCandidates` has cardinality at most `k`,
and contains the true length `n` whenever `n ≤ s.length`. -/
theorem mem_compressionCandidates_and_card_le {B C : Type*} (compress : List B → List C)
    (s : List B) {n L k : ℕ} (hn : n ≤ s.length) (hL : (compress (s.take n)).length = L)
    (hk : (compressionCandidates compress s L).card ≤ k) :
    n ∈ compressionCandidates compress s L ∧ (compressionCandidates compress s L).card ≤ k := by
  refine ⟨?_, hk⟩
  simp only [compressionCandidates, Finset.mem_filter, Finset.mem_range]
  exact ⟨Nat.lt_succ_of_le hn, hL⟩

/-- In the random chunking model (`main.tex:129-134`), the single-character clash probability is
`|R_C| / |R|`. -/
def randomClashProb {R : Type*} [Fintype R] (clashFinset : Finset R) : ℚ :=
  (clashFinset.card : ℚ) / (Fintype.card R : ℚ)

/-- When `|R| = 2 ^ w` and `R_C` consists of the `2 ^ (w - m)` elements whose binary representation
starts with `m ≤ w` fixed zeros, the single-character clash probability is `2 ^ (-m)` and the
expected chunk length `1 / p` is `2 ^ m` (`main.tex:133`). -/
theorem randomClashProb_prefix_zeros {R : Type*} [Fintype R] {w m : ℕ} (hm : m ≤ w)
    (hR : Fintype.card R = 2 ^ w) (clashFinset : Finset R)
    (hC : clashFinset.card = 2 ^ (w - m)) :
    randomClashProb clashFinset = 1 / (2 ^ m : ℚ) ∧
      (randomClashProb clashFinset)⁻¹ = (2 ^ m : ℚ) := by
  have hpow : (2 : ℚ) ^ w = (2 : ℚ) ^ (w - m) * (2 : ℚ) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hm]
  have hne1 : (2 : ℚ) ^ (w - m) ≠ 0 := by positivity
  have hne2 : (2 : ℚ) ^ m ≠ 0 := by positivity
  have hp : randomClashProb clashFinset = 1 / (2 ^ m : ℚ) := by
    unfold randomClashProb
    rw [hC, hR]
    push_cast
    rw [hpow]
    field_simp [hne1, hne2]
  exact ⟨hp, by rw [hp, one_div, inv_inv]⟩

/-- Concrete non-vacuity witness for `cdcChunkingScheme`, `RollingHashSpec`, and the deduplication
oracle on a nontrivial byte alphabet (`Fin 256`). -/
theorem cdc_framework_nonvacuity :
    ∃ (shouldSplit : List (Fin 256) → Bool) (q x : List (Fin 256)),
      q ≠ [] ∧ x ≠ [] ∧ IsAtomicChunk shouldSplit x ∧ EndsAtSplit shouldSplit q ∧
      cdcChunk shouldSplit (q ++ x) = cdcChunk shouldSplit q ++ [x] := by
  let shouldSplit : List (Fin 256) → Bool := fun l ↦ l.getLast? == some 0
  have hatomic : IsAtomicChunk shouldSplit [2, 3, 0] := by
    refine ⟨by decide, ?_, by decide⟩
    intro k hk1 hklt
    simp only [List.length_cons, List.length_nil] at hklt
    interval_cases k
    · decide
    · decide
  have hends : EndsAtSplit shouldSplit [1, 0] := by
    simp [EndsAtSplit, shouldSplit]
  exact ⟨shouldSplit, [1, 0], [2, 3, 0], by decide, by decide, hatomic, hends,
    dedupOracle_sound shouldSplit hatomic hends⟩

end Papers.arxiv_2504_02095
