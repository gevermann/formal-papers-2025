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

public import Papers.arxiv_2502_12544.Defs
import Mathlib.Data.List.GetD

/-!
# Audio Steganography Mixing Algorithm — Correctness, Capacity, Deletion & Discrepancies

Formal proofs of the core algorithmic properties from Section 4 of Sachith Dassanayaka,
*"Mixing Algorithm for Extending the Tiers of the Unapparent Information Send through the Audio
Streams"* (`arXiv:2502.12544`), together with formal counterexample theorems documenting exact
index-bound and deletion-range discrepancies in the Section 4 prose and summary pseudocode.

## Main results

* `Papers.arxiv_2502_12544.extractRegular_embedRegular`,
  `Papers.arxiv_2502_12544.extractExcessive_embedExcessive`,
  `Papers.arxiv_2502_12544.extract_embed`: exact round-trip invertibility of Regular, Excessive,
  and mode-dispatched embedding and extraction.
* `Papers.arxiv_2502_12544.excessiveAdmissible_of_regularAdmissible`,
  `Papers.arxiv_2502_12544.excessive_capacity_tier_extension`,
  `Papers.arxiv_2502_12544.mode_selection_trichotomy`: capacity tier extension proving that
  Excessive mode more than doubles the Regular-mode payload tier plus metadata-overhead savings.
* `Papers.arxiv_2502_12544.embedRegular_eq_self_of_bits_match`: zero-modification optimality when
  all target carrier bits already agree with the embedded bits.
* `Papers.arxiv_2502_12544.removeRegular_embedRegular_clears_metadata_and_payload`,
  `Papers.arxiv_2502_12544.removeExcessive_embedExcessive_preserves_m2`: formal behavior of the
  Regular and Excessive message-removal procedures.
* `Papers.arxiv_2502_12544.counterexample_regular_R2_capacity`,
  `Papers.arxiv_2502_12544.counterexample_regular_even_m2_endpoint`,
  `Papers.arxiv_2502_12544.counterexample_regular_odd_endpoints`,
  `Papers.arxiv_2502_12544.counterexample_regular_prose_missing_offset`,
  `Papers.arxiv_2502_12544.counterexample_excessive_header_overlap`,
  `Papers.arxiv_2502_12544.counterexample_excessive_odd_m2_length`,
  `Papers.arxiv_2502_12544.counterexample_delete_regular_overflow`,
  `Papers.arxiv_2502_12544.counterexample_delete_excessive_literal_retains_m1`: compiling
  counterexamples for the Section 4 source discrepancies documented in `README.md`.
-/

public section

namespace Papers.arxiv_2502_12544

open Cslib.Crypto Cslib.BitString

/-! ### Round-trip invertibility of Regular and Excessive embedding (Sections 4.1–4.2) -/

private theorem regular_m1_bound {H m k : ℕ} (hk : k < 8 * splitLen₁ m) :
    H + 41 + 2 * k < regularMinCarrierLen H m := by
  rw [regularMinCarrierLen_eq_add]
  by_cases hm0 : m = 0
  · subst hm0
    have h1 : splitLen₁ 0 = 0 := by rw [splitLen₁_of_even (by omega)]
    rw [h1] at hk; omega
  · by_cases heven : m % 2 = 0
    · rw [splitLen₁_of_even heven] at hk
      rw [regularPayloadSpan_of_even heven]
      omega
    · have hodd : m % 2 = 1 := by omega
      rw [splitLen₁_of_odd hodd] at hk
      rw [regularPayloadSpan_of_odd hodd]
      omega

private theorem regular_m2_bound {H m k : ℕ} (hk : k < 8 * splitLen₂ m) :
    H + 41 + 2 * k + 1 < regularMinCarrierLen H m := by
  rw [regularMinCarrierLen_eq_add]
  rw [splitLen₂_eq_div_two] at hk
  by_cases heven : m % 2 = 0
  · rw [regularPayloadSpan_of_even heven]; omega
  · have hodd : m % 2 = 1 := by omega
    rw [regularPayloadSpan_of_odd hodd]; omega

private theorem map_range_eq_bytesToBitsBE (X : List Byte) (f : ℕ → Bool)
    (hf : ∀ k < 8 * X.length, f k = (bytesToBitsBE X).getD k false) :
    (List.range (8 * X.length)).map f = bytesToBitsBE X := by
  apply List.ext_getElem (by simp)
  intro k hk _
  have hk' : k < 8 * X.length := by
    simp only [List.length_map, List.length_range] at hk; exact hk
  have hbl : k < (bytesToBitsBE X).length := by simp [hk']
  simp only [List.getElem_map, List.getElem_range, hf k hk', List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hbl, Option.getD_some]

private theorem reassemble_split_bytes (ct : List Byte) (b1 b2 : List Bool)
    (hb1 : b1 = bytesToBitsBE (splitMessage ct).1)
    (hb2 : b2 = bytesToBitsBE (splitMessage ct).2) :
    (bitsToFixedBytesBE (splitLen₁ ct.length) b1).toList ++
      (bitsToFixedBytesBE (splitLen₂ ct.length) b2).toList = ct := by
  rw [hb1, hb2, ← length_splitMessage_fst, ← length_splitMessage_snd,
    bitsToFixedBytesBE_bytesToBitsBE, bitsToFixedBytesBE_bytesToBitsBE, splitMessage_append]

/-- Regular Type extraction exactly inverts Regular Type embedding under the tight minimum
carrier-length bound and 4-byte size bound (`ct.length < 2 ^ 32`) (Sections 4.1.1 & 4.2.1). -/
theorem extractRegular_embedRegular {H : ℕ} {cover : List Byte} {fmt : Byte} {ct : List Byte}
    (hmin : regularMinCarrierLen H ct.length ≤ cover.length) (hsize : ct.length < 2 ^ 32) :
    extractRegular H (embedRegular H cover fmt ct) = some (fmt, ct) := by
  have hres : regularReserved H ≤ cover.length :=
    le_trans (regularReserved_le_minCarrierLen H ct.length) hmin
  have hres' : regularReserved H ≤ (embedRegular H cover fmt ct).length := by
    rw [length_embedRegular]; exact hres
  have hread : readRegularSize H (embedRegular H cover fmt ct) = ct.length :=
    readRegularSize_embedRegular hres hsize
  have hmin' : regularMinCarrierLen H (readRegularSize H (embedRegular H cover fmt ct)) ≤
      (embedRegular H cover fmt ct).length := by
    rw [hread, length_embedRegular]; exact hmin
  rw [extractRegular_eq_some hres' hmin', hread]
  have hfmt : ((List.range 8).map fun j =>
      getLsb ((embedRegular H cover fmt ct).getD (H + 1 + j) 0)) = byteBitsBE fmt := by
    apply List.ext_getElem (by simp [byteBitsBE, length_binaryWord fmt.isLt])
    intro j hj _
    have hj8 : j < 8 := by simp only [List.length_map, List.length_range] at hj; exact hj
    have hcov : H + 1 + j < cover.length := by
      rw [regularReserved_eq_add] at hres; omega
    have hemb : H + 1 + j < (embedRegular H cover fmt ct).length := by
      rw [length_embedRegular]; exact hcov
    have hfl : j < (byteBitsBE fmt).length := by
      rw [byteBitsBE, length_binaryWord fmt.isLt]; exact hj8
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hemb, Option.getD_some, embedRegular_getElem_fmt hj8 hcov,
      getLsb_setLsb, List.getElem?_eq_getElem hfl]
  have ha1 : ((List.range (8 * splitLen₁ ct.length)).map fun k =>
      getLsb ((embedRegular H cover fmt ct).getD (H + 41 + 2 * k) 0)) =
      bytesToBitsBE (splitMessage ct).1 := by
    rw [← length_splitMessage_fst]
    refine map_range_eq_bytesToBitsBE (splitMessage ct).1 _ fun k hk => ?_
    rw [length_splitMessage_fst] at hk
    have hcov : H + 41 + 2 * k < cover.length := lt_of_lt_of_le (regular_m1_bound hk) hmin
    have hemb : H + 41 + 2 * k < (embedRegular H cover fmt ct).length := by
      rw [length_embedRegular]; exact hcov
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hemb, Option.getD_some,
      embedRegular_getElem_m1 hk hcov, getLsb_setLsb]
  have ha2 : ((List.range (8 * splitLen₂ ct.length)).map fun k =>
      getLsb ((embedRegular H cover fmt ct).getD (H + 41 + 2 * k + 1) 0)) =
      bytesToBitsBE (splitMessage ct).2 := by
    rw [← length_splitMessage_snd]
    refine map_range_eq_bytesToBitsBE (splitMessage ct).2 _ fun k hk => ?_
    rw [length_splitMessage_snd] at hk
    have hcov : H + 41 + 2 * k + 1 < cover.length := lt_of_lt_of_le (regular_m2_bound hk) hmin
    have hemb : H + 41 + 2 * k + 1 < (embedRegular H cover fmt ct).length := by
      rw [length_embedRegular]; exact hcov
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hemb, Option.getD_some,
      embedRegular_getElem_m2 hk hcov, getLsb_setLsb]
  dsimp only
  rw [hfmt, byteOfBitsBE_byteBitsBE, reassemble_split_bytes ct _ _ ha1 ha2]

/-- Regular Type extraction inverts Regular Type embedding under the paper's Section 4.1
admissibility condition `(M - R₁) / 8 > m`. -/
theorem extractRegular_embedRegular_of_admissible {H : ℕ} {cover : List Byte} {fmt : Byte}
    {ct : List Byte} (hadm : regularAdmissible cover.length H ct.length)
    (hsize : ct.length < 2 ^ 32) :
    extractRegular H (embedRegular H cover fmt ct) = some (fmt, ct) :=
  extractRegular_embedRegular (regularMinCarrierLen_le_of_admissible hadm) hsize

/-- Excessive Type extraction exactly inverts Excessive Type embedding under the tight minimum
carrier-length bound and 4-byte size bound (`ct.length < 2 ^ 32`) (Sections 4.1.2 & 4.2.2). -/
theorem extractExcessive_embedExcessive {H : ℕ} {cover : List Byte} {fmt : Byte} {ct : List Byte}
    (hmin : excessiveMinCarrierLen H ct.length ≤ cover.length) (hsize : ct.length < 2 ^ 32) :
    extractExcessive H (embedExcessive H cover fmt ct) = some (fmt, ct) := by
  have hres : excessiveReserved H ≤ cover.length :=
    le_trans (excessiveReserved_le_minCarrierLen H ct.length) hmin
  have hres' : excessiveReserved H ≤ (embedExcessive H cover fmt ct).length := by
    rw [length_embedExcessive]; exact hres
  have hread : readExcessiveSize H (embedExcessive H cover fmt ct) = ct.length :=
    readExcessiveSize_embedExcessive hres hsize
  have hmin' : excessiveMinCarrierLen H (readExcessiveSize H (embedExcessive H cover fmt ct)) ≤
      (embedExcessive H cover fmt ct).length := by
    rw [hread, length_embedExcessive]; exact hmin
  rw [extractExcessive_eq_some hres' hmin', hread]
  have hfmt : (((List.range 4).map fun j =>
        getLsb ((embedExcessive H cover fmt ct).getD (H + 1 + j) 0)) ++
      ((List.range 4).map fun j =>
        getBit7 ((embedExcessive H cover fmt ct).getD (H + 1 + j) 0))) = byteBitsBE fmt := by
    apply List.ext_getElem (by simp [byteBitsBE, length_binaryWord fmt.isLt])
    intro j hj _
    have hj8 : j < 8 := by
      simp only [List.length_append, List.length_map, List.length_range] at hj
      omega
    have hfl : j < (byteBitsBE fmt).length := by
      rw [byteBitsBE, length_binaryWord fmt.isLt]; exact hj8
    by_cases h4 : j < 4
    · have hcov : H + 1 + j < cover.length := by
        rw [excessiveReserved_eq_add] at hres; omega
      have hemb : H + 1 + j < (embedExcessive H cover fmt ct).length := by
        rw [length_embedExcessive]; exact hcov
      rw [List.getElem_append_left (by simp [h4])]
      simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hemb, Option.getD_some, embedExcessive_getElem_fmt h4 hcov,
        getLsb_setBit7, getLsb_setLsb, List.getElem?_eq_getElem hfl]
    · have hj' : j - 4 < 4 := by omega
      have hcov : H + 1 + (j - 4) < cover.length := by
        rw [excessiveReserved_eq_add] at hres; omega
      have hemb : H + 1 + (j - 4) < (embedExcessive H cover fmt ct).length := by
        rw [length_embedExcessive]; exact hcov
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hemb, Option.getD_some,
        embedExcessive_getElem_fmt hj' hcov, getBit7_setBit7]
      have heq : j - 4 + 4 = j := by omega
      rw [heq, List.getElem?_eq_getElem hfl, Option.getD_some]
  have ha1 : ((List.range (8 * splitLen₁ ct.length)).map fun k =>
      getLsb ((embedExcessive H cover fmt ct).getD (H + 21 + k) 0)) =
      bytesToBitsBE (splitMessage ct).1 := by
    rw [← length_splitMessage_fst]
    refine map_range_eq_bytesToBitsBE (splitMessage ct).1 _ fun k hk => ?_
    rw [length_splitMessage_fst] at hk
    have hcov : H + 21 + k < cover.length := by
      rw [excessiveMinCarrierLen_eq_add, excessivePayloadSpan_eq_eight_mul] at hmin; omega
    have hemb : H + 21 + k < (embedExcessive H cover fmt ct).length := by
      rw [length_embedExcessive]; exact hcov
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hemb, Option.getD_some,
      getLsb_embedExcessive_payload hk hcov]
  have ha2 : ((List.range (8 * splitLen₂ ct.length)).map fun k =>
      getBit7 ((embedExcessive H cover fmt ct).getD (H + 21 + k) 0)) =
      bytesToBitsBE (splitMessage ct).2 := by
    rw [← length_splitMessage_snd]
    refine map_range_eq_bytesToBitsBE (splitMessage ct).2 _ fun k hk => ?_
    rw [length_splitMessage_snd] at hk
    have hk1 : k < 8 * splitLen₁ ct.length :=
      lt_of_lt_of_le hk (Nat.mul_le_mul_left 8 (splitLen₂_le_splitLen₁ ct.length))
    have hcov : H + 21 + k < cover.length := by
      rw [excessiveMinCarrierLen_eq_add, excessivePayloadSpan_eq_eight_mul] at hmin; omega
    have hemb : H + 21 + k < (embedExcessive H cover fmt ct).length := by
      rw [length_embedExcessive]; exact hcov
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hemb, Option.getD_some,
      getBit7_embedExcessive_payload hk hcov]
  dsimp only
  rw [hfmt, byteOfBitsBE_byteBitsBE, reassemble_split_bytes ct _ _ ha1 ha2]

/-- Excessive Type extraction inverts Excessive Type embedding under the paper's Section 4.1 / 4.2
admissibility condition `(M - R₂) / 4 > m`. -/
theorem extractExcessive_embedExcessive_of_admissible {H : ℕ} {cover : List Byte} {fmt : Byte}
    {ct : List Byte} (hadm : excessiveAdmissible cover.length H ct.length)
    (hsize : ct.length < 2 ^ 32) :
    extractExcessive H (embedExcessive H cover fmt ct) = some (fmt, ct) :=
  extractExcessive_embedExcessive (excessiveMinCarrierLen_le_of_admissible hadm) hsize

/-- Unified mode-dispatched extraction (`extract`) exactly inverts unified embedding (`embed`) in
both Regular and Excessive modes (Sections 4.1 & 4.2). -/
theorem extract_embed {mode : HideMode} {H : ℕ} {cover : List Byte} {fmt : Byte} {ct : List Byte}
    (hmin : mode.minCarrierLen H ct.length ≤ cover.length) (hsize : ct.length < 2 ^ 32) :
    extract H (embed mode H cover fmt ct) = some (fmt, ct) := by
  cases mode with
  | regular =>
    simp only [HideMode.minCarrierLen_regular] at hmin
    have hH : H < cover.length := by
      have hres := le_trans (regularReserved_le_minCarrierLen H ct.length) hmin
      rw [regularReserved_eq_add] at hres; omega
    have hH' : H < (embedRegular H cover fmt ct).length := by
      rw [length_embedRegular]; exact hH
    have hbit : getLsb ((embedRegular H cover fmt ct)[H]'hH') = true := by
      rw [embedRegular_getElem_mode hH, getLsb_setLsb]
    rw [embed_regular, extract_of_getLsb_true hH' hbit]
    exact extractRegular_embedRegular hmin hsize
  | excessive =>
    simp only [HideMode.minCarrierLen_excessive] at hmin
    have hH : H < cover.length := by
      have hres := le_trans (excessiveReserved_le_minCarrierLen H ct.length) hmin
      rw [excessiveReserved_eq_add] at hres; omega
    have hH' : H < (embedExcessive H cover fmt ct).length := by
      rw [length_embedExcessive]; exact hH
    have hbit : getLsb ((embedExcessive H cover fmt ct)[H]'hH') = false := by
      rw [embedExcessive_getElem_mode hH, getLsb_setLsb]
    rw [embed_excessive, extract_of_getLsb_false hH' hbit]
    exact extractExcessive_embedExcessive hmin hsize

/-- Unified extraction inverts unified embedding under the paper's capacity admissibility
predicate `admissible mode cover.length H ct.length`. -/
theorem extract_embed_of_admissible {mode : HideMode} {H : ℕ} {cover : List Byte} {fmt : Byte}
    {ct : List Byte} (hadm : admissible mode cover.length H ct.length)
    (hsize : ct.length < 2 ^ 32) :
    extract H (embed mode H cover fmt ct) = some (fmt, ct) :=
  extract_embed (minCarrierLen_le_of_admissible hadm) hsize

/-! ### Capacity tier extension and mode-selection trichotomy (Section 4.1) -/

/-- Every message length admissible for Regular mode is also admissible for Excessive mode
(Section 4.1). -/
theorem excessiveAdmissible_of_regularAdmissible {M H m : ℕ} (h : regularAdmissible M H m) :
    excessiveAdmissible M H m := by
  rw [regularAdmissible_iff] at h
  rw [excessiveAdmissible_iff]
  omega

/-- Quantitative capacity tier extension: whenever the carrier accommodates Regular metadata
(`R₁ ≤ M`), Excessive mode's capacity threshold `(M - R₂) / 4` is at least twice Regular mode's
threshold `(M - R₁) / 8` plus `5` extra bytes gained from the 20-byte metadata reduction
(`R₁ - R₂ = 20 = 4 * 5`). -/
theorem excessive_capacity_tier_extension {M H : ℕ} (hM : regularReserved H ≤ M) :
    2 * ((M - regularReserved H) / 8) + 5 ≤ (M - excessiveReserved H) / 4 := by
  rw [regularReserved_eq_add] at hM ⊢
  rw [excessiveReserved_eq_add]
  omega

/-- Section 4.1 mode-selection trichotomy: for any carrier length `M`, header length `H`, and
message length `m`, exactly one of three regimes holds — both modes fit, only Excessive fits, or
neither mode fits. -/
theorem mode_selection_trichotomy (M H m : ℕ) :
    (regularAdmissible M H m ∧ excessiveAdmissible M H m) ∨
    (¬ regularAdmissible M H m ∧ excessiveAdmissible M H m) ∨
    (¬ regularAdmissible M H m ∧ ¬ excessiveAdmissible M H m) := by
  by_cases hr : regularAdmissible M H m
  · exact Or.inl ⟨hr, excessiveAdmissible_of_regularAdmissible hr⟩
  · by_cases he : excessiveAdmissible M H m
    · exact Or.inr (Or.inl ⟨hr, he⟩)
    · exact Or.inr (Or.inr ⟨hr, he⟩)

/-- For every header length `H` and message length `m`, Excessive mode strictly extends the
feasible carrier tier: there exists a carrier length `M` admitting Excessive mode but not Regular
mode. -/
theorem exists_only_excessive_admissible (H m : ℕ) :
    ∃ M : ℕ, excessiveAdmissible M H m ∧ ¬ regularAdmissible M H m := by
  refine ⟨H + 21 + 4 * (m + 1), ?_, ?_⟩
  · rw [excessiveAdmissible_iff]
  · rw [regularAdmissible_iff]; omega

/-! ### Conditional-write zero-modification optimality (Section 4.1, line 128) -/

/-- If every target LSB in the cover audio already matches the mode, format, size, and payload
bits written by `embedRegular`, then `embedRegular` returns the exact unmodified cover audio
(Section 4.1 conditional-write property). -/
theorem embedRegular_eq_self_of_bits_match {H : ℕ} {cover : List Byte} {fmt : Byte} {ct : List Byte}
    (hmode : ∀ h : H < cover.length, getLsb (cover[H]'h) = true)
    (hfmt : ∀ j < 8, ∀ h : H + 1 + j < cover.length,
      getLsb (cover[H + 1 + j]'h) = (byteBitsBE fmt).getD j false)
    (hsize : ∀ j < 32, ∀ h : H + 9 + j < cover.length,
      getLsb (cover[H + 9 + j]'h) = (encodeSizeBits ct.length).getD j false)
    (hm1 : ∀ k < 8 * splitLen₁ ct.length, ∀ h : H + 41 + 2 * k < cover.length,
      getLsb (cover[H + 41 + 2 * k]'h) = (bytesToBitsBE (splitMessage ct).1).getD k false)
    (hm2 : ∀ k < 8 * splitLen₂ ct.length, ∀ h : H + 41 + 2 * k + 1 < cover.length,
      getLsb (cover[H + 41 + 2 * k + 1]'h) = (bytesToBitsBE (splitMessage ct).2).getD k false) :
    embedRegular H cover fmt ct = cover := by
  apply List.ext_getElem (length_embedRegular H cover fmt ct)
  intro i hi hi'
  by_cases hH : i < H
  · exact embedRegular_getElem_of_lt hi' hH
  · by_cases heq : i = H
    · subst heq
      rw [embedRegular_getElem_mode hi', ← hmode hi', setLsb_getLsb]
    · by_cases h9 : i < H + 9
      · have hj : i - (H + 1) < 8 := by omega
        have hi_eq : H + 1 + (i - (H + 1)) = i := by omega
        have hcov : H + 1 + (i - (H + 1)) < cover.length := by omega
        have hstep := embedRegular_getElem_fmt (H := H) (cover := cover) (fmt := fmt) (ct := ct)
          hj hcov
        rw [← hfmt (i - (H + 1)) hj hcov, setLsb_getLsb] at hstep
        simpa only [hi_eq] using hstep
      · by_cases h41 : i < H + 41
        · have hj : i - (H + 9) < 32 := by omega
          have hi_eq : H + 9 + (i - (H + 9)) = i := by omega
          have hcov : H + 9 + (i - (H + 9)) < cover.length := by omega
          have hstep := embedRegular_getElem_size (H := H) (cover := cover) (fmt := fmt) (ct := ct)
            hj hcov
          rw [← hsize (i - (H + 9)) hj hcov, setLsb_getLsb] at hstep
          simpa only [hi_eq] using hstep
        · by_cases hge : regularMinCarrierLen H ct.length ≤ i
          · exact embedRegular_getElem_of_ge hi' hge
          · have hlt : i < regularMinCarrierLen H ct.length := by omega
            set off := i - (H + 41) with hoff
            by_cases heven : off % 2 = 0
            · have hk : off / 2 < 8 * splitLen₁ ct.length := by
                rw [regularMinCarrierLen_eq_add] at hlt
                by_cases hm0 : ct.length = 0
                · rw [hm0, regularPayloadSpan_zero] at hlt; omega
                · by_cases hme : ct.length % 2 = 0
                  · rw [regularPayloadSpan_of_even hme] at hlt
                    rw [splitLen₁_of_even hme]; omega
                  · have hmo : ct.length % 2 = 1 := by omega
                    rw [regularPayloadSpan_of_odd hmo] at hlt
                    rw [splitLen₁_of_odd hmo]; omega
              have hi_eq : H + 41 + 2 * (off / 2) = i := by omega
              have hcov : H + 41 + 2 * (off / 2) < cover.length := by omega
              have hstep := embedRegular_getElem_m1 (H := H) (cover := cover) (fmt := fmt)
                (ct := ct) hk hcov
              rw [← hm1 (off / 2) hk hcov, setLsb_getLsb] at hstep
              simpa only [hi_eq] using hstep
            · by_cases hk2 : off / 2 < 8 * splitLen₂ ct.length
              · have hi_eq : H + 41 + 2 * (off / 2) + 1 = i := by omega
                have hcov : H + 41 + 2 * (off / 2) + 1 < cover.length := by omega
                have hstep := embedRegular_getElem_m2 (H := H) (cover := cover) (fmt := fmt)
                  (ct := ct) hk2 hcov
                rw [← hm2 (off / 2) hk2 hcov, setLsb_getLsb] at hstep
                simpa only [hi_eq] using hstep
              · exact embedRegular_getElem_odd_gap hi' (by omega) (by omega) (by omega)

/-! ### Message removal / deletion theorems (Section 4.2, lines 159–164 & 238–245) -/

/-- Dispatched `remove` on a Regular-embedded stream invokes `removeRegular`. -/
theorem remove_embedRegular_eq {H : ℕ} {cover : List Byte} {fmt : Byte} {ct : List Byte}
    (hH : H < cover.length) :
    remove H (embedRegular H cover fmt ct) = removeRegular H (embedRegular H cover fmt ct) := by
  have hH' : H < (embedRegular H cover fmt ct).length := by rw [length_embedRegular]; exact hH
  have hbit : getLsb ((embedRegular H cover fmt ct)[H]'hH') = true := by
    rw [embedRegular_getElem_mode hH, getLsb_setLsb]
  exact remove_of_getLsb_true hH' hbit

/-- Dispatched `remove` on an Excessive-embedded stream invokes `removeExcessive`. -/
theorem remove_embedExcessive_eq {H : ℕ} {cover : List Byte} {fmt : Byte} {ct : List Byte}
    (hH : H < cover.length) :
    remove H (embedExcessive H cover fmt ct) =
      removeExcessive H (embedExcessive H cover fmt ct) := by
  have hH' : H < (embedExcessive H cover fmt ct).length := by rw [length_embedExcessive]; exact hH
  have hbit : getLsb ((embedExcessive H cover fmt ct)[H]'hH') = false := by
    rw [embedExcessive_getElem_mode hH, getLsb_setLsb]
  exact remove_of_getLsb_false hH' hbit

/-- Removing a Regular-embedded message clears the mode bit, zeros the decoded Regular size field,
and zeros the LSB of every payload byte while preserving the `H`-byte audio header. -/
theorem removeRegular_embedRegular_clears_metadata_and_payload {H : ℕ} {cover : List Byte}
    {fmt : Byte} {ct : List Byte} (hmin : regularMinCarrierLen H ct.length ≤ cover.length)
    (hsize : ct.length < 2 ^ 32) :
    let cleaned := remove H (embedRegular H cover fmt ct)
    cleaned.take H = cover.take H ∧
    readRegularSize H cleaned = 0 ∧
    (∀ hH : H < cleaned.length, getLsb (cleaned[H]'hH) = false) ∧
    (∀ off < regularPayloadSpan ct.length, ∀ hi : H + 41 + off < cleaned.length,
      getLsb (cleaned[H + 41 + off]'hi) = false) := by
  have hres : regularReserved H ≤ cover.length :=
    le_trans (regularReserved_le_minCarrierLen H ct.length) hmin
  have hH : H < cover.length := by rw [regularReserved_eq_add] at hres; omega
  have hres' : regularReserved H ≤ (embedRegular H cover fmt ct).length := by
    rw [length_embedRegular]; exact hres
  have hrm := remove_embedRegular_eq (H := H) (cover := cover) (fmt := fmt) (ct := ct) hH
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [remove_take_header, ← embed_regular, embed_take_header]
  · rw [hrm]; exact readRegularSize_removeRegular hres'
  · intro _
    simpa only [hrm] using getLsb_removeRegular_mode hres'
  · intro off hoff hi
    have hread : readRegularSize H (embedRegular H cover fmt ct) = ct.length :=
      readRegularSize_embedRegular hres hsize
    have hoff' : off < regularPayloadSpan (readRegularSize H (embedRegular H cover fmt ct)) := by
      rw [hread]; exact hoff
    have hi' : H + 41 + off < (embedRegular H cover fmt ct).length := by
      simpa only [length_remove] using hi
    simpa only [hrm] using getLsb_removeRegular_payload hres' hoff' hi'

/-- Removing an Excessive-embedded message zeros the high 16 bits of the size field and all LSBs
of `m₁`, yet because Section 4.2 intentionally leaves all 7th bits untouched to avoid additional
noise, the entire second half `m₂ = (splitMessage ct).2` of the encrypted message remains
verbatim recoverable from the 7th-bit plane of the cleaned stream. -/
theorem removeExcessive_embedExcessive_clears_m1_preserves_m2 {H : ℕ} {cover : List Byte}
    {fmt : Byte} {ct : List Byte} (hmin : excessiveMinCarrierLen H ct.length ≤ cover.length)
    (hsize : ct.length < 2 ^ 32) :
    let cleaned := remove H (embedExcessive H cover fmt ct)
    cleaned.take H = cover.take H ∧
    (∀ k < excessivePayloadSpan ct.length, ∀ hi : H + 21 + k < cleaned.length,
      getLsb (cleaned[H + 21 + k]'hi) = false) ∧
    (bitsToFixedBytesBE (splitLen₂ ct.length)
      ((List.range (8 * splitLen₂ ct.length)).map fun k =>
        getBit7 (cleaned.getD (H + 21 + k) 0))).toList = (splitMessage ct).2 := by
  have hres : excessiveReserved H ≤ cover.length :=
    le_trans (excessiveReserved_le_minCarrierLen H ct.length) hmin
  have hH : H < cover.length := by rw [excessiveReserved_eq_add] at hres; omega
  have hres' : excessiveReserved H ≤ (embedExcessive H cover fmt ct).length := by
    rw [length_embedExcessive]; exact hres
  have hrm := remove_embedExcessive_eq (H := H) (cover := cover) (fmt := fmt) (ct := ct) hH
  refine ⟨?_, ?_, ?_⟩
  · rw [remove_take_header, ← embed_excessive, embed_take_header]
  · intro k hk hi
    have hread : readExcessiveSize H (embedExcessive H cover fmt ct) = ct.length :=
      readExcessiveSize_embedExcessive hres hsize
    have hk' : k < excessivePayloadSpan (readExcessiveSize H (embedExcessive H cover fmt ct)) := by
      rw [hread]; exact hk
    have hi' : H + 21 + k < (embedExcessive H cover fmt ct).length := by
      simpa only [length_remove] using hi
    simpa only [hrm] using getLsb_removeExcessive_payload hres' hk' hi'
  · have hbits : ((List.range (8 * splitLen₂ ct.length)).map fun k =>
        getBit7 ((remove H (embedExcessive H cover fmt ct)).getD (H + 21 + k) 0)) =
        bytesToBitsBE (splitMessage ct).2 := by
      rw [hrm, ← length_splitMessage_snd]
      refine map_range_eq_bytesToBitsBE (splitMessage ct).2 _ fun k hk => ?_
      rw [length_splitMessage_snd] at hk
      have hk1 : k < 8 * splitLen₁ ct.length :=
        lt_of_lt_of_le hk (Nat.mul_le_mul_left 8 (splitLen₂_le_splitLen₁ ct.length))
      have hcov : H + 21 + k < cover.length := by
        rw [excessiveMinCarrierLen_eq_add, excessivePayloadSpan_eq_eight_mul] at hmin; omega
      have hemb : H + 21 + k < (embedExcessive H cover fmt ct).length := by
        rw [length_embedExcessive]; exact hcov
      have hcln : H + 21 + k < (removeExcessive H (embedExcessive H cover fmt ct)).length := by
        rw [length_removeExcessive]; exact hemb
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcln, Option.getD_some,
        getBit7_removeExcessive H (embedExcessive H cover fmt ct) (H + 21 + k) hemb,
        getBit7_embedExcessive_payload hk hcov]
    rw [hbits, ← length_splitMessage_snd]
    exact bitsToFixedBytesBE_bytesToBitsBE (splitMessage ct).2

/-! ### Formal counterexamples for Section 4 source discrepancies (`README.md`) -/

/-- **Source Discrepancy 1 (Section 4.2 summary, line 183)**: The summary writes
`(M - R₂) / 8 > m` (using `R₂ = H + 21` instead of `R₁ = H + 41`) as the Regular-mode capacity
check. This does not guarantee sufficient carrier bytes: for `H = 44, m = 1, M = 86`, we have
`(86 - 65) / 8 = 2 > 1`, yet `M = 86 < 100 = regularMinCarrierLen 44 1` (and for `M = 81`, `M`
does not even reach `R₁ = 85`). -/
theorem counterexample_regular_R2_capacity :
    ∃ M H m : ℕ,
      excessiveReserved H ≤ M ∧
      m < (M - excessiveReserved H) / 8 ∧
      M < regularMinCarrierLen H m := by
  refine ⟨86, 44, 1, ?_, ?_, ?_⟩
  · rw [excessiveReserved_eq_add]; omega
  · rw [excessiveReserved_eq_add]; omega
  · rw [regularMinCarrierLen_eq_add, regularPayloadSpan_of_odd (by omega)]; omega

/-- **Source Discrepancy 2a (Section 4.2 summary, lines 190–191 & 223)**: For even `m = 2n`, the
summary's stride-2 interval `R₁ + 2, R₁ + 4, ..., R₁ + 16(n + 1)` for `m₂` contains `8(n + 1)`
positions rather than `8n = 8 * splitLen₂ (2n)` bits, and its upper endpoint `R₁ + 16(n + 1)`
overflows the admissible carrier length `M = R₁ + 8(2n + 1)`. -/
theorem counterexample_regular_even_m2_endpoint (H n : ℕ) :
    regularAdmissible (regularReserved H + 8 * (2 * n + 1)) H (2 * n) ∧
    ((regularReserved H + 16 * (n + 1)) - (regularReserved H + 2)) / 2 + 1 ≠
      8 * splitLen₂ (2 * n) ∧
    regularReserved H + 8 * (2 * n + 1) < regularReserved H + 16 * (n + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [regularAdmissible_iff, regularReserved_eq_add]
  · rw [splitLen₂_eq_div_two]; omega
  · omega

/-- **Source Discrepancy 2b (Section 4.2 summary, lines 194–197 & 226–227)**: For odd
`m = 2n + 1`, the summary's upper endpoint `R₁ + 16(n + 2)` for `m₁` overflows the admissible
carrier length `M = R₁ + 8(m + 1)`, and the `m₂` interval `R₁ + 2 .. R₁ + 16(n + 1)` spans
`8(n + 1)` positions instead of `8n = 8 * splitLen₂ m`. -/
theorem counterexample_regular_odd_endpoints (H n : ℕ) :
    regularAdmissible (regularReserved H + 8 * (2 * n + 2)) H (2 * n + 1) ∧
    regularReserved H + 8 * (2 * n + 2) < regularReserved H + 16 * (n + 2) ∧
    ((regularReserved H + 16 * (n + 1)) - (regularReserved H + 2)) / 2 + 1 ≠
      8 * splitLen₂ (2 * n + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [regularAdmissible_iff, regularReserved_eq_add]
  · omega
  · rw [splitLen₂_eq_div_two]; omega

/-- **Source Discrepancy 2c (Section 4.2.1 prose, lines 146–148)**: Omitting the reserved offset
`R₁ = H + 41` from the upper endpoint `8m` produces an empty range (`H + 42 > 8m`) for standard
headers such as `H = 44` (WAV) and `m = 2`. -/
theorem counterexample_regular_prose_missing_offset :
    ∃ H m : ℕ, 0 < m ∧ 8 * m < H + 42 :=
  ⟨44, 2, by omega, by omega⟩

/-- **Source Discrepancy 3 (Section 4.1.2 prose, line 136)**: Writing Excessive payload starting
at the `(H + 21)`-th byte (0-indexed `H + 20`) instead of the `(H + 22)`-th byte (`R₂ + 1`,
0-indexed `H + 21`) collides with the final byte of the 16-byte size field `[H + 5, H + 21)`. -/
theorem counterexample_excessive_header_overlap (H : ℕ) :
    H + 5 ≤ H + 20 ∧ H + 20 < H + 21 ∧ H + 20 < excessiveReserved H := by
  rw [excessiveReserved_eq_add]; omega

/-- **Source Discrepancy 4 (Section 4.2 summary, lines 212–213 & 235)**: For odd `m = 2n + 1`,
reading `8(n + 1)` bits for `A₁` and `8(n + 1)` bits for `A₂` produces `16(n + 1) = 8(m + 1)` bits
(`m + 1` bytes) instead of `8m` bits (`m` bytes). -/
theorem counterexample_excessive_odd_m2_length (n : ℕ) :
    8 * (n + 1) + 8 * (n + 1) ≠ 8 * (2 * n + 1) ∧ 8 * (n + 1) ≠ 8 * splitLen₂ (2 * n + 1) := by
  rw [splitLen₂_eq_div_two]; omega

/-- **Source Discrepancy 5 (Section 4.2 summary, line 241)**: Regular deletion's upper bound
`R₁ + 16y` can exceed the carrier length `M` even when `(M, H, y)` satisfies `regularAdmissible`:
for `H = 44, y = 2, M = 110`, `regularAdmissible 110 44 2` holds, yet `R₁ + 16y = 117 > 110`. -/
theorem counterexample_delete_regular_overflow :
    ∃ M H y : ℕ, regularAdmissible M H y ∧ M < regularReserved H + 16 * y := by
  refine ⟨110, 44, 2, ?_, ?_⟩
  · rw [regularAdmissible_iff]; omega
  · rw [regularReserved_eq_add]; omega

/-- **Source Discrepancy 6 (Section 4.2 summary, line 244)**: Excessive deletion's literal range
`R₂ + 1 .. R₂ + 2z` (`removeExcessiveLiteral`) covers strictly fewer than `excessivePayloadSpan z`
bytes for every nonempty ciphertext (`z ≥ 1`), leaving the trailing LSBs of `m₁` at indices
`2 * z ≤ k < excessivePayloadSpan z` completely unmodified. -/
theorem counterexample_delete_excessive_literal_retains_m1 {H : ℕ} {cover : List Byte} {fmt : Byte}
    {ct : List Byte} (hpos : 0 < ct.length)
    (hmin : excessiveMinCarrierLen H ct.length ≤ cover.length) (hsize : ct.length < 2 ^ 32) :
    2 * ct.length < excessivePayloadSpan ct.length ∧
    ∀ k, 2 * ct.length ≤ k → k < excessivePayloadSpan ct.length →
      ∀ hi : H + 21 + k < (removeExcessiveLiteral H (embedExcessive H cover fmt ct)).length,
        getLsb ((removeExcessiveLiteral H (embedExcessive H cover fmt ct))[H + 21 + k]'hi) =
          (bytesToBitsBE (splitMessage ct).1).getD k false := by
  have hres : excessiveReserved H ≤ cover.length :=
    le_trans (excessiveReserved_le_minCarrierLen H ct.length) hmin
  have hres' : excessiveReserved H ≤ (embedExcessive H cover fmt ct).length := by
    rw [length_embedExcessive]; exact hres
  have hread : readExcessiveSize H (embedExcessive H cover fmt ct) = ct.length :=
    readExcessiveSize_embedExcessive hres hsize
  refine ⟨?_, ?_⟩
  · by_cases heven : ct.length % 2 = 0
    · rw [excessivePayloadSpan_of_even heven]; omega
    · rw [excessivePayloadSpan_of_odd (by omega)]; omega
  · intro k hk1 hk2 hi
    have hemb : H + 21 + k < (embedExcessive H cover fmt ct).length := by
      simpa only [length_removeExcessiveLiteral] using hi
    have hcov : H + 21 + k < cover.length := by
      simpa only [length_embedExcessive] using hemb
    have hk_read : 2 * readExcessiveSize H (embedExcessive H cover fmt ct) ≤ k := by
      rw [hread]; exact hk1
    rw [removeExcessiveLiteral_getElem_of_ge hres' hk_read hemb]
    rw [excessivePayloadSpan_eq_eight_mul] at hk2
    exact getLsb_embedExcessive_payload hk2 hcov

end Papers.arxiv_2502_12544
