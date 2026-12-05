module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Biswajit Kumar Sahoo, Pedro Machado, Isibor
   Kennedy Ihianle, Andreas Oikonomou, Srinivas Boppu, "SteganoSNN: SNN-Based Audio-in-Image
   Steganography with Encryption", arXiv:2511.06573, https://arxiv.org/abs/2511.06573. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Primitives.ByteString
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2511_06573.AudioCoding
public import Papers.arxiv_2511_06573.Defs
public import Papers.arxiv_2511_06573.SpikeCipher
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Steganographic 2-LSB RGBA Embedding, Distortion Bounds, and End-to-End Recovery

Formalization of Section 3.4 (`main.tex:326-355`), Example 2 (`main.tex:331-339`), Table 3
(`main.tex:341-355`), Example 3 (`main.tex:364-370`), Algorithms 2–3 (`main.tex:377-430`),
and the capacity, visual-fidelity, and lossless-recovery claims of Sections 4.2–4.3
(`main.tex:441-449`) of Sahoo et al. (`arXiv:2511.06573`).

## Main definitions

* `PixelNoise`, `PixelNoise.Bounded`: channelwise additive dithering noise tuple and bound.
* `pixelSqErrorRGBA`, `imageMSERGBA`, `psnr`: four-channel squared error, mean squared error,
  and peak signal-to-noise ratio (in dB) for 8-bit RGBA images.
* `encryptSampleNibbles`, `embedSampleIntoThree`, `extractSampleNibbles`,
  `decryptSampleFromThree`, `decryptSampleFromThreeWithQuotientKey`: single-sample 3-pixel
  (24-bit) embedding and lossless recovery codecs.
* `embedAudioStream`, `decryptAudioStream`: full multi-sample audio-in-image steganographic
  pipeline (Algorithms 2–3).

## Main results

* `extract2LSB_embed2LSB`, `byteBitsBE_embed2LSB`, `extractPixel_embedPixel_dither`: exact
  2-LSB round-trip and bit-level preservation of the six most significant bits via upstream
  `Cslib.Crypto.byteBitsBE` and `Cslib.BitString.binaryWord`, independent of cover pixel
  values or prior dithering noise.
* `embed2LSB_abs_sub_le`, `embed2LSB_dither_abs_le`, `embed2LSB_dither_bound_sharp_fpga`,
  `embed2LSB_dither_bound_sharp_sw`: sharp channel distortion bounds (`≤ 3` pure 2-LSB,
  `≤ d + 3` with `0..d` dithering; tight at `5` for FPGA `d = 2` and `6` for software `d = 3`).
* `imageMSERGBA_le_of_channel_bound` & `psnr_ge_of_mse_le`: deterministic worst-case MSE and
  PSNR lower bounds for bounded-perturbation stego-images.
* `example2_encrypted_nibbles`, `example2_24bit_stream`, `table3_embedding_example`,
  `example3_lsb_extraction`: verification of Examples 2–3 and Table 3.
* `decryptAudioStream_embedAudioStream` & `embedAudioStream_mse_le`: end-to-end 100% lossless
  audio recovery and bounded image distortion across arbitrary audio streams and cover images
  with `3 * audio.length ≤ cover.length`.
* `fullHD_capacity_arithmetic`: exact Full-HD (`1920 × 1080`) capacity arithmetic reconciling
  the 3-pixel/sample (`7.2` s stereo at 48 kHz) and raw 2-byte/sample (`10.8` s) durations
  (`main.tex:444-445`).
* `end_to_end_nonvacuity_witness`: concrete non-degenerate multi-sample witness.
-/

public section

namespace Papers.arxiv_2511_06573

open Cslib.BitString Cslib.Crypto

/-! ### 2-LSB Channel Operations and `Cslib.Crypto.byteBitsBE` Bit-Level Bridge -/

/-- Extracting the two LSBs after 2-LSB substitution recovers the embedded 2-bit payload
exactly. -/
@[simp] theorem extract2LSB_embed2LSB (c : Byte) (v : TwoBit) :
    extract2LSB (embed2LSB c v) = v := by
  apply Fin.ext
  rw [val_extract2LSB, val_embed2LSB]
  have hv := v.isLt
  omega

/-- 2-LSB substitution leaves the six most significant bits (`c / 4`) untouched. -/
theorem embed2LSB_high6_eq (c : Byte) (v : TwoBit) :
    (embed2LSB c v).val / 4 = c.val / 4 := by
  rw [val_embed2LSB]
  have hv := v.isLt
  omega

private lemma binaryValue_append_two (w : List Bool) (b₁ b₀ : Bool) :
    binaryValue (w ++ [b₁, b₀]) = 4 * binaryValue w + 2 * b₁.toNat + b₀.toNat := by
  have h : w ++ [b₁, b₀] = (w ++ [b₁]) ++ [b₀] := by simp
  rw [h, binaryValue_snoc, binaryValue_snoc]
  omega

/-- Exact big-endian bit-string decomposition of an 8-bit `Cslib.Crypto.Byte` into its 6 MSBs
and 2 LSBs (`Cslib.BitString.binaryWord`). -/
theorem byteBitsBE_split_six_two (c : Byte) :
    byteBitsBE c = binaryWord 6 (c.val / 4) ++ binaryWord 2 (c.val % 4) := by
  have hc : c.val < 2 ^ 8 := c.isLt
  have h6 : c.val / 4 < 2 ^ 6 := by omega
  have h2 : c.val % 4 < 2 ^ 2 := by omega
  apply binaryValue_injective_of_length_eq
  · simp only [byteBitsBE, List.length_append, length_binaryWord hc, length_binaryWord h6,
      length_binaryWord h2]
  · have hlen2 : (binaryWord 2 (c.val % 4)).length = 2 := length_binaryWord h2
    rcases hlist : binaryWord 2 (c.val % 4) with _ | ⟨b₁, _ | ⟨b₀, _ | _⟩⟩
    · simp [hlist] at hlen2
    · simp [hlist] at hlen2
    · have hval2 : 2 * b₁.toNat + b₀.toNat = c.val % 4 := by
        have hv := binaryValue_binaryWord 2 (c.val % 4)
        rw [hlist] at hv
        simpa [binaryValue] using hv
      rw [byteBitsBE, binaryValue_binaryWord, binaryValue_append_two, binaryValue_binaryWord]
      omega
    · simp [hlist] at hlen2

/-- Bit-level characterization of 2-LSB substitution via upstream `Cslib.Crypto.byteBitsBE`:
`embed2LSB c v` keeps the top 6 big-endian bits of `c` identical and replaces the bottom 2 bits
with `binaryWord 2 v`. -/
theorem byteBitsBE_embed2LSB (c : Byte) (v : TwoBit) :
    byteBitsBE (embed2LSB c v) = (byteBitsBE c).take 6 ++ binaryWord 2 v.val := by
  rw [byteBitsBE_split_six_two (embed2LSB c v), embed2LSB_high6_eq,
    show (embed2LSB c v).val % 4 = v.val by
      rw [val_embed2LSB]; have := v.isLt; omega]
  rw [byteBitsBE_split_six_two c]
  have h6 : c.val / 4 < 2 ^ 6 := by have := c.isLt; omega
  rw [List.take_left' (length_binaryWord h6)]

/-- Splitting a 4-bit nibble into high and low 2-bit halves and reassembling is the identity. -/
@[simp] theorem nibbleOfTwoBits_high_low (x : Nibble) :
    nibbleOfTwoBits (nibbleHigh2 x) (nibbleLow2 x) = x := by
  apply Fin.ext
  rw [val_nibbleOfTwoBits, val_nibbleHigh2, val_nibbleLow2]
  omega

/-- Extracting the 2 LSBs of all four RGBA channels recovers both embedded 4-bit nibbles
(8 hidden bits per pixel, `main.tex:327`). -/
@[simp] theorem extractPixel_embedPixel (p : RGBAPixel) (n₁ n₂ : Nibble) :
    extractPixel (embedPixel p n₁ n₂) = (n₁, n₂) := by
  apply Prod.ext
  · simp
  · simp

/-- Dither-invariance of 2-LSB extraction: applying arbitrary channelwise dithering before
2-LSB substitution has zero effect on the extracted 8-bit payload (`main.tex:327`, `358`). -/
theorem extractPixel_embedPixel_dither (p : RGBAPixel) (dr dg db da : ℕ) (n₁ n₂ : Nibble) :
    extractPixel (embedPixel (ditherPixel p dr dg db da) n₁ n₂) = (n₁, n₂) :=
  extractPixel_embedPixel (ditherPixel p dr dg db da) n₁ n₂

/-! ### Per-Channel Distortion Bounds, Sharpness, MSE and PSNR (§3.4, §3.7, §4.3) -/

/-- Pure 2-LSB substitution perturbs any 8-bit channel by at most `3`. -/
theorem embed2LSB_abs_sub_le (c : Byte) (v : TwoBit) :
    |((embed2LSB c v).val : ℤ) - (c.val : ℤ)| ≤ 3 := by
  rw [val_embed2LSB]
  have hv := v.isLt
  rw [abs_le]
  constructor <;> omega

/-- Clamped additive dithering by `δ ≤ d` followed by 2-LSB substitution shifts any 8-bit
channel by a signed offset in `[-3, d + 3]`. -/
theorem embed2LSB_dither_bounds (c : Byte) {δ d : ℕ} (hδ : δ ≤ d) (v : TwoBit) :
    -3 ≤ ((embed2LSB (ditherChannel c δ) v).val : ℤ) - (c.val : ℤ) ∧
      ((embed2LSB (ditherChannel c δ) v).val : ℤ) - (c.val : ℤ) ≤ (d : ℤ) + 3 := by
  rw [val_embed2LSB, val_ditherChannel]
  have hc := c.isLt
  have hv := v.isLt
  constructor <;> omega

/-- Absolute channel distortion bound: bounded `0..d` dithering plus 2-LSB embedding perturbs
every 8-bit channel by at most `d + 3`. -/
theorem embed2LSB_dither_abs_le (c : Byte) {δ d : ℕ} (hδ : δ ≤ d) (v : TwoBit) :
    |((embed2LSB (ditherChannel c δ) v).val : ℤ) - (c.val : ℤ)| ≤ (d : ℤ) + 3 := by
  have ⟨hlo, hhi⟩ := embed2LSB_dither_bounds c hδ v
  rw [abs_le]
  exact ⟨by omega, hhi⟩

/-- Sharpness of the channel distortion bound for the FPGA 0–2 dithering range (`main.tex:402`,
`448`): distortion `2 + 3 = 5` is attained (e.g. `c = 2`, `δ = 2`, `v = 3` gives `7 - 2 = 5`). -/
theorem embed2LSB_dither_bound_sharp_fpga :
    ∃ (c : Byte) (δ : ℕ) (v : TwoBit),
      δ ≤ 2 ∧ ((embed2LSB (ditherChannel c δ) v).val : ℤ) - (c.val : ℤ) = 5 := by
  refine ⟨⟨2, by omega⟩, 2, ⟨3, by omega⟩, by omega, ?_⟩
  simp

/-- Sharpness of the channel distortion bound for the software 0–3 dithering range
(`main.tex:448`): distortion `3 + 3 = 6` is attained (`c = 1`, `δ = 3`, `v = 3` gives `6`). -/
theorem embed2LSB_dither_bound_sharp_sw :
    ∃ (c : Byte) (δ : ℕ) (v : TwoBit),
      δ ≤ 3 ∧ ((embed2LSB (ditherChannel c δ) v).val : ℤ) - (c.val : ℤ) = 6 := by
  refine ⟨⟨1, by omega⟩, 3, ⟨3, by omega⟩, by omega, ?_⟩
  simp

/-- Channelwise additive dithering offsets for one RGBA pixel. -/
@[ext] structure PixelNoise where
  /-- Red-channel dithering offset. -/
  dr : ℕ
  /-- Green-channel dithering offset. -/
  dg : ℕ
  /-- Blue-channel dithering offset. -/
  db : ℕ
  /-- Alpha-channel dithering offset. -/
  da : ℕ
deriving DecidableEq

/-- Zero dithering noise. -/
def PixelNoise.zero : PixelNoise := ⟨0, 0, 0, 0⟩

/-- A `PixelNoise` tuple is bounded by `d` when every channel offset is `≤ d`. -/
def PixelNoise.Bounded (d : ℕ) (η : PixelNoise) : Prop :=
  η.dr ≤ d ∧ η.dg ≤ d ∧ η.db ≤ d ∧ η.da ≤ d

/-- Characterization of `PixelNoise.Bounded`. -/
theorem PixelNoise.bounded_iff (d : ℕ) (η : PixelNoise) :
    η.Bounded d ↔ η.dr ≤ d ∧ η.dg ≤ d ∧ η.db ≤ d ∧ η.da ≤ d :=
  Iff.rfl

/-- Zero dithering noise is bounded by any `d : ℕ`. -/
theorem PixelNoise.bounded_zero (d : ℕ) : PixelNoise.zero.Bounded d :=
  ⟨Nat.zero_le d, Nat.zero_le d, Nat.zero_le d, Nat.zero_le d⟩

/-- Sum of squared channel errors between two RGBA pixels across all four channels `(R,G,B,A)`. -/
def pixelSqErrorRGBA (p q : RGBAPixel) : ℝ :=
  ((p.r.val : ℝ) - (q.r.val : ℝ)) ^ 2 + ((p.g.val : ℝ) - (q.g.val : ℝ)) ^ 2 +
    ((p.b.val : ℝ) - (q.b.val : ℝ)) ^ 2 + ((p.a.val : ℝ) - (q.a.val : ℝ)) ^ 2

/-- Mean squared error (`MSE_RGBA`) across all four channels of two RGBA images. -/
noncomputable def imageMSERGBA (orig stego : List RGBAPixel) : ℝ :=
  (List.zipWith pixelSqErrorRGBA orig stego).sum / (4 * (orig.length : ℝ))

/-- Standard 8-bit Peak Signal-to-Noise Ratio in decibels (`PSNR = 10 · log₁₀(255² / MSE)`). -/
noncomputable def psnr (mse : ℝ) : ℝ :=
  10 * Real.log ((255 : ℝ) ^ 2 / mse) / Real.log 10

private lemma sq_sub_le_of_int_abs_le {a b : ℕ} {B : ℝ}
    (h : |(a : ℤ) - (b : ℤ)| ≤ B) : ((b : ℝ) - (a : ℝ)) ^ 2 ≤ B ^ 2 := by
  have hR : |(b : ℝ) - (a : ℝ)| ≤ B := by
    have hab : |(b : ℝ) - (a : ℝ)| = |((a : ℤ) - (b : ℤ) : ℝ)| := by
      rw [← abs_neg]
      congr 1
      push_cast
      ring
    rw [hab]
    exact_mod_cast h
  have hB : 0 ≤ B := le_trans (abs_nonneg _) hR
  exact sq_le_sq.mpr (by rw [abs_of_nonneg hB]; exact hR)

/-- If every channel of `p` and `q` differs by at most `B`, then `pixelSqErrorRGBA p q ≤ 4 B²`. -/
theorem pixelSqErrorRGBA_le_of_channel_bound {p q : RGBAPixel} {B : ℝ}
    (hr : |(q.r.val : ℤ) - (p.r.val : ℤ)| ≤ B)
    (hg : |(q.g.val : ℤ) - (p.g.val : ℤ)| ≤ B)
    (hb : |(q.b.val : ℤ) - (p.b.val : ℤ)| ≤ B)
    (ha : |(q.a.val : ℤ) - (p.a.val : ℤ)| ≤ B) :
    pixelSqErrorRGBA p q ≤ 4 * B ^ 2 := by
  dsimp only [pixelSqErrorRGBA]
  have h1 := sq_sub_le_of_int_abs_le hr
  have h2 := sq_sub_le_of_int_abs_le hg
  have h3 := sq_sub_le_of_int_abs_le hb
  have h4 := sq_sub_le_of_int_abs_le ha
  linarith

/-- Per-pixel squared error of bounded `0..d` dithering followed by 2-LSB embedding is at most
`4 · (d + 3)²`. -/
theorem pixelSqErrorRGBA_embed_dither_le (p : RGBAPixel) {η : PixelNoise} {d : ℕ}
    (hη : η.Bounded d) (n₁ n₂ : Nibble) :
    pixelSqErrorRGBA p (embedPixel (ditherPixel p η.dr η.dg η.db η.da) n₁ n₂) ≤
      4 * ((d : ℝ) + 3) ^ 2 := by
  apply pixelSqErrorRGBA_le_of_channel_bound
  · exact_mod_cast embed2LSB_dither_abs_le p.r hη.1 (nibbleHigh2 n₁)
  · exact_mod_cast embed2LSB_dither_abs_le p.g hη.2.1 (nibbleLow2 n₁)
  · exact_mod_cast embed2LSB_dither_abs_le p.b hη.2.2.1 (nibbleHigh2 n₂)
  · exact_mod_cast embed2LSB_dither_abs_le p.a hη.2.2.2 (nibbleLow2 n₂)

private lemma zipWith_sum_le_mul {orig stego : List RGBAPixel} {C : ℝ}
    (hlen : orig.length = stego.length)
    (hpt : ∀ i (h1 : i < orig.length) (h2 : i < stego.length),
      pixelSqErrorRGBA (orig[i]'h1) (stego[i]'h2) ≤ C) :
    (List.zipWith pixelSqErrorRGBA orig stego).sum ≤ (orig.length : ℝ) * C := by
  induction orig generalizing stego with
  | nil =>
    cases stego with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    cases stego with
    | nil => simp at hlen
    | cons q qs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.zipWith_cons_cons, List.sum_cons, List.length_cons, Nat.cast_add,
        Nat.cast_one]
      have hhead : pixelSqErrorRGBA p q ≤ C := hpt 0 (by simp) (by simp)
      have htail : (List.zipWith pixelSqErrorRGBA ps qs).sum ≤ (ps.length : ℝ) * C :=
        ih hlen (fun i h1 h2 => hpt (i + 1) (by simpa using Nat.succ_lt_succ h1)
          (by simpa using Nat.succ_lt_succ h2))
      linarith

/-- Image-level worst-case `MSE_RGBA` bound: if two non-empty equal-length RGBA images have
every pixel's four-channel squared error bounded by `4 B²`, then `imageMSERGBA ≤ B²`. -/
theorem imageMSERGBA_le_of_pixel_bound {orig stego : List RGBAPixel} {B : ℝ}
    (hne : orig ≠ []) (hlen : orig.length = stego.length)
    (hpt : ∀ i (h1 : i < orig.length) (h2 : i < stego.length),
      pixelSqErrorRGBA (orig[i]'h1) (stego[i]'h2) ≤ 4 * B ^ 2) :
    imageMSERGBA orig stego ≤ B ^ 2 := by
  have hpos : (0 : ℝ) < 4 * (orig.length : ℝ) := by
    have : 0 < orig.length := List.length_pos_iff.mpr hne
    positivity
  dsimp only [imageMSERGBA]
  rw [div_le_iff₀ hpos]
  have hsum := zipWith_sum_le_mul hlen hpt
  linarith

/-- Monotonicity of PSNR: if `0 < mse ≤ M`, then `psnr M ≤ psnr mse`. -/
theorem psnr_ge_of_mse_le {mse M : ℝ} (hmse : 0 < mse) (hle : mse ≤ M) :
    psnr M ≤ psnr mse := by
  have hM : 0 < M := lt_of_lt_of_le hmse hle
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hdiv : (255 : ℝ) ^ 2 / M ≤ (255 : ℝ) ^ 2 / mse :=
    div_le_div_of_nonneg_left (by norm_num) hmse hle
  have hlog : Real.log ((255 : ℝ) ^ 2 / M) ≤ Real.log ((255 : ℝ) ^ 2 / mse) :=
    Real.log_le_log (by positivity) hdiv
  dsimp only [psnr]
  exact div_le_div_of_nonneg_right (by linarith) hlog10.le

/-! ### Example 2, Table 3, and Example 3 Verification (`main.tex:331-370`) -/

/-- Encrypt all six decimal digits of a 16-bit audio sample into six 4-bit nibbles via Table 2
(`main.tex:329-332`). -/
def encryptSampleNibbles (s : Int16) : Fin 6 → Nibble :=
  fun i => encryptDigit (encodeSampleDigits s i)

/-- Value of each encrypted nibble produced by `encryptSampleNibbles`. -/
@[simp] theorem encryptSampleNibbles_apply (s : Int16) (i : Fin 6) :
    encryptSampleNibbles s i = encryptDigit (encodeSampleDigits s i) := by
  simp only [encryptSampleNibbles]

/-- Verification of Example 2 (`main.tex:331-332`): the sample `+12345` maps to encrypted
modulo-16 remainders `[0, 11, 7, 13, 5, 2]`. -/
theorem example2_encrypted_nibbles :
    List.ofFn (fun i => (encryptSampleNibbles (12345 : Int16) i).val) =
      [0, 11, 7, 13, 5, 2] := by
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, encryptSampleNibbles_apply, val_encryptDigit]
  have h0 : encodeSampleDigits (12345 : Int16) 0 = 0 := by
    apply Fin.ext; simp
  have h1 : encodeSampleDigits (12345 : Int16) 1 = 1 := by
    apply Fin.ext; simp
  have h2 : encodeSampleDigits (12345 : Int16) 2 = 2 := by
    apply Fin.ext; simp
  have h3 : encodeSampleDigits (12345 : Int16) 3 = 3 := by
    apply Fin.ext; simp
  have h4 : encodeSampleDigits (12345 : Int16) 4 = 4 := by
    apply Fin.ext; simp
  have h5 : encodeSampleDigits (12345 : Int16) 5 = 5 := by
    apply Fin.ext; simp
  change [chosenTimestamp (encodeSampleDigits (12345 : Int16) 0) % 16,
    chosenTimestamp (encodeSampleDigits (12345 : Int16) 1) % 16,
    chosenTimestamp (encodeSampleDigits (12345 : Int16) 2) % 16,
    chosenTimestamp (encodeSampleDigits (12345 : Int16) 3) % 16,
    chosenTimestamp (encodeSampleDigits (12345 : Int16) 4) % 16,
    chosenTimestamp (encodeSampleDigits (12345 : Int16) 5) % 16] = [0, 11, 7, 13, 5, 2]
  rw [h0, h1, h2, h3, h4, h5]
  simp

/-- Verification of Example 2's 24-bit big-endian stream (`main.tex:335`):
`0000 1011 0111 1101 0101 0010` via upstream `Cslib.BitString.binaryWord 4`. -/
theorem example2_24bit_stream :
    (List.ofFn (fun i => binaryWord 4 (encryptSampleNibbles (12345 : Int16) i).val)).flatten =
      [false, false, false, false,
       true,  false, true,  true,
       false, true,  true,  true,
       true,  true,  false, true,
       false, true,  false, true,
       false, false, true,  false] := by
  have hvals := example2_encrypted_nibbles
  have hmap : (List.ofFn (fun i => binaryWord 4 (encryptSampleNibbles (12345 : Int16) i).val)) =
      (List.ofFn (fun i => (encryptSampleNibbles (12345 : Int16) i).val)).map (binaryWord 4) := by
    simp
  rw [hmap, hvals]
  decide

/-- The original cover pixel from Table 3 (`main.tex:341-355`): `(150, 200, 75, 253)`. -/
@[expose, simps] def table3CoverPixel : RGBAPixel where
  r := ⟨150, by omega⟩
  g := ⟨200, by omega⟩
  b := ⟨75, by omega⟩
  a := ⟨253, by omega⟩

/-- The exact stego-pixel obtained by dithering `table3CoverPixel` by `(1, 1, 1, 1)` to
`(151, 201, 76, 254)` and replacing the two LSBs of each channel with `(00, 00, 10, 11)`:
`(148, 200, 78, 255)` (note that Table 3 at `main.tex:351` prints `74 = 01001010₂` for the Blue
channel rather than `78 = 01001110₂`). -/
@[expose, simps] def table3StegoPixel : RGBAPixel where
  r := ⟨148, by omega⟩
  g := ⟨200, by omega⟩
  b := ⟨78, by omega⟩
  a := ⟨255, by omega⟩

/-- Verification of Table 3 and Example 3 (`main.tex:341-370`):
adding dithering noise `(1, 1, 1, 1)` to `(150, 200, 75, 253)` yields `(151, 201, 76, 254)`,
replacing the two LSBs with `(00, 00, 10, 11)` (nibbles `0` and `11`) yields
`(148, 200, 78, 255)`, and extracting the two LSBs recovers `(0, 11)`. -/
theorem table3_and_example3_verified :
    ditherPixel table3CoverPixel 1 1 1 1 =
        ⟨⟨151, by omega⟩, ⟨201, by omega⟩, ⟨76, by omega⟩, ⟨254, by omega⟩⟩ ∧
      embedPixel (ditherPixel table3CoverPixel 1 1 1 1) 0 11 = table3StegoPixel ∧
      extractPixel table3StegoPixel = (0, 11) := by
  refine ⟨?_, ?_, ?_⟩
  · ext <;> simp
  · ext <;> simp
  · apply Prod.ext <;> apply Fin.ext <;> simp

/-- Verification of the arithmetic discrepancy in Table 3's Blue channel (`main.tex:351`):
replacing the two LSBs of the post-noise Blue value `76` (`01001100₂`) with `10` gives `78`
(`01001110₂ ≠ 74`), whereas replacing the two LSBs of the pre-noise value `75` (`01001011₂`)
with `10` gives the printed `74` (`01001010₂`); both share LSB pair `10`. -/
theorem table3_blue_channel_discrepancy :
    embed2LSB ⟨76, by omega⟩ ⟨2, by omega⟩ = ⟨78, by omega⟩ ∧
      embed2LSB ⟨76, by omega⟩ ⟨2, by omega⟩ ≠ ⟨74, by omega⟩ ∧
      embed2LSB ⟨75, by omega⟩ ⟨2, by omega⟩ = ⟨74, by omega⟩ ∧
      extract2LSB ⟨78, by omega⟩ = extract2LSB ⟨74, by omega⟩ := by
  refine ⟨by apply Fin.ext; simp, ?_, by apply Fin.ext; simp, by apply Fin.ext; simp⟩
  intro h
  have hv := congrArg Fin.val h
  simp at hv

/-! ### End-to-End SteganoSNN Audio-in-Image Pipeline (Algorithms 2 & 3) -/

/-- Embed one 16-bit signed PCM audio sample `s : Int16` (six 4-bit encrypted nibbles = 24 bits)
into three cover RGBA pixels `(p₀, p₁, p₂)` with per-pixel dithering offsets `(η₀, η₁, η₂)`
(`main.tex:329`, Algorithm 2 `main.tex:389`, Algorithm 3 `main.tex:419`). -/
def embedSampleIntoThree (p₀ p₁ p₂ : RGBAPixel) (η₀ η₁ η₂ : PixelNoise) (s : Int16) :
    RGBAPixel × RGBAPixel × RGBAPixel :=
  let nibs := encryptSampleNibbles s
  (embedPixel (ditherPixel p₀ η₀.dr η₀.dg η₀.db η₀.da) (nibs 0) (nibs 1),
   embedPixel (ditherPixel p₁ η₁.dr η₁.dg η₁.db η₁.da) (nibs 2) (nibs 3),
   embedPixel (ditherPixel p₂ η₂.dr η₂.dg η₂.db η₂.da) (nibs 4) (nibs 5))

/-- Extract the six 4-bit ciphertext nibbles stored across three stego RGBA pixels. -/
def extractSampleNibbles (p₀ p₁ p₂ : RGBAPixel) : Fin 6 → Nibble :=
  let (n0, n1) := extractPixel p₀
  let (n2, n3) := extractPixel p₁
  let (n4, n5) := extractPixel p₂
  fun i => match i with
  | ⟨0, _⟩ => n0
  | ⟨1, _⟩ => n1
  | ⟨2, _⟩ => n2
  | ⟨3, _⟩ => n3
  | ⟨4, _⟩ => n4
  | ⟨5, _⟩ => n5

/-- Extracting the six nibbles from `embedSampleIntoThree` recovers `encryptSampleNibbles s`
identically, independent of cover pixels and dithering noise. -/
theorem extractSampleNibbles_embedSampleIntoThree (p₀ p₁ p₂ : RGBAPixel)
    (η₀ η₁ η₂ : PixelNoise) (s : Int16) :
    let (q₀, q₁, q₂) := embedSampleIntoThree p₀ p₁ p₂ η₀ η₁ η₂ s
    extractSampleNibbles q₀ q₁ q₂ = encryptSampleNibbles s := by
  dsimp only [embedSampleIntoThree, extractSampleNibbles]
  rw [extractPixel_embedPixel_dither, extractPixel_embedPixel_dither,
    extractPixel_embedPixel_dither]
  funext i
  rcases i with ⟨v, hv⟩
  match v, hv with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl

/-- Decrypt one 16-bit audio sample from three stego RGBA pixels using Repair 1
(`decodeDigitByRemainder`, matching `Key_and_Map.py`'s exported map in Algorithm 2). -/
def decryptSampleFromThree (p₀ p₁ p₂ : RGBAPixel) : Option Int16 :=
  let nibs := extractSampleNibbles p₀ p₁ p₂
  match decodeDigitByRemainder (nibs 0), decodeDigitByRemainder (nibs 1),
        decodeDigitByRemainder (nibs 2), decodeDigitByRemainder (nibs 3),
        decodeDigitByRemainder (nibs 4), decodeDigitByRemainder (nibs 5) with
  | some d0, some d1, some d2, some d3, some d4, some d5 =>
    some (decodeSample fun i => match i with
      | ⟨0, _⟩ => d0
      | ⟨1, _⟩ => d1
      | ⟨2, _⟩ => d2
      | ⟨3, _⟩ => d3
      | ⟨4, _⟩ => d4
      | ⟨5, _⟩ => d5)
  | _, _, _, _, _, _ => none

/-- Exact single-sample lossless round-trip recovery via Repair 1 (`decodeDigitByRemainder`). -/
theorem decryptSampleFromThree_embedSampleIntoThree (p₀ p₁ p₂ : RGBAPixel)
    (η₀ η₁ η₂ : PixelNoise) (s : Int16) :
    let (q₀, q₁, q₂) := embedSampleIntoThree p₀ p₁ p₂ η₀ η₁ η₂ s
    decryptSampleFromThree q₀ q₁ q₂ = some s := by
  have hext := extractSampleNibbles_embedSampleIntoThree p₀ p₁ p₂ η₀ η₁ η₂ s
  dsimp only at hext ⊢
  dsimp only [decryptSampleFromThree]
  rw [hext]
  simp only [encryptSampleNibbles_apply, decodeDigitByRemainder_encryptDigit]
  have hseq : (fun i : Fin 6 => match i with
      | ⟨0, _⟩ => encodeSampleDigits s 0
      | ⟨1, _⟩ => encodeSampleDigits s 1
      | ⟨2, _⟩ => encodeSampleDigits s 2
      | ⟨3, _⟩ => encodeSampleDigits s 3
      | ⟨4, _⟩ => encodeSampleDigits s 4
      | ⟨5, _⟩ => encodeSampleDigits s 5) = encodeSampleDigits s := by
    funext i
    rcases i with ⟨v, hv⟩
    match v, hv with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
  rw [hseq, decodeSample_encodeSampleDigits]

/-- Decrypt one 16-bit audio sample from three stego RGBA pixels using Repair 2
(quotient-augmented `(r, KEY, q)` spike-pattern lookup). -/
def decryptSampleFromThreeWithQuotientKey (p₀ p₁ p₂ : RGBAPixel)
    (ks : Fin 6 → Option ℕ) (qs : Fin 6 → Fin 4) : Option Int16 :=
  let nibs := extractSampleNibbles p₀ p₁ p₂
  match decodeDigitWithQuotientKey (nibs 0) (ks 0) (qs 0),
        decodeDigitWithQuotientKey (nibs 1) (ks 1) (qs 1),
        decodeDigitWithQuotientKey (nibs 2) (ks 2) (qs 2),
        decodeDigitWithQuotientKey (nibs 3) (ks 3) (qs 3),
        decodeDigitWithQuotientKey (nibs 4) (ks 4) (qs 4),
        decodeDigitWithQuotientKey (nibs 5) (ks 5) (qs 5) with
  | some d0, some d1, some d2, some d3, some d4, some d5 =>
    some (decodeSample fun i => match i with
      | ⟨0, _⟩ => d0
      | ⟨1, _⟩ => d1
      | ⟨2, _⟩ => d2
      | ⟨3, _⟩ => d3
      | ⟨4, _⟩ => d4
      | ⟨5, _⟩ => d5)
  | _, _, _, _, _, _ => none

/-- Exact single-sample lossless round-trip recovery via Repair 2
(`decodeDigitWithQuotientKey`). -/
theorem decryptSampleFromThreeWithQuotientKey_embed (p₀ p₁ p₂ : RGBAPixel)
    (η₀ η₁ η₂ : PixelNoise) (s : Int16) :
    let (q₀, q₁, q₂) := embedSampleIntoThree p₀ p₁ p₂ η₀ η₁ η₂ s
    decryptSampleFromThreeWithQuotientKey q₀ q₁ q₂
      (fun i => keyIndex (encodeSampleDigits s i))
      (fun i => quotientIndex (encodeSampleDigits s i)) = some s := by
  have hext := extractSampleNibbles_embedSampleIntoThree p₀ p₁ p₂ η₀ η₁ η₂ s
  dsimp only at hext ⊢
  dsimp only [decryptSampleFromThreeWithQuotientKey]
  rw [hext]
  simp only [encryptSampleNibbles_apply, decodeDigitWithQuotientKey_encrypt]
  have hseq : (fun i : Fin 6 => match i with
      | ⟨0, _⟩ => encodeSampleDigits s 0
      | ⟨1, _⟩ => encodeSampleDigits s 1
      | ⟨2, _⟩ => encodeSampleDigits s 2
      | ⟨3, _⟩ => encodeSampleDigits s 3
      | ⟨4, _⟩ => encodeSampleDigits s 4
      | ⟨5, _⟩ => encodeSampleDigits s 5) = encodeSampleDigits s := by
    funext i
    rcases i with ⟨v, hv⟩
    match v, hv with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
  rw [hseq, decodeSample_encodeSampleDigits]

/-- Embed a stream of 16-bit PCM audio samples into a cover RGBA pixel list (three pixels per
sample), applying the corresponding dithering offsets (defaulting to `PixelNoise.zero` if the
noise list is shorter) and leaving all trailing pixels untouched (`main.tex:389`, `419`). -/
def embedAudioStream : List RGBAPixel → List PixelNoise → List Int16 → List RGBAPixel
  | cover, _, [] => cover
  | p₀ :: p₁ :: p₂ :: rest, noise, s :: ss =>
    let η₀ := noise.getD 0 PixelNoise.zero
    let η₁ := noise.getD 1 PixelNoise.zero
    let η₂ := noise.getD 2 PixelNoise.zero
    let (q₀, q₁, q₂) := embedSampleIntoThree p₀ p₁ p₂ η₀ η₁ η₂ s
    q₀ :: q₁ :: q₂ :: embedAudioStream rest (noise.drop 3) ss
  | cover, _, _ :: _ => cover

/-- Extract and decrypt `n` 16-bit PCM audio samples from the first `3 * n` pixels of a stego
RGBA image (`main.tex:390-391`, `425-426`). -/
def decryptAudioStream : ℕ → List RGBAPixel → Option (List Int16)
  | 0, _ => some []
  | n + 1, q₀ :: q₁ :: q₂ :: rest =>
    match decryptSampleFromThree q₀ q₁ q₂, decryptAudioStream n rest with
    | some s, some ss => some (s :: ss)
    | _, _ => none
  | _ + 1, _ => none

/-- Decrypting more than `0` samples from fewer than `3` pixels returns `none`. -/
theorem decryptAudioStream_none_of_length_lt_three {n : ℕ} {stego : List RGBAPixel}
    (hlt : stego.length < 3) : decryptAudioStream (n + 1) stego = none := by
  rcases stego with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
  · simp [decryptAudioStream]
  · simp [decryptAudioStream]
  · simp [decryptAudioStream]
  · simp at hlt; omega

/-- Stream embedding preserves the exact pixel count of the cover image. -/
theorem length_embedAudioStream (cover : List RGBAPixel) (noise : List PixelNoise)
    (audio : List Int16) :
    (embedAudioStream cover noise audio).length = cover.length := by
  induction audio generalizing cover noise with
  | nil => simp [embedAudioStream]
  | cons s ss ih =>
    rcases cover with _ | ⟨p₀, _ | ⟨p₁, _ | ⟨p₂, rest⟩⟩⟩
    · simp [embedAudioStream]
    · simp [embedAudioStream]
    · simp [embedAudioStream]
    · simp only [embedAudioStream, List.length_cons, ih]

/-- Trailing cover pixels at indices `i ≥ 3 * audio.length` are left unmodified by
`embedAudioStream`. -/
theorem embedAudioStream_drop (cover : List RGBAPixel) (noise : List PixelNoise)
    (audio : List Int16) :
    (embedAudioStream cover noise audio).drop (3 * audio.length) =
      cover.drop (3 * audio.length) := by
  induction audio generalizing cover noise with
  | nil => simp [embedAudioStream]
  | cons s ss ih =>
    rcases cover with _ | ⟨p₀, _ | ⟨p₁, _ | ⟨p₂, rest⟩⟩⟩
    · simp [embedAudioStream]
    · simp [embedAudioStream]
    · simp [embedAudioStream]
    · have hlen : 3 * (s :: ss).length = (3 * ss.length) + 3 := by simp; omega
      simp only [embedAudioStream, hlen, List.drop_succ_cons]
      exact ih rest (noise.drop 3)

/-- End-to-end 100% lossless audio-in-image recovery theorem for SteganoSNN (Algorithm 2
`main.tex:382`, Algorithm 3 `main.tex:412`, Section 4.2 `main.tex:442`):
for every 16-bit PCM audio stream `audio`, every cover RGBA image `cover` with sufficient
capacity `3 * audio.length ≤ cover.length`, and every dithering schedule `noise`, decrypting
the stego-image recovers `audio` with 100% bitwise accuracy. -/
theorem decryptAudioStream_embedAudioStream (cover : List RGBAPixel) (noise : List PixelNoise)
    (audio : List Int16) (hcap : 3 * audio.length ≤ cover.length) :
    decryptAudioStream audio.length (embedAudioStream cover noise audio) = some audio := by
  induction audio generalizing cover noise with
  | nil => simp [embedAudioStream, decryptAudioStream]
  | cons s ss ih =>
    rcases cover with _ | ⟨p₀, _ | ⟨p₁, _ | ⟨p₂, rest⟩⟩⟩
    · simp at hcap
    · simp at hcap; omega
    · simp at hcap; omega
    · have hcap' : 3 * ss.length ≤ rest.length := by simp at hcap; omega
      simp only [embedAudioStream, List.length_cons, decryptAudioStream]
      have h1 := decryptSampleFromThree_embedSampleIntoThree p₀ p₁ p₂
        (noise.getD 0 PixelNoise.zero) (noise.getD 1 PixelNoise.zero)
        (noise.getD 2 PixelNoise.zero) s
      dsimp only at h1
      rw [h1, ih rest (noise.drop 3) hcap']

private lemma pixelSqErrorRGBA_self (p : RGBAPixel) : pixelSqErrorRGBA p p = 0 := by
  simp [pixelSqErrorRGBA]

private lemma getD_bounded_of_forall {noise : List PixelNoise} {d : ℕ}
    (h : ∀ η ∈ noise, η.Bounded d) (k : ℕ) : (noise.getD k PixelNoise.zero).Bounded d := by
  rw [List.getD_eq_getElem?_getD]
  cases hget : noise[k]? with
  | none => exact PixelNoise.bounded_zero d
  | some η => exact h η (List.mem_of_getElem? hget)

/-- End-to-end pixelwise squared-error bound for `embedAudioStream`: when every dithering tuple
in `noise` is bounded by `d`, every pixel of `embedAudioStream cover noise audio` satisfies
`pixelSqErrorRGBA ≤ 4 · (d + 3)²`. -/
theorem embedAudioStream_pixelSqError_le (cover : List RGBAPixel) (noise : List PixelNoise)
    (audio : List Int16) {d : ℕ} (hnoise : ∀ η ∈ noise, η.Bounded d) :
    ∀ i (h1 : i < cover.length) (h2 : i < (embedAudioStream cover noise audio).length),
      pixelSqErrorRGBA (cover[i]'h1) ((embedAudioStream cover noise audio)[i]'h2) ≤
        4 * ((d : ℝ) + 3) ^ 2 := by
  induction audio generalizing cover noise with
  | nil =>
    intro i h1 h2
    simp only [embedAudioStream, pixelSqErrorRGBA_self]
    positivity
  | cons s ss ih =>
    rcases cover with _ | ⟨p₀, _ | ⟨p₁, _ | ⟨p₂, rest⟩⟩⟩
    · intro i h1 _; simp at h1
    · intro i h1 h2; simp only [embedAudioStream, pixelSqErrorRGBA_self]; positivity
    · intro i h1 h2; simp only [embedAudioStream, pixelSqErrorRGBA_self]; positivity
    · intro i h1 h2
      have h0b := getD_bounded_of_forall hnoise 0
      have h1b := getD_bounded_of_forall hnoise 1
      have h2b := getD_bounded_of_forall hnoise 2
      have hdrop : ∀ η ∈ noise.drop 3, η.Bounded d := fun η hη =>
        hnoise η (List.mem_of_mem_drop hη)
      match i with
      | 0 =>
        simpa [embedAudioStream, embedSampleIntoThree] using
          pixelSqErrorRGBA_embed_dither_le p₀ h0b
            (encryptSampleNibbles s 0) (encryptSampleNibbles s 1)
      | 1 =>
        simpa [embedAudioStream, embedSampleIntoThree] using
          pixelSqErrorRGBA_embed_dither_le p₁ h1b
            (encryptSampleNibbles s 2) (encryptSampleNibbles s 3)
      | 2 =>
        simpa [embedAudioStream, embedSampleIntoThree] using
          pixelSqErrorRGBA_embed_dither_le p₂ h2b
            (encryptSampleNibbles s 4) (encryptSampleNibbles s 5)
      | j + 3 =>
        simpa [embedAudioStream] using ih rest (noise.drop 3) hdrop j (by simpa using h1)
          (by simpa [embedAudioStream] using h2)

/-- End-to-end deterministic `MSE_RGBA` upper bound for SteganoSNN: for any non-empty cover
image and `0..d`-bounded dithering schedule, `imageMSERGBA cover stego ≤ (d + 3)²`. -/
theorem embedAudioStream_mse_le (cover : List RGBAPixel) (noise : List PixelNoise)
    (audio : List Int16) {d : ℕ} (hne : cover ≠ [])
    (hnoise : ∀ η ∈ noise, η.Bounded d) :
    imageMSERGBA cover (embedAudioStream cover noise audio) ≤ ((d : ℝ) + 3) ^ 2 :=
  imageMSERGBA_le_of_pixel_bound hne (length_embedAudioStream cover noise audio).symm
    (embedAudioStream_pixelSqError_le cover noise audio hnoise)

/-! ### Full-HD Capacity Arithmetic & Non-Degenerate End-to-End Witness (`main.tex:444-445`) -/

/-- Exact capacity arithmetic for a Full-HD (`1920 × 1080`) RGBA cover image at 8 bpp
(`main.tex:444-445`):
* `1920 × 1080 = 2,073,600` pixels (`2,073,600` embedded bytes at 8 hidden bits/pixel).
* Under SteganoSNN's 3-pixels-per-channel-sample encoding (`6` pixels per stereo 48 kHz frame),
  capacity is `691,200` mono samples = `345,600` stereo frames = exactly `7.2` seconds (`72 / 10`
  seconds), which comfortably holds the paper's 6-second test clip (`1,728,000 ≤ 2,073,600`
  pixels).
* By contrast, the ~11 s (`10.8` s) estimate in Section 4.2 (`main.tex:445`) corresponds to raw
  16-bit stereo 48 kHz PCM (`192,000` bytes/s, i.e., `2` bytes/channel-sample without the
  `16 → 24` bit decimal-nibble expansion). -/
theorem fullHD_capacity_arithmetic :
    1920 * 1080 = 2073600 ∧
      2073600 = 3 * 691200 ∧
      691200 = 2 * 345600 ∧
      345600 * 10 = 72 * 48000 ∧
      2073600 * 10 = 108 * 192000 ∧
      6 * 48000 * 2 * 3 ≤ 2073600 := by
  decide

/-- Unconditional non-degenerate joint-hypothesis witness for the full SteganoSNN pipeline:
embeds five distinct 16-bit PCM audio samples `[12345, -32768, 0, -1, 32767]` into a 16-pixel
non-trivial RGBA cover image with non-zero FPGA-bounded (`0..2`) dithering noise, verifying:
1. strict capacity margin (`3 * 5 < 16`, leaving pixel 15 untouched),
2. FPGA dithering bound (`PixelNoise.Bounded 2`),
3. exact lossless recovery `decryptAudioStream 5 stego = some [12345, -32768, 0, -1, 32767]`,
4. deterministic `MSE_RGBA ≤ 25`. -/
theorem end_to_end_nonvacuity_witness :
    let audio : List Int16 := [12345, -32768, 0, -1, 32767]
    let cover : List RGBAPixel := List.replicate 16 table3CoverPixel
    let noise : List PixelNoise := List.replicate 15 ⟨1, 2, 0, 1⟩
    let stego := embedAudioStream cover noise audio
    3 * audio.length < cover.length ∧
      (∀ η ∈ noise, η.Bounded 2) ∧
      decryptAudioStream audio.length stego = some audio ∧
      stego.drop (3 * audio.length) = [table3CoverPixel] ∧
      imageMSERGBA cover stego ≤ 25 := by
  intro audio cover noise stego
  have hcap : 3 * audio.length ≤ cover.length := by decide
  have hnoise : ∀ η ∈ noise, η.Bounded 2 := by
    intro η hη
    have heq := List.eq_of_mem_replicate hη
    subst heq
    exact ⟨by decide, by decide, by decide, by decide⟩
  refine ⟨by decide, hnoise, decryptAudioStream_embedAudioStream cover noise audio hcap, ?_, ?_⟩
  · dsimp only [stego]
    rw [embedAudioStream_drop]
    simp [cover, audio]
  · have hmse := embedAudioStream_mse_le cover noise audio (by decide : cover ≠ []) hnoise
    dsimp only [stego]
    linarith [hmse, show (((2 : ℕ) : ℝ) + 3) ^ 2 = 25 by norm_num]

end Papers.arxiv_2511_06573

end
