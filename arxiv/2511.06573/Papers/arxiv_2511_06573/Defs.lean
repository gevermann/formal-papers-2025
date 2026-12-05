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
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Core Definitions for SteganoSNN

Core mathematical carriers and definitions for the four-stage SteganoSNN audio-in-image
steganography framework of Sahoo et al. (`arXiv:2511.06573`, Sections 3.1–3.5, Tables 1–2):

1. Sign-magnitude decimal digit encoding of 16-bit signed PCM audio samples (`Int16`,
   amplitude range `[-32768, 32767]`) into six decimal digits (`main.tex:220`, `main.tex:329`).
2. Leaky Integrate-and-Fire (LIF) biophysical neuron parameters from Table 1 (`main.tex:264-289`).
3. Spike patterns, selected timestamps, modulo-16 remainders, key indices, and candidate
   spike positions from Table 2 and Sections 3.3–3.5 (`main.tex:292-363`).
4. Four-channel 8-bit RGBA pixels over `Cslib.Crypto.Byte`, bounded additive dithering, and
   2-LSB substitution embedding/extraction (`main.tex:326-355`).

## Main definitions

* `Digit`, `Nibble`, `TwoBit`, `DigitSeq`: canonical finite-domain carriers for decimal digits,
  4-bit modulo-16 remainders, 2-bit channel payloads, and 6-digit sample encodings.
* `encodeSampleDigits`, `decodeSampleMagnitude`, `decodeSampleInt`, `decodeSample`: lossless
  sign-magnitude decimal codec for `Int16` audio samples.
* `LIFParams`, `LIFParams.Admissible`, `steganosnnLIFParams`: LIF neuron parameters (Table 1).
* `spikePattern`, `chosenTimestamp`, `encryptDigit`, `keyIndex`, `quotientIndex`,
  `candidatePositions`: Table 2 spike-train cipher and Section 3.5 candidate generator.
* `RGBAPixel`, `ditherChannel`, `ditherPixel`, `embed2LSB`, `extract2LSB`,
  `embedPixel`, `extractPixel`: 2-LSB RGBA steganographic pixel operations.
-/

public section

namespace Papers.arxiv_2511_06573

open Cslib.Crypto

/-- A decimal digit in `{0, …, 9}`. -/
abbrev Digit := Fin 10

/-- A 4-bit ciphertext nibble (modulo-16 remainder) in `{0, …, 15}`. -/
abbrev Nibble := Fin 16

/-- A 2-bit channel payload in `{0, …, 3}` stored in the two LSBs of an 8-bit channel. -/
abbrev TwoBit := Fin 4

/-- A six-digit signed decimal representation `(sign, d₄, d₃, d₂, d₁, d₀)` of a 16-bit PCM
audio sample (`main.tex:220`, `main.tex:329`). -/
abbrev DigitSeq := Fin 6 → Digit

/-! ### Stage 1: Audio Sample Sign-Magnitude Decimal Encoding -/

/-- Encode a 16-bit signed PCM audio sample `s : Int16` (amplitude in `[-32768, 32767]`) into
a sign digit (`0` for `s ≥ 0`, `1` for `s < 0`) followed by the five base-10 digits of `|s|`
from most significant to least significant (`main.tex:220`, `main.tex:329`). -/
def encodeSampleDigits (s : Int16) : DigitSeq :=
  let m : ℕ := s.toInt.natAbs
  fun i => match i with
  | ⟨0, _⟩ => if 0 ≤ s.toInt then ⟨0, by omega⟩ else ⟨1, by omega⟩
  | ⟨1, _⟩ => ⟨(m / 10000) % 10, Nat.mod_lt _ (by omega)⟩
  | ⟨2, _⟩ => ⟨(m / 1000) % 10, Nat.mod_lt _ (by omega)⟩
  | ⟨3, _⟩ => ⟨(m / 100) % 10, Nat.mod_lt _ (by omega)⟩
  | ⟨4, _⟩ => ⟨(m / 10) % 10, Nat.mod_lt _ (by omega)⟩
  | ⟨5, _⟩ => ⟨m % 10, Nat.mod_lt _ (by omega)⟩

/-- Value of the sign digit produced by `encodeSampleDigits`. -/
@[simp] theorem encodeSampleDigits_zero (s : Int16) :
    (encodeSampleDigits s 0).val = if 0 ≤ s.toInt then 0 else 1 := by
  dsimp [encodeSampleDigits]
  split_ifs <;> rfl

/-- Ten-thousands digit produced by `encodeSampleDigits`. -/
@[simp] theorem encodeSampleDigits_one (s : Int16) :
    (encodeSampleDigits s 1).val = (s.toInt.natAbs / 10000) % 10 := by
  simp only [encodeSampleDigits]

/-- Thousands digit produced by `encodeSampleDigits`. -/
@[simp] theorem encodeSampleDigits_two (s : Int16) :
    (encodeSampleDigits s 2).val = (s.toInt.natAbs / 1000) % 10 := by
  simp only [encodeSampleDigits]

/-- Hundreds digit produced by `encodeSampleDigits`. -/
@[simp] theorem encodeSampleDigits_three (s : Int16) :
    (encodeSampleDigits s 3).val = (s.toInt.natAbs / 100) % 10 := by
  simp only [encodeSampleDigits]

/-- Tens digit produced by `encodeSampleDigits`. -/
@[simp] theorem encodeSampleDigits_four (s : Int16) :
    (encodeSampleDigits s 4).val = (s.toInt.natAbs / 10) % 10 := by
  simp only [encodeSampleDigits]

/-- Units digit produced by `encodeSampleDigits`. -/
@[simp] theorem encodeSampleDigits_five (s : Int16) :
    (encodeSampleDigits s 5).val = s.toInt.natAbs % 10 := by
  simp only [encodeSampleDigits]

/-- Reconstruct the unsigned base-10 magnitude from the five magnitude digits of `seq`. -/
def decodeSampleMagnitude (seq : DigitSeq) : ℕ :=
  10000 * (seq 1).val + 1000 * (seq 2).val + 100 * (seq 3).val +
    10 * (seq 4).val + (seq 5).val

/-- Characterization of `decodeSampleMagnitude`. -/
theorem decodeSampleMagnitude_eq (seq : DigitSeq) :
    decodeSampleMagnitude seq =
      10000 * (seq 1).val + 1000 * (seq 2).val + 100 * (seq 3).val +
        10 * (seq 4).val + (seq 5).val := by
  simp only [decodeSampleMagnitude]

/-- Reconstruct the signed integer amplitude from a six-digit sequence (`0` = non-negative,
nonzero = negative). -/
def decodeSampleInt (seq : DigitSeq) : ℤ :=
  if (seq 0).val = 0 then (decodeSampleMagnitude seq : ℤ)
  else -(decodeSampleMagnitude seq : ℤ)

/-- Characterization of `decodeSampleInt`. -/
theorem decodeSampleInt_eq (seq : DigitSeq) :
    decodeSampleInt seq =
      if (seq 0).val = 0 then (decodeSampleMagnitude seq : ℤ)
      else -(decodeSampleMagnitude seq : ℤ) := by
  simp only [decodeSampleInt]

/-- Reconstruct a 16-bit signed PCM audio sample from a six-digit sequence. -/
def decodeSample (seq : DigitSeq) : Int16 :=
  Int16.ofInt (decodeSampleInt seq)

/-- Characterization of `decodeSample`. -/
theorem decodeSample_eq (seq : DigitSeq) :
    decodeSample seq = Int16.ofInt (decodeSampleInt seq) := by
  simp only [decodeSample]

/-! ### Stage 2: Leaky Integrate-and-Fire (LIF) Neuron Parameters (Table 1) -/

/-- Biophysical and simulation parameters of a constant-current Leaky Integrate-and-Fire (LIF)
neuron (`main.tex:264-289`, Table 1). Units in Table 1: capacitance `cm` in pF, times
`tauM`, `tRef`, `tSim` in ms, potentials `eL`, `vTh`, `vReset`, `vInit` in mV. -/
@[ext] structure LIFParams where
  /-- Membrane capacitance `C_m` (pF). -/
  cm : ℝ
  /-- Membrane time constant `τ_m` (ms). -/
  tauM : ℝ
  /-- Refractory period `t_ref` (ms). -/
  tRef : ℝ
  /-- Resting (leak reversal) potential `E_L` (mV). -/
  eL : ℝ
  /-- Firing threshold potential `V_th` (mV). -/
  vTh : ℝ
  /-- Post-spike reset potential `V_reset` (mV). -/
  vReset : ℝ
  /-- Initial membrane potential `V_m(0)` (mV). -/
  vInit : ℝ
  /-- Simulation window duration `T_sim` (ms). -/
  tSim : ℝ

/-- Physical admissibility conditions for a LIF neuron parameter tuple: positive capacitance,
time constant, refractory period, and simulation window, with initial and reset potentials
strictly below threshold and resting potential below threshold. -/
structure LIFParams.Admissible (p : LIFParams) : Prop where
  /-- Membrane capacitance is strictly positive. -/
  cm_pos : 0 < p.cm
  /-- Membrane time constant is strictly positive. -/
  tauM_pos : 0 < p.tauM
  /-- Refractory period is strictly positive. -/
  tRef_pos : 0 < p.tRef
  /-- Simulation window duration is strictly positive. -/
  tSim_pos : 0 < p.tSim
  /-- Resting potential is strictly below firing threshold. -/
  eL_lt_vTh : p.eL < p.vTh
  /-- Initial membrane potential is strictly below firing threshold. -/
  vInit_lt_vTh : p.vInit < p.vTh
  /-- Reset potential is strictly below firing threshold. -/
  vReset_lt_vTh : p.vReset < p.vTh

/-- The concrete LIF neuron parameters tabulated in Table 1 (`main.tex:264-289`):
`C_m = 250 pF`, `τ_m = 10 ms`, `t_ref = 2 ms`, `E_L = 0 mV`, `V_th = 20 mV`,
`V_reset = 10 mV`, `V_m(0) = -70 mV`, `T_sim = 60 ms`. -/
@[expose, simps] def steganosnnLIFParams : LIFParams where
  cm := 250
  tauM := 10
  tRef := 2
  eL := 0
  vTh := 20
  vReset := 10
  vInit := -70
  tSim := 60

/-- Table 1's LIF neuron parameters satisfy all physical admissibility conditions. -/
theorem steganosnnLIFParams_admissible : steganosnnLIFParams.Admissible where
  cm_pos := by norm_num [steganosnnLIFParams]
  tauM_pos := by norm_num [steganosnnLIFParams]
  tRef_pos := by norm_num [steganosnnLIFParams]
  tSim_pos := by norm_num [steganosnnLIFParams]
  eL_lt_vTh := by norm_num [steganosnnLIFParams]
  vInit_lt_vTh := by norm_num [steganosnnLIFParams]
  vReset_lt_vTh := by norm_num [steganosnnLIFParams]

/-! ### Stage 3: Spike Pattern Mapping & Modulo-16 Encryption (Table 2) -/

/-- Simulation window upper bound (60 ms, `main.tex:224`, `main.tex:361`). -/
def simWindowMax : ℕ := 60

/-- Exact numerical value of `simWindowMax` (`60` ms). -/
@[simp] theorem simWindowMax_eq : simWindowMax = 60 := by simp only [simWindowMax]

/-- Recorded NEST LIF spike timestamps (in ms within `[0, 60]`) for each decimal digit `0..9`
from Table 2 (`main.tex:292-312`). Digit `0` produces no spikes. -/
def spikePattern : Digit → List ℕ
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => [59]
  | ⟨2, _⟩ => [39, 59]
  | ⟨3, _⟩ => [31, 45, 59]
  | ⟨4, _⟩ => [26, 37, 48, 60]
  | ⟨5, _⟩ => [23, 32, 41, 50, 59]
  | ⟨6, _⟩ => [20, 28, 36, 44, 52, 59]
  | ⟨7, _⟩ => [18, 25, 32, 39, 46, 52, 59]
  | ⟨8, _⟩ => [17, 23, 29, 35, 41, 47, 53, 59]
  | ⟨9, _⟩ => [15, 21, 26, 32, 37, 43, 48, 54, 59]

/-- Spike pattern for digit `0` (empty). -/
@[simp] theorem spikePattern_0 : spikePattern 0 = [] := by simp only [spikePattern]
/-- Spike pattern for digit `1`. -/
@[simp] theorem spikePattern_1 : spikePattern 1 = [59] := by simp only [spikePattern]
/-- Spike pattern for digit `2`. -/
@[simp] theorem spikePattern_2 : spikePattern 2 = [39, 59] := by simp only [spikePattern]
/-- Spike pattern for digit `3`. -/
@[simp] theorem spikePattern_3 : spikePattern 3 = [31, 45, 59] := by simp only [spikePattern]
/-- Spike pattern for digit `4`. -/
@[simp] theorem spikePattern_4 : spikePattern 4 = [26, 37, 48, 60] := by simp only [spikePattern]
/-- Spike pattern for digit `5`. -/
@[simp] theorem spikePattern_5 : spikePattern 5 = [23, 32, 41, 50, 59] := by
  simp only [spikePattern]
/-- Spike pattern for digit `6`. -/
@[simp] theorem spikePattern_6 : spikePattern 6 = [20, 28, 36, 44, 52, 59] := by
  simp only [spikePattern]
/-- Spike pattern for digit `7`. -/
@[simp] theorem spikePattern_7 : spikePattern 7 = [18, 25, 32, 39, 46, 52, 59] := by
  simp only [spikePattern]
/-- Spike pattern for digit `8`. -/
@[simp] theorem spikePattern_8 : spikePattern 8 = [17, 23, 29, 35, 41, 47, 53, 59] := by
  simp only [spikePattern]
/-- Spike pattern for digit `9`. -/
@[simp] theorem spikePattern_9 : spikePattern 9 = [15, 21, 26, 32, 37, 43, 48, 54, 59] := by
  simp only [spikePattern]

/-- Selected spike timestamp for each decimal digit in Table 2 (`main.tex:292-312`). -/
def chosenTimestamp : Digit → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 59
  | ⟨2, _⟩ => 39
  | ⟨3, _⟩ => 45
  | ⟨4, _⟩ => 37
  | ⟨5, _⟩ => 50
  | ⟨6, _⟩ => 44
  | ⟨7, _⟩ => 52
  | ⟨8, _⟩ => 41
  | ⟨9, _⟩ => 54

/-- Chosen timestamp for digit `0`. -/
@[simp] theorem chosenTimestamp_0 : chosenTimestamp 0 = 0 := by simp only [chosenTimestamp]
/-- Chosen timestamp for digit `1`. -/
@[simp] theorem chosenTimestamp_1 : chosenTimestamp 1 = 59 := by simp only [chosenTimestamp]
/-- Chosen timestamp for digit `2`. -/
@[simp] theorem chosenTimestamp_2 : chosenTimestamp 2 = 39 := by simp only [chosenTimestamp]
/-- Chosen timestamp for digit `3`. -/
@[simp] theorem chosenTimestamp_3 : chosenTimestamp 3 = 45 := by simp only [chosenTimestamp]
/-- Chosen timestamp for digit `4`. -/
@[simp] theorem chosenTimestamp_4 : chosenTimestamp 4 = 37 := by simp only [chosenTimestamp]
/-- Chosen timestamp for digit `5`. -/
@[simp] theorem chosenTimestamp_5 : chosenTimestamp 5 = 50 := by simp only [chosenTimestamp]
/-- Chosen timestamp for digit `6`. -/
@[simp] theorem chosenTimestamp_6 : chosenTimestamp 6 = 44 := by simp only [chosenTimestamp]
/-- Chosen timestamp for digit `7`. -/
@[simp] theorem chosenTimestamp_7 : chosenTimestamp 7 = 52 := by simp only [chosenTimestamp]
/-- Chosen timestamp for digit `8`. -/
@[simp] theorem chosenTimestamp_8 : chosenTimestamp 8 = 41 := by simp only [chosenTimestamp]
/-- Chosen timestamp for digit `9`. -/
@[simp] theorem chosenTimestamp_9 : chosenTimestamp 9 = 54 := by simp only [chosenTimestamp]

/-- Zero-based ordinal `KEY` index of the chosen spike in `spikePattern d` from Table 2
(`main.tex:292-312`); `none` for digit `0` which has no spikes. -/
def keyIndex : Digit → Option ℕ
  | ⟨0, _⟩ => none
  | ⟨1, _⟩ => some 0
  | ⟨2, _⟩ => some 0
  | ⟨3, _⟩ => some 1
  | ⟨4, _⟩ => some 1
  | ⟨5, _⟩ => some 3
  | ⟨6, _⟩ => some 3
  | ⟨7, _⟩ => some 5
  | ⟨8, _⟩ => some 4
  | ⟨9, _⟩ => some 7

/-- Key index for digit `0`. -/
@[simp] theorem keyIndex_0 : keyIndex 0 = none := by simp only [keyIndex]
/-- Key index for digit `1`. -/
@[simp] theorem keyIndex_1 : keyIndex 1 = some 0 := by simp only [keyIndex]
/-- Key index for digit `2`. -/
@[simp] theorem keyIndex_2 : keyIndex 2 = some 0 := by simp only [keyIndex]
/-- Key index for digit `3`. -/
@[simp] theorem keyIndex_3 : keyIndex 3 = some 1 := by simp only [keyIndex]
/-- Key index for digit `4`. -/
@[simp] theorem keyIndex_4 : keyIndex 4 = some 1 := by simp only [keyIndex]
/-- Key index for digit `5`. -/
@[simp] theorem keyIndex_5 : keyIndex 5 = some 3 := by simp only [keyIndex]
/-- Key index for digit `6`. -/
@[simp] theorem keyIndex_6 : keyIndex 6 = some 3 := by simp only [keyIndex]
/-- Key index for digit `7`. -/
@[simp] theorem keyIndex_7 : keyIndex 7 = some 5 := by simp only [keyIndex]
/-- Key index for digit `8`. -/
@[simp] theorem keyIndex_8 : keyIndex 8 = some 4 := by simp only [keyIndex]
/-- Key index for digit `9`. -/
@[simp] theorem keyIndex_9 : keyIndex 9 = some 7 := by simp only [keyIndex]

/-- Modulo-16 digit encryption map (`main.tex:226`, `main.tex:315`, Table 2). -/
def encryptDigit (d : Digit) : Nibble :=
  ⟨chosenTimestamp d % 16, Nat.mod_lt _ (by omega)⟩

/-- Value of `encryptDigit d` is `chosenTimestamp d % 16`. -/
@[simp] theorem val_encryptDigit (d : Digit) : (encryptDigit d).val = chosenTimestamp d % 16 := by
  simp only [encryptDigit]

/-- Every chosen timestamp in Table 2 lies inside the `0..60` ms simulation window. -/
theorem chosenTimestamp_le_window (d : Digit) : chosenTimestamp d ≤ simWindowMax := by
  rcases d with ⟨v, hv⟩
  match v, hv with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ =>
    simp [chosenTimestamp, simWindowMax]

/-- The 2-bit quotient `chosenTimestamp d / 16 ∈ {0, 1, 2, 3}` accompanying `encryptDigit d`,
satisfying `chosenTimestamp d = (encryptDigit d).val + 16 * (quotientIndex d).val`. -/
def quotientIndex (d : Digit) : Fin 4 :=
  ⟨chosenTimestamp d / 16, by
    have h := chosenTimestamp_le_window d
    rw [simWindowMax_eq] at h
    omega⟩

/-- Value of `quotientIndex d` is `chosenTimestamp d / 16`. -/
@[simp] theorem val_quotientIndex (d : Digit) : (quotientIndex d).val = chosenTimestamp d / 16 := by
  simp only [quotientIndex]

/-- Candidate spike timestamps `{r, r + 16, r + 32, r + 48}` bounded within the `0..60` ms
simulation window (`main.tex:358-361`). -/
def candidatePositions (r : Nibble) : List ℕ :=
  [r.val, r.val + 16, r.val + 32, r.val + 48].filter (· ≤ simWindowMax)

/-- Explicit list representation of `candidatePositions`. -/
theorem candidatePositions_eq (r : Nibble) :
    candidatePositions r =
      [r.val, r.val + 16, r.val + 32, r.val + 48].filter (· ≤ simWindowMax) := by
  simp only [candidatePositions]

/-! ### Stage 4: Four-Channel RGBA Pixels, Dithering & 2-LSB Embedding -/

/-- A four-channel 8-bit RGBA pixel backed by `Cslib.Crypto.Byte` (`Fin 256`)
(`main.tex:327`, Table 3). -/
@[ext] structure RGBAPixel where
  /-- Red 8-bit channel. -/
  r : Byte
  /-- Green 8-bit channel. -/
  g : Byte
  /-- Blue 8-bit channel. -/
  b : Byte
  /-- Alpha 8-bit channel. -/
  a : Byte
deriving DecidableEq

/-- View an `RGBAPixel` as a 4-byte `Cslib.Crypto.FixedBytes 4` vector `(R, G, B, A)`. -/
def RGBAPixel.toFixedBytes (p : RGBAPixel) : FixedBytes 4
  | ⟨0, _⟩ => p.r
  | ⟨1, _⟩ => p.g
  | ⟨2, _⟩ => p.b
  | ⟨3, _⟩ => p.a

/-- Red channel of `RGBAPixel.toFixedBytes`. -/
@[simp] theorem RGBAPixel.toFixedBytes_zero (p : RGBAPixel) : p.toFixedBytes 0 = p.r := by
  simp only [RGBAPixel.toFixedBytes]
/-- Green channel of `RGBAPixel.toFixedBytes`. -/
@[simp] theorem RGBAPixel.toFixedBytes_one (p : RGBAPixel) : p.toFixedBytes 1 = p.g := by
  simp only [RGBAPixel.toFixedBytes]
/-- Blue channel of `RGBAPixel.toFixedBytes`. -/
@[simp] theorem RGBAPixel.toFixedBytes_two (p : RGBAPixel) : p.toFixedBytes 2 = p.b := by
  simp only [RGBAPixel.toFixedBytes]
/-- Alpha channel of `RGBAPixel.toFixedBytes`. -/
@[simp] theorem RGBAPixel.toFixedBytes_three (p : RGBAPixel) : p.toFixedBytes 3 = p.a := by
  simp only [RGBAPixel.toFixedBytes]

/-- Bounded additive dithering of one 8-bit channel, clamped to `[0, 255]`
(`main.tex:327`, `main.tex:341-355`, `main.tex:448`). -/
def ditherChannel (c : Byte) (δ : ℕ) : Byte :=
  ⟨min (c.val + δ) 255, by omega⟩

/-- Value of `ditherChannel`. -/
@[simp] theorem val_ditherChannel (c : Byte) (δ : ℕ) :
    (ditherChannel c δ).val = min (c.val + δ) 255 := by
  simp only [ditherChannel]

/-- Channelwise bounded additive dithering of an RGBA pixel (`main.tex:341-355`). -/
@[expose, simps] def ditherPixel (p : RGBAPixel) (dr dg db da : ℕ) : RGBAPixel where
  r := ditherChannel p.r dr
  g := ditherChannel p.g dg
  b := ditherChannel p.b db
  a := ditherChannel p.a da

/-- Replace the two least significant bits of an 8-bit channel `c` with `v : TwoBit`
(`main.tex:327`, Table 3). -/
def embed2LSB (c : Byte) (v : TwoBit) : Byte :=
  ⟨(c.val / 4) * 4 + v.val, by omega⟩

/-- Value of `embed2LSB`. -/
@[simp] theorem val_embed2LSB (c : Byte) (v : TwoBit) :
    (embed2LSB c v).val = (c.val / 4) * 4 + v.val := by
  simp only [embed2LSB]

/-- Extract the two least significant bits of an 8-bit channel `c` (`main.tex:358`). -/
def extract2LSB (c : Byte) : TwoBit :=
  ⟨c.val % 4, Nat.mod_lt _ (by omega)⟩

/-- Value of `extract2LSB`. -/
@[simp] theorem val_extract2LSB (c : Byte) : (extract2LSB c).val = c.val % 4 := by
  simp only [extract2LSB]

/-- Upper two bits of a 4-bit nibble. -/
def nibbleHigh2 (x : Nibble) : TwoBit :=
  ⟨x.val / 4, by omega⟩

/-- Value of `nibbleHigh2`. -/
@[simp] theorem val_nibbleHigh2 (x : Nibble) : (nibbleHigh2 x).val = x.val / 4 := by
  simp only [nibbleHigh2]

/-- Lower two bits of a 4-bit nibble. -/
def nibbleLow2 (x : Nibble) : TwoBit :=
  ⟨x.val % 4, Nat.mod_lt _ (by omega)⟩

/-- Value of `nibbleLow2`. -/
@[simp] theorem val_nibbleLow2 (x : Nibble) : (nibbleLow2 x).val = x.val % 4 := by
  simp only [nibbleLow2]

/-- Reassemble a 4-bit nibble from its upper and lower 2-bit halves. -/
def nibbleOfTwoBits (hi lo : TwoBit) : Nibble :=
  ⟨4 * hi.val + lo.val, by omega⟩

/-- Value of `nibbleOfTwoBits`. -/
@[simp] theorem val_nibbleOfTwoBits (hi lo : TwoBit) :
    (nibbleOfTwoBits hi lo).val = 4 * hi.val + lo.val := by
  simp only [nibbleOfTwoBits]

/-- Embed two 4-bit ciphertext nibbles `(n₁, n₂)` (8 hidden bits) into the two LSBs of the
four channels `(R, G, B, A)` of an RGBA pixel (`main.tex:327-355`). -/
@[expose, simps] def embedPixel (p : RGBAPixel) (n₁ n₂ : Nibble) : RGBAPixel where
  r := embed2LSB p.r (nibbleHigh2 n₁)
  g := embed2LSB p.g (nibbleLow2 n₁)
  b := embed2LSB p.b (nibbleHigh2 n₂)
  a := embed2LSB p.a (nibbleLow2 n₂)

/-- Extract the two 4-bit ciphertext nibbles stored in the two LSBs of `(R, G, B, A)`
(`main.tex:358-370`). -/
def extractPixel (p : RGBAPixel) : Nibble × Nibble :=
  (nibbleOfTwoBits (extract2LSB p.r) (extract2LSB p.g),
   nibbleOfTwoBits (extract2LSB p.b) (extract2LSB p.a))

/-- First nibble extracted by `extractPixel`. -/
@[simp] theorem fst_extractPixel (p : RGBAPixel) :
    (extractPixel p).1 = nibbleOfTwoBits (extract2LSB p.r) (extract2LSB p.g) := by
  simp only [extractPixel]

/-- Second nibble extracted by `extractPixel`. -/
@[simp] theorem snd_extractPixel (p : RGBAPixel) :
    (extractPixel p).2 = nibbleOfTwoBits (extract2LSB p.b) (extract2LSB p.a) := by
  simp only [extractPixel]

end Papers.arxiv_2511_06573

end
