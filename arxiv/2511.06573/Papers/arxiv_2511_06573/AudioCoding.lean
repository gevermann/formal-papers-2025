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

public import Papers.arxiv_2511_06573.Defs

/-!
# Audio Sample Digitization and Binary-to-BCD (Double-Dabble) Coding

Formalization of Stage 1 of SteganoSNN (`arXiv:2511.06573`, Section 3.2 `main.tex:220`,
Figure 1 `main.tex:167-170`, Example 2 `main.tex:331-332`, and the FPGA Encryptor's
Binary-to-BCD Double-Dabble Digit Extractor in Section 3.7 `main.tex:399-402`).

## Main definitions

* `IsCanonicalDigitSeq`: exact characterization of the image of `encodeSampleDigits` inside
  `DigitSeq` (sign in `{0, 1}`, magnitude in `[0, 32767]` for sign `0` and `[1, 32768]` for
  sign `1`).
* `BCDRegister`, `doubleDabbleAdd3`, `doubleDabbleStep`, `doubleDabble16`: executable
  hardware-level shift-and-add-3 (Double-Dabble) converter mapping a 16-bit unsigned magnitude
  into five decimal BCD digits.

## Main results

* `decodeSample_encodeSampleDigits`: exact lossless round-trip recovery for every 16-bit signed
  PCM sample `s : Int16` (`[-32768, 32767]`), including `-32768`, `0`, and `+32767`.
* `encodeSampleDigits_injective`: injectivity of sign-magnitude decimal digitization.
* `encodeSampleDigits_decodeSample_of_canonical`: exact right-inverse on canonical sequences.
* `example2_digit_encoding`: verifies `+12345 ↦ [0, 1, 2, 3, 4, 5]` (`main.tex:170`, `332`).
* `doubleDabble16_correct` & `doubleDabble16_eq_encodeSampleDigits`: proves that the 16-cycle
  Double-Dabble hardware circuit produces the exact five decimal magnitude digits of every
  16-bit unsigned integer and agrees identically with `encodeSampleDigits` on all `Int16` samples.
-/

public section

namespace Papers.arxiv_2511_06573

/-! ### Signed 16-Bit PCM Bounds and Lossless Digit Codec -/

/-- Every 16-bit signed PCM sample lies in `[-32768, 32767]` (`main.tex:167`, `main.tex:220`). -/
theorem int16_toInt_bounds (s : Int16) : -32768 ≤ s.toInt ∧ s.toInt ≤ 32767 :=
  ⟨Int16.le_toInt s, Int16.toInt_le s⟩

/-- Every 16-bit signed PCM sample has unsigned magnitude at most `32768 < 10^5`. -/
theorem int16_natAbs_le (s : Int16) : s.toInt.natAbs ≤ 32768 := by
  have ⟨hlo, hhi⟩ := int16_toInt_bounds s
  omega

/-- The sign digit produced by `encodeSampleDigits` is always `0` (non-negative) or `1`
(negative). -/
theorem encodeSampleDigits_sign_le_one (s : Int16) : (encodeSampleDigits s 0).val ≤ 1 := by
  rw [encodeSampleDigits_zero]
  by_cases h : 0 ≤ s.toInt <;> simp [h]

/-- Decoding the five magnitude digits of `encodeSampleDigits s` recovers `|s|` exactly. -/
theorem decodeSampleMagnitude_encodeSampleDigits (s : Int16) :
    decodeSampleMagnitude (encodeSampleDigits s) = s.toInt.natAbs := by
  have hle := int16_natAbs_le s
  rw [decodeSampleMagnitude_eq]
  simp only [encodeSampleDigits_one, encodeSampleDigits_two, encodeSampleDigits_three,
    encodeSampleDigits_four, encodeSampleDigits_five]
  omega

/-- Decoding the signed integer value of `encodeSampleDigits s` recovers `s.toInt` exactly. -/
theorem decodeSampleInt_encodeSampleDigits (s : Int16) :
    decodeSampleInt (encodeSampleDigits s) = s.toInt := by
  rw [decodeSampleInt_eq, encodeSampleDigits_zero, decodeSampleMagnitude_encodeSampleDigits]
  by_cases h : 0 ≤ s.toInt
  · simp [h]
  · simp only [h, ↓reduceIte, one_ne_zero]
    have hneg : (s.toInt.natAbs : ℤ) = -s.toInt := Int.ofNat_natAbs_of_nonpos (by omega)
    omega

/-- Lossless round-trip recovery of every 16-bit signed PCM audio sample `s : Int16` from its
six-digit sign-magnitude decimal encoding (`main.tex:220`, `main.tex:362`). -/
@[simp] theorem decodeSample_encodeSampleDigits (s : Int16) :
    decodeSample (encodeSampleDigits s) = s := by
  rw [decodeSample_eq, decodeSampleInt_encodeSampleDigits, Int16.ofInt_toInt]

/-- Sign-magnitude decimal digitization is injective on all `Int16` audio samples. -/
theorem encodeSampleDigits_injective : Function.Injective encodeSampleDigits :=
  Function.LeftInverse.injective decodeSample_encodeSampleDigits

/-- Canonical six-digit sequences representing 16-bit signed PCM audio samples:
sign `0` with magnitude in `[0, 32767]`, or sign `1` with magnitude in `[1, 32768]`
(excluding redundant negative zero). -/
def IsCanonicalDigitSeq (seq : DigitSeq) : Prop :=
  ((seq 0).val = 0 ∧ decodeSampleMagnitude seq ≤ 32767) ∨
    ((seq 0).val = 1 ∧ 1 ≤ decodeSampleMagnitude seq ∧ decodeSampleMagnitude seq ≤ 32768)

/-- Characterization of `IsCanonicalDigitSeq`. -/
theorem isCanonicalDigitSeq_iff (seq : DigitSeq) :
    IsCanonicalDigitSeq seq ↔
      ((seq 0).val = 0 ∧ decodeSampleMagnitude seq ≤ 32767) ∨
        ((seq 0).val = 1 ∧ 1 ≤ decodeSampleMagnitude seq ∧ decodeSampleMagnitude seq ≤ 32768) :=
  Iff.rfl

/-- Every encoded `Int16` sample produces a canonical six-digit sequence. -/
theorem encodeSampleDigits_isCanonical (s : Int16) :
    IsCanonicalDigitSeq (encodeSampleDigits s) := by
  rw [isCanonicalDigitSeq_iff, encodeSampleDigits_zero, decodeSampleMagnitude_encodeSampleDigits]
  have ⟨hlo, hhi⟩ := int16_toInt_bounds s
  by_cases h : 0 ≤ s.toInt
  · left; simp [h]; omega
  · right; simp [h]; omega

private lemma int16_toInt_ofInt_eq {z : ℤ} (hlo : -32768 ≤ z) (hhi : z ≤ 32767) :
    (Int16.ofInt z).toInt = z := by
  rw [Int16.toInt_ofInt, Int.bmod_def]
  have hsize : (Int16.size : ℕ) = 65536 := rfl
  rw [hsize]
  split_ifs <;> omega

/-- On canonical six-digit sequences, `encodeSampleDigits` is the exact right inverse of
`decodeSample`. -/
theorem encodeSampleDigits_decodeSample_of_canonical {seq : DigitSeq}
    (h : IsCanonicalDigitSeq seq) :
    encodeSampleDigits (decodeSample seq) = seq := by
  have hInt : (decodeSample seq).toInt = decodeSampleInt seq := by
    rw [decodeSample_eq]
    apply int16_toInt_ofInt_eq
    · rw [decodeSampleInt_eq]
      rcases h with ⟨hs, _⟩ | ⟨hs, _, hm⟩
      · simp [hs]
      · simp [show (seq 0).val ≠ 0 by omega]; omega
    · rw [decodeSampleInt_eq]
      rcases h with ⟨hs, hm⟩ | ⟨hs, _, _⟩
      · simp [hs]; omega
      · simp [show (seq 0).val ≠ 0 by omega]
  have hMag : decodeSampleMagnitude seq =
      10000 * (seq 1).val + 1000 * (seq 2).val + 100 * (seq 3).val +
        10 * (seq 4).val + (seq 5).val := decodeSampleMagnitude_eq seq
  have h1 := (seq 1).isLt
  have h2 := (seq 2).isLt
  have h3 := (seq 3).isLt
  have h4 := (seq 4).isLt
  have h5 := (seq 5).isLt
  have hAbs : (decodeSample seq).toInt.natAbs = decodeSampleMagnitude seq := by
    rw [hInt, decodeSampleInt_eq]
    rcases h with ⟨hs, _⟩ | ⟨hs, _, _⟩
    · simp [hs]
    · simp [show (seq 0).val ≠ 0 by omega]
  funext i
  rcases i with ⟨v, hv⟩
  match v, hv with
  | 0, _ =>
    apply Fin.ext
    change (encodeSampleDigits (decodeSample seq) 0).val = (seq 0).val
    rw [encodeSampleDigits_zero, hInt, decodeSampleInt_eq]
    rcases h with ⟨hs, _⟩ | ⟨hs, hpos, _⟩
    · simp [hs]
    · simp [hs]
      omega
  | 1, _ =>
    apply Fin.ext
    change (encodeSampleDigits (decodeSample seq) 1).val = (seq 1).val
    rw [encodeSampleDigits_one, hAbs, hMag]; omega
  | 2, _ =>
    apply Fin.ext
    change (encodeSampleDigits (decodeSample seq) 2).val = (seq 2).val
    rw [encodeSampleDigits_two, hAbs, hMag]; omega
  | 3, _ =>
    apply Fin.ext
    change (encodeSampleDigits (decodeSample seq) 3).val = (seq 3).val
    rw [encodeSampleDigits_three, hAbs, hMag]; omega
  | 4, _ =>
    apply Fin.ext
    change (encodeSampleDigits (decodeSample seq) 4).val = (seq 4).val
    rw [encodeSampleDigits_four, hAbs, hMag]; omega
  | 5, _ =>
    apply Fin.ext
    change (encodeSampleDigits (decodeSample seq) 5).val = (seq 5).val
    rw [encodeSampleDigits_five, hAbs, hMag]; omega

/-- Verification of Example 2 and Figure 1 (`main.tex:170`, `main.tex:332`):
the audio sample `+12345` encodes to the digit sequence `[0, 1, 2, 3, 4, 5]`. -/
theorem example2_digit_encoding :
    List.ofFn (fun i => (encodeSampleDigits (12345 : Int16) i).val) = [0, 1, 2, 3, 4, 5] := by
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  change [(encodeSampleDigits (12345 : Int16) 0).val,
    (encodeSampleDigits (12345 : Int16) 1).val,
    (encodeSampleDigits (12345 : Int16) 2).val,
    (encodeSampleDigits (12345 : Int16) 3).val,
    (encodeSampleDigits (12345 : Int16) 4).val,
    (encodeSampleDigits (12345 : Int16) 5).val] = [0, 1, 2, 3, 4, 5]
  simp only [encodeSampleDigits_zero, encodeSampleDigits_one, encodeSampleDigits_two,
    encodeSampleDigits_three, encodeSampleDigits_four, encodeSampleDigits_five]
  decide

/-- Verification of the extreme negative 16-bit PCM sample `-32768`:
it encodes to `[1, 3, 2, 7, 6, 8]` and decodes losslessly back to `-32768`. -/
theorem min_int16_digit_encoding :
    List.ofFn (fun i => (encodeSampleDigits (-32768 : Int16) i).val) = [1, 3, 2, 7, 6, 8] ∧
      decodeSample (encodeSampleDigits (-32768 : Int16)) = (-32768 : Int16) := by
  refine ⟨?_, decodeSample_encodeSampleDigits (-32768 : Int16)⟩
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  change [(encodeSampleDigits (-32768 : Int16) 0).val,
    (encodeSampleDigits (-32768 : Int16) 1).val,
    (encodeSampleDigits (-32768 : Int16) 2).val,
    (encodeSampleDigits (-32768 : Int16) 3).val,
    (encodeSampleDigits (-32768 : Int16) 4).val,
    (encodeSampleDigits (-32768 : Int16) 5).val] = [1, 3, 2, 7, 6, 8]
  simp only [encodeSampleDigits_zero, encodeSampleDigits_one, encodeSampleDigits_two,
    encodeSampleDigits_three, encodeSampleDigits_four, encodeSampleDigits_five]
  decide

/-! ### Binary-to-BCD (Double-Dabble) Hardware Algorithm (§3.7, `main.tex:402`) -/

/-- A five-nibble BCD shift register holding ten-thousands through units digits
`(d₄, d₃, d₂, d₁, d₀)` in the FPGA Encryptor Digit Extractor (`main.tex:402`). -/
@[ext] structure BCDRegister where
  /-- Ten-thousands BCD nibble. -/
  d4 : ℕ
  /-- Thousands BCD nibble. -/
  d3 : ℕ
  /-- Hundreds BCD nibble. -/
  d2 : ℕ
  /-- Tens BCD nibble. -/
  d1 : ℕ
  /-- Units BCD nibble. -/
  d0 : ℕ
deriving DecidableEq

/-- All five nibbles of a `BCDRegister` hold valid decimal digits (`< 10`). -/
def BCDRegister.IsDecimal (reg : BCDRegister) : Prop :=
  reg.d4 < 10 ∧ reg.d3 < 10 ∧ reg.d2 < 10 ∧ reg.d1 < 10 ∧ reg.d0 < 10

/-- Characterization of `BCDRegister.IsDecimal`. -/
theorem BCDRegister.isDecimal_iff (reg : BCDRegister) :
    reg.IsDecimal ↔ reg.d4 < 10 ∧ reg.d3 < 10 ∧ reg.d2 < 10 ∧ reg.d1 < 10 ∧ reg.d0 < 10 :=
  Iff.rfl

/-- Base-10 integer value represented by a five-nibble `BCDRegister`. -/
def BCDRegister.toNat (reg : BCDRegister) : ℕ :=
  10000 * reg.d4 + 1000 * reg.d3 + 100 * reg.d2 + 10 * reg.d1 + reg.d0

/-- Characterization of `BCDRegister.toNat`. -/
theorem BCDRegister.toNat_eq (reg : BCDRegister) :
    reg.toNat = 10000 * reg.d4 + 1000 * reg.d3 + 100 * reg.d2 + 10 * reg.d1 + reg.d0 := by
  simp only [BCDRegister.toNat]

/-- The Double-Dabble add-3 nibble correction: add `3` whenever a BCD nibble is `≥ 5`. -/
def doubleDabbleAdd3 (d : ℕ) : ℕ :=
  if 5 ≤ d then d + 3 else d

/-- Characterization of `doubleDabbleAdd3`. -/
theorem doubleDabbleAdd3_eq (d : ℕ) :
    doubleDabbleAdd3 d = if 5 ≤ d then d + 3 else d := by
  simp only [doubleDabbleAdd3]

/-- One hardware clock cycle of the 5-digit Binary-to-BCD Double-Dabble algorithm:
apply `add3` to every nibble, then shift the 20-bit packed BCD register left by 1 bit and
shift in the incoming binary bit `bit : Bool` at bit 0 (`main.tex:402`). -/
def doubleDabbleStep (reg : BCDRegister) (bit : Bool) : BCDRegister :=
  let a0 := 2 * doubleDabbleAdd3 reg.d0 + bit.toNat
  let a1 := 2 * doubleDabbleAdd3 reg.d1 + a0 / 16
  let a2 := 2 * doubleDabbleAdd3 reg.d2 + a1 / 16
  let a3 := 2 * doubleDabbleAdd3 reg.d3 + a2 / 16
  let a4 := 2 * doubleDabbleAdd3 reg.d4 + a3 / 16
  { d4 := a4 % 16, d3 := a3 % 16, d2 := a2 % 16, d1 := a1 % 16, d0 := a0 % 16 }

/-- Overflow sharpness for `doubleDabbleStep`: dropping `reg.d4 < 5` allows a valid decimal
register (`50000`) to overflow its 5th nibble so `toNat ≠ 2 * reg.toNat`. -/
theorem doubleDabbleStep_overflow_of_ge_five :
    let reg : BCDRegister := ⟨5, 0, 0, 0, 0⟩
    reg.IsDecimal ∧ (doubleDabbleStep reg false).toNat ≠ 2 * reg.toNat := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, ?_⟩
  decide

/-- Single-nibble Double-Dabble carry identity: applying `add3` and doubling with incoming
carry `c ≤ 1` produces a valid BCD nibble `< 10`, a single-bit carry `≤ 1`, and preserves
weighted base-10 value `10 * carry + nibble = 2 * d + c`. -/
private lemma doubleDabbleNibble_spec (d c : ℕ) (hd : d < 10) (hc : c ≤ 1) :
    (2 * doubleDabbleAdd3 d + c) % 16 < 10 ∧
      (2 * doubleDabbleAdd3 d + c) / 16 ≤ 1 ∧
      10 * ((2 * doubleDabbleAdd3 d + c) / 16) + (2 * doubleDabbleAdd3 d + c) % 16 =
        2 * d + c := by
  dsimp only [doubleDabbleAdd3]
  by_cases h5 : 5 ≤ d
  · simp only [h5, ↓reduceIte]; omega
  · simp only [h5, ↓reduceIte]; omega

/-- Fundamental single-cycle invariant of the Double-Dabble circuit: whenever `reg` holds valid
decimal digits and `reg.d4 < 5` (no carry out of the 5th digit), `doubleDabbleStep reg bit`
remains a valid BCD register whose base-10 value equals `2 * reg.toNat + bit.toNat`. -/
theorem doubleDabbleStep_invariant (reg : BCDRegister) (bit : Bool)
    (hval : reg.IsDecimal) (hno : reg.d4 < 5) :
    (doubleDabbleStep reg bit).IsDecimal ∧
      (doubleDabbleStep reg bit).toNat = 2 * reg.toNat + bit.toNat := by
  rcases reg with ⟨d4, d3, d2, d1, d0⟩
  dsimp only at hno
  rcases hval with ⟨h4, h3, h2, h1, h0⟩
  dsimp only at h4 h3 h2 h1 h0
  have hb : bit.toNat ≤ 1 := by cases bit <;> decide
  have s0 := doubleDabbleNibble_spec d0 bit.toNat h0 hb
  have s1 := doubleDabbleNibble_spec d1 ((2 * doubleDabbleAdd3 d0 + bit.toNat) / 16) h1 s0.2.1
  have s2 := doubleDabbleNibble_spec d2
    ((2 * doubleDabbleAdd3 d1 + (2 * doubleDabbleAdd3 d0 + bit.toNat) / 16) / 16) h2 s1.2.1
  have s3 := doubleDabbleNibble_spec d3
    ((2 * doubleDabbleAdd3 d2 +
      (2 * doubleDabbleAdd3 d1 + (2 * doubleDabbleAdd3 d0 + bit.toNat) / 16) / 16) / 16)
    h3 s2.2.1
  have h4add : doubleDabbleAdd3 d4 = d4 := by
    dsimp only [doubleDabbleAdd3]
    simp [show ¬(5 ≤ d4) by omega]
  dsimp only [BCDRegister.IsDecimal, BCDRegister.toNat, doubleDabbleStep]
  rw [h4add]
  refine ⟨⟨?_, s3.1, s2.1, s1.1, s0.1⟩, ?_⟩ <;> omega

/-- Run `k` top-down shift-and-add-3 cycles of Double-Dabble on a 16-bit unsigned value `n`,
shifting bits `15, 14, …, 16 - k` into the BCD register. -/
def doubleDabbleLoop (n : ℕ) : ℕ → BCDRegister
  | 0 => { d4 := 0, d3 := 0, d2 := 0, d1 := 0, d0 := 0 }
  | k + 1 => doubleDabbleStep (doubleDabbleLoop n k) (n.testBit (15 - k))

/-- Inductive loop invariant for `doubleDabbleLoop`: after `k ≤ 16` cycles on any `n < 2^16`,
the register holds valid BCD digits whose decimal value equals `n / 2^(16 - k)`. -/
theorem doubleDabbleLoop_invariant (n : ℕ) (hn : n < 2 ^ 16) :
    ∀ k ≤ 16, (doubleDabbleLoop n k).IsDecimal ∧
      (doubleDabbleLoop n k).toNat = n / 2 ^ (16 - k) := by
  intro k hk
  induction k with
  | zero =>
    constructor
    · simp [doubleDabbleLoop, BCDRegister.IsDecimal]
    · simp only [doubleDabbleLoop, BCDRegister.toNat, Nat.sub_zero]
      exact (Nat.div_eq_of_lt hn).symm
  | succ k ih =>
    have hk' : k ≤ 16 := by omega
    have ⟨hval, hnat⟩ := ih hk'
    have hlt5 : (doubleDabbleLoop n k).d4 < 5 := by
      have hdiv : n / 2 ^ (16 - k) < 50000 := by
        have hpow : 2 ^ 1 ≤ 2 ^ (16 - k) := Nat.pow_le_pow_right (by omega) (by omega)
        have : n / 2 ^ (16 - k) ≤ n / 2 := Nat.div_le_div_left hpow (by omega)
        omega
      dsimp only [BCDRegister.toNat] at hnat
      omega
    have ⟨hval', hnat'⟩ := doubleDabbleStep_invariant (doubleDabbleLoop n k)
      (n.testBit (15 - k)) hval hlt5
    refine ⟨hval', ?_⟩
    rw [doubleDabbleLoop, hnat', hnat]
    have hexp : 16 - k = (15 - k) + 1 := by omega
    have hbit : (n.testBit (15 - k)).toNat = (n / 2 ^ (15 - k)) % 2 := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      cases hmod : (n / 2 ^ (15 - k)) % 2 with
      | zero => simp
      | succ m =>
        have hlt2 : (n / 2 ^ (15 - k)) % 2 < 2 := Nat.mod_lt _ (by omega)
        have hm : m = 0 := by omega
        subst hm
        simp
    have hstep : n / 2 ^ (16 - (k + 1)) =
        2 * (n / 2 ^ (16 - k)) + (n / 2 ^ (15 - k)) % 2 := by
      have h1 : 16 - (k + 1) = 15 - k := by omega
      rw [h1, hexp, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
      have := Nat.div_add_mod (n / 2 ^ (15 - k)) 2
      omega
    rw [hbit, hstep]

/-- Complete 16-cycle FPGA Binary-to-BCD Double-Dabble converter (`main.tex:402`), returning
the five decimal digits `(d₄, d₃, d₂, d₁, d₀) : Fin 5 → Digit` of any 16-bit unsigned integer
`n : Fin (2 ^ 16)`. -/
def doubleDabble16 (n : Fin (2 ^ 16)) : Fin 5 → Digit :=
  let reg := doubleDabbleLoop n.val 16
  have hval : reg.IsDecimal := (doubleDabbleLoop_invariant n.val n.isLt 16 (le_refl 16)).1
  fun i => match i with
  | ⟨0, _⟩ => ⟨reg.d4, hval.1⟩
  | ⟨1, _⟩ => ⟨reg.d3, hval.2.1⟩
  | ⟨2, _⟩ => ⟨reg.d2, hval.2.2.1⟩
  | ⟨3, _⟩ => ⟨reg.d1, hval.2.2.2.1⟩
  | ⟨4, _⟩ => ⟨reg.d0, hval.2.2.2.2⟩

/-- Exact correctness of the 16-cycle Double-Dabble circuit: for every 16-bit unsigned value
`n : Fin (2 ^ 16)`, the reconstructed base-10 value of its five BCD output digits equals `n`. -/
theorem doubleDabble16_correct (n : Fin (2 ^ 16)) :
    10000 * (doubleDabble16 n 0).val + 1000 * (doubleDabble16 n 1).val +
      100 * (doubleDabble16 n 2).val + 10 * (doubleDabble16 n 3).val +
      (doubleDabble16 n 4).val = n.val := by
  have h := (doubleDabbleLoop_invariant n.val n.isLt 16 (le_refl 16)).2
  simpa [doubleDabble16, BCDRegister.toNat] using h

/-- Exact equivalence between the FPGA Encryptor's Double-Dabble Digit Extractor (§3.7,
`main.tex:402`) and the software decimal digit encoder `encodeSampleDigits` (§3.2, `main.tex:220`)
on every 16-bit signed PCM audio sample `s : Int16`. -/
theorem doubleDabble16_eq_encodeSampleDigits (s : Int16) (i : Fin 5) :
    doubleDabble16 ⟨s.toInt.natAbs, by have := int16_natAbs_le s; omega⟩ i =
      encodeSampleDigits s i.succ := by
  let n : Fin (2 ^ 16) := ⟨s.toInt.natAbs, by have := int16_natAbs_le s; omega⟩
  have hcorr := doubleDabble16_correct n
  have h0 := (doubleDabble16 n 0).isLt
  have h1 := (doubleDabble16 n 1).isLt
  have h2 := (doubleDabble16 n 2).isLt
  have h3 := (doubleDabble16 n 3).isLt
  have h4 := (doubleDabble16 n 4).isLt
  have hn : n.val = s.toInt.natAbs := rfl
  rw [hn] at hcorr
  rcases i with ⟨v, hv⟩
  match v, hv with
  | 0, _ =>
    apply Fin.ext
    change (doubleDabble16 n 0).val = (encodeSampleDigits s 1).val
    rw [encodeSampleDigits_one]; omega
  | 1, _ =>
    apply Fin.ext
    change (doubleDabble16 n 1).val = (encodeSampleDigits s 2).val
    rw [encodeSampleDigits_two]; omega
  | 2, _ =>
    apply Fin.ext
    change (doubleDabble16 n 2).val = (encodeSampleDigits s 3).val
    rw [encodeSampleDigits_three]; omega
  | 3, _ =>
    apply Fin.ext
    change (doubleDabble16 n 3).val = (encodeSampleDigits s 4).val
    rw [encodeSampleDigits_four]; omega
  | 4, _ =>
    apply Fin.ext
    change (doubleDabble16 n 4).val = (encodeSampleDigits s 5).val
    rw [encodeSampleDigits_five]; omega

end Papers.arxiv_2511_06573

end
