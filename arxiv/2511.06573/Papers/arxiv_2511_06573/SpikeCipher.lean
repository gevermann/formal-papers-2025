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

public import Cslib.Crypto.Protocols.PerfectSecrecy.Defs
public import Cslib.Crypto.Protocols.PerfectSecrecy.Encryption
public import Papers.arxiv_2511_06573.Defs
import Cslib.Crypto.Protocols.PerfectSecrecy.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases

/-!
# Spike-Train Modulo-16 Cipher, Modulus Optimality, and Section 3.5 Ambiguity Analysis

Formalization of Table 2 (`main.tex:292-312`), Section 3.3 (`main.tex:314-325`),
Example 1 (`main.tex:317-322`), Section 3.5 (`main.tex:357-370`), and Example 3
(`main.tex:364-370`) of Sahoo et al. (`arXiv:2511.06573`).

## Main definitions

* `matchesCandidateAndKey`: literal Section 3.5 candidate-set + `KEY` index matching relation.
* `decodeDigitByRemainder`, `decodeDigitByRemainderTotal`: injective inverse lookup of Table 2's
  modulo-16 remainder table (matching `Key_and_Map.py` in Algorithm 2, `main.tex:387`).
* `decodeDigitByTimestampKey`, `decodeDigitWithQuotientKey`: quotient-augmented `(r, k, q)`
  spike-pattern decoder recovering the exact timestamp `t = r + 16 * q` before pattern lookup.
* `digitEncScheme`: instantiation of upstream `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`
  for the Table 2 digit cipher.

## Main results

* `spikePattern_length`, `spikePattern_pairwise_lt`, `spikePattern_mem_le_window`,
  `spikePattern_strictAnti_in_digit`, `spikePattern_timestamp_key_unique`: structural
  verification of Table 2 and global uniqueness of `(timestamp, keyIndex)`.
* `encryptDigit_injective`, `encryptDigit_ne_zero`, `chosenTimestamp_at_keyIndex`: Table 2
  consistency and injectivity of modulo-16 remainders.
* `mod_eight_remainder_collision` & `exists_injective_zero_preserving_pow2_iff`: pigeonhole
  proof of Section 3.3's modulus-16 optimality claim (`main.tex:315`).
* `candidatePositions_spec`, `example1_digit6`, `example3_digit1_unique`: verification of
  candidate-set coverage and Examples 1 and 3.
* `section3_5_key_disambiguation_refuted` & `table2_no_key_selection_resolves_all_collisions`:
  concrete disproof showing that `(remainder, KEY)` alone still leaves three colliding digit
  pairs on Table 2 (`(2, 5)` at `(7, 0)`, `(4, 9)` at `(5, 1)`, `(6, 4)` at `(12, 3)`), and
  that no distinct-remainder re-selection of indices in Table 2 avoids the `(7, 0)` collision.
* `decodeDigitByRemainder_encryptDigit` & `decodeDigitWithQuotientKey_encrypt`: two lossless
  decoders repairing the Section 3.5 ambiguity.
* `digitEncScheme_not_perfectlySecret`: application of `Cslib`'s Shannon key-space bound to
  the fixed-table substitution cipher.
-/

public section

namespace Papers.arxiv_2511_06573

open Cslib.Crypto.Protocols.PerfectSecrecy

/-! ### Table 2 Structural Verification (`main.tex:292-312`) -/

/-- Each digit `d ∈ {0, …, 9}` in Table 2 has exactly `d` recorded spikes. -/
theorem spikePattern_length (d : Digit) : (spikePattern d).length = d.val := by
  fin_cases d <;> simp

/-- Every spike pattern in Table 2 is strictly increasing in time. -/
theorem spikePattern_pairwise_lt (d : Digit) : (spikePattern d).Pairwise (· < ·) := by
  fin_cases d <;> simp

/-- Every spike timestamp recorded in Table 2 lies inside the `0..60` ms window. -/
theorem spikePattern_mem_le_window (d : Digit) {t : ℕ} (ht : t ∈ spikePattern d) :
    t ≤ simWindowMax := by
  rw [simWindowMax_eq]
  fin_cases d <;> simp at ht <;> omega

private lemma spikePattern_step_lt (n k : ℕ) (hn : n + 1 < 10) (hk : k < n) :
    (spikePattern ⟨n + 1, hn⟩)[k]'(by rw [spikePattern_length]; dsimp; omega) <
      (spikePattern ⟨n, by omega⟩)[k]'(by rw [spikePattern_length]; dsimp; omega) := by
  match n, hn with
  | 1, _ =>
    have hk0 : k = 0 := by omega
    subst hk0; simp
  | 2, _ =>
    interval_cases k <;> simp
  | 3, _ =>
    interval_cases k <;> simp
  | 4, _ =>
    interval_cases k <;> simp
  | 5, _ =>
    interval_cases k <;> simp
  | 6, _ =>
    interval_cases k <;> simp
  | 7, _ =>
    interval_cases k <;> simp
  | 8, _ =>
    interval_cases k <;> simp

private lemma spikePattern_lt_of_val_lt {n₁ n₂ k : ℕ} (h12 : n₁ < n₂) (hn₂ : n₂ < 10)
    (hk : k < n₁) :
    (spikePattern ⟨n₂, hn₂⟩)[k]'(by rw [spikePattern_length]; dsimp; omega) <
      (spikePattern ⟨n₁, by omega⟩)[k]'(by rw [spikePattern_length]; dsimp; omega) := by
  induction n₂ with
  | zero => omega
  | succ m ih =>
    by_cases heq : n₁ = m
    · subst heq
      exact spikePattern_step_lt n₁ k hn₂ hk
    · have hlt : n₁ < m := by omega
      exact lt_trans (spikePattern_step_lt m k hn₂ (by omega)) (ih hlt (by omega))

/-- Discrete Table 2 monotonicity: at any shared spike index `k`, higher digits (higher input
currents) have strictly earlier spike timestamps (`t₂ < t₁`). -/
theorem spikePattern_strictAnti_in_digit {d₁ d₂ : Digit} {k t₁ t₂ : ℕ} (h12 : d₁ < d₂)
    (h1 : (spikePattern d₁)[k]? = some t₁) (h2 : (spikePattern d₂)[k]? = some t₂) :
    t₂ < t₁ := by
  have hk₁ : k < (spikePattern d₁).length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h1
    cases h1
  have hk₂ : k < (spikePattern d₂).length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h2
    cases h2
  have ht₁ : (spikePattern d₁)[k]'hk₁ = t₁ := by
    rw [List.getElem?_eq_getElem hk₁] at h1
    exact Option.some.inj h1
  have ht₂ : (spikePattern d₂)[k]'hk₂ = t₂ := by
    rw [List.getElem?_eq_getElem hk₂] at h2
    exact Option.some.inj h2
  rw [← ht₁, ← ht₂]
  have hk_val : k < d₁.val := by rwa [spikePattern_length] at hk₁
  exact spikePattern_lt_of_val_lt h12 d₂.isLt hk_val

/-- Global uniqueness of `(timestamp, keyIndex)` across all entries of Table 2:
no two distinct digits ever share the same spike timestamp at the same ordinal index `k`. -/
theorem spikePattern_timestamp_key_unique {d₁ d₂ : Digit} {k t : ℕ}
    (h1 : (spikePattern d₁)[k]? = some t) (h2 : (spikePattern d₂)[k]? = some t) :
    d₁ = d₂ := by
  rcases lt_trichotomy d₁ d₂ with hlt | heq | hgt
  · exact absurd (spikePattern_strictAnti_in_digit hlt h1 h2) (lt_irrefl t)
  · exact heq
  · exact absurd (spikePattern_strictAnti_in_digit hgt h2 h1) (lt_irrefl t)

/-- For every non-zero digit `d ≠ 0`, `keyIndex d = some k` indexes `chosenTimestamp d` in
`spikePattern d` (`main.tex:292-312`). -/
theorem chosenTimestamp_at_keyIndex (d : Digit) (hd : d ≠ 0) :
    ∃ k, keyIndex d = some k ∧ (spikePattern d)[k]? = some (chosenTimestamp d) := by
  fin_cases d
  · exact absurd rfl hd
  · exact ⟨0, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨3, by simp⟩
  · exact ⟨3, by simp⟩
  · exact ⟨5, by simp⟩
  · exact ⟨4, by simp⟩
  · exact ⟨7, by simp⟩

/-- Euclidean decomposition of each chosen timestamp into its 4-bit ciphertext remainder and
2-bit quotient index: `chosenTimestamp d = encryptDigit d + 16 * quotientIndex d`. -/
theorem chosenTimestamp_eq_rem_add_quot (d : Digit) :
    chosenTimestamp d = (encryptDigit d).val + 16 * (quotientIndex d).val := by
  rw [val_encryptDigit, val_quotientIndex]
  have := Nat.mod_add_div (chosenTimestamp d) 16
  omega

/-- Digit `0` encrypts to remainder `0` (`main.tex:300`, `main.tex:315`). -/
@[simp] theorem encryptDigit_zero : encryptDigit 0 = 0 := by
  apply Fin.ext
  simp

/-- Every non-zero digit `1..9` encrypts to a non-zero modulo-16 remainder (`main.tex:226`). -/
theorem encryptDigit_ne_zero (d : Digit) (hd : d ≠ 0) : encryptDigit d ≠ 0 := by
  fin_cases d
  · exact absurd rfl hd
  all_goals
    intro h
    have hv := congrArg Fin.val h
    simp at hv

/-- Repair 1 (matching `Key_and_Map.py`'s exported digit–remainder JSON map in Algorithm 2,
`main.tex:387`): direct inverse of Table 2's injective modulo-16 remainder table. -/
def decodeDigitByRemainder (r : Nibble) : Option Digit :=
  match r.val with
  | 0  => some 0
  | 11 => some 1
  | 7  => some 2
  | 13 => some 3
  | 5  => some 4
  | 2  => some 5
  | 12 => some 6
  | 4  => some 7
  | 9  => some 8
  | 6  => some 9
  | _  => none

/-- Exact lossless decoding via Table 2's injective remainder map (`Repair 1`). -/
@[simp] theorem decodeDigitByRemainder_encryptDigit (d : Digit) :
    decodeDigitByRemainder (encryptDigit d) = some d := by
  fin_cases d <;> simp [decodeDigitByRemainder]

/-- All ten modulo-16 remainders in Table 2 (`{0, 11, 7, 13, 5, 2, 12, 4, 9, 6}`) are pairwise
distinct (`main.tex:226`, `main.tex:315`). -/
theorem encryptDigit_injective : Function.Injective encryptDigit := by
  intro d₁ d₂ h
  have hdec := congrArg decodeDigitByRemainder h
  simp only [decodeDigitByRemainder_encryptDigit, Option.some.injEq] at hdec
  exact hdec

/-- Characterization of `decodeDigitByRemainder`: returns `some d` iff `encryptDigit d = r`. -/
theorem decodeDigitByRemainder_eq_some_iff (r : Nibble) (d : Digit) :
    decodeDigitByRemainder r = some d ↔ encryptDigit d = r := by
  constructor
  · intro h
    rcases r with ⟨v, hv⟩
    dsimp only [decodeDigitByRemainder] at h
    match v, hv with
    | 0, _ | 2, _ | 4, _ | 5, _ | 6, _ | 7, _ | 9, _ | 11, _ | 12, _ | 13, _ =>
      have hd := Option.some.inj h
      subst hd
      apply Fin.ext
      simp
    | 1, _ | 3, _ | 8, _ | 10, _ | 14, _ | 15, _ =>
      cases h
  · rintro rfl
    exact decodeDigitByRemainder_encryptDigit d

/-- Totalized remainder decoder returning `0` on unused 4-bit nibbles (used to instantiate
`Cslib`'s total `EncScheme.dec`). -/
def decodeDigitByRemainderTotal (r : Nibble) : Digit :=
  (decodeDigitByRemainder r).getD 0

/-- Exact left-inverse property of `decodeDigitByRemainderTotal`. -/
@[simp] theorem decodeDigitByRemainderTotal_encryptDigit (d : Digit) :
    decodeDigitByRemainderTotal (encryptDigit d) = d := by
  simp [decodeDigitByRemainderTotal]

/-- Verification of Example 1 (`main.tex:317-322`): digit `6` has spike pattern
`[20, 28, 36, 44, 52, 59]`, chosen timestamp `44`, remainder `12`, and `KEY = 3`. -/
theorem example1_digit6 :
    spikePattern 6 = [20, 28, 36, 44, 52, 59] ∧
      chosenTimestamp 6 = 44 ∧
      encryptDigit 6 = 12 ∧
      keyIndex 6 = some 3 := by
  refine ⟨by simp, by simp, ?_, by simp⟩
  apply Fin.ext
  simp

/-! ### Modulus-16 Optimality and Key Space (§3.3, `main.tex:315, 324`) -/

/-- Pigeonhole bound: no modulus `m < 10` admits an injective encoding of the ten decimal
digits. -/
theorem no_injective_digit_map_of_lt_ten {m : ℕ} (hm : m < 10) (f : Digit → Fin m) :
    ¬ Function.Injective f := by
  intro hinj
  have hcard := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hcard
  omega

/-- Modulo-8 collision inevitability (`main.tex:315`: "Smaller moduli such as 8 would cause
remainder collisions"): every map `Digit → Fin 8` has two distinct colliding digits. -/
theorem mod_eight_remainder_collision (f : Digit → Fin 8) :
    ∃ d₁ d₂ : Digit, d₁ ≠ d₂ ∧ f d₁ = f d₂ := by
  by_contra h
  push Not at h
  apply no_injective_digit_map_of_lt_ten (by omega : 8 < 10) f
  intro d₁ d₂ heq
  by_contra hne
  exact h d₁ d₂ hne heq

/-- Bit-width optimality of modulo-16 (`main.tex:315`): a `b`-bit modulus `2^b` admits an
injective, zero-preserving digit cipher iff `4 ≤ b`. Thus `b = 4` (modulus `16`) is the unique
minimum power-of-2 modulus avoiding remainder collisions. -/
theorem exists_injective_zero_preserving_pow2_iff (b : ℕ) :
    (∃ f : Digit → Fin (2 ^ b), Function.Injective f ∧ f 0 = 0) ↔ 4 ≤ b := by
  constructor
  · rintro ⟨f, hinj, _⟩
    by_contra hlt
    have hb : b ≤ 3 := by omega
    have hpow : 2 ^ b ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) hb
    exact no_injective_digit_map_of_lt_ten (by omega) f hinj
  · intro hb
    have h16 : 16 ≤ 2 ^ b := by
      calc
        16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb
    refine ⟨fun d => ⟨(encryptDigit d).val, lt_of_lt_of_le (encryptDigit d).isLt h16⟩, ?_, ?_⟩
    · intro d₁ d₂ h
      apply encryptDigit_injective
      apply Fin.ext
      exact congrArg (fun x : Fin (2 ^ b) => x.val) h
    · apply Fin.ext
      simp

/-- Exact characterization of Section 3.5's candidate spike positions (`main.tex:358-361`):
`t ∈ candidatePositions r` iff `t ≤ 60` and `t % 16 = r`. -/
theorem candidatePositions_spec (r : Nibble) (t : ℕ) :
    t ∈ candidatePositions r ↔ t ≤ simWindowMax ∧ t % 16 = r.val := by
  rw [candidatePositions_eq]
  simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq,
    simWindowMax_eq]
  have hr : r.val < 16 := r.isLt
  constructor
  · rintro ⟨ht | ht | ht | ht, hle⟩ <;> exact ⟨hle, by omega⟩
  · rintro ⟨hle, hmod⟩
    refine ⟨?_, hle⟩
    have hq : t / 16 < 4 := by omega
    have hdiv := Nat.div_add_mod t 16
    interval_cases (t / 16) <;> omega

/-- Cardinality of the cipher–key pair space `Fin 16 × Fin N` for a digit with `N` spikes
equals `16 * N` (`main.tex:324`). -/
theorem keySpace_card (N : ℕ) : Fintype.card (Nibble × Fin N) = 16 * N := by
  simp [Fintype.card_prod, Fintype.card_fin]

/-! ### Section 3.5 Candidate-Set + `KEY` Decryption & Ambiguity Analysis (`main.tex:357-370`) -/

/-- Literal Section 3.5 candidate-set + `KEY` matching predicate (`main.tex:358-363`):
digit `d` matches remainder `r` and spike index `k` iff its `k`-th spike timestamp lies in
`candidatePositions r` (i.e., lies in `{r, r+16, r+32, r+48} ∩ [0, 60]`). -/
def matchesCandidateAndKey (r : Nibble) (k : ℕ) (d : Digit) : Prop :=
  ∃ t ∈ candidatePositions r, (spikePattern d)[k]? = some t

/-- Characterization of `matchesCandidateAndKey`. -/
theorem matchesCandidateAndKey_iff (r : Nibble) (k : ℕ) (d : Digit) :
    matchesCandidateAndKey r k d ↔
      ∃ t, t ≤ simWindowMax ∧ t % 16 = r.val ∧ (spikePattern d)[k]? = some t := by
  dsimp only [matchesCandidateAndKey]
  constructor
  · rintro ⟨t, ht, hget⟩
    have ⟨hle, hmod⟩ := (candidatePositions_spec r t).mp ht
    exact ⟨t, hle, hmod, hget⟩
  · rintro ⟨t, hle, hmod, hget⟩
    exact ⟨t, (candidatePositions_spec r t).mpr ⟨hle, hmod⟩, hget⟩

/-- Verification of Example 3's candidate set (`main.tex:367`): for remainder `11`, the
candidate spike positions in `[0, 60]` are `[11, 27, 43, 59]`. -/
theorem example3_candidatePositions : candidatePositions 11 = [11, 27, 43, 59] := by
  rw [candidatePositions_eq]
  simp

/-- Verification of Example 3 (`main.tex:367-368`): for remainder `11` and `KEY = 0`, digit `1`
is the unique matching digit in Table 2. -/
theorem example3_digit1_unique (d : Digit) : matchesCandidateAndKey 11 0 d ↔ d = 1 := by
  rw [matchesCandidateAndKey_iff]
  fin_cases d <;> simp

/-- Soundness of Section 3.5's `(remainder, KEY)` lookup on six of the nine non-zero digits
in Table 2 (`d ∈ {1, 3, 5, 7, 8, 9}`). -/
theorem matchesCandidateAndKey_unique_on_six_digits :
    (∀ d : Digit, matchesCandidateAndKey (encryptDigit 1) 0 d ↔ d = 1) ∧
    (∀ d : Digit, matchesCandidateAndKey (encryptDigit 3) 1 d ↔ d = 3) ∧
    (∀ d : Digit, matchesCandidateAndKey (encryptDigit 5) 3 d ↔ d = 5) ∧
    (∀ d : Digit, matchesCandidateAndKey (encryptDigit 7) 5 d ↔ d = 7) ∧
    (∀ d : Digit, matchesCandidateAndKey (encryptDigit 8) 4 d ↔ d = 8) ∧
    (∀ d : Digit, matchesCandidateAndKey (encryptDigit 9) 7 d ↔ d = 9) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro d
    rw [matchesCandidateAndKey_iff]
    fin_cases d <;> simp

/-- Disproof of the literal Section 3.5 claim (`main.tex:362`) that the pre-shared `KEY` index
resolves all candidate-set ambiguity on Table 2 (`main.tex:292-312`):
for three of the nine non-zero digits (`2`, `4`, `6`), `(encryptDigit d, keyIndex d)` still
matches a second distinct digit in Table 2 because their spikes at index `KEY` differ by `16`:
* Digit `2` `(r = 7, k = 0)`: `P₂[0] = 39` collides with `P₅[0] = 23` (`39 ≡ 23 ≡ 7 (mod 16)`).
* Digit `4` `(r = 5, k = 1)`: `P₄[1] = 37` collides with `P₉[1] = 21` (`37 ≡ 21 ≡ 5 (mod 16)`).
* Digit `6` `(r = 12, k = 3)`: `P₆[3] = 44` collides with `P₄[3] = 60` (`44 ≡ 60 ≡ 12 (mod 16)`).
-/
theorem section3_5_key_disambiguation_refuted :
    (matchesCandidateAndKey (encryptDigit 2) 0 2 ∧
      matchesCandidateAndKey (encryptDigit 2) 0 5) ∧
    (matchesCandidateAndKey (encryptDigit 4) 1 4 ∧
      matchesCandidateAndKey (encryptDigit 4) 1 9) ∧
    (matchesCandidateAndKey (encryptDigit 6) 3 6 ∧
      matchesCandidateAndKey (encryptDigit 6) 3 4) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [matchesCandidateAndKey_iff]; exact ⟨39, by simp⟩
  · rw [matchesCandidateAndKey_iff]; exact ⟨23, by simp⟩
  · rw [matchesCandidateAndKey_iff]; exact ⟨37, by simp⟩
  · rw [matchesCandidateAndKey_iff]; exact ⟨21, by simp⟩
  · rw [matchesCandidateAndKey_iff]; exact ⟨44, by simp⟩
  · rw [matchesCandidateAndKey_iff]; exact ⟨60, by simp⟩

/-- Strengthened impossibility theorem for Table 2: for *any* assignment `sel : Digit → ℕ`
choosing one spike index per non-zero digit in Table 2 whose induced modulo-16 remainders are
pairwise distinct across non-zero digits, digit `2` is forced to `(r = 7, k = 0)` and collides
with digit `5` (`P₅[0] = 23 ≡ 7 (mod 16)`). Hence no index re-selection on Table 2 can make
Section 3.5's `(remainder, KEY)` candidate-set matcher globally unambiguous. -/
theorem table2_no_key_selection_resolves_all_collisions (sel : Digit → ℕ)
    (hvalid : ∀ d : Digit, d ≠ 0 → sel d < (spikePattern d).length)
    (hinj : ∀ d₁ d₂ : Digit, (hd₁ : d₁ ≠ 0) → (hd₂ : d₂ ≠ 0) →
      (spikePattern d₁)[sel d₁]'(hvalid d₁ hd₁) % 16 =
        (spikePattern d₂)[sel d₂]'(hvalid d₂ hd₂) % 16 → d₁ = d₂) :
    ∃ d d' : Digit, ∃ hd : d ≠ 0, d ≠ d' ∧
      let r : Nibble :=
        ⟨(spikePattern d)[sel d]'(hvalid d hd) % 16, Nat.mod_lt _ (by omega)⟩
      matchesCandidateAndKey r (sel d) d ∧ matchesCandidateAndKey r (sel d) d' := by
  have h1len : sel 1 < 1 := by simpa using hvalid 1 (by decide)
  have hsel1 : sel 1 = 0 := by omega
  have h2len : sel 2 < 2 := by simpa using hvalid 2 (by decide)
  have hsel2 : sel 2 = 0 := by
    by_contra hne
    have hsel2_eq : sel 2 = 1 := by omega
    have hsame : (spikePattern 1)[sel 1]'(hvalid 1 (by decide)) % 16 =
        (spikePattern 2)[sel 2]'(hvalid 2 (by decide)) % 16 := by
      simp [hsel1, hsel2_eq]
    have h12 : (1 : Digit) = 2 := hinj 1 2 (by decide) (by decide) hsame
    exact absurd h12 (by decide)
  refine ⟨2, 5, by decide, by decide, ?_, ?_⟩
  · rw [matchesCandidateAndKey_iff]
    exact ⟨39, by simp [hsel2]⟩
  · rw [matchesCandidateAndKey_iff]
    exact ⟨23, by simp [hsel2]⟩

/-! ### Sharp Repair 2: Quotient-Augmented `(r, KEY, q)` Timestamp-Key Decoder -/

/-- Repair 2 (quotient-augmented spike lookup): given ciphertext remainder `r : Nibble`,
spike index `k : ℕ`, and 2-bit quotient `q : Fin 4`, reconstruct `t = r + 16 * q` and locate
the unique digit in Table 2 whose `k`-th spike equals `t`. -/
def decodeDigitByTimestampKey (r : Nibble) (k : ℕ) (q : Fin 4) : Option Digit :=
  let t := r.val + 16 * q.val
  (List.finRange 10).find? (fun d => (spikePattern d)[k]? == some t)

/-- Exact lossless recovery of every non-zero digit via quotient-augmented `(r, KEY, q)`
spike-pattern lookup (`Repair 2`). -/
theorem decodeDigitByTimestampKey_encrypt (d : Digit) (hd : d ≠ 0) {k : ℕ}
    (hk : keyIndex d = some k) :
    decodeDigitByTimestampKey (encryptDigit d) k (quotientIndex d) = some d := by
  rcases d with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact absurd rfl hd
  | 1, _ =>
    have hk' : k = 0 := (Option.some.inj (by simpa using hk)).symm
    subst hk'; simp [decodeDigitByTimestampKey, List.finRange]
  | 2, _ =>
    have hk' : k = 0 := (Option.some.inj (by simpa using hk)).symm
    subst hk'; simp [decodeDigitByTimestampKey, List.finRange]
  | 3, _ =>
    have hk' : k = 1 := (Option.some.inj (by simpa using hk)).symm
    subst hk'; simp [decodeDigitByTimestampKey, List.finRange]
  | 4, _ =>
    have hk' : k = 1 := (Option.some.inj (by simpa using hk)).symm
    subst hk'; simp [decodeDigitByTimestampKey, List.finRange]
  | 5, _ =>
    have hk' : k = 3 := (Option.some.inj (by simpa using hk)).symm
    subst hk'; simp [decodeDigitByTimestampKey, List.finRange]
  | 6, _ =>
    have hk' : k = 3 := (Option.some.inj (by simpa using hk)).symm
    subst hk'; simp [decodeDigitByTimestampKey, List.finRange]
  | 7, _ =>
    have hk' : k = 5 := (Option.some.inj (by simpa using hk)).symm
    subst hk'; simp [decodeDigitByTimestampKey, List.finRange]
  | 8, _ =>
    have hk' : k = 4 := (Option.some.inj (by simpa using hk)).symm
    subst hk'; simp [decodeDigitByTimestampKey, List.finRange]
  | 9, _ =>
    have hk' : k = 7 := (Option.some.inj (by simpa using hk)).symm
    subst hk'; simp [decodeDigitByTimestampKey, List.finRange]

/-- Combined quotient-augmented decoder handling digit `0` (remainder `0`, no spikes) as well
as non-zero digits `1..9` via `(r, k, q)`. -/
def decodeDigitWithQuotientKey (r : Nibble) (k : Option ℕ) (q : Fin 4) : Option Digit :=
  if r.val = 0 then some 0
  else match k with
  | none => none
  | some idx => decodeDigitByTimestampKey r idx q

/-- Lossless recovery of every decimal digit `0..9` under `decodeDigitWithQuotientKey`. -/
theorem decodeDigitWithQuotientKey_encrypt (d : Digit) :
    decodeDigitWithQuotientKey (encryptDigit d) (keyIndex d) (quotientIndex d) = some d := by
  by_cases hd : d = 0
  · subst hd
    simp [decodeDigitWithQuotientKey]
  · obtain ⟨k, hk, _⟩ := chosenTimestamp_at_keyIndex d hd
    have hne : (encryptDigit d).val ≠ 0 := by
      intro hz
      exact encryptDigit_ne_zero d hd (Fin.ext hz)
    simp only [decodeDigitWithQuotientKey, hne, ↓reduceIte, hk]
    exact decodeDigitByTimestampKey_encrypt d hd hk

/-! ### Upstream `Cslib.Crypto.Protocols.PerfectSecrecy` Integration -/

/-- The fixed-table Table 2 digit substitution cipher instantiated as an upstream
`Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme` (with trivial fixed key `Unit`). -/
noncomputable def digitEncScheme : EncScheme Digit Unit Nibble :=
  EncScheme.ofPure (PMF.pure ()) (fun _ => encryptDigit) (fun _ => decodeDigitByRemainderTotal)
    (fun _ => decodeDigitByRemainderTotal_encryptDigit)

/-- Because Table 2 uses a single fixed substitution map (`|Key| = 1 < 10 = |Digit|`),
`digitEncScheme` does not satisfy Shannon perfect secrecy (an immediate consequence of
`Cslib`'s `EncScheme.perfectlySecret_keySpace_ge`). -/
theorem digitEncScheme_not_perfectlySecret : ¬ digitEncScheme.PerfectlySecret := by
  intro hps
  have hcard := digitEncScheme.perfectlySecret_keySpace_ge hps
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_unique] at hcard
  omega

end Papers.arxiv_2511_06573

end
