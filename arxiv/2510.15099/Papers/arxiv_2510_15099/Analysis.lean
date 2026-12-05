module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravin Kumar, "Adaptive Base Representation
   Theorem: An Alternative to Binary Number System", arXiv:2510.15099 (v1),
   https://arxiv.org/abs/2510.15099v1, DOI: https://doi.org/10.1007/978-981-96-7499-2_37. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.BinaryHamming
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2510_15099.Theorem

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# In-Depth ABR Analysis, Bit Usage, Steganography, and Hamming (7,4) Compatibility

This module formalizes the analysis and applications in Sections 5 and 6 of the paper:
the full 4-bit encoding comparison (Table 2), the closed-form analysis of maximum bit usage
(all bits set to `1`, Figure 1), the 8-bit hybrid BNS/ABR steganographic transform
(Figure 2), and systematic Hamming `(7, 4)` single-bit error detection and correction over
`TauCeti.binaryHammingCode 3` (Tables 3 and 4).

## Main declarations

* `Papers.arxiv_2510_15099.abr_table2`: verification of all 16 rows of Table 2 ($n = 4$).
* `Papers.arxiv_2510_15099.bitUsage`, `Papers.arxiv_2510_15099.bnsValue_all_ones`,
  `Papers.arxiv_2510_15099.abrValue_all_ones_even`,
  `Papers.arxiv_2510_15099.abrValue_all_ones_odd`,
  `Papers.arxiv_2510_15099.abrValue_all_ones_gt_half`,
  `Papers.arxiv_2510_15099.abrValue_all_ones_lt_two_pow_sub_one`,
  `Papers.arxiv_2510_15099.bitUsage_abrMaxCodeword`,
  `Papers.arxiv_2510_15099.bitUsage_fig1_percentages`: bit-usage analysis and full 16-row
  verification of Figure 1 (`bit_usage.png`).
* `Papers.arxiv_2510_15099.steganographyRightNibble`,
  `Papers.arxiv_2510_15099.steganography_fig2_example`,
  `Papers.arxiv_2510_15099.steganography_fig2_distinct_bns`: 8-bit steganographic nibble
  transformation and Figure 2 witness.
* `Papers.arxiv_2510_15099.hamming7Pos`, `Papers.arxiv_2510_15099.hamming74Encode`,
  `Papers.arxiv_2510_15099.hamming74Correct`,
  `Papers.arxiv_2510_15099.hamming74_syndrome_coords`,
  `Papers.arxiv_2510_15099.hamming74_syndrome_error_pos`,
  `Papers.arxiv_2510_15099.hamming74Correct_abrValue_single_error`,
  `Papers.arxiv_2510_15099.hamming74Correct_abr_single_error`,
  `Papers.arxiv_2510_15099.hamming74_table3_table4_thirteen`,
  `Papers.arxiv_2510_15099.hamming74_table3_table4_full_codewords`: Hamming `(7, 4)`
  encoding, explicit syndrome equations, universal single-bit error recovery for ABR nibbles on
  `TauCeti.binaryHammingCode 3`, and full verification of Tables 3–4 for decimal `13`.

## Source correspondence

* `main.tex` (`arXiv:2510.15099v1`):
  * Section 5.2, Table 2 (lines 345–374): `abr_table2`.
  * Section 5.2, Figure 1 (`bit_usage.png`, lines 375–382): `bitUsage`, `bnsValue_all_ones`,
    `abrValue_all_ones_one`, `abrValue_all_ones_even`, `abrValue_all_ones_odd`,
    `abrValue_all_ones_gt_half`, `abrValue_all_ones_lt_two_pow_sub_one`,
    `abrValue_all_ones_four`, `bitUsage_abrMaxCodeword`, `bitUsage_fig1_percentages`.
  * Section 6.1, Figure 2 (`steganography.png`, lines 387–393): `steganographyRightNibble`,
    `steganography_fig2_example`, `steganography_fig2_distinct_bns`.
  * Section 6.1, Tables 3 and 4 (lines 394–440): `hamming7Pos`, `hamming74Encode`,
    `hamming74Encode_mem`, `hamming74Correct`, `hamming74_syndrome_coords`,
    `hamming74_syndrome_error_pos`, `hamming74Correct_abrValue_single_error`,
    `hamming74Correct_abr_single_error`, `hamming74_table3_table4_thirteen`,
    `hamming74_table3_table4_full_codewords`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_15099

/-! ### 4-Bit Representation Table (Section 5.2, Table 2) -/

/-- The canonical 4-bit BNS and ABR encodings for all 16 values `0..15` in Table 2, ordered
with index `0` as the least significant bit (`![d₀, d₁, d₂, d₃]` corresponds to paper order
$(d_3, d_2, d_1, d_0)$). -/
def table2Pairs : List (ℤ × (Fin 4 → Fin 2) × (Fin 4 → Fin 2)) :=
  [ (0, ![0, 0, 0, 0], ![0, 0, 0, 0]),
    (1, ![1, 0, 0, 0], ![1, 1, 0, 0]),
    (2, ![0, 1, 0, 0], ![1, 0, 0, 0]),
    (3, ![1, 1, 0, 0], ![0, 1, 0, 0]),
    (4, ![0, 0, 1, 0], ![0, 0, 1, 0]),
    (5, ![1, 0, 1, 0], ![1, 1, 1, 0]),
    (6, ![0, 1, 1, 0], ![1, 0, 1, 0]),
    (7, ![1, 1, 1, 0], ![0, 1, 1, 0]),
    (8, ![0, 0, 0, 1], ![0, 0, 1, 1]),
    (9, ![1, 0, 0, 1], ![1, 1, 1, 1]),
    (10, ![0, 1, 0, 1], ![1, 0, 1, 1]),
    (11, ![1, 1, 0, 1], ![0, 1, 1, 1]),
    (12, ![0, 0, 1, 1], ![0, 0, 0, 1]),
    (13, ![1, 0, 1, 1], ![1, 1, 0, 1]),
    (14, ![0, 1, 1, 1], ![1, 0, 0, 1]),
    (15, ![1, 1, 1, 1], ![0, 1, 0, 1]) ]

private lemma abrValue_four_eval (d : Fin 4 → Fin 2) :
    abrValue 4 d =
      (2 : ℤ) * ((d 0 + d 1).val : ℤ) + ((d 1).val : ℤ) +
        (4 : ℤ) * (((d 2 + d 3).val : ℤ) + 2 * ((d 3).val : ℤ)) := by
  have h := abrValue_two_mul_add_two (m := 1) (by decide) d
  rw [abrValue_two] at h
  simpa using h

private lemma bnsValue_four_eval (b : Fin 4 → Fin 2) :
    bnsValue 4 b =
      ((b 0).val : ℤ) + 2 * ((b 1).val : ℤ) +
        4 * (((b 2).val : ℤ) + 2 * ((b 3).val : ℤ)) := by
  have h := bnsValue_two_mul_add_two 1 b
  rw [bnsValue_two] at h
  simpa using h

/-- Verification of Table 2 (Section 5.2): every entry `(v, b, d)` in `table2Pairs` satisfies
`bnsValue 4 b = v`, `abrValue 4 d = v`, and `abrToBns 4 d = b`. -/
theorem abr_table2 :
    ∀ entry ∈ table2Pairs,
      bnsValue 4 entry.2.1 = entry.1 ∧
        abrValue 4 entry.2.2 = entry.1 ∧
        abrToBns 4 entry.2.2 = entry.2.1 := by
  intro entry hent
  simp only [table2Pairs, List.mem_cons, List.not_mem_nil, or_false] at hent
  rcases hent with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨?_, ?_, ?_⟩
    · rw [bnsValue_four_eval]; norm_num
    · rw [abrValue_four_eval]; norm_num
    · rw [abrToBns_four]; decide

/-! ### Bit-Usage Analysis and All-Ones Value (Section 5.2, Figure 1) -/

/-- Number of bits set to `1` in an $n$-bit vector `d : Fin n → Fin 2` (its Hamming weight). -/
def bitUsage {n : ℕ} (d : Fin n → Fin 2) : ℕ :=
  ∑ i : Fin n, (d i).val

/-- Definitional expansion of `bitUsage`. -/
theorem bitUsage_def {n : ℕ} (d : Fin n → Fin 2) :
    bitUsage d = ∑ i : Fin n, (d i).val := by
  unfold bitUsage
  rfl

/-- `bitUsage` equals the canonical `Mathlib` Hamming weight `hammingNorm d`. -/
@[simp]
theorem bitUsage_eq_hammingNorm {n : ℕ} (d : Fin n → Fin 2) :
    bitUsage d = hammingNorm d := by
  rw [bitUsage_def, hammingNorm, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  generalize ha : d i = a
  fin_cases a <;> simp

/-- `bitUsage` equals the cardinality of the set of indices where `d i = 1`. -/
theorem bitUsage_eq_card_filter {n : ℕ} (d : Fin n → Fin 2) :
    bitUsage d = (Finset.univ.filter fun i : Fin n ↦ d i = 1).card := by
  rw [bitUsage_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  generalize ha : d i = a
  fin_cases a <;> simp

/-- Every $n$-bit vector uses at most $n$ bits set to `1`. -/
theorem bitUsage_le {n : ℕ} (d : Fin n → Fin 2) : bitUsage d ≤ n := by
  rw [bitUsage_eq_hammingNorm]
  simpa using (hammingNorm_le_card_fintype (x := d))

/-- Full bit usage (`bitUsage d = n`) holds iff all $n$ bits of `d` equal `1`. -/
theorem bitUsage_eq_iff_all_ones {n : ℕ} (d : Fin n → Fin 2) :
    bitUsage d = n ↔ d = fun _ ↦ 1 := by
  constructor
  · intro h
    funext i
    rw [bitUsage_eq_card_filter] at h
    have huniv : (Finset.univ.filter fun j : Fin n ↦ d j = 1) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using h)
    have hi : i ∈ Finset.univ.filter fun j : Fin n ↦ d j = 1 := by
      rw [huniv]
      exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).2
  · rintro rfl
    rw [bitUsage_def]
    simp

/-- In BNS, setting all $n$ bits to `1` represents the maximum element $2^n - 1$ of
$\mathbb{B}_n$. -/
theorem bnsValue_all_ones (n : ℕ) :
    bnsValue n (fun _ ↦ 1) = (2 : ℤ) ^ n - 1 := by
  induction n with
  | zero => simp [bnsValue_def]
  | succ k ih =>
    rw [bnsValue_succ, ih]
    simp [pow_succ]
    ring

/-- At $n = 1$, all-ones in ABR represents `1`. -/
theorem abrValue_all_ones_one : abrValue 1 (fun _ ↦ 1) = 1 := by
  rw [abrValue_one]
  rfl

private lemma abrValue_all_ones_congr {a b : ℕ} (h : a = b) :
    abrValue a (fun _ ↦ 1) = abrValue b (fun _ ↦ 1) := by
  subst h
  rfl

private lemma abrValue_all_ones_even_aux (m : ℕ) (hm : 1 ≤ m) :
    3 * abrValue (2 * m) (fun _ ↦ 1) = 2 * (2 : ℤ) ^ (2 * m) - 5 := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [abrValue_all_ones_congr (show 2 * 1 = 2 from rfl), abrValue_two]
    norm_num
  | succ k hk ih =>
    have hsucc : 2 * (k + 1) = 2 * k + 2 := by ring
    rw [abrValue_all_ones_congr hsucc, abrValue_two_mul_add_two hk]
    have h11 : ((1 : Fin 2) + (1 : Fin 2)).val = 0 := rfl
    have h1 : (1 : Fin 2).val = 1 := rfl
    simp only [h11, h1, Nat.cast_zero, Nat.cast_one, zero_add, mul_one]
    have hpow : (2 : ℤ) ^ (2 * (k + 1)) = 4 * (2 : ℤ) ^ (2 * k) := by
      rw [hsucc, pow_add]
      ring
    linarith

/-- For every even bit width $n = 2m \ge 2$, the all-ones ABR vector satisfies
$3 \cdot \mathrm{abrValue}(2m, \mathbf{1}) = 2 \cdot 2^{2m} - 5$. -/
theorem abrValue_all_ones_even {m : ℕ} (hm : 1 ≤ m) :
    3 * abrValue (2 * m) (fun _ ↦ 1) = 2 * (2 : ℤ) ^ (2 * m) - 5 :=
  abrValue_all_ones_even_aux m hm

/-- For every odd bit width $n = 2m + 1 \ge 3$, the all-ones ABR vector satisfies
$3 \cdot \mathrm{abrValue}(2m + 1, \mathbf{1}) = 5 \cdot 2^{2m} - 5$. -/
theorem abrValue_all_ones_odd {m : ℕ} (hm : 1 ≤ m) :
    3 * abrValue (2 * m + 1) (fun _ ↦ 1) = 5 * (2 : ℤ) ^ (2 * m) - 5 := by
  rw [abrValue_two_mul_add_one hm]
  have h1 : (1 : Fin 2).val = 1 := rfl
  simp only [h1, Nat.cast_one, one_mul]
  linarith [abrValue_all_ones_even hm]

/-- Figure 1 property (Section 5.2): for every $n \ge 2$, the all-ones ABR vector represents a
strictly smaller number than the BNS maximum $2^n - 1$. -/
theorem abrValue_all_ones_lt_two_pow_sub_one {n : ℕ} (hn : 2 ≤ n) :
    abrValue n (fun _ ↦ 1) < (2 : ℤ) ^ n - 1 := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 1 ≤ m := by omega
    have h2 : m + m = 2 * m := by ring
    have h := abrValue_all_ones_even hm
    have hpow : (1 : ℤ) ≤ (2 : ℤ) ^ (2 * m) := by
      have : (0 : ℤ) < (2 : ℤ) ^ (2 * m) := by positivity
      omega
    rw [abrValue_all_ones_congr h2, h2]
    linarith
  · have hm : 1 ≤ m := by omega
    have h := abrValue_all_ones_odd hm
    have hpow : (4 : ℤ) ≤ (2 : ℤ) ^ (2 * m) := by
      have hle : 2 ≤ 2 * m := by omega
      have hpow4 : (2 : ℤ) ^ 2 ≤ (2 : ℤ) ^ (2 * m) :=
        pow_le_pow_right₀ (by norm_num) hle
      linarith
    have h2 : (2 : ℤ) ^ (2 * m + 1) = 2 * (2 : ℤ) ^ (2 * m) := by rw [pow_succ]; ring
    linarith

/-- Figure 1 ($n = 4$): the all-ones ABR vector `1111` represents decimal `9` (100% bit
usage in the middle of `[0, 15]`). -/
theorem abrValue_all_ones_four : abrValue 4 (fun _ ↦ 1) = 9 := by
  have h := abrValue_all_ones_even (m := 2) (by decide)
  norm_num at h
  linarith

/-- Quantitative interior bound for Figure 1 (Section 5.2, line 382): for every $n \ge 3$, the
all-ones ABR value strictly exceeds half the range ($2^{n-1}$), while staying strictly below the
BNS maximum $2^n - 1$. -/
theorem abrValue_all_ones_gt_half {n : ℕ} (hn : 3 ≤ n) :
    (2 : ℤ) ^ (n - 1) < abrValue n (fun _ ↦ 1) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 2 ≤ m := by omega
    have h2 : m + m = 2 * m := by ring
    have h := abrValue_all_ones_even (by omega : 1 ≤ m)
    have hpow : (16 : ℤ) ≤ (2 : ℤ) ^ (2 * m) := by
      have hle : 4 ≤ 2 * m := by omega
      have h16 : (2 : ℤ) ^ 4 ≤ (2 : ℤ) ^ (2 * m) := pow_le_pow_right₀ (by norm_num) hle
      linarith
    have hhalf : (2 : ℤ) ^ (2 * m) = 2 * (2 : ℤ) ^ (m + m - 1) := by
      have hsub : 2 * m = (m + m - 1) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    rw [abrValue_all_ones_congr h2]
    linarith
  · have hm : 1 ≤ m := by omega
    have h := abrValue_all_ones_odd hm
    have hpow : (4 : ℤ) ≤ (2 : ℤ) ^ (2 * m) := by
      have hle : 2 ≤ 2 * m := by omega
      have h4 : (2 : ℤ) ^ 2 ≤ (2 : ℤ) ^ (2 * m) := pow_le_pow_right₀ (by norm_num) hle
      linarith
    have hsub : 2 * m + 1 - 1 = 2 * m := by omega
    rw [hsub]
    linarith

private lemma bitUsage_abrMaxCodeword_even (m : ℕ) :
    bitUsage (abrMaxCodeword (2 * m)) = m := by
  induction m with
  | zero =>
    rw [bitUsage_def]
    simp
  | succ k ih =>
    have hsucc : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
    rw [bitUsage_def]
    have hcard :
        ∑ i : Fin (2 * (k + 1)), (abrMaxCodeword (2 * (k + 1)) i).val =
          ∑ i : Fin (2 * k + 1 + 1), (abrMaxCodeword (2 * k + 1 + 1) i).val := by
      refine Fintype.sum_equiv (finCongr hsucc) _ _ fun i ↦ ?_
      rw [abrMaxCodeword_def, abrMaxCodeword_def]
      simp [hsucc]
    rw [hcard, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hpref :
        ∑ i : Fin (2 * k), (abrMaxCodeword (2 * k + 1 + 1) i.castSucc.castSucc).val =
          bitUsage (abrMaxCodeword (2 * k)) := by
      rw [bitUsage_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      rw [abrMaxCodeword_def, abrMaxCodeword_def]
      have hlt1 : i.1 ≠ 2 * k + 1 := by omega
      have hlt2 : ¬ (i.1 + 1 = 2 * k ∧ Even i.1) := by
        rintro ⟨heq, r, hr⟩
        omega
      simp [hlt1, hlt2]
    have h2k : abrMaxCodeword (2 * k + 1 + 1) (Fin.last (2 * k)).castSucc = 0 := by
      rw [abrMaxCodeword_def]
      have hno : ¬ Odd (2 * k) := Nat.not_odd_iff_even.mpr ⟨k, by ring⟩
      simp [hno]
    have h2k1 : abrMaxCodeword (2 * k + 1 + 1) (Fin.last (2 * k + 1)) = 1 := by
      rw [abrMaxCodeword_def]
      have ho : Odd (2 * k + 1) := ⟨k, rfl⟩
      simp [ho]
    rw [hpref, ih, h2k, h2k1]
    rfl

/-- Hamming-weight bit usage of the maximum-value ABR codeword ($2^n - 1$):
`bitUsage (abrMaxCodeword n) = (n + 1) / 2` (50% of bits for even $n$, compared to 100% in BNS;
Figure 1). -/
theorem bitUsage_abrMaxCodeword (n : ℕ) :
    bitUsage (abrMaxCodeword n) = (n + 1) / 2 := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2 : m + m = 2 * m := by ring
    have hval : bitUsage (abrMaxCodeword (m + m)) = bitUsage (abrMaxCodeword (2 * m)) := by
      rw [bitUsage_def, bitUsage_def]
      refine Fintype.sum_equiv (finCongr h2) _ _ fun i ↦ ?_
      rw [abrMaxCodeword_def, abrMaxCodeword_def]
      simp [h2]
    rw [hval, bitUsage_abrMaxCodeword_even m]
    omega
  · rw [bitUsage_def, Fin.sum_univ_castSucc]
    have hpref :
        ∑ i : Fin (2 * m), (abrMaxCodeword (2 * m + 1) i.castSucc).val =
          bitUsage (abrMaxCodeword (2 * m)) := by
      rw [bitUsage_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      rw [abrMaxCodeword_def, abrMaxCodeword_def]
      have hlt1 : i.1 ≠ 2 * m := by omega
      have hlt2 : ¬ (i.1 + 1 = 2 * m ∧ Even i.1) := by
        rintro ⟨heq, r, hr⟩
        omega
      simp [hlt1, hlt2]
    have hlast : abrMaxCodeword (2 * m + 1) (Fin.last (2 * m)) = 1 := by
      rw [abrMaxCodeword_def]
      have he : Even (2 * m) := ⟨m, by ring⟩
      simp [he]
    rw [hpref, bitUsage_abrMaxCodeword_even m, hlast]
    have h1 : (1 : Fin 2).val = 1 := rfl
    rw [h1]
    omega

/-- Verification of Figure 1 (`bit_usage.png`, $n = 4$): exact percentage of bits set to `1`
(`25 * bitUsage`) for every decimal value `0..15` in BNS and ABR, matching every bar in
Figure 1. -/
theorem bitUsage_fig1_percentages :
    table2Pairs.map (fun e ↦ (e.1, 25 * bitUsage e.2.1, 25 * bitUsage e.2.2)) =
      [ (0, 0, 0), (1, 25, 50), (2, 25, 25), (3, 50, 25),
        (4, 25, 25), (5, 50, 75), (6, 50, 50), (7, 75, 50),
        (8, 25, 50), (9, 50, 100), (10, 50, 75), (11, 75, 75),
        (12, 50, 25), (13, 75, 75), (14, 75, 50), (15, 100, 50) ] := by
  decide

/-! ### Steganography Transform on 1-Byte Data (Section 6.1, Figure 2) -/

/-- Forward 1-byte steganography map from Figure 2: keeps the high 4 bits (`i ≥ 4`) in BNS
and converts the low 4 bits (`i < 4`) from BNS into their ABR representation. -/
def steganographyFun (x : Fin 8 → Fin 2) (i : Fin 8) : Fin 2 :=
  if h : i.1 < 4 then (abrToBns 4).symm (fun j : Fin 4 ↦ x ⟨j.1, by omega⟩) ⟨i.1, h⟩
  else x i

/-- Inverse 1-byte steganography map: keeps the high 4 bits (`i ≥ 4`) and decodes the low
4 bits (`i < 4`) from ABR back to BNS. -/
def steganographyInvFun (y : Fin 8 → Fin 2) (i : Fin 8) : Fin 2 :=
  if h : i.1 < 4 then abrToBns 4 (fun j : Fin 4 ↦ y ⟨j.1, by omega⟩) ⟨i.1, h⟩
  else y i

private lemma steganography_left_inv (x : Fin 8 → Fin 2) :
    steganographyInvFun (steganographyFun x) = x := by
  funext i
  rw [steganographyInvFun]
  by_cases hi : i.1 < 4
  · simp only [hi, ↓reduceDIte]
    have hlow :
        (fun j : Fin 4 ↦ steganographyFun x ⟨j.1, by omega⟩) =
          (abrToBns 4).symm (fun j : Fin 4 ↦ x ⟨j.1, by omega⟩) := by
      funext j
      simp [steganographyFun, j.isLt]
    rw [hlow, Equiv.apply_symm_apply]
  · simp [hi, steganographyFun]

private lemma steganography_right_inv (y : Fin 8 → Fin 2) :
    steganographyFun (steganographyInvFun y) = y := by
  funext i
  rw [steganographyFun]
  by_cases hi : i.1 < 4
  · simp only [hi, ↓reduceDIte]
    have hlow :
        (fun j : Fin 4 ↦ steganographyInvFun y ⟨j.1, by omega⟩) =
          abrToBns 4 (fun j : Fin 4 ↦ y ⟨j.1, by omega⟩) := by
      funext j
      simp [steganographyInvFun, j.isLt]
    rw [hlow, Equiv.symm_apply_apply]
  · simp [hi, steganographyInvFun]

/-- Bijection on 8-bit bytes implementing the Figure 2 BNS/ABR steganographic encoding. -/
def steganographyRightNibble : (Fin 8 → Fin 2) ≃ (Fin 8 → Fin 2) where
  toFun := steganographyFun
  invFun := steganographyInvFun
  left_inv := steganography_left_inv
  right_inv := steganography_right_inv

theorem steganographyRightNibble_apply (x : Fin 8 → Fin 2) :
    steganographyRightNibble x = steganographyFun x := by
  unfold steganographyRightNibble
  rfl

theorem steganographyRightNibble_symm_apply (y : Fin 8 → Fin 2) :
    steganographyRightNibble.symm y = steganographyInvFun y := by
  unfold steganographyRightNibble
  rfl

/-- Verification of Figure 2 (`steganography.png`): the BNS byte `11011001` (right nibble
`1001` = 9) maps under `steganographyRightNibble` to `11011111` (right nibble `1111`, which
represents `9` in ABR), and recovers `11011001` upon inversion. -/
theorem steganography_fig2_example :
    let orig : Fin 8 → Fin 2 := ![1, 0, 0, 1, 1, 0, 1, 1]
    let stego : Fin 8 → Fin 2 := ![1, 1, 1, 1, 1, 0, 1, 1]
    bnsValue 4 (fun j : Fin 4 ↦ orig ⟨j.1, by omega⟩) = 9 ∧
      abrValue 4 (fun j : Fin 4 ↦ stego ⟨j.1, by omega⟩) = 9 ∧
      steganographyRightNibble orig = stego ∧
      steganographyRightNibble.symm stego = orig := by
  intro orig stego
  have hbns : bnsValue 4 (fun j : Fin 4 ↦ orig ⟨j.1, by omega⟩) = 9 := by
    rw [bnsValue_four_eval]
    norm_num [orig]
  have habr : abrValue 4 (fun j : Fin 4 ↦ stego ⟨j.1, by omega⟩) = 9 := by
    rw [abrValue_four_eval]
    norm_num [stego]
  have hlow : abrToBns 4 (fun j : Fin 4 ↦ stego ⟨j.1, by omega⟩) =
      fun j : Fin 4 ↦ orig ⟨j.1, by omega⟩ := by
    rw [abrToBns_four]
    decide
  have hstego : steganographyRightNibble orig = stego := by
    funext i
    rw [steganographyRightNibble_apply, steganographyFun]
    have heq : (fun j : Fin 4 ↦ orig ⟨j.1, by omega⟩) =
        abrToBns 4 (fun j : Fin 4 ↦ stego ⟨j.1, by omega⟩) := hlow.symm
    by_cases hi : i.1 < 4
    · simp only [hi, ↓reduceDIte, heq, Equiv.symm_apply_apply]
    · simp only [hi, ↓reduceDIte]
      fin_cases i <;> first | contradiction | rfl
  refine ⟨hbns, habr, hstego, ?_⟩
  rw [← hstego, Equiv.symm_apply_apply]

/-- Companion verification for Figure 2 (`steganography.png`, line 393): converting the right
nibble of `11011001` to ABR yields a strictly different byte (`11011111`, BNS value `223` vs
`217`) while preserving the high binary nibble (`1101` = `13`). -/
theorem steganography_fig2_distinct_bns :
    let orig : Fin 8 → Fin 2 := ![1, 0, 0, 1, 1, 0, 1, 1]
    let stego : Fin 8 → Fin 2 := steganographyRightNibble orig
    bnsValue 4 (fun j : Fin 4 ↦ orig ⟨j.1 + 4, by omega⟩) = 13 ∧
      bnsValue 4 (fun j : Fin 4 ↦ stego ⟨j.1 + 4, by omega⟩) = 13 ∧
      bnsValue 8 orig = 217 ∧
      bnsValue 8 stego = 223 ∧
      orig ≠ stego := by
  intro orig stego
  have hst : stego = ![1, 1, 1, 1, 1, 0, 1, 1] := steganography_fig2_example.2.2.1
  have hhi_orig : bnsValue 4 (fun j : Fin 4 ↦ orig ⟨j.1 + 4, by omega⟩) = 13 := by
    rw [bnsValue_four_eval]
    norm_num [orig]
  have hhi_stego : bnsValue 4 (fun j : Fin 4 ↦ stego ⟨j.1 + 4, by omega⟩) = 13 := by
    rw [hst, bnsValue_four_eval]
    norm_num
  have horig8 : bnsValue 8 orig = 217 := by
    rw [bnsValue_def, Fin.sum_univ_eight]
    norm_num [orig]
  have hstego8 : bnsValue 8 stego = 223 := by
    rw [hst, bnsValue_def, Fin.sum_univ_eight]
    norm_num
  refine ⟨hhi_orig, hhi_stego, horig8, hstego8, ?_⟩
  intro heq
  rw [heq] at horig8
  omega

/-! ### Hamming (7, 4) Error Detection and Correction (Section 6.1, Tables 3 and 4) -/

private def hamming7Vec (k : Fin 7) : Fin 3 → ZMod 2 :=
  match k with
  | ⟨0, _⟩ => ![1, 0, 0]
  | ⟨1, _⟩ => ![0, 1, 0]
  | ⟨2, _⟩ => ![1, 1, 0]
  | ⟨3, _⟩ => ![0, 0, 1]
  | ⟨4, _⟩ => ![1, 0, 1]
  | ⟨5, _⟩ => ![0, 1, 1]
  | ⟨6, _⟩ => ![1, 1, 1]

private lemma hamming7Vec_ne_zero (k : Fin 7) : hamming7Vec k ≠ 0 := by
  fin_cases k <;> decide

private def hamming7Idx (v : TauCeti.NonzeroBitVec 3) : Fin 7 :=
  if v.1 = ![1, 0, 0] then 0
  else if v.1 = ![0, 1, 0] then 1
  else if v.1 = ![1, 1, 0] then 2
  else if v.1 = ![0, 0, 1] then 3
  else if v.1 = ![1, 0, 1] then 4
  else if v.1 = ![0, 1, 1] then 5
  else 6

private lemma hamming7Vec_idx :
    ∀ v : TauCeti.NonzeroBitVec 3, hamming7Vec (hamming7Idx v) = v.1 := by
  decide

/-- Explicit bijection identifying `Fin 7` (1-indexed bit positions `1..7` shifted by `-1`)
with `TauCeti.NonzeroBitVec 3`, the coordinate space of the binary Hamming code $\mathcal{H}_3$:
positions `0, 1, 3` (`1, 2, 4`) are parity bits $p_1, p_2, p_3$, and positions `2, 4, 5, 6`
(`3, 5, 6, 7`) are data bits $d_1, d_2, d_3, d_4$. -/
def hamming7Pos : Fin 7 ≃ TauCeti.NonzeroBitVec 3 where
  toFun k := ⟨hamming7Vec k, hamming7Vec_ne_zero k⟩
  invFun := hamming7Idx
  left_inv k := by
    fin_cases k <;> decide
  right_inv v := TauCeti.NonzeroBitVec.ext (hamming7Vec_idx v)

/-- Binary representation of the 1-indexed coordinate `k + 1` via `hamming7Pos`. -/
theorem hamming7Pos_coe (k : Fin 7) :
    (hamming7Pos k).1 =
      ![(((k.1 + 1) % 2 : ℕ) : ZMod 2), ((((k.1 + 1) / 2) % 2 : ℕ) : ZMod 2),
        ((((k.1 + 1) / 4) % 2 : ℕ) : ZMod 2)] := by
  revert k
  decide

/-- Systematic even-parity Hamming `(7, 4)` encoder from a 4-bit data nibble `Fin 4 → Fin 2`
into `TauCeti.NonzeroBitVec 3 → ZMod 2`, matching Table 3 of the paper: data bits
`(d₀, d₁, d₂, d₃) = (d_1, d_2, d_3, d_4)` sit at positions `(3, 5, 6, 7)` (`hamming7Pos`
indices `2, 4, 5, 6`) and even-parity bits `(p₁, p₂, p₃)` sit at `(1, 2, 4)` (`hamming7Pos`
indices `0, 1, 3`). -/
def hamming74Encode (d : Fin 4 → Fin 2) : TauCeti.NonzeroBitVec 3 → ZMod 2 :=
  let z : Fin 4 → ZMod 2 := fun i ↦ (d i).val
  fun v ↦ match hamming7Pos.symm v with
  | ⟨0, _⟩ => z 0 + z 1 + z 3
  | ⟨1, _⟩ => z 0 + z 2 + z 3
  | ⟨2, _⟩ => z 0
  | ⟨3, _⟩ => z 1 + z 2 + z 3
  | ⟨4, _⟩ => z 1
  | ⟨5, _⟩ => z 2
  | ⟨6, _⟩ => z 3

/-- Definitional expansion of `hamming74Encode` on `hamming7Pos k`. -/
theorem hamming74Encode_apply_pos (d : Fin 4 → Fin 2) (k : Fin 7) :
    hamming74Encode d (hamming7Pos k) =
      let z : Fin 4 → ZMod 2 := fun i ↦ (d i).val
      match k with
      | ⟨0, _⟩ => z 0 + z 1 + z 3
      | ⟨1, _⟩ => z 0 + z 2 + z 3
      | ⟨2, _⟩ => z 0
      | ⟨3, _⟩ => z 1 + z 2 + z 3
      | ⟨4, _⟩ => z 1
      | ⟨5, _⟩ => z 2
      | ⟨6, _⟩ => z 3 := by
  unfold hamming74Encode
  dsimp only
  rw [Equiv.symm_apply_apply]
  fin_cases k <;> rfl

/-- Extracting the 4 data bits `(d_1, d_2, d_3, d_4)` as `Fin 4 → Fin 2` from a 7-bit
Hamming word. -/
def hamming74Extract (w : TauCeti.NonzeroBitVec 3 → ZMod 2) : Fin 4 → Fin 2 :=
  fun i ↦ match i with
  | ⟨0, _⟩ => ⟨(w (hamming7Pos 2)).val, ZMod.val_lt _⟩
  | ⟨1, _⟩ => ⟨(w (hamming7Pos 4)).val, ZMod.val_lt _⟩
  | ⟨2, _⟩ => ⟨(w (hamming7Pos 5)).val, ZMod.val_lt _⟩
  | ⟨3, _⟩ => ⟨(w (hamming7Pos 6)).val, ZMod.val_lt _⟩

/-- Definitional expansion of `hamming74Extract`. -/
theorem hamming74Extract_def (w : TauCeti.NonzeroBitVec 3 → ZMod 2) (i : Fin 4) :
    hamming74Extract w i =
      match i with
      | ⟨0, _⟩ => ⟨(w (hamming7Pos 2)).val, ZMod.val_lt _⟩
      | ⟨1, _⟩ => ⟨(w (hamming7Pos 4)).val, ZMod.val_lt _⟩
      | ⟨2, _⟩ => ⟨(w (hamming7Pos 5)).val, ZMod.val_lt _⟩
      | ⟨3, _⟩ => ⟨(w (hamming7Pos 6)).val, ZMod.val_lt _⟩ := by
  unfold hamming74Extract
  rfl

private lemma hamming74Extract_encode_aux :
    ∀ d : Fin 4 → Fin 2, hamming74Extract (hamming74Encode d) = d := by
  decide

@[simp]
theorem hamming74Extract_encode (d : Fin 4 → Fin 2) :
    hamming74Extract (hamming74Encode d) = d :=
  hamming74Extract_encode_aux d

private lemma hamming74Encode_parity_sum :
    ∀ d : Fin 4 → Fin 2, ∑ v : TauCeti.NonzeroBitVec 3, hamming74Encode d v • v.1 = 0 := by
  decide

/-- Every systematic Hamming `(7, 4)` codeword lies in `TauCeti.binaryHammingCode 3`. -/
theorem hamming74Encode_mem (d : Fin 4 → Fin 2) :
    hamming74Encode d ∈ TauCeti.binaryHammingCode 3 :=
  TauCeti.mem_binaryHammingCode_iff.mpr (hamming74Encode_parity_sum d)

/-- Syndrome of a single-bit error at coordinate `pos` on `hamming74Encode d` equals `pos.1`. -/
theorem hamming74_single_error_syndrome (d : Fin 4 → Fin 2) (pos : TauCeti.NonzeroBitVec 3) :
    TauCeti.hammingParityCheck 3 (hamming74Encode d + Pi.single pos 1) = pos.1 := by
  have hker : TauCeti.hammingParityCheck 3 (hamming74Encode d) = 0 := by
    have hm := hamming74Encode_mem d
    rw [TauCeti.binaryHammingCode_def] at hm
    exact LinearMap.mem_ker.mp hm
  rw [map_add, hker, zero_add, TauCeti.hammingParityCheck_single, one_smul]

/-- Single-bit error correction decoder for `TauCeti.binaryHammingCode 3`: flips the coordinate
matching the nonzero syndrome via `TauCeti.optionNonzeroBitVecEquiv 3`. -/
def hamming74Correct (r : TauCeti.NonzeroBitVec 3 → ZMod 2) :
    TauCeti.NonzeroBitVec 3 → ZMod 2 :=
  match (TauCeti.optionNonzeroBitVecEquiv 3).symm (TauCeti.hammingParityCheck 3 r) with
  | none => r
  | some pos => r + Pi.single pos 1

/-- Definitional expansion of `hamming74Correct`. -/
theorem hamming74Correct_def (r : TauCeti.NonzeroBitVec 3 → ZMod 2) :
    hamming74Correct r =
      match (TauCeti.optionNonzeroBitVecEquiv 3).symm (TauCeti.hammingParityCheck 3 r) with
      | none => r
      | some pos => r + Pi.single pos 1 := by
  unfold hamming74Correct
  rfl

/-- Any error-free Hamming `(7, 4)` codeword is fixed by `hamming74Correct`. -/
@[simp]
theorem hamming74Correct_encode (d : Fin 4 → Fin 2) :
    hamming74Correct (hamming74Encode d) = hamming74Encode d := by
  have hker : TauCeti.hammingParityCheck 3 (hamming74Encode d) = 0 := by
    have hm := hamming74Encode_mem d
    rw [TauCeti.binaryHammingCode_def] at hm
    exact LinearMap.mem_ker.mp hm
  rw [hamming74Correct_def, hker, TauCeti.optionNonzeroBitVecEquiv_symm_zero]

/-- Any single-bit error on a Hamming `(7, 4)` codeword is corrected exactly. -/
theorem hamming74Correct_single_error (d : Fin 4 → Fin 2) (pos : TauCeti.NonzeroBitVec 3) :
    hamming74Correct (hamming74Encode d + Pi.single pos 1) = hamming74Encode d := by
  rw [hamming74Correct, hamming74_single_error_syndrome,
    TauCeti.optionNonzeroBitVecEquiv_symm_coe]
  dsimp only
  rw [add_assoc]
  have htwo : (Pi.single pos (1 : ZMod 2) + Pi.single pos 1 :
      TauCeti.NonzeroBitVec 3 → ZMod 2) = 0 := by
    funext v
    by_cases hv : v = pos
    · subst hv
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply]
      decide
    · simp [hv]
  rw [htwo, add_zero]

/-- Compatibility of ABR with Hamming `(7, 4)` error correction: for any $v \in [0, 16)$,
encoding its 4-bit ABR codeword via `hamming74Encode`, corrupting any single bit, correcting via
`hamming74Correct`, extracting the data nibble, and evaluating `abrValue 4` recovers $v$. -/
theorem hamming74Correct_abr_single_error {v : ℤ} (hv0 : 0 ≤ v) (hvlt : v < 16)
    (pos : TauCeti.NonzeroBitVec 3) :
    ∃ d : Fin 4 → Fin 2,
      abrValue 4 d = v ∧
        hamming74Extract
          (hamming74Correct (hamming74Encode d + Pi.single pos 1)) = d := by
  obtain ⟨d, hd, _⟩ := existsUnique_abr_of_bounds (n := 4) hv0 (by norm_num; exact hvlt)
  refine ⟨d, hd, ?_⟩
  rw [hamming74Correct_single_error, hamming74Extract_encode]

/-- Verification of Tables 3 and 4 (Section 6.1) for decimal `13`:
* BNS(13) = `1101` encodes to `1100110` (`p₁ = 0, p₂ = 1, p₃ = 0`), flips bit 7 (`d_4`) to
  `0100110`, yields syndrome `(1, 1, 1)` (position 7), and corrects back to `1101` (`13`).
* ABR(13) = `1011` encodes to `1010101` (`p₁ = 1, p₂ = 0, p₃ = 0`), flips bit 7 (`d_4`) to
  `0010101`, yields syndrome `(1, 1, 1)` (position 7), and corrects back to `1011` (`13`). -/
theorem hamming74_table3_table4_thirteen :
    let bns13 : Fin 4 → Fin 2 := ![1, 0, 1, 1]
    let abr13 : Fin 4 → Fin 2 := ![1, 1, 0, 1]
    let cwBns := hamming74Encode bns13
    let cwAbr := hamming74Encode abr13
    let pos7 := hamming7Pos 6
    bnsValue 4 bns13 = 13 ∧
      abrValue 4 abr13 = 13 ∧
      cwBns (hamming7Pos 0) = 0 ∧ cwBns (hamming7Pos 1) = 1 ∧ cwBns (hamming7Pos 3) = 0 ∧
      cwAbr (hamming7Pos 0) = 1 ∧ cwAbr (hamming7Pos 1) = 0 ∧ cwAbr (hamming7Pos 3) = 0 ∧
      TauCeti.hammingParityCheck 3 (cwBns + Pi.single pos7 1) = ![1, 1, 1] ∧
      TauCeti.hammingParityCheck 3 (cwAbr + Pi.single pos7 1) = ![1, 1, 1] ∧
      bnsValue 4 (hamming74Extract (hamming74Correct (cwBns + Pi.single pos7 1))) = 13 ∧
      abrValue 4 (hamming74Extract (hamming74Correct (cwAbr + Pi.single pos7 1))) = 13 := by
  intro bns13 abr13 cwBns cwAbr pos7
  have hbns : bnsValue 4 bns13 = 13 := by
    rw [bnsValue_four_eval]
    norm_num [bns13]
  have habr : abrValue 4 abr13 = 13 := by
    rw [abrValue_four_eval]
    norm_num [abr13]
  refine ⟨hbns, habr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact hamming74_single_error_syndrome bns13 pos7
  · exact hamming74_single_error_syndrome abr13 pos7
  · dsimp only [cwBns]
    rw [hamming74Correct_single_error, hamming74Extract_encode]
    exact hbns
  · dsimp only [cwAbr]
    rw [hamming74Correct_single_error, hamming74Extract_encode]
    exact habr

/-- Explicit syndrome bit equations matching Table 4 Steps 4, 6, and 8 (Section 6.1):
* $s_1$ is the even-parity sum of $(d_4, d_2, d_1, p_1)$ (positions `7, 5, 3, 1`),
* $s_2$ is the even-parity sum of $(d_4, d_3, d_1, p_2)$ (positions `7, 6, 3, 2`),
* $s_3$ is the even-parity sum of $(d_4, d_3, d_2, p_3)$ (positions `7, 6, 5, 4`). -/
theorem hamming74_syndrome_coords (r : TauCeti.NonzeroBitVec 3 → ZMod 2) :
    TauCeti.hammingParityCheck 3 r 0 =
        r (hamming7Pos 6) + r (hamming7Pos 4) + r (hamming7Pos 2) + r (hamming7Pos 0) ∧
      TauCeti.hammingParityCheck 3 r 1 =
        r (hamming7Pos 6) + r (hamming7Pos 5) + r (hamming7Pos 2) + r (hamming7Pos 1) ∧
      TauCeti.hammingParityCheck 3 r 2 =
        r (hamming7Pos 6) + r (hamming7Pos 5) + r (hamming7Pos 4) + r (hamming7Pos 3) := by
  have hsum : TauCeti.hammingParityCheck 3 r =
      ∑ k : Fin 7, r (hamming7Pos k) • (hamming7Pos k).1 := by
    rw [TauCeti.hammingParityCheck_apply]
    exact (Fintype.sum_equiv hamming7Pos _ _ fun _ ↦ rfl).symm
  rw [hsum]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_seven]
    change r (hamming7Pos 0) * 1 + r (hamming7Pos 1) * 0 + r (hamming7Pos 2) * 1 +
        r (hamming7Pos 3) * 0 + r (hamming7Pos 4) * 1 + r (hamming7Pos 5) * 0 +
        r (hamming7Pos 6) * 1 =
      r (hamming7Pos 6) + r (hamming7Pos 4) + r (hamming7Pos 2) + r (hamming7Pos 0)
    ring
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_seven]
    change r (hamming7Pos 0) * 0 + r (hamming7Pos 1) * 1 + r (hamming7Pos 2) * 1 +
        r (hamming7Pos 3) * 0 + r (hamming7Pos 4) * 0 + r (hamming7Pos 5) * 1 +
        r (hamming7Pos 6) * 1 =
      r (hamming7Pos 6) + r (hamming7Pos 5) + r (hamming7Pos 2) + r (hamming7Pos 1)
    ring
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_seven]
    change r (hamming7Pos 0) * 0 + r (hamming7Pos 1) * 0 + r (hamming7Pos 2) * 0 +
        r (hamming7Pos 3) * 1 + r (hamming7Pos 4) * 1 + r (hamming7Pos 5) * 1 +
        r (hamming7Pos 6) * 1 =
      r (hamming7Pos 6) + r (hamming7Pos 5) + r (hamming7Pos 4) + r (hamming7Pos 3)
    ring

/-- The 3-bit syndrome $(s_3, s_2, s_1)$ of a single-bit error at `hamming7Pos k` evaluates in
BNS to the 1-indexed bit position `k.1 + 1` (Table 4 Step 10). -/
theorem hamming74_syndrome_error_pos (d : Fin 4 → Fin 2) (k : Fin 7) :
    let s := TauCeti.hammingParityCheck 3 (hamming74Encode d + Pi.single (hamming7Pos k) 1)
    bnsValue 3 (fun i : Fin 3 ↦ ⟨(s i).val, ZMod.val_lt _⟩) = (k.1 : ℤ) + 1 := by
  intro s
  have hs : s = (hamming7Pos k).1 := hamming74_single_error_syndrome d (hamming7Pos k)
  rw [hs, bnsValue_def, Fin.sum_univ_three]
  fin_cases k <;> decide

/-- Universal Hamming `(7, 4)` single-bit error recovery for ABR nibbles: for every 4-bit ABR
vector `d` and every single-bit error position `pos`, correcting and decoding recovers the exact
integer value `abrValue 4 d`. -/
theorem hamming74Correct_abrValue_single_error (d : Fin 4 → Fin 2)
    (pos : TauCeti.NonzeroBitVec 3) :
    abrValue 4 (hamming74Extract (hamming74Correct (hamming74Encode d + Pi.single pos 1))) =
      abrValue 4 d := by
  rw [hamming74Correct_single_error, hamming74Extract_encode]

/-- Full 7-bit codeword verification for Table 3 Step 9 and Table 4 Steps 1 and 11 (ordered
from bit index `7` down to `1`: $d_4, d_3, d_2, p_3, d_1, p_2, p_1$). -/
theorem hamming74_table3_table4_full_codewords :
    let bns13 : Fin 4 → Fin 2 := ![1, 0, 1, 1]
    let abr13 : Fin 4 → Fin 2 := ![1, 1, 0, 1]
    let cwBns := hamming74Encode bns13
    let cwAbr := hamming74Encode abr13
    let pos7 := hamming7Pos 6
    let rxBns := cwBns + Pi.single pos7 1
    let rxAbr := cwAbr + Pi.single pos7 1
    let toBits (w : TauCeti.NonzeroBitVec 3 → ZMod 2) : List (ZMod 2) :=
      [w (hamming7Pos 6), w (hamming7Pos 5), w (hamming7Pos 4), w (hamming7Pos 3),
        w (hamming7Pos 2), w (hamming7Pos 1), w (hamming7Pos 0)]
    toBits cwBns = [1, 1, 0, 0, 1, 1, 0] ∧
      toBits cwAbr = [1, 0, 1, 0, 1, 0, 1] ∧
      toBits rxBns = [0, 1, 0, 0, 1, 1, 0] ∧
      toBits rxAbr = [0, 0, 1, 0, 1, 0, 1] ∧
      toBits (hamming74Correct rxBns) = [1, 1, 0, 0, 1, 1, 0] ∧
      toBits (hamming74Correct rxAbr) = [1, 0, 1, 0, 1, 0, 1] := by
  intro bns13 abr13 cwBns cwAbr pos7 rxBns rxAbr toBits
  have hcwBns : toBits cwBns = [1, 1, 0, 0, 1, 1, 0] := by decide
  have hcwAbr : toBits cwAbr = [1, 0, 1, 0, 1, 0, 1] := by decide
  have hrxBns : toBits rxBns = [0, 1, 0, 0, 1, 1, 0] := by decide
  have hrxAbr : toBits rxAbr = [0, 0, 1, 0, 1, 0, 1] := by decide
  refine ⟨hcwBns, hcwAbr, hrxBns, hrxAbr, ?_, ?_⟩
  · dsimp only [rxBns, cwBns]
    rw [hamming74Correct_single_error]
    exact hcwBns
  · dsimp only [rxAbr, cwAbr]
    rw [hamming74Correct_single_error]
    exact hcwAbr

end Papers.arxiv_2510_15099
