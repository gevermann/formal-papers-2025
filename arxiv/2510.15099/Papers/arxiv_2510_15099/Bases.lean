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

public import Papers.arxiv_2510_15099.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed-Form Base Analysis and Block Decomposition for ABR

This module proves the closed-form formulas for the BNS base recurrence (`bnsBaseRec`) and
the ABR base weights (`abrBase`), establishes positivity and strict monotonicity of `abrBase`
for $n > 1$, verifies Table 1 ($n = 16$) of the paper, and proves the two-bit pair and
odd-parity extension decompositions for `abrValue` and `bnsValue`.

## Main declarations

* `Papers.arxiv_2510_15099.bnsBaseRec_eq_two_pow`,
  `Papers.arxiv_2510_15099.sum_bnsBaseRec`,
  `Papers.arxiv_2510_15099.bnsValue_le_sum_bnsBaseRec`: $BNS\_Base_i = 2^i$ and its prefix sum
  $2^i - 1$ as the maximum $i$-bit BNS value.
* `Papers.arxiv_2510_15099.sum_odd_abrBase`: $\sum_{j < 2k,\, j \text{ odd}} B_j = 2^{2k} - 1$.
* `Papers.arxiv_2510_15099.abrBase_odd`: $B_{2k+1} = 3 \cdot 2^{2k}$.
* `Papers.arxiv_2510_15099.abrBase_even_of_pos`: $B_{2k} = 2^{2k}$ for $k \ge 1$.
* `Papers.arxiv_2510_15099.abrBase_even_eq_two_pow`,
  `Papers.arxiv_2510_15099.abrBase_even_eq_bnsBaseRec`: $B_i = 2^i = BNS\_Base_i$ for even
  $i > 1$ (Section 5.1).
* `Papers.arxiv_2510_15099.abrBase_pos`, `Papers.arxiv_2510_15099.abrBase_strictMono`:
  positivity and strict monotonicity of ABR base weights for $n > 1$.
* `Papers.arxiv_2510_15099.abrBase_table1`: verification of Table 1 ($n = 16$, $0 \le i < 16$).
* `Papers.arxiv_2510_15099.abrValue_two_mul_add_one`,
  `Papers.arxiv_2510_15099.abrValue_two_mul_add_two`: parity and 2-bit block decompositions.
* `Papers.arxiv_2510_15099.abrMaxCodeword`, `Papers.arxiv_2510_15099.abrSign_abrMaxCodeword`,
  `Papers.arxiv_2510_15099.abrValue_abrMaxCodeword`: explicit $n$-bit ABR codeword achieving the
  maximum value $2^n - 1$ with $\epsilon(i) = 0$ at every index.

## Source correspondence

* `main.tex` (`arXiv:2510.15099v1`):
  * Section 4 (lines 217–247, 288): `bnsBaseRec_eq_two_pow`, `sum_bnsBaseRec`,
    `bnsValue_le_sum_bnsBaseRec`, `sum_odd_abrBase`, `abrBase_odd`, `abrBase_even_of_pos`,
    `abrMaxCodeword`, `abrSign_abrMaxCodeword`, `abrValue_abrMaxCodeword`.
  * Section 5.1 (Table 1 and lines 314–344): `abrBase_even_eq_two_pow`,
    `abrBase_even_eq_bnsBaseRec`, `abrBase_table1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_15099

/-! ### Closed Form for the BNS Base Recurrence -/

private lemma sum_two_pow_range (i : ℕ) :
    ∑ j ∈ Finset.range i, (2 : ℤ) ^ j = (2 : ℤ) ^ i - 1 := by
  induction i with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- The BNS base recurrence from Section 4 satisfies $BNS\_Base_i = 2^i$ for all
$i \in \mathbb{N}$. -/
theorem bnsBaseRec_eq_two_pow (i : ℕ) : bnsBaseRec i = (2 : ℤ) ^ i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rw [bnsBaseRec_eq]
    have hsum : ∑ j ∈ Finset.range i, bnsBaseRec j = ∑ j ∈ Finset.range i, (2 : ℤ) ^ j :=
      Finset.sum_congr rfl fun j hj ↦ ih j (Finset.mem_range.mp hj)
    rw [hsum, sum_two_pow_range]
    ring

/-- Every recursive BNS base weight is strictly positive. -/
theorem bnsBaseRec_pos (i : ℕ) : 0 < bnsBaseRec i := by
  rw [bnsBaseRec_eq_two_pow]
  positivity

/-- Prefix sum of recursive BNS base weights:
$\sum_{j < i} BNS\_Base_j = 2^i - 1$ (Section 4, line 223). -/
theorem sum_bnsBaseRec (i : ℕ) :
    ∑ j ∈ Finset.range i, bnsBaseRec j = (2 : ℤ) ^ i - 1 := by
  have h : ∑ j ∈ Finset.range i, bnsBaseRec j = ∑ j ∈ Finset.range i, (2 : ℤ) ^ j :=
    Finset.sum_congr rfl fun j _ ↦ bnsBaseRec_eq_two_pow j
  rw [h, sum_two_pow_range]

/-- Every $i$-bit BNS value is bounded above by $\sum_{j < i} BNS\_Base_j = 2^i - 1$,
matching the maximum-representable-value interpretation in Section 4 (line 223). -/
theorem bnsValue_le_sum_bnsBaseRec (i : ℕ) (b : Fin i → Fin 2) :
    bnsValue i b ≤ ∑ j ∈ Finset.range i, bnsBaseRec j := by
  rw [sum_bnsBaseRec]
  have hlt := bnsValue_lt_two_pow i b
  omega

/-! ### Closed Form for ABR Base Weights $B_i$ -/

private lemma filter_odd_range_two_mul_add_two (k : ℕ) :
    (Finset.range (2 * (k + 1))).filter Odd =
      insert (2 * k + 1) ((Finset.range (2 * k)).filter Odd) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
  constructor
  · rintro ⟨hj, hodd⟩
    by_cases h : j = 2 * k + 1
    · exact Or.inl h
    · refine Or.inr ⟨?_, hodd⟩
      have hne : j ≠ 2 * k := by
        intro heq
        subst heq
        exact (Nat.not_odd_iff_even.mpr ⟨k, by ring⟩) hodd
      omega
  · rintro (rfl | ⟨hj, hodd⟩)
    · exact ⟨by omega, ⟨k, rfl⟩⟩
    · exact ⟨by omega, hodd⟩

private lemma filter_odd_range_two_mul_add_one (k : ℕ) :
    (Finset.range (2 * k + 1)).filter Odd = (Finset.range (2 * k)).filter Odd := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hj, hodd⟩
    have hne : j ≠ 2 * k := by
      intro heq
      subst heq
      exact (Nat.not_odd_iff_even.mpr ⟨k, by ring⟩) hodd
    exact ⟨by omega, hodd⟩
  · rintro ⟨hj, hodd⟩
    exact ⟨by omega, hodd⟩

private lemma sum_odd_abrBase_and_odd (n k : ℕ) :
    (∑ j ∈ (Finset.range (2 * k)).filter Odd, abrBase n j = (2 : ℤ) ^ (2 * k) - 1) ∧
      abrBase n (2 * k + 1) = 3 * (2 : ℤ) ^ (2 * k) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hsum :
        ∑ j ∈ (Finset.range (2 * (k + 1))).filter Odd, abrBase n j =
          (2 : ℤ) ^ (2 * (k + 1)) - 1 := by
      rw [filter_odd_range_two_mul_add_two, Finset.sum_insert (by simp)]
      rw [ih.1, ih.2, show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
      ring
    refine ⟨hsum, ?_⟩
    rw [abrBase_of_two_le (by omega), filter_odd_range_two_mul_add_one, hsum,
      show 2 * (k + 1) + 1 + 1 = 2 * (k + 1) + 2 by ring, pow_add]
    ring

/-- Sum of odd-indexed ABR base weights strictly below $2k$:
$\sum_{j < 2k,\, j \text{ odd}} B_j = 2^{2k} - 1$. -/
theorem sum_odd_abrBase (n k : ℕ) :
    ∑ j ∈ (Finset.range (2 * k)).filter Odd, abrBase n j = (2 : ℤ) ^ (2 * k) - 1 :=
  (sum_odd_abrBase_and_odd n k).1

/-- Closed form for odd-indexed ABR base weights: $B_{2k+1} = 3 \cdot 2^{2k}$. -/
@[simp]
theorem abrBase_odd (n k : ℕ) : abrBase n (2 * k + 1) = 3 * (2 : ℤ) ^ (2 * k) :=
  (sum_odd_abrBase_and_odd n k).2

/-- Closed form for positive even-indexed ABR base weights: $B_{2k} = 2^{2k}$ for $k \ge 1$. -/
theorem abrBase_even_of_pos (n : ℕ) {k : ℕ} (hk : 0 < k) :
    abrBase n (2 * k) = (2 : ℤ) ^ (2 * k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [abrBase_of_two_le (by omega), show 2 * m.succ = 2 * (m + 1) by rfl,
    sum_odd_abrBase n (m + 1), pow_succ]
  ring

/-- Section 5.1 observation: for every even index $i > 1$, the ABR base weight $B_i$ equals the
binary base weight $2^i$ (and hence `bnsBaseRec i`). -/
theorem abrBase_even_eq_two_pow (n : ℕ) {i : ℕ} (hi : 1 < i) (he : Even i) :
    abrBase n i = (2 : ℤ) ^ i := by
  obtain ⟨k, rfl⟩ := he
  have hk : 0 < k := by omega
  rw [show k + k = 2 * k by ring]
  exact abrBase_even_of_pos n hk

/-- Section 5.1 observation (line 344): for every even index $i > 1$, the ABR base weight $B_i$
equals the recursive BNS base weight $BNS\_Base_i$. -/
theorem abrBase_even_eq_bnsBaseRec (n : ℕ) {i : ℕ} (hi : 1 < i) (he : Even i) :
    abrBase n i = bnsBaseRec i := by
  rw [abrBase_even_eq_two_pow n hi he, bnsBaseRec_eq_two_pow]

/-- Closed form for any odd index $i$: $B_i = 3 \cdot 2^{i-1}$. -/
theorem abrBase_odd_eq (n : ℕ) {i : ℕ} (ho : Odd i) :
    abrBase n i = 3 * (2 : ℤ) ^ (i - 1) := by
  obtain ⟨k, rfl⟩ := ho
  simp

/-- Every ABR base weight $B_i$ is strictly positive. -/
theorem abrBase_pos (n i : ℕ) : 0 < abrBase n i := by
  rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by ring]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · by_cases hn : 1 < n
      · rw [abrBase_zero_of_one_lt hn]
        norm_num
      · rw [abrBase_zero_of_le_one (by omega)]
        norm_num
    · rw [abrBase_even_of_pos n hk]
      positivity
  · rw [abrBase_odd]
    positivity

private lemma abrBase_lt_succ {n : ℕ} (hn : 1 < n) (i : ℕ) : abrBase n i < abrBase n (i + 1) := by
  rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by ring]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [abrBase_zero_of_one_lt hn, show 2 * 0 + 1 = 1 by ring, abrBase_one]
      norm_num
    · rw [abrBase_even_of_pos n hk, abrBase_odd]
      have hpow : (0 : ℤ) < (2 : ℤ) ^ (2 * k) := by positivity
      linarith
  · rw [abrBase_odd, show 2 * k + 1 + 1 = 2 * (k + 1) by ring,
      abrBase_even_of_pos n (Nat.succ_pos k), show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
    have hpow : (0 : ℤ) < (2 : ℤ) ^ (2 * k) := by positivity
    linarith

/-- For $n > 1$, the ABR base sequence $i \mapsto B_i$ is strictly increasing. -/
theorem abrBase_strictMono {n : ℕ} (hn : 1 < n) : StrictMono (abrBase n) :=
  strictMono_nat_of_lt_succ (abrBase_lt_succ hn)

/-- Verification of Table 1 (Section 5.1, $n = 16$): exact comparison of BNS base weights $2^i$
and ABR base weights $B_i$ for $i = 0, \dots, 15$. -/
theorem abrBase_table1 :
    List.ofFn (fun i : Fin 16 ↦ (i.1, bnsBaseRec i.1, abrBase 16 i.1)) =
      [ (0, 1, 2), (1, 2, 3), (2, 4, 4), (3, 8, 12),
        (4, 16, 16), (5, 32, 48), (6, 64, 64), (7, 128, 192),
        (8, 256, 256), (9, 512, 768), (10, 1024, 1024), (11, 2048, 3072),
        (12, 4096, 4096), (13, 8192, 12288), (14, 16384, 16384), (15, 32768, 49152) ] := by
  have h16 : (1 : ℕ) < 16 := by decide
  have hb0 : abrBase 16 0 = 2 := abrBase_zero_of_one_lt h16
  have hb1 : abrBase 16 1 = 3 := abrBase_one 16
  have he2 : abrBase 16 2 = 4 := abrBase_even_of_pos 16 (k := 1) (by decide)
  have ho3 : abrBase 16 3 = 12 := abrBase_odd 16 1
  have he4 : abrBase 16 4 = 16 := abrBase_even_of_pos 16 (k := 2) (by decide)
  have ho5 : abrBase 16 5 = 48 := abrBase_odd 16 2
  have he6 : abrBase 16 6 = 64 := abrBase_even_of_pos 16 (k := 3) (by decide)
  have ho7 : abrBase 16 7 = 192 := abrBase_odd 16 3
  have he8 : abrBase 16 8 = 256 := abrBase_even_of_pos 16 (k := 4) (by decide)
  have ho9 : abrBase 16 9 = 768 := abrBase_odd 16 4
  have he10 : abrBase 16 10 = 1024 := abrBase_even_of_pos 16 (k := 5) (by decide)
  have ho11 : abrBase 16 11 = 3072 := abrBase_odd 16 5
  have he12 : abrBase 16 12 = 4096 := abrBase_even_of_pos 16 (k := 6) (by decide)
  have ho13 : abrBase 16 13 = 12288 := abrBase_odd 16 6
  have he14 : abrBase 16 14 = 16384 := abrBase_even_of_pos 16 (k := 7) (by decide)
  have ho15 : abrBase 16 15 = 49152 := abrBase_odd 16 7
  simp only [List.ofFn_succ, Fin.val_zero, Fin.val_succ, bnsBaseRec_eq_two_pow, hb0, hb1,
    he2, ho3, he4, ho5, he6, ho7, he8, ho9, he10, ho11, he12, ho13, he14, ho15]
  norm_num [List.ofFn_zero]

/-! ### Bit-Block Decomposition Lemmas for `abrValue` and `bnsValue` -/

/-- Value of a 1-bit vector in BNS: `bnsValue 1 b = (b 0).val`. -/
theorem bnsValue_one (b : Fin 1 → Fin 2) : bnsValue 1 b = ((b 0).val : ℤ) := by
  rw [bnsValue_def, Fin.sum_univ_one]
  simp

/-- Value of a 1-bit vector in ABR: `abrValue 1 d = (d 0).val`. -/
theorem abrValue_one (d : Fin 1 → Fin 2) : abrValue 1 d = ((d 0).val : ℤ) := by
  rw [abrValue_def, Fin.sum_univ_one]
  have h0 : abrBase 1 0 = 1 := abrBase_zero_of_le_one (le_refl 1)
  simp [h0]

/-- Value of a 2-bit vector in BNS: `bnsValue 2 b = (b 0).val + 2 * (b 1).val`. -/
theorem bnsValue_two (b : Fin 2 → Fin 2) :
    bnsValue 2 b = ((b 0).val : ℤ) + 2 * ((b 1).val : ℤ) := by
  rw [bnsValue_def, Fin.sum_univ_two]
  simp [mul_comm]

/-- Value of a 2-bit vector in ABR in terms of `Fin 2` XOR-sum:
`abrValue 2 d = 2 * ((d 0 + d 1).val : ℤ) + (d 1).val`. -/
theorem abrValue_two (d : Fin 2 → Fin 2) :
    abrValue 2 d = 2 * ((d 0 + d 1).val : ℤ) + ((d 1).val : ℤ) := by
  rw [abrValue_def, Fin.sum_univ_two]
  have h0 : abrBase 2 0 = 2 := abrBase_zero_of_one_lt (by decide)
  have h1 : abrBase 2 1 = 3 := abrBase_one 2
  have hs0 : abrSign 2 d 0 = if d 0 = 1 ∧ d 1 = 1 then 1 else 0 := by
    rw [abrSign_def]
    simp
  have hs1 : abrSign 2 d 1 = 0 := abrSign_of_odd (by decide)
  simp only [Fin.val_zero, Fin.val_one, h0, h1, hs0, hs1, pow_zero, one_mul]
  generalize ha : d 0 = a
  generalize hb : d 1 = b
  fin_cases a <;> fin_cases b <;> norm_num

/-- Extension of `bnsValue` from $n$ bits to $n + 1$ bits. -/
theorem bnsValue_succ (n : ℕ) (b : Fin (n + 1) → Fin 2) :
    bnsValue (n + 1) b =
      bnsValue n (fun i ↦ b i.castSucc) + ((b (Fin.last n)).val : ℤ) * (2 : ℤ) ^ n := by
  rw [bnsValue_def, Fin.sum_univ_castSucc, bnsValue_def]
  simp

/-- Extension of `bnsValue` from $2m$ bits to $2m + 2$ bits. -/
theorem bnsValue_two_mul_add_two (m : ℕ) (b : Fin (2 * m + 2) → Fin 2) :
    bnsValue (2 * m + 2) b =
      bnsValue (2 * m) (fun i ↦ b (Fin.castLE (by omega) i)) +
        (2 : ℤ) ^ (2 * m) *
          (((b ⟨2 * m, by omega⟩).val : ℤ) + 2 * ((b ⟨2 * m + 1, by omega⟩).val : ℤ)) := by
  rw [bnsValue_succ (2 * m + 1) b, bnsValue_succ (2 * m) (fun i ↦ b i.castSucc)]
  have hcast :
      (fun i : Fin (2 * m) ↦ (fun j : Fin (2 * m + 1) ↦ b j.castSucc) i.castSucc) =
        fun i ↦ b (Fin.castLE (by omega) i) := rfl
  have hlast1 : (Fin.last (2 * m + 1) : Fin (2 * m + 2)) = ⟨2 * m + 1, by omega⟩ := rfl
  have hlast0 : (Fin.last (2 * m) : Fin (2 * m + 1)).castSucc = ⟨2 * m, by omega⟩ := rfl
  rw [hcast, hlast1, hlast0, pow_succ]
  ring

private lemma abrSign_castLE_of_even_len {m k : ℕ} (hk : 2 * m ≤ k)
    (d : Fin k → Fin 2) (i : Fin (2 * m)) :
    abrSign k d (Fin.castLE hk i) = abrSign (2 * m) (fun j ↦ d (Fin.castLE hk j)) i := by
  rcases Nat.even_or_odd i.1 with he | ho
  · obtain ⟨r, hr⟩ := he
    have hi_lt : i.1 + 1 < 2 * m := by omega
    have hi_ltk : i.1 + 1 < k := by omega
    have he' : Even i.1 := ⟨r, hr⟩
    rw [abrSign_def, abrSign_def]
    simp only [Fin.val_castLE, he', hi_ltk, hi_lt, and_self, ↓reduceDIte]
    rfl
  · rw [abrSign_of_odd ho, abrSign_of_odd]
    simpa using ho

/-- Extension of `abrValue` from $2m$ bits to $2m + 1$ bits for $m \ge 1$. -/
theorem abrValue_two_mul_add_one {m : ℕ} (hm : 1 ≤ m) (d : Fin (2 * m + 1) → Fin 2) :
    abrValue (2 * m + 1) d =
      abrValue (2 * m) (fun i ↦ d i.castSucc) +
        ((d (Fin.last (2 * m))).val : ℤ) * (2 : ℤ) ^ (2 * m) := by
  rw [abrValue_def, Fin.sum_univ_castSucc, abrValue_def]
  have hs_last : abrSign (2 * m + 1) d (Fin.last (2 * m)) = 0 := by
    apply abrSign_of_not_lt
    simp
  have hb_last : abrBase (2 * m + 1) (Fin.last (2 * m)).1 = (2 : ℤ) ^ (2 * m) := by
    simp [abrBase_even_of_pos (2 * m + 1) (by omega : 0 < m)]
  have hprefix :
      ∑ i : Fin (2 * m),
          (-1 : ℤ) ^ abrSign (2 * m + 1) d i.castSucc * ((d i.castSucc).val : ℤ) *
            abrBase (2 * m + 1) i.castSucc.1 =
        ∑ i : Fin (2 * m),
          (-1 : ℤ) ^ abrSign (2 * m) (fun j ↦ d j.castSucc) i * ((d i.castSucc).val : ℤ) *
            abrBase (2 * m) i.1 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsign :
        abrSign (2 * m + 1) d i.castSucc = abrSign (2 * m) (fun j ↦ d j.castSucc) i :=
      abrSign_castLE_of_even_len (by omega) d i
    have hbase : abrBase (2 * m + 1) i.1 = abrBase (2 * m) i.1 :=
      abrBase_eq_of_one_lt (by omega) (by omega) i.1
    simp [hsign, hbase]
  rw [hprefix, hs_last, hb_last]
  simp

/-- Extension of `abrValue` from $2m$ bits to $2m + 2$ bits for $m \ge 1$: the pair of bits
$(d_{2m}, d_{2m+1})$ contributes $2^{2m} \cdot (2 d_{2m+1} + (d_{2m} \oplus d_{2m+1}))$. -/
theorem abrValue_two_mul_add_two {m : ℕ} (hm : 1 ≤ m) (d : Fin (2 * m + 2) → Fin 2) :
    abrValue (2 * m + 2) d =
      abrValue (2 * m) (fun i ↦ d (Fin.castLE (by omega) i)) +
        (2 : ℤ) ^ (2 * m) *
          (((d ⟨2 * m, by omega⟩ + d ⟨2 * m + 1, by omega⟩).val : ℤ) +
            2 * ((d ⟨2 * m + 1, by omega⟩).val : ℤ)) := by
  rw [abrValue_def, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, abrValue_def]
  have hprefix :
      ∑ i : Fin (2 * m),
          (-1 : ℤ) ^ abrSign (2 * m + 2) d (i.castSucc).castSucc *
            ((d (i.castSucc).castSucc).val : ℤ) *
            abrBase (2 * m + 2) (i.castSucc).castSucc.1 =
        ∑ i : Fin (2 * m),
          (-1 : ℤ) ^ abrSign (2 * m) (fun j ↦ d (Fin.castLE (by omega) j)) i *
            ((d (Fin.castLE (by omega) i)).val : ℤ) * abrBase (2 * m) i.1 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcast : (i.castSucc).castSucc = Fin.castLE (by omega : 2 * m ≤ 2 * m + 2) i := rfl
    rw [hcast, abrSign_castLE_of_even_len (by omega) d i, Fin.val_castLE,
      abrBase_eq_of_one_lt (by omega : 1 < 2 * m + 2) (by omega : 1 < 2 * m) i.1]
  have h2m_cast :
      (Fin.last (2 * m) : Fin (2 * m + 1)).castSucc = ⟨2 * m, by omega⟩ := rfl
  have h2m1_last : (Fin.last (2 * m + 1) : Fin (2 * m + 2)) = ⟨2 * m + 1, by omega⟩ := rfl
  have hs_2m :
      abrSign (2 * m + 2) d ⟨2 * m, by omega⟩ =
        if d ⟨2 * m, by omega⟩ = 1 ∧ d ⟨2 * m + 1, by omega⟩ = 1 then 1 else 0 := by
    rw [abrSign_def]
    have he : Even (2 * m) := ⟨m, by ring⟩
    have hlt : 2 * m + 1 < 2 * m + 2 := by omega
    simp [he, hlt]
  have hs_2m1 : abrSign (2 * m + 2) d ⟨2 * m + 1, by omega⟩ = 0 :=
    abrSign_of_odd ⟨m, rfl⟩
  have hb_2m : abrBase (2 * m + 2) (2 * m) = (2 : ℤ) ^ (2 * m) :=
    abrBase_even_of_pos (2 * m + 2) (by omega : 0 < m)
  have hb_2m1 : abrBase (2 * m + 2) (2 * m + 1) = 3 * (2 : ℤ) ^ (2 * m) :=
    abrBase_odd (2 * m + 2) m
  rw [hprefix, h2m_cast, h2m1_last, hs_2m, hs_2m1]
  simp only [hb_2m, hb_2m1, pow_zero, one_mul, add_assoc]
  congr 1
  generalize ha : d ⟨2 * m, by omega⟩ = a
  generalize hb : d ⟨2 * m + 1, by omega⟩ = b
  fin_cases a <;> fin_cases b <;> norm_num <;> ring

/-! ### Maximum-Value ABR Codeword (Section 4, Lines 225–236 and 288) -/

/-- The canonical $n$-bit ABR codeword representing the maximum BNS integer $2^n - 1$:
sets every odd index to `1`, and when $n$ is odd also sets the top even index $n - 1$ to `1`
(all lower even indices are `0`, so $\epsilon(i) = 0$ identically). -/
def abrMaxCodeword (n : ℕ) (i : Fin n) : Fin 2 :=
  if Odd i.1 ∨ (i.1 + 1 = n ∧ Even i.1) then 1 else 0

/-- Definitional expansion of `abrMaxCodeword`. -/
theorem abrMaxCodeword_def (n : ℕ) (i : Fin n) :
    abrMaxCodeword n i = if Odd i.1 ∨ (i.1 + 1 = n ∧ Even i.1) then 1 else 0 := by
  unfold abrMaxCodeword
  rfl

/-- Every index of `abrMaxCodeword n` has corrective sign exponent $\epsilon(i) = 0$
(Section 4, line 232). -/
@[simp]
theorem abrSign_abrMaxCodeword (n : ℕ) (i : Fin n) :
    abrSign n (abrMaxCodeword n) i = 0 := by
  rw [abrSign_def]
  split_ifs with h h1
  · exfalso
    have h0 : abrMaxCodeword n i = 0 := by
      rw [abrMaxCodeword_def]
      have hno : ¬ Odd i.1 := Nat.not_odd_iff_even.mpr h.1
      have hne : i.1 + 1 ≠ n := by omega
      simp [hno, hne]
    simp [h0] at h1
  · rfl
  · rfl

private lemma abrValue_abrMaxCodeword_congr {a b : ℕ} (h : a = b) :
    abrValue a (abrMaxCodeword a) = abrValue b (abrMaxCodeword b) := by
  subst h
  rfl

private lemma abrValue_abrMaxCodeword_even_aux (m : ℕ) :
    abrValue (2 * m) (abrMaxCodeword (2 * m)) = (2 : ℤ) ^ (2 * m) - 1 := by
  induction m with
  | zero =>
    simp [abrValue_def]
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [abrValue_abrMaxCodeword_congr (show 2 * (0 + 1) = 2 from rfl), abrValue_two]
      have h0 : abrMaxCodeword 2 0 = 0 := by decide
      have h1 : abrMaxCodeword 2 1 = 1 := by decide
      simp [h0, h1]
    · have hsucc : 2 * (k + 1) = 2 * k + 2 := by ring
      rw [abrValue_abrMaxCodeword_congr hsucc, abrValue_two_mul_add_two hk]
      have hpref :
          (fun i : Fin (2 * k) ↦ abrMaxCodeword (2 * k + 2) (Fin.castLE (by omega) i)) =
            abrMaxCodeword (2 * k) := by
        funext i
        rw [abrMaxCodeword_def, abrMaxCodeword_def]
        have hlt1 : i.1 ≠ 2 * k + 1 := by omega
        have hlt2 : ¬ (i.1 + 1 = 2 * k ∧ Even i.1) := by
          rintro ⟨heq, r, hr⟩
          omega
        simp [hlt1, hlt2]
      have h2k : abrMaxCodeword (2 * k + 2) ⟨2 * k, by omega⟩ = 0 := by
        rw [abrMaxCodeword_def]
        have hno : ¬ Odd (2 * k) := Nat.not_odd_iff_even.mpr ⟨k, by ring⟩
        simp [hno]
      have h2k1 : abrMaxCodeword (2 * k + 2) ⟨2 * k + 1, by omega⟩ = 1 := by
        rw [abrMaxCodeword_def]
        have ho : Odd (2 * k + 1) := ⟨k, rfl⟩
        simp [ho]
      rw [hpref, ih, h2k, h2k1]
      have h01 : ((0 : Fin 2) + (1 : Fin 2)).val = 1 := rfl
      have h1 : (1 : Fin 2).val = 1 := rfl
      simp only [h01, h1, Nat.cast_one, mul_one]
      rw [hsucc, pow_add]
      ring

/-- For every bit width $n \in \mathbb{N}$, `abrMaxCodeword n` represents the maximum $n$-bit
integer $2^n - 1$ in ABR (Section 4, line 288). -/
theorem abrValue_abrMaxCodeword (n : ℕ) :
    abrValue n (abrMaxCodeword n) = (2 : ℤ) ^ n - 1 := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2 : m + m = 2 * m := by ring
    rw [abrValue_abrMaxCodeword_congr h2, h2]
    exact abrValue_abrMaxCodeword_even_aux m
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [abrValue_abrMaxCodeword_congr (show 2 * 0 + 1 = 1 from rfl), abrValue_one]
      have h0 : abrMaxCodeword 1 0 = 1 := by decide
      simp [h0]
    · rw [abrValue_two_mul_add_one hm]
      have hpref :
          (fun i : Fin (2 * m) ↦ abrMaxCodeword (2 * m + 1) i.castSucc) =
            abrMaxCodeword (2 * m) := by
        funext i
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
      rw [hpref, abrValue_abrMaxCodeword_even_aux m, hlast]
      have h1 : (1 : Fin 2).val = 1 := rfl
      simp only [h1, Nat.cast_one, one_mul, pow_succ]
      ring

/-- For even bit width $2m$, the maximum $2m$-bit ABR value equals the odd-base sum
$\sum_{j < 2m,\, j \text{ odd}} B_j$ subtracted in the ABR base recurrence (Section 4,
lines 234–236). -/
theorem abrValue_abrMaxCodeword_even_eq_sum_odd (m : ℕ) :
    abrValue (2 * m) (abrMaxCodeword (2 * m)) =
      ∑ j ∈ (Finset.range (2 * m)).filter Odd, abrBase (2 * m) j := by
  rw [abrValue_abrMaxCodeword, sum_odd_abrBase]

end Papers.arxiv_2510_15099
