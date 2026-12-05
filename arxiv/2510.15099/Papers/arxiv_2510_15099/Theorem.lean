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

public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2510_15099.Bases

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Adaptive Base Representation Theorem and Uniqueness

This module proves the Adaptive Base Representation (ABR) Theorem ($\mathbb{B}_n = \mathbb{A}_n$
for every $n \ge 1$, and unconditionally for all $n \in \mathbb{N}$) together with uniqueness of
the $n$-bit ABR representation, following the case structure of Section 4 ($n = 1$, $n = 2$, and
inductive $n \ge 2$) via an explicit $\mathbb{F}_2$-linear bit-level bijection `abrToBns`.

## Main declarations

* `Papers.arxiv_2510_15099.abrSet_one_eq_bnsSet_one`,
  `Papers.arxiv_2510_15099.abrSet_two_eq_bnsSet_two`: base cases $n = 1$ and $n = 2$.
* `Papers.arxiv_2510_15099.abrToBns`: explicit equivalence `(Fin n → Fin 2) ≃ (Fin n → Fin 2)`
  converting ABR bit strings to BNS bit strings.
* `Papers.arxiv_2510_15099.abrToBnsLinear`: $\mathbb{F}_2$-linear automorphism realizing
  `abrToBns n` on `Fin n → ZMod 2`.
* `Papers.arxiv_2510_15099.abrValue_eq_bnsValue_abrToBns`: exact value preservation
  `abrValue n d = bnsValue n (abrToBns n d)`.
* `Papers.arxiv_2510_15099.abr_theorem`, `Papers.arxiv_2510_15099.abrSet_eq_bnsSet`:
  the Adaptive Base Representation Theorem $\mathbb{A}_n = \mathbb{B}_n$.
* `Papers.arxiv_2510_15099.abrValue_injective`,
  `Papers.arxiv_2510_15099.abrValue_injective_of_abrSet_eq_bnsSet`,
  `Papers.arxiv_2510_15099.existsUnique_abr_of_mem_bnsSet`,
  `Papers.arxiv_2510_15099.abrMaxCodeword_eq_symm_all_ones`,
  `Papers.arxiv_2510_15099.abrEquivFin`, `Papers.arxiv_2510_15099.abrEquivBitVec`:
  uniqueness (both via `abrToBns` and directly by finite cardinality from $\mathbb{A}_n =
  \mathbb{B}_n$), maximum-codeword correspondence, and canonical bijections with `Fin (2 ^ n)`
  and `BitVec n`.

## Source correspondence

* `main.tex` (`arXiv:2510.15099v1`):
  * Section 4, Theorem (lines 98–108) and Conclusion (lines 305–309): `abr_theorem`,
    `abrSet_eq_bnsSet`, `abrValue_injective`, `abrValue_injective_of_abrSet_eq_bnsSet`,
    `existsUnique_abr_of_mem_bnsSet`.
  * Section 4, Case 1 ($n = 1$, lines 153–174): `abrSet_one`, `bnsSet_one`,
    `abrSet_one_eq_bnsSet_one`.
  * Section 4, Case 2 ($n = 2$, lines 176–215): `abrValue_two_00`, `abrValue_two_10`,
    `abrValue_two_01`, `abrValue_two_11`, `abrSet_two`, `bnsSet_two`, `abrSet_two_eq_bnsSet_two`.
  * Section 4, Case 3 ($n \ge 2$, lines 249–304): `abrToBns`, `abrValue_eq_bnsValue_abrToBns`,
    `abrSet_two_mul_add_one_of_eq`, `abrSet_two_mul_add_two_of_eq`,
    `abrMaxCodeword_eq_symm_all_ones`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_15099

/-! ### Base Cases: $n = 1$ and $n = 2$ (Section 4, Cases 1 and 2) -/

/-- For $n = 1$, `![0]` represents `0` in ABR. -/
theorem abrValue_one_0 : abrValue 1 ![0] = 0 := by
  rw [abrValue_one]
  rfl

/-- For $n = 1$, `![1]` represents `1` in ABR. -/
theorem abrValue_one_1 : abrValue 1 ![1] = 1 := by
  rw [abrValue_one]
  rfl

/-- Section 4, Case 1 ($n = 1$): $\mathbb{B}_1 = \{0, 1\}$. -/
theorem bnsSet_one : bnsSet 1 = ({0, 1} : Set ℤ) := by
  rw [bnsSet_eq_Ico]
  ext v
  simp only [pow_one, Set.mem_Ico, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- Section 4, Case 1 ($n = 1$): $\mathbb{A}_1 = \{0, 1\}$. -/
theorem abrSet_one : abrSet 1 = ({0, 1} : Set ℤ) := by
  ext v
  simp only [mem_abrSet_iff, abrValue_one, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨d, rfl⟩
    generalize d 0 = a
    fin_cases a <;> simp
  · rintro (rfl | rfl)
    · exact ⟨![0], rfl⟩
    · exact ⟨![1], rfl⟩

/-- Section 4, Case 1 ($n = 1$): $\mathbb{A}_1 = \mathbb{B}_1$. -/
theorem abrSet_one_eq_bnsSet_one : abrSet 1 = bnsSet 1 := by
  rw [abrSet_one, bnsSet_one]

/-- Section 4, Case 2 ($n = 2$): $(d_1, d_0) = (0, 0)$ gives `0` in ABR. -/
theorem abrValue_two_00 : abrValue 2 ![0, 0] = 0 := by
  rw [abrValue_two]
  rfl

/-- Section 4, Case 2 ($n = 2$): $(d_1, d_0) = (0, 1)$ gives `2` in ABR. -/
theorem abrValue_two_10 : abrValue 2 ![1, 0] = 2 := by
  rw [abrValue_two]
  rfl

/-- Section 4, Case 2 ($n = 2$): $(d_1, d_0) = (1, 0)$ gives `3` in ABR. -/
theorem abrValue_two_01 : abrValue 2 ![0, 1] = 3 := by
  rw [abrValue_two]
  rfl

/-- Section 4, Case 2 ($n = 2$): $(d_1, d_0) = (1, 1)$ gives `1` in ABR. -/
theorem abrValue_two_11 : abrValue 2 ![1, 1] = 1 := by
  rw [abrValue_two]
  rfl

/-- Section 4, Case 2 ($n = 2$): $\mathbb{B}_2 = \{0, 1, 2, 3\}$. -/
theorem bnsSet_two : bnsSet 2 = ({0, 1, 2, 3} : Set ℤ) := by
  rw [bnsSet_eq_Ico]
  ext v
  simp only [Set.mem_Ico, Set.mem_insert_iff, Set.mem_singleton_iff]
  norm_num
  omega

/-- Section 4, Case 2 ($n = 2$): $\mathbb{A}_2 = \{0, 1, 2, 3\}$. -/
theorem abrSet_two : abrSet 2 = ({0, 1, 2, 3} : Set ℤ) := by
  ext v
  simp only [mem_abrSet_iff, abrValue_two, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨d, rfl⟩
    generalize d 0 = a
    generalize d 1 = b
    fin_cases a <;> fin_cases b <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨![0, 0], rfl⟩
    · exact ⟨![1, 1], rfl⟩
    · exact ⟨![1, 0], rfl⟩
    · exact ⟨![0, 1], rfl⟩

/-- Section 4, Case 2 ($n = 2$): $\mathbb{A}_2 = \mathbb{B}_2$. -/
theorem abrSet_two_eq_bnsSet_two : abrSet 2 = bnsSet 2 := by
  rw [abrSet_two, bnsSet_two]

/-! ### Explicit ABR ↔ BNS Bit-Vector Bijection -/

/-- Forward bit-level conversion from $n$-bit ABR codewords to $n$-bit BNS codewords.
When $n > 1$, the lowest pair $(d_0, d_1)$ maps to $(d_1, d_0 + d_1)$ in `Fin 2`, every
higher even-odd pair $(d_{2k}, d_{2k+1})$ ($k \ge 1$) maps to $(d_{2k} + d_{2k+1}, d_{2k+1})$,
and any unpaired top bit (or $n = 1$) is fixed. -/
def abrToBnsFun (n : ℕ) (d : Fin n → Fin 2) (i : Fin n) : Fin 2 :=
  if h0 : i.1 = 0 ∧ 1 < n then d ⟨1, h0.2⟩
  else if h1 : i.1 = 1 ∧ 1 < n then d ⟨0, by omega⟩ + d ⟨1, h1.2⟩
  else if h2 : Even i.1 ∧ i.1 + 1 < n then d i + d ⟨i.1 + 1, h2.2⟩
  else d i

/-- Inverse bit-level conversion from $n$-bit BNS codewords to $n$-bit ABR codewords. -/
def bnsToAbrFun (n : ℕ) (b : Fin n → Fin 2) (i : Fin n) : Fin 2 :=
  if h0 : i.1 = 0 ∧ 1 < n then b ⟨0, by omega⟩ + b ⟨1, h0.2⟩
  else if h1 : i.1 = 1 ∧ 1 < n then b ⟨0, by omega⟩
  else if h2 : Even i.1 ∧ i.1 + 1 < n then b i + b ⟨i.1 + 1, h2.2⟩
  else b i

private lemma fin2_add_add_cancel (x y : Fin 2) : x + y + y = x := by
  fin_cases x <;> fin_cases y <;> rfl

private lemma fin2_add_self_cancel (x y : Fin 2) : y + (x + y) = x := by
  fin_cases x <;> fin_cases y <;> rfl

private lemma fin2_add_left_cancel (x y : Fin 2) : x + y + x = y := by
  fin_cases x <;> fin_cases y <;> rfl

private lemma abrToBnsFun_zero {n : ℕ} (hn : 1 < n) (d : Fin n → Fin 2) :
    abrToBnsFun n d ⟨0, by omega⟩ = d ⟨1, hn⟩ := by
  rw [abrToBnsFun]
  simp [hn]

private lemma abrToBnsFun_one {n : ℕ} (hn : 1 < n) (d : Fin n → Fin 2) :
    abrToBnsFun n d ⟨1, hn⟩ = d ⟨0, by omega⟩ + d ⟨1, hn⟩ := by
  rw [abrToBnsFun]
  simp [hn]

private lemma abrToBnsFun_even {n : ℕ} (d : Fin n → Fin 2) {i : Fin n} (hi0 : i.1 ≠ 0)
    (he : Even i.1) (hlt : i.1 + 1 < n) :
    abrToBnsFun n d i = d i + d ⟨i.1 + 1, hlt⟩ := by
  have hi1 : i.1 ≠ 1 := by
    obtain ⟨r, hr⟩ := he
    omega
  rw [abrToBnsFun]
  simp [hi0, hi1, he, hlt]

private lemma abrToBnsFun_odd_ge {n : ℕ} (d : Fin n → Fin 2) {i : Fin n} (hi1 : i.1 ≠ 1)
    (ho : Odd i.1) : abrToBnsFun n d i = d i := by
  have hi0 : i.1 ≠ 0 := by
    obtain ⟨r, hr⟩ := ho
    omega
  have hne : ¬ Even i.1 := Nat.not_even_iff_odd.mpr ho
  rw [abrToBnsFun]
  simp [hi0, hi1, hne]

private lemma abrToBnsFun_fixed_of_le_one {n : ℕ} (hn : n ≤ 1) (d : Fin n → Fin 2) (i : Fin n) :
    abrToBnsFun n d i = d i := by
  rw [abrToBnsFun]
  have hlt : ¬ (i.1 + 1 < n) := by omega
  have hn1 : ¬ (1 < n) := by omega
  simp [hn1, hlt]

private lemma abrToBnsFun_last_even {n : ℕ} (d : Fin n → Fin 2) {i : Fin n} (hi0 : i.1 ≠ 0)
    (hi1 : i.1 ≠ 1) (hlt : ¬ i.1 + 1 < n) : abrToBnsFun n d i = d i := by
  rw [abrToBnsFun]
  simp [hi0, hi1, hlt]

private lemma bnsToAbrFun_zero {n : ℕ} (hn : 1 < n) (b : Fin n → Fin 2) :
    bnsToAbrFun n b ⟨0, by omega⟩ = b ⟨0, by omega⟩ + b ⟨1, hn⟩ := by
  rw [bnsToAbrFun]
  simp [hn]

private lemma bnsToAbrFun_one {n : ℕ} (hn : 1 < n) (b : Fin n → Fin 2) :
    bnsToAbrFun n b ⟨1, hn⟩ = b ⟨0, by omega⟩ := by
  rw [bnsToAbrFun]
  simp [hn]

private lemma bnsToAbrFun_even {n : ℕ} (b : Fin n → Fin 2) {i : Fin n} (hi0 : i.1 ≠ 0)
    (he : Even i.1) (hlt : i.1 + 1 < n) :
    bnsToAbrFun n b i = b i + b ⟨i.1 + 1, hlt⟩ := by
  have hi1 : i.1 ≠ 1 := by
    obtain ⟨r, hr⟩ := he
    omega
  rw [bnsToAbrFun]
  simp [hi0, hi1, he, hlt]

private lemma bnsToAbrFun_odd_ge {n : ℕ} (b : Fin n → Fin 2) {i : Fin n} (hi1 : i.1 ≠ 1)
    (ho : Odd i.1) : bnsToAbrFun n b i = b i := by
  have hi0 : i.1 ≠ 0 := by
    obtain ⟨r, hr⟩ := ho
    omega
  have hne : ¬ Even i.1 := Nat.not_even_iff_odd.mpr ho
  rw [bnsToAbrFun]
  simp [hi0, hi1, hne]

private lemma bnsToAbrFun_fixed_of_le_one {n : ℕ} (hn : n ≤ 1) (b : Fin n → Fin 2) (i : Fin n) :
    bnsToAbrFun n b i = b i := by
  rw [bnsToAbrFun]
  have hlt : ¬ (i.1 + 1 < n) := by omega
  have hn1 : ¬ (1 < n) := by omega
  simp [hn1, hlt]

private lemma bnsToAbrFun_last_even {n : ℕ} (b : Fin n → Fin 2) {i : Fin n} (hi0 : i.1 ≠ 0)
    (hi1 : i.1 ≠ 1) (hlt : ¬ i.1 + 1 < n) : bnsToAbrFun n b i = b i := by
  rw [bnsToAbrFun]
  simp [hi0, hi1, hlt]

private lemma abrToBnsFun_left_inv (n : ℕ) (d : Fin n → Fin 2) :
    bnsToAbrFun n (abrToBnsFun n d) = d := by
  funext i
  by_cases hn : 1 < n
  · by_cases hi0 : i.1 = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi, bnsToAbrFun_zero hn, abrToBnsFun_zero hn, abrToBnsFun_one hn]
      exact fin2_add_self_cancel (d ⟨0, by omega⟩) (d ⟨1, hn⟩)
    · by_cases hi1 : i.1 = 1
      · have hi : i = ⟨1, hn⟩ := Fin.ext hi1
        rw [hi, bnsToAbrFun_one hn, abrToBnsFun_zero hn]
      · rcases Nat.even_or_odd i.1 with he | ho
        · by_cases hlt : i.1 + 1 < n
          · have hs1 : (⟨i.1 + 1, hlt⟩ : Fin n).1 ≠ 1 := by simp; omega
            have hso : Odd (⟨i.1 + 1, hlt⟩ : Fin n).1 := he.add_one
            rw [bnsToAbrFun_even _ hi0 he hlt, abrToBnsFun_even _ hi0 he hlt,
              abrToBnsFun_odd_ge _ hs1 hso]
            exact fin2_add_add_cancel (d i) (d ⟨i.1 + 1, hlt⟩)
          · rw [bnsToAbrFun_last_even _ hi0 hi1 hlt, abrToBnsFun_last_even _ hi0 hi1 hlt]
        · rw [bnsToAbrFun_odd_ge _ hi1 ho, abrToBnsFun_odd_ge _ hi1 ho]
  · rw [bnsToAbrFun_fixed_of_le_one (by omega), abrToBnsFun_fixed_of_le_one (by omega)]

private lemma abrToBnsFun_right_inv (n : ℕ) (b : Fin n → Fin 2) :
    abrToBnsFun n (bnsToAbrFun n b) = b := by
  funext i
  by_cases hn : 1 < n
  · by_cases hi0 : i.1 = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi, abrToBnsFun_zero hn, bnsToAbrFun_one hn]
    · by_cases hi1 : i.1 = 1
      · have hi : i = ⟨1, hn⟩ := Fin.ext hi1
        rw [hi, abrToBnsFun_one hn, bnsToAbrFun_zero hn, bnsToAbrFun_one hn]
        exact fin2_add_left_cancel (b ⟨0, by omega⟩) (b ⟨1, hn⟩)
      · rcases Nat.even_or_odd i.1 with he | ho
        · by_cases hlt : i.1 + 1 < n
          · have hs1 : (⟨i.1 + 1, hlt⟩ : Fin n).1 ≠ 1 := by simp; omega
            have hso : Odd (⟨i.1 + 1, hlt⟩ : Fin n).1 := he.add_one
            rw [abrToBnsFun_even _ hi0 he hlt, bnsToAbrFun_even _ hi0 he hlt,
              bnsToAbrFun_odd_ge _ hs1 hso]
            exact fin2_add_add_cancel (b i) (b ⟨i.1 + 1, hlt⟩)
          · rw [abrToBnsFun_last_even _ hi0 hi1 hlt, bnsToAbrFun_last_even _ hi0 hi1 hlt]
        · rw [abrToBnsFun_odd_ge _ hi1 ho, bnsToAbrFun_odd_ge _ hi1 ho]
  · rw [abrToBnsFun_fixed_of_le_one (by omega), bnsToAbrFun_fixed_of_le_one (by omega)]

/-- Canonical bijection between $n$-bit ABR codewords and $n$-bit BNS codewords. -/
def abrToBns (n : ℕ) : (Fin n → Fin 2) ≃ (Fin n → Fin 2) where
  toFun := abrToBnsFun n
  invFun := bnsToAbrFun n
  left_inv := abrToBnsFun_left_inv n
  right_inv := abrToBnsFun_right_inv n

theorem abrToBns_apply (n : ℕ) (d : Fin n → Fin 2) :
    abrToBns n d = abrToBnsFun n d := by
  unfold abrToBns
  rfl

theorem abrToBns_symm_apply (n : ℕ) (b : Fin n → Fin 2) :
    (abrToBns n).symm b = bnsToAbrFun n b := by
  unfold abrToBns
  rfl

/-- At $n = 1$, `abrToBns 1` is the identity equivalence. -/
@[simp]
theorem abrToBns_one (d : Fin 1 → Fin 2) : abrToBns 1 d = d := by
  funext i
  rw [abrToBns_apply]
  exact abrToBnsFun_fixed_of_le_one (le_refl 1) d i

/-- At $n = 2$, `abrToBns 2` sends `(d 0, d 1)` to `(d 1, d 0 + d 1)`. -/
theorem abrToBns_two (d : Fin 2 → Fin 2) : abrToBns 2 d = ![d 1, d 0 + d 1] := by
  funext i
  fin_cases i
  · exact abrToBnsFun_zero (by decide) d
  · exact abrToBnsFun_one (by decide) d

/-- At $n = 4$, `abrToBns 4` sends `(d 0, d 1, d 2, d 3)` to
`(d 1, d 0 + d 1, d 2 + d 3, d 3)`. -/
theorem abrToBns_four (d : Fin 4 → Fin 2) :
    abrToBns 4 d = ![d 1, d 0 + d 1, d 2 + d 3, d 3] := by
  funext i
  fin_cases i
  · exact abrToBnsFun_zero (by decide) d
  · exact abrToBnsFun_one (by decide) d
  · exact abrToBnsFun_even d (i := 2) (by decide) ⟨1, rfl⟩ (by decide)
  · exact abrToBnsFun_odd_ge d (i := 3) (by decide) ⟨1, rfl⟩

private lemma abrToBnsFun_zero_vec (n : ℕ) : abrToBnsFun n 0 = 0 := by
  funext i
  by_cases hn : 1 < n
  · by_cases hi0 : i.1 = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi, abrToBnsFun_zero hn]
      rfl
    · by_cases hi1 : i.1 = 1
      · have hi : i = ⟨1, hn⟩ := Fin.ext hi1
        rw [hi, abrToBnsFun_one hn]
        rfl
      · rcases Nat.even_or_odd i.1 with he | ho
        · by_cases hlt : i.1 + 1 < n
          · rw [abrToBnsFun_even _ hi0 he hlt]
            rfl
          · exact abrToBnsFun_last_even _ hi0 hi1 hlt
        · exact abrToBnsFun_odd_ge _ hi1 ho
  · exact abrToBnsFun_fixed_of_le_one (by omega) _ i

private lemma abrToBnsFun_add_fin2 (n : ℕ) (x y : Fin n → Fin 2) (i : Fin n) :
    abrToBnsFun n (x + y) i = abrToBnsFun n x i + abrToBnsFun n y i := by
  by_cases hn : 1 < n
  · by_cases hi0 : i.1 = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi, abrToBnsFun_zero hn, abrToBnsFun_zero hn, abrToBnsFun_zero hn]
      rfl
    · by_cases hi1 : i.1 = 1
      · have hi : i = ⟨1, hn⟩ := Fin.ext hi1
        rw [hi, abrToBnsFun_one hn, abrToBnsFun_one hn, abrToBnsFun_one hn]
        simp only [Pi.add_apply]
        exact add_add_add_comm _ _ _ _
      · rcases Nat.even_or_odd i.1 with he | ho
        · by_cases hlt : i.1 + 1 < n
          · rw [abrToBnsFun_even _ hi0 he hlt, abrToBnsFun_even _ hi0 he hlt,
              abrToBnsFun_even _ hi0 he hlt]
            simp only [Pi.add_apply]
            exact add_add_add_comm _ _ _ _
          · rw [abrToBnsFun_last_even _ hi0 hi1 hlt, abrToBnsFun_last_even _ hi0 hi1 hlt,
              abrToBnsFun_last_even _ hi0 hi1 hlt]
            rfl
        · rw [abrToBnsFun_odd_ge _ hi1 ho, abrToBnsFun_odd_ge _ hi1 ho,
            abrToBnsFun_odd_ge _ hi1 ho]
          rfl
  · rw [abrToBnsFun_fixed_of_le_one (by omega), abrToBnsFun_fixed_of_le_one (by omega),
      abrToBnsFun_fixed_of_le_one (by omega)]
    rfl

/-- `abrToBns n` is an $\mathbb{F}_2$-linear automorphism of `Fin n → ZMod 2`. -/
def abrToBnsLinear (n : ℕ) : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun x := abrToBns n x
  invFun y := (abrToBns n).symm y
  left_inv x := (abrToBns n).left_inv x
  right_inv y := (abrToBns n).right_inv y
  map_add' x y := by
    let x' : Fin n → Fin 2 := x
    let y' : Fin n → Fin 2 := y
    have hxy : ((x + y : Fin n → ZMod 2) : Fin n → Fin 2) = x' + y' := rfl
    funext i
    change abrToBnsFun n ((x + y : Fin n → ZMod 2) : Fin n → Fin 2) i =
      ((abrToBnsFun n x' i : ZMod 2) + (abrToBnsFun n y' i : ZMod 2) : ZMod 2)
    rw [hxy, abrToBnsFun_add_fin2]
  map_smul' c x := by
    let y : Fin n → ZMod 2 := abrToBns n x
    fin_cases c
    · change (abrToBns n ((0 : ZMod 2) • x) : Fin n → ZMod 2) = (0 : ZMod 2) • y
      rw [zero_smul, zero_smul]
      exact abrToBnsFun_zero_vec n
    · change (abrToBns n ((1 : ZMod 2) • x) : Fin n → ZMod 2) = (1 : ZMod 2) • y
      rw [one_smul, one_smul]

@[simp]
theorem abrToBnsLinear_toEquiv (n : ℕ) : (abrToBnsLinear n).toEquiv = abrToBns n := by
  unfold abrToBnsLinear
  rfl

/-! ### Value Preservation and Section 4 Inductive Steps -/

private lemma abrToBnsFun_castLE_of_even_len {m k : ℕ} (hm : 1 ≤ m) (hk : 2 * m ≤ k)
    (d : Fin k → Fin 2) (i : Fin (2 * m)) :
    abrToBnsFun k d (Fin.castLE hk i) = abrToBnsFun (2 * m) (fun j ↦ d (Fin.castLE hk j)) i := by
  rw [abrToBnsFun, abrToBnsFun]
  have hm2 : 1 < 2 * m := by omega
  have hk2 : 1 < k := by omega
  by_cases hi0 : i.1 = 0
  · simp [Fin.val_castLE, hi0, hm2, hk2]
  · by_cases hi1 : i.1 = 1
    · simp [Fin.val_castLE, hi1, hm2, hk2]
    · rcases Nat.even_or_odd i.1 with he | ho
      · obtain ⟨r, hr⟩ := he
        have hi_lt : i.1 + 1 < 2 * m := by omega
        have hi_ltk : i.1 + 1 < k := by omega
        have he' : Even i.1 := ⟨r, hr⟩
        simp [Fin.val_castLE, hi0, hi1, he', hi_lt, hi_ltk]
      · have hne : ¬ Even i.1 := Nat.not_even_iff_odd.mpr ho
        simp [Fin.val_castLE, hi0, hi1, hne]

private lemma abrValue_eq_bnsValue_of_eq {a b : ℕ} (h : a = b)
    (hb : ∀ d : Fin b → Fin 2, abrValue b d = bnsValue b (abrToBns b d))
    (d : Fin a → Fin 2) : abrValue a d = bnsValue a (abrToBns a d) := by
  subst h
  exact hb d

private lemma abrValue_eq_bnsValue_abrToBns_even (m : ℕ) :
    ∀ d : Fin (2 * m) → Fin 2, abrValue (2 * m) d = bnsValue (2 * m) (abrToBns (2 * m) d) := by
  induction m with
  | zero =>
    intro d
    simp [abrValue_def, bnsValue_def]
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine abrValue_eq_bnsValue_of_eq (show 2 * (0 + 1) = 2 by rfl) fun d ↦ ?_
      rw [abrValue_two, bnsValue_two, abrToBns_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    · refine abrValue_eq_bnsValue_of_eq (show 2 * (k + 1) = 2 * k + 2 by ring) fun d ↦ ?_
      rw [abrValue_two_mul_add_two hk, bnsValue_two_mul_add_two k]
      have hpref :
          abrValue (2 * k) (fun i ↦ d (Fin.castLE (by omega) i)) =
            bnsValue (2 * k) (fun i ↦ abrToBns (2 * k + 2) d (Fin.castLE (by omega) i)) := by
        rw [ih]
        congr 1
        funext i
        exact (abrToBnsFun_castLE_of_even_len hk (by omega) d i).symm
      have hbit0 :
          abrToBns (2 * k + 2) d ⟨2 * k, by omega⟩ =
            d ⟨2 * k, by omega⟩ + d ⟨2 * k + 1, by omega⟩ := by
        rw [abrToBns_apply]
        exact abrToBnsFun_even d (by change 2 * k ≠ 0; omega) ⟨k, by ring⟩
          (by change 2 * k + 1 < 2 * k + 2; omega)
      have hbit1 :
          abrToBns (2 * k + 2) d ⟨2 * k + 1, by omega⟩ = d ⟨2 * k + 1, by omega⟩ := by
        rw [abrToBns_apply]
        exact abrToBnsFun_odd_ge d (by change 2 * k + 1 ≠ 1; omega) ⟨k, rfl⟩
      rw [hpref, hbit0, hbit1]

/-- Exact value preservation: for every $n \in \mathbb{N}$ and $n$-bit vector `d`,
the ABR integer value of `d` equals the BNS integer value of `abrToBns n d`. -/
theorem abrValue_eq_bnsValue_abrToBns (n : ℕ) (d : Fin n → Fin 2) :
    abrValue n d = bnsValue n (abrToBns n d) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact abrValue_eq_bnsValue_of_eq (show m + m = 2 * m by ring)
      (abrValue_eq_bnsValue_abrToBns_even m) d
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · refine abrValue_eq_bnsValue_of_eq (show 2 * 0 + 1 = 1 by rfl) (fun d' ↦ ?_) d
      rw [abrValue_one, bnsValue_one, abrToBns_one]
    · rw [abrValue_two_mul_add_one hm, bnsValue_succ]
      have hpref :
          abrValue (2 * m) (fun i ↦ d i.castSucc) =
            bnsValue (2 * m) (fun i ↦ abrToBns (2 * m + 1) d i.castSucc) := by
        rw [abrValue_eq_bnsValue_abrToBns_even m]
        congr 1
        funext i
        exact (abrToBnsFun_castLE_of_even_len hm (by omega) d i).symm
      have hlast : abrToBns (2 * m + 1) d (Fin.last (2 * m)) = d (Fin.last (2 * m)) := by
        rw [abrToBns_apply]
        exact abrToBnsFun_last_even d (by change 2 * m ≠ 0; omega)
          (by change 2 * m ≠ 1; omega) (by change ¬ (2 * m + 1 < 2 * m + 1); omega)
      rw [hpref, hlast]

/-- Inverse value preservation: `bnsValue n b = abrValue n ((abrToBns n).symm b)`. -/
theorem bnsValue_eq_abrValue_symm (n : ℕ) (b : Fin n → Fin 2) :
    bnsValue n b = abrValue n ((abrToBns n).symm b) := by
  rw [abrValue_eq_bnsValue_abrToBns, Equiv.apply_symm_apply]

/-- Section 4 odd-step extension: for any $m \ge 1$, `abrSet (2 * m) = bnsSet (2 * m)`
extends directly to `abrSet (2 * m + 1) = bnsSet (2 * m + 1)`. -/
theorem abrSet_two_mul_add_one_of_eq {m : ℕ} (hm : 1 ≤ m)
    (hprev : abrSet (2 * m) = bnsSet (2 * m)) :
    abrSet (2 * m + 1) = bnsSet (2 * m + 1) := by
  ext v
  simp only [mem_abrSet_iff, mem_bnsSet_iff]
  constructor
  · rintro ⟨d, rfl⟩
    have hv0 : abrValue (2 * m) (fun i ↦ d i.castSucc) ∈ bnsSet (2 * m) := by
      rw [← hprev]
      exact mem_abrSet_iff.mpr ⟨fun i ↦ d i.castSucc, rfl⟩
    obtain ⟨b0, hb0⟩ := mem_bnsSet_iff.mp hv0
    refine ⟨Fin.snoc b0 (d (Fin.last (2 * m))), ?_⟩
    rw [abrValue_two_mul_add_one hm, bnsValue_succ]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [hb0]
  · rintro ⟨b, rfl⟩
    have hv0 : bnsValue (2 * m) (fun i ↦ b i.castSucc) ∈ abrSet (2 * m) := by
      rw [hprev]
      exact mem_bnsSet_iff.mpr ⟨fun i ↦ b i.castSucc, rfl⟩
    obtain ⟨d0, hd0⟩ := mem_abrSet_iff.mp hv0
    refine ⟨Fin.snoc d0 (b (Fin.last (2 * m))), ?_⟩
    rw [abrValue_two_mul_add_one hm, bnsValue_succ]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [hd0]

/-- Section 4 even-step extension: for any $m \ge 1$, `abrSet (2 * m) = bnsSet (2 * m)`
extends directly to `abrSet (2 * m + 2) = bnsSet (2 * m + 2)`. -/
theorem abrSet_two_mul_add_two_of_eq {m : ℕ} (hm : 1 ≤ m)
    (hprev : abrSet (2 * m) = bnsSet (2 * m)) :
    abrSet (2 * m + 2) = bnsSet (2 * m + 2) := by
  ext v
  simp only [mem_abrSet_iff, mem_bnsSet_iff]
  constructor
  · rintro ⟨d, rfl⟩
    have hv0 : abrValue (2 * m) (fun i ↦ d (Fin.castLE (by omega) i)) ∈ bnsSet (2 * m) := by
      rw [← hprev]
      exact mem_abrSet_iff.mpr ⟨fun i ↦ d (Fin.castLE (by omega) i), rfl⟩
    obtain ⟨b0, hb0⟩ := mem_bnsSet_iff.mp hv0
    let b' : Fin (2 * m + 2) → Fin 2 :=
      Fin.snoc (Fin.snoc b0 (d ⟨2 * m, by omega⟩ + d ⟨2 * m + 1, by omega⟩))
        (d ⟨2 * m + 1, by omega⟩)
    refine ⟨b', ?_⟩
    have hb_pref : (fun i : Fin (2 * m) ↦ b' (Fin.castLE (by omega) i)) = b0 := by
      funext i
      have hcast : Fin.castLE (by omega : 2 * m ≤ 2 * m + 2) i = (i.castSucc).castSucc := rfl
      dsimp only [b']
      rw [hcast, Fin.snoc_castSucc, Fin.snoc_castSucc]
    have hb_2m : b' ⟨2 * m, by omega⟩ = d ⟨2 * m, by omega⟩ + d ⟨2 * m + 1, by omega⟩ := by
      have h2m : (⟨2 * m, by omega⟩ : Fin (2 * m + 2)) = (Fin.last (2 * m)).castSucc := rfl
      dsimp only [b']
      rw [h2m, Fin.snoc_castSucc, Fin.snoc_last]
    have hb_2m1 : b' ⟨2 * m + 1, by omega⟩ = d ⟨2 * m + 1, by omega⟩ := by
      have h2m1 : (⟨2 * m + 1, by omega⟩ : Fin (2 * m + 2)) = Fin.last (2 * m + 1) := rfl
      dsimp only [b']
      rw [h2m1, Fin.snoc_last]
    rw [bnsValue_two_mul_add_two, hb_pref, hb_2m, hb_2m1, hb0, abrValue_two_mul_add_two hm]
  · rintro ⟨b, rfl⟩
    have hv0 : bnsValue (2 * m) (fun i ↦ b (Fin.castLE (by omega) i)) ∈ abrSet (2 * m) := by
      rw [hprev]
      exact mem_bnsSet_iff.mpr ⟨fun i ↦ b (Fin.castLE (by omega) i), rfl⟩
    obtain ⟨d0, hd0⟩ := mem_abrSet_iff.mp hv0
    let d' : Fin (2 * m + 2) → Fin 2 :=
      Fin.snoc (Fin.snoc d0 (b ⟨2 * m, by omega⟩ + b ⟨2 * m + 1, by omega⟩))
        (b ⟨2 * m + 1, by omega⟩)
    refine ⟨d', ?_⟩
    have hd_pref : (fun i : Fin (2 * m) ↦ d' (Fin.castLE (by omega) i)) = d0 := by
      funext i
      have hcast : Fin.castLE (by omega : 2 * m ≤ 2 * m + 2) i = (i.castSucc).castSucc := rfl
      dsimp only [d']
      rw [hcast, Fin.snoc_castSucc, Fin.snoc_castSucc]
    have hd_2m : d' ⟨2 * m, by omega⟩ = b ⟨2 * m, by omega⟩ + b ⟨2 * m + 1, by omega⟩ := by
      have h2m : (⟨2 * m, by omega⟩ : Fin (2 * m + 2)) = (Fin.last (2 * m)).castSucc := rfl
      dsimp only [d']
      rw [h2m, Fin.snoc_castSucc, Fin.snoc_last]
    have hd_2m1 : d' ⟨2 * m + 1, by omega⟩ = b ⟨2 * m + 1, by omega⟩ := by
      have h2m1 : (⟨2 * m + 1, by omega⟩ : Fin (2 * m + 2)) = Fin.last (2 * m + 1) := rfl
      dsimp only [d']
      rw [h2m1, Fin.snoc_last]
    rw [abrValue_two_mul_add_two hm, hd_pref, hd_2m, hd_2m1, hd0, bnsValue_two_mul_add_two,
      fin2_add_add_cancel]

/-! ### Main Adaptive Base Representation Theorem and Uniqueness -/

private lemma abrSet_two_mul_eq_bnsSet {m : ℕ} (hm : 1 ≤ m) :
    abrSet (2 * m) = bnsSet (2 * m) := by
  induction m, hm using Nat.le_induction with
  | base => exact abrSet_two_eq_bnsSet_two
  | succ k hk ih => exact abrSet_two_mul_add_two_of_eq hk ih

/-- **Adaptive Base Representation Theorem** (Section 4): for every positive integer $n \ge 1$,
$\mathbb{A}_n = \mathbb{B}_n$. -/
theorem abr_theorem {n : ℕ} (hn : 1 ≤ n) : abrSet n = bnsSet n := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 1 ≤ m := by omega
    rw [show m + m = 2 * m by ring]
    exact abrSet_two_mul_eq_bnsSet hm
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact abrSet_one_eq_bnsSet_one
    · exact abrSet_two_mul_add_one_of_eq hm (abrSet_two_mul_eq_bnsSet hm)

/-- Unconditional Adaptive Base Representation Theorem: for every bit width $n \in \mathbb{N}$,
$\mathbb{A}_n = \mathbb{B}_n$. -/
theorem abrSet_eq_bnsSet (n : ℕ) : abrSet n = bnsSet n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [abrSet_zero, bnsSet_zero]
  · exact abr_theorem hn

/-- Exact integer interval represented by $n$-bit ABR: $\mathbb{A}_n = [0, 2^n) \cap \mathbb{Z}$. -/
theorem abrSet_eq_Ico (n : ℕ) : abrSet n = Set.Ico (0 : ℤ) ((2 : ℤ) ^ n) := by
  rw [abrSet_eq_bnsSet, bnsSet_eq_Ico]

/-- Every $n$-bit ABR value is nonnegative. -/
theorem abrValue_nonneg (n : ℕ) (d : Fin n → Fin 2) : 0 ≤ abrValue n d := by
  rw [abrValue_eq_bnsValue_abrToBns]
  exact bnsValue_nonneg n (abrToBns n d)

/-- Every $n$-bit ABR value is strictly less than $2^n$. -/
theorem abrValue_lt_two_pow (n : ℕ) (d : Fin n → Fin 2) : abrValue n d < (2 : ℤ) ^ n := by
  rw [abrValue_eq_bnsValue_abrToBns]
  exact bnsValue_lt_two_pow n (abrToBns n d)

/-- Direct cardinality deduction of uniqueness from $\mathbb{A}_n = \mathbb{B}_n$ (Section 4
Conclusion, line 307): since `Fin n → Fin 2` is finite and `bnsValue n` is injective,
set equality $\mathbb{A}_n = \mathbb{B}_n$ alone implies injectivity of `abrValue n`. -/
theorem abrValue_injective_of_abrSet_eq_bnsSet {n : ℕ} (h : abrSet n = bnsSet n) :
    Function.Injective (abrValue n) := by
  rw [abrSet_def, bnsSet_def] at h
  let e : (Fin n → Fin 2) ≃ Set.range (bnsValue n) :=
    Equiv.ofInjective (bnsValue n) (bnsValue_injective n)
  let g : (Fin n → Fin 2) → Set.range (bnsValue n) :=
    fun d ↦ ⟨abrValue n d, h ▸ ⟨d, rfl⟩⟩
  have hg_surj : Function.Surjective g := by
    rintro ⟨v, hv⟩
    rw [← h] at hv
    obtain ⟨d, rfl⟩ := hv
    exact ⟨d, rfl⟩
  have hcomp_surj : Function.Surjective (e.symm ∘ g) := e.symm.surjective.comp hg_surj
  have hcomp_inj : Function.Injective (e.symm ∘ g) :=
    Finite.injective_iff_surjective.mpr hcomp_surj
  intro d₁ d₂ hd
  apply hcomp_inj
  change e.symm (g d₁) = e.symm (g d₂)
  congr 1
  exact Subtype.ext hd

/-- Uniqueness of ABR bit representation (Section 4 Conclusion): distinct $n$-bit vectors
represent distinct integers in ABR. -/
theorem abrValue_injective (n : ℕ) : Function.Injective (abrValue n) := by
  intro d₁ d₂ h
  simp only [abrValue_eq_bnsValue_abrToBns] at h
  exact (abrToBns n).injective (bnsValue_injective n h)

/-- Injectivity iff characterization for `abrValue n`. -/
@[simp]
theorem abrValue_inj_iff {n : ℕ} {d₁ d₂ : Fin n → Fin 2} :
    abrValue n d₁ = abrValue n d₂ ↔ d₁ = d₂ :=
  (abrValue_injective n).eq_iff

/-- Every integer in $\mathbb{B}_n$ admits a unique $n$-bit ABR representation. -/
theorem existsUnique_abr_of_mem_bnsSet {n : ℕ} {v : ℤ} (hv : v ∈ bnsSet n) :
    ∃! d : Fin n → Fin 2, abrValue n d = v := by
  rw [← abrSet_eq_bnsSet] at hv
  obtain ⟨d, rfl⟩ := mem_abrSet_iff.mp hv
  exact ⟨d, rfl, fun d' hd' ↦ abrValue_injective n hd'⟩

/-- Every integer $v$ with $0 \le v < 2^n$ admits a unique $n$-bit ABR representation. -/
theorem existsUnique_abr_of_bounds {n : ℕ} {v : ℤ} (hv0 : 0 ≤ v) (hvlt : v < (2 : ℤ) ^ n) :
    ∃! d : Fin n → Fin 2, abrValue n d = v := by
  apply existsUnique_abr_of_mem_bnsSet
  rw [bnsSet_eq_Ico]
  exact ⟨hv0, hvlt⟩

/-- The inverse ABR↔BNS bijection maps the all-ones BNS maximum `fun _ ↦ 1` directly to
`abrMaxCodeword n`. -/
theorem abrMaxCodeword_eq_symm_all_ones (n : ℕ) :
    abrMaxCodeword n = (abrToBns n).symm (fun _ ↦ 1) := by
  apply abrValue_injective n
  rw [abrValue_abrMaxCodeword, ← bnsValue_eq_abrValue_symm]
  induction n with
  | zero => simp [bnsValue_def]
  | succ k ih =>
    rw [bnsValue_succ, ← ih]
    simp [pow_succ]
    ring

/-- Canonical bijection `(Fin n → Fin 2) ≃ Fin (2 ^ n)` induced by the ABR value map. -/
def abrEquivFin (n : ℕ) : (Fin n → Fin 2) ≃ Fin (2 ^ n) :=
  (abrToBns n).trans (bnsEquivFin n)

@[simp]
theorem abrEquivFin_apply_val (n : ℕ) (d : Fin n → Fin 2) :
    ((abrEquivFin n d : Fin (2 ^ n)).val : ℤ) = abrValue n d := by
  rw [abrEquivFin, Equiv.trans_apply, bnsEquivFin_apply_val, ← abrValue_eq_bnsValue_abrToBns]

/-- Canonical bijection `(Fin n → Fin 2) ≃ BitVec n` induced by ABR encoding. -/
def abrEquivBitVec (n : ℕ) : (Fin n → Fin 2) ≃ BitVec n :=
  (abrToBns n).trans (bnsBitVecEquiv n).symm

/-- `abrValue n d` equals `(abrEquivBitVec n d).toNat` cast to `ℤ`. -/
theorem abrValue_eq_toNat_abrEquivBitVec (n : ℕ) (d : Fin n → Fin 2) :
    abrValue n d = ((abrEquivBitVec n d).toNat : ℤ) := by
  rw [abrValue_eq_bnsValue_abrToBns, abrEquivBitVec, Equiv.trans_apply,
    ← bnsValue_bnsBitVecEquiv n ((bnsBitVecEquiv n).symm (abrToBns n d)),
    Equiv.apply_symm_apply]

end Papers.arxiv_2510_15099
