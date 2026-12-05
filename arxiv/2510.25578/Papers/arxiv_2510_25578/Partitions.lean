module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kanti Bose, Abhay Kumar Singh,
   "Weight distributions of two classes of linear codes with few weights derived from Weil
   sums", arXiv:2510.25578 (v2), https://arxiv.org/abs/2510.25578. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25578.Defs

import Mathlib.GroupTheory.OrderOfElement

/-!
# Index Set Partitions and Primitive-Element Modular Logarithms

This module defines the index set $P = \{0, \dots, 2\ell^k - 1\}$, its partitions $P_1, P_2,
P_3, P_4$ and sub-partitions $P_1^{(j)}, P_3^{(j)}$ ($j = 1, 2, 3$), discrete logarithms
$\mathrm{Ind}_\alpha(b)$, and $i_b = -\mathrm{Ind}_\alpha(b) \pmod{2\ell^k}$,
establishing all subset characterizations, disjointness/cardinality formulas, and fiber counts.

## Main declarations

* `PSet`, `P1`, `P2`, `P3`, `P4`, `P1Part1`, `P1Part2`, `P1Part3`, `P3Part1`, `P3Part2`,
  `P3Part3`: index sets partitioning $P = \{0, \dots, 2\ell^k - 1\}$.
* `P1Part2_union_P3Part2_iff`, `P1Part3_union_P3Part3_iff`, `card_P1Part2`, `card_P1Part3`,
  `card_P3Part2`, `card_P3Part3`, `card_P1Part2_union_P3Part2`, `card_P1Part3_union_P3Part3`,
  `card_sdiff_P1234`, `card_sdiff_zero_lk_P1234`: partition characterizations and sizes.
* `ind`, `negIndMod`, `pow_ind_eq`, `ind_pow_eq`, `negIndMod_mem_PSet`,
  `xiElem_pow_two_mul_pow`, `inv_pow_expN_eq_xiElem_pow_negIndMod`,
  `card_filter_negIndMod_mem`: discrete logarithm properties and modular fiber cardinality.

## Source correspondence

* `main.tex`:
  * Section 2.1 (`ssec2.1`): $P$, $P_1$–$P_4$, $P_1^{(1)}$–$P_3^{(3)}$, Remark after `Le3`
    ($i_b = -\mathrm{Ind}_\alpha(b) \pmod{2\ell^k}$ and $b^{-N} = \xi^{i_b}$).
  * Sections 3–4 (`Th1` proof, `Th2` proof): fiber count
    $|\{\delta \in \mathbb{F}_q^* : i_\delta \in Q\}| = \frac{q-1}{2\ell^k}|Q|$
    (`card_filter_negIndMod_mem`).
-/

public section

namespace Papers.arxiv_2510_25578

open Finset

/-! ### 1. Index Sets $P$, $P_1$–$P_4$, and Sub-Partitions -/

/-- The index set $P = \{0, 1, \dots, 2\ell^k - 1\}$. -/
def PSet (ℓ k : ℕ) : Finset ℕ := Finset.range (2 * ℓ ^ k)

/-- Unfolding lemma for `PSet`. -/
theorem PSet_def (ℓ k : ℕ) : PSet ℓ k = Finset.range (2 * ℓ ^ k) := (rfl)

@[simp, grind =]
theorem mem_PSet_iff {ℓ k i : ℕ} : i ∈ PSet ℓ k ↔ i < 2 * ℓ ^ k := Finset.mem_range

/-- $P_1 = \{i \in P : 1 \le i \le (\ell-1)\ell^{k-1}\}$. -/
def P1 (ℓ k : ℕ) : Finset ℕ :=
  (PSet ℓ k).filter (fun i ↦ 1 ≤ i ∧ i ≤ (ℓ - 1) * ℓ ^ (k - 1))

/-- Unfolding lemma for `P1`. -/
theorem P1_def (ℓ k : ℕ) :
    P1 ℓ k = (PSet ℓ k).filter (fun i ↦ 1 ≤ i ∧ i ≤ (ℓ - 1) * ℓ ^ (k - 1)) := (rfl)

@[simp, grind =]
theorem mem_P1_iff {ℓ k i : ℕ} :
    i ∈ P1 ℓ k ↔ i < 2 * ℓ ^ k ∧ 1 ≤ i ∧ i ≤ (ℓ - 1) * ℓ ^ (k - 1) := by
  simp [P1_def]

/-- $P_2 = \{i \in P : (\ell-1)\ell^{k-1} < i \le \ell^k\}$. -/
def P2 (ℓ k : ℕ) : Finset ℕ :=
  (PSet ℓ k).filter (fun i ↦ (ℓ - 1) * ℓ ^ (k - 1) < i ∧ i ≤ ℓ ^ k)

/-- Unfolding lemma for `P2`. -/
theorem P2_def (ℓ k : ℕ) :
    P2 ℓ k = (PSet ℓ k).filter (fun i ↦ (ℓ - 1) * ℓ ^ (k - 1) < i ∧ i ≤ ℓ ^ k) := (rfl)

@[simp, grind =]
theorem mem_P2_iff {ℓ k i : ℕ} :
    i ∈ P2 ℓ k ↔ i < 2 * ℓ ^ k ∧ (ℓ - 1) * ℓ ^ (k - 1) < i ∧ i ≤ ℓ ^ k := by
  simp [P2_def]

/-- $P_3 = \{i \in P : \ell^k < i \le 2\ell^k - \ell^{k-1}\}$. -/
def P3 (ℓ k : ℕ) : Finset ℕ :=
  (PSet ℓ k).filter (fun i ↦ ℓ ^ k < i ∧ i ≤ 2 * ℓ ^ k - ℓ ^ (k - 1))

/-- Unfolding lemma for `P3`. -/
theorem P3_def (ℓ k : ℕ) :
    P3 ℓ k = (PSet ℓ k).filter (fun i ↦ ℓ ^ k < i ∧ i ≤ 2 * ℓ ^ k - ℓ ^ (k - 1)) := (rfl)

@[simp, grind =]
theorem mem_P3_iff {ℓ k i : ℕ} :
    i ∈ P3 ℓ k ↔ i < 2 * ℓ ^ k ∧ ℓ ^ k < i ∧ i ≤ 2 * ℓ ^ k - ℓ ^ (k - 1) := by
  simp [P3_def]

/-- $P_4 = \{i \in P : 2\ell^k - \ell^{k-1} < i \le 2\ell^k - 1\}$. -/
def P4 (ℓ k : ℕ) : Finset ℕ :=
  (PSet ℓ k).filter (fun i ↦ 2 * ℓ ^ k - ℓ ^ (k - 1) < i ∧ i ≤ 2 * ℓ ^ k - 1)

/-- Unfolding lemma for `P4`. -/
theorem P4_def (ℓ k : ℕ) :
    P4 ℓ k = (PSet ℓ k).filter (fun i ↦ 2 * ℓ ^ k - ℓ ^ (k - 1) < i ∧ i ≤ 2 * ℓ ^ k - 1) := (rfl)

@[simp, grind =]
theorem mem_P4_iff {ℓ k i : ℕ} :
    i ∈ P4 ℓ k ↔ i < 2 * ℓ ^ k ∧ 2 * ℓ ^ k - ℓ ^ (k - 1) < i ∧ i ≤ 2 * ℓ ^ k - 1 := by
  simp [P4_def]

/-- $P_1^{(1)} = \{i \in P_1 : \ell^{k-1} \nmid i\}$. -/
def P1Part1 (ℓ k : ℕ) : Finset ℕ := (P1 ℓ k).filter (fun i ↦ ¬ ℓ ^ (k - 1) ∣ i)

/-- Unfolding lemma for `P1Part1`. -/
theorem P1Part1_def (ℓ k : ℕ) :
    P1Part1 ℓ k = (P1 ℓ k).filter (fun i ↦ ¬ ℓ ^ (k - 1) ∣ i) := (rfl)

@[simp, grind =]
theorem mem_P1Part1_iff {ℓ k i : ℕ} :
    i ∈ P1Part1 ℓ k ↔ i ∈ P1 ℓ k ∧ ¬ ℓ ^ (k - 1) ∣ i := by
  simp [P1Part1_def]

/-- $P_1^{(2)} = \{i \in P_1 : \ell^{k-1} \mid i \wedge 2 \nmid i\}$. -/
def P1Part2 (ℓ k : ℕ) : Finset ℕ :=
  (P1 ℓ k).filter (fun i ↦ ℓ ^ (k - 1) ∣ i ∧ ¬ 2 ∣ i)

/-- Unfolding lemma for `P1Part2`. -/
theorem P1Part2_def (ℓ k : ℕ) :
    P1Part2 ℓ k = (P1 ℓ k).filter (fun i ↦ ℓ ^ (k - 1) ∣ i ∧ ¬ 2 ∣ i) := (rfl)

@[simp, grind =]
theorem mem_P1Part2_iff {ℓ k i : ℕ} :
    i ∈ P1Part2 ℓ k ↔ i ∈ P1 ℓ k ∧ ℓ ^ (k - 1) ∣ i ∧ ¬ 2 ∣ i := by
  simp [P1Part2_def]

/-- $P_1^{(3)} = \{i \in P_1 : 2\ell^{k-1} \mid i\}$. -/
def P1Part3 (ℓ k : ℕ) : Finset ℕ := (P1 ℓ k).filter (fun i ↦ 2 * ℓ ^ (k - 1) ∣ i)

/-- Unfolding lemma for `P1Part3`. -/
theorem P1Part3_def (ℓ k : ℕ) :
    P1Part3 ℓ k = (P1 ℓ k).filter (fun i ↦ 2 * ℓ ^ (k - 1) ∣ i) := (rfl)

@[simp, grind =]
theorem mem_P1Part3_iff {ℓ k i : ℕ} :
    i ∈ P1Part3 ℓ k ↔ i ∈ P1 ℓ k ∧ 2 * ℓ ^ (k - 1) ∣ i := by
  simp [P1Part3_def]

/-- $P_3^{(1)} = \{i \in P_3 : \ell^{k-1} \nmid i\}$. -/
def P3Part1 (ℓ k : ℕ) : Finset ℕ := (P3 ℓ k).filter (fun i ↦ ¬ ℓ ^ (k - 1) ∣ i)

/-- Unfolding lemma for `P3Part1`. -/
theorem P3Part1_def (ℓ k : ℕ) :
    P3Part1 ℓ k = (P3 ℓ k).filter (fun i ↦ ¬ ℓ ^ (k - 1) ∣ i) := (rfl)

@[simp, grind =]
theorem mem_P3Part1_iff {ℓ k i : ℕ} :
    i ∈ P3Part1 ℓ k ↔ i ∈ P3 ℓ k ∧ ¬ ℓ ^ (k - 1) ∣ i := by
  simp [P3Part1_def]

/-- $P_3^{(2)} = \{\ell^k + u \ell^{k-1} : 1 \le u \le \ell - 1,\ 2 \mid u\}$. -/
def P3Part2 (ℓ k : ℕ) : Finset ℕ :=
  ((Finset.Icc 1 (ℓ - 1)).filter (fun u ↦ 2 ∣ u)).image (fun u ↦ ℓ ^ k + u * ℓ ^ (k - 1))

/-- Unfolding lemma for `P3Part2`. -/
theorem P3Part2_def (ℓ k : ℕ) :
    P3Part2 ℓ k =
      ((Finset.Icc 1 (ℓ - 1)).filter (fun u ↦ 2 ∣ u)).image (fun u ↦ ℓ ^ k + u * ℓ ^ (k - 1)) :=
  (rfl)

/-- $P_3^{(3)} = \{\ell^k + u \ell^{k-1} : 1 \le u \le \ell - 1,\ 2 \nmid u\}$. -/
def P3Part3 (ℓ k : ℕ) : Finset ℕ :=
  ((Finset.Icc 1 (ℓ - 1)).filter (fun u ↦ ¬ 2 ∣ u)).image (fun u ↦ ℓ ^ k + u * ℓ ^ (k - 1))

/-- Unfolding lemma for `P3Part3`. -/
theorem P3Part3_def (ℓ k : ℕ) :
    P3Part3 ℓ k =
      ((Finset.Icc 1 (ℓ - 1)).filter (fun u ↦ ¬ 2 ∣ u)).image (fun u ↦ ℓ ^ k + u * ℓ ^ (k - 1)) :=
  (rfl)

section PartitionLemmas

private lemma pow_pred_eq {ℓ k : ℕ} (hk : 0 < k) : ℓ ^ k = ℓ * ℓ ^ (k - 1) := by
  rw [← pow_succ', Nat.sub_add_cancel hk]

private lemma sum_pred_eq {ℓ k : ℕ} (hℓ : ℓ.Prime) (hk : 0 < k) :
    ℓ ^ k + (ℓ - 1) * ℓ ^ (k - 1) = 2 * ℓ ^ k - ℓ ^ (k - 1) := by
  have hle : ℓ ^ (k - 1) ≤ ℓ ^ k := by
    rw [pow_pred_eq hk]; exact Nat.le_mul_of_pos_left _ hℓ.pos
  rw [Nat.sub_mul, one_mul, ← pow_pred_eq hk]
  omega

/-- Membership characterization of $P_3^{(2)}$ inside $P_3$. -/
theorem mem_P3Part2_iff {ℓ k i : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k) :
    i ∈ P3Part2 ℓ k ↔ i ∈ P3 ℓ k ∧ ℓ ^ (k - 1) ∣ i ∧ ¬ 2 ∣ i := by
  have hℓpow : 0 < ℓ ^ (k - 1) := Nat.pow_pos hℓ.pos
  have hℓ2pos : 0 < 2 * ℓ ^ k := Nat.mul_pos two_pos (Nat.pow_pos hℓ.pos)
  have hℓ_odd : ℓ ^ k % 2 = 1 := Nat.odd_iff.mp (Odd.pow (hℓ.odd_of_ne_two hℓ2))
  have hk_odd : ℓ ^ (k - 1) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (hℓ.odd_of_ne_two hℓ2))
  have h2k : ℓ ^ k + (ℓ - 1) * ℓ ^ (k - 1) = 2 * ℓ ^ k - ℓ ^ (k - 1) := sum_pred_eq hℓ hk
  rw [P3Part2_def, Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_Icc] at hu
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_P3_iff]
      have hbd1 : ℓ ^ k < ℓ ^ k + u * ℓ ^ (k - 1) :=
        Nat.lt_add_of_pos_right (Nat.mul_pos (by omega) hℓpow)
      have hbd2 : ℓ ^ k + u * ℓ ^ (k - 1) ≤ 2 * ℓ ^ k - ℓ ^ (k - 1) := by
        rw [← h2k]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hu.1.2) _
      have hbd3 : 2 * ℓ ^ k - ℓ ^ (k - 1) < 2 * ℓ ^ k := Nat.sub_lt hℓ2pos hℓpow
      exact ⟨hbd2.trans_lt hbd3, hbd1, hbd2⟩
    · rw [pow_pred_eq hk]
      exact ⟨ℓ + u, by ring⟩
    · rw [Nat.dvd_iff_mod_eq_zero]
      have hu2 : u % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hu.2
      rw [Nat.add_mod, Nat.mul_mod, hu2, zero_mul, Nat.zero_mod, add_zero, hℓ_odd]
      decide
  · rintro ⟨hi3, ⟨m, rfl⟩, hndvd2⟩
    rw [mem_P3_iff] at hi3
    have hm_gt : ℓ < m := by
      by_contra! hmle
      have h1 : ℓ ^ (k - 1) * m ≤ ℓ ^ (k - 1) * ℓ := Nat.mul_le_mul_left _ hmle
      rw [mul_comm (ℓ ^ (k - 1)) ℓ, ← pow_pred_eq hk] at h1
      omega
    have hpow_m : ℓ ^ (k - 1) * m = (m - ℓ) * ℓ ^ (k - 1) + ℓ ^ k := by
      rw [mul_comm, Nat.sub_mul, ← pow_pred_eq hk]
      have hle : ℓ ^ k ≤ m * ℓ ^ (k - 1) := by
        rw [pow_pred_eq hk]; exact Nat.mul_le_mul_right _ hm_gt.le
      omega
    have hm_le : m ≤ 2 * ℓ - 1 := by
      have h1 : ℓ ^ (k - 1) * m ≤ ℓ ^ k + (ℓ - 1) * ℓ ^ (k - 1) := h2k ▸ hi3.2.2
      rw [pow_pred_eq hk, ← add_mul, mul_comm (ℓ ^ (k - 1)) m] at h1
      have hm_le' : m ≤ ℓ + (ℓ - 1) := Nat.le_of_mul_le_mul_right h1 hℓpow
      have h1ℓ : 1 ≤ ℓ := hℓ.one_lt.le
      omega
    refine ⟨m - ℓ, ?_, by rw [hpow_m, add_comm]⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [Nat.dvd_iff_mod_eq_zero] at hndvd2 ⊢
    rw [Nat.mul_mod, hk_odd, one_mul, Nat.mod_mod_of_dvd _ (dvd_refl 2)] at hndvd2
    have hm_mod : m % 2 = 1 := by omega
    have hℓ_mod : ℓ % 2 = 1 := Nat.odd_iff.mp (hℓ.odd_of_ne_two hℓ2)
    omega

/-- Membership characterization of $P_3^{(3)}$ inside $P_3$. -/
theorem mem_P3Part3_iff {ℓ k i : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k) :
    i ∈ P3Part3 ℓ k ↔ i ∈ P3 ℓ k ∧ 2 * ℓ ^ (k - 1) ∣ i := by
  have hℓpow : 0 < ℓ ^ (k - 1) := Nat.pow_pos hℓ.pos
  have hℓ2pos : 0 < 2 * ℓ ^ k := Nat.mul_pos two_pos (Nat.pow_pos hℓ.pos)
  have h2k : ℓ ^ k + (ℓ - 1) * ℓ ^ (k - 1) = 2 * ℓ ^ k - ℓ ^ (k - 1) := sum_pred_eq hℓ hk
  rw [P3Part3_def, Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_Icc] at hu
    refine ⟨?_, ?_⟩
    · rw [mem_P3_iff]
      have hbd1 : ℓ ^ k < ℓ ^ k + u * ℓ ^ (k - 1) :=
        Nat.lt_add_of_pos_right (Nat.mul_pos (by omega) hℓpow)
      have hbd2 : ℓ ^ k + u * ℓ ^ (k - 1) ≤ 2 * ℓ ^ k - ℓ ^ (k - 1) := by
        rw [← h2k]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hu.1.2) _
      exact ⟨hbd2.trans_lt (Nat.sub_lt hℓ2pos hℓpow), hbd1, hbd2⟩
    · have hu_odd : u % 2 = 1 := by
        have := Nat.dvd_iff_mod_eq_zero.not.mp hu.2
        omega
      have h2 : 2 ∣ ℓ + u := by
        have hℓm : ℓ % 2 = 1 := Nat.odd_iff.mp (hℓ.odd_of_ne_two hℓ2)
        omega
      obtain ⟨q, hq⟩ := h2
      refine ⟨q, ?_⟩
      calc ℓ ^ k + u * ℓ ^ (k - 1) = (ℓ + u) * ℓ ^ (k - 1) := by rw [pow_pred_eq hk]; ring
        _ = 2 * ℓ ^ (k - 1) * q := by rw [hq]; ring
  · rintro ⟨hi3, ⟨q, hq⟩⟩
    rw [mem_P3_iff] at hi3
    have hm_gt : ℓ < 2 * q := by
      by_contra! hmle
      have h1 : 2 * q * ℓ ^ (k - 1) ≤ ℓ * ℓ ^ (k - 1) := Nat.mul_le_mul_right _ hmle
      rw [← pow_pred_eq hk, show 2 * q * ℓ ^ (k - 1) = 2 * ℓ ^ (k - 1) * q by ring, ← hq] at h1
      omega
    have hpow_m : ℓ ^ (k - 1) * (2 * q) = (2 * q - ℓ) * ℓ ^ (k - 1) + ℓ ^ k := by
      rw [mul_comm, Nat.sub_mul, ← pow_pred_eq hk]
      have hle : ℓ ^ k ≤ 2 * q * ℓ ^ (k - 1) := by
        rw [pow_pred_eq hk]; exact Nat.mul_le_mul_right _ hm_gt.le
      omega
    have hm_le : 2 * q ≤ 2 * ℓ - 1 := by
      have h1' : (2 * q) * ℓ ^ (k - 1) ≤ (ℓ + (ℓ - 1)) * ℓ ^ (k - 1) := by
        calc 2 * q * ℓ ^ (k - 1) = 2 * ℓ ^ (k - 1) * q := by ring
          _ ≤ ℓ ^ k + (ℓ - 1) * ℓ ^ (k - 1) := h2k ▸ (hq ▸ hi3.2.2)
          _ = (ℓ + (ℓ - 1)) * ℓ ^ (k - 1) := by rw [pow_pred_eq hk, add_mul]
      have hle' := Nat.le_of_mul_le_mul_right h1' hℓpow
      have h1ℓ : 1 ≤ ℓ := hℓ.one_lt.le
      omega
    refine ⟨2 * q - ℓ, ?_, by rw [hq, show 2 * ℓ ^ (k - 1) * q = ℓ ^ (k - 1) * (2 * q) by ring,
      hpow_m, add_comm]⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hℓ_mod : ℓ % 2 = 1 := Nat.odd_iff.mp (hℓ.odd_of_ne_two hℓ2)
    rw [Nat.dvd_iff_mod_eq_zero]
    omega

/-- Explicit element characterization of $P_1^{(2)} \cup P_3^{(2)}$. -/
theorem P1Part2_union_P3Part2_iff {ℓ k i : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k) :
    i ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k ↔
      i < 2 * ℓ ^ k ∧ i ≠ 0 ∧ i ≠ ℓ ^ k ∧ ℓ ^ (k - 1) ∣ i ∧ ¬ 2 ∣ i := by
  have hkpos : 0 < ℓ ^ (k - 1) := Nat.pow_pos hℓ.pos
  have hk_odd : ℓ ^ (k - 1) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (hℓ.odd_of_ne_two hℓ2))
  have h2k : ℓ ^ k + (ℓ - 1) * ℓ ^ (k - 1) = 2 * ℓ ^ k - ℓ ^ (k - 1) := sum_pred_eq hℓ hk
  rw [Finset.mem_union, mem_P1Part2_iff, mem_P3Part2_iff hℓ hℓ2 hk, mem_P1_iff, mem_P3_iff]
  constructor
  · rintro (⟨⟨hlt, h1, hle⟩, hdvd, hndvd⟩ | ⟨⟨hlt, hgt, hle⟩, hdvd, hndvd⟩)
    · have hpow_le : (ℓ - 1) * ℓ ^ (k - 1) < ℓ ^ k := by
        rw [pow_pred_eq hk]
        exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt hℓ.pos zero_lt_one) hkpos
      exact ⟨hlt, by omega, by omega, hdvd, hndvd⟩
    · exact ⟨hlt, by omega, by omega, hdvd, hndvd⟩
  · rintro ⟨hlt, hne0, hnek, ⟨m, hm⟩, hndvd⟩
    have hm_ne0 : m ≠ 0 := by intro h; subst h; simp only [mul_zero] at hm; exact hne0 hm
    have hm_neℓ : m ≠ ℓ := by
      intro h; subst h; rw [mul_comm, ← pow_pred_eq hk] at hm; exact hnek hm
    have hm_lt : m < 2 * ℓ := by
      by_contra! hge
      have h1 : 2 * ℓ * ℓ ^ (k - 1) ≤ m * ℓ ^ (k - 1) := Nat.mul_le_mul_right _ hge
      rw [mul_assoc, ← pow_pred_eq hk, mul_comm m, ← hm] at h1
      omega
    rcases lt_or_gt_of_ne hm_neℓ with hm_ltℓ | hm_gtℓ
    · left
      refine ⟨⟨hlt, ?_, ?_⟩, ⟨m, hm⟩, hndvd⟩
      · rw [hm]; exact Nat.mul_pos hkpos (Nat.pos_of_ne_zero hm_ne0)
      · rw [hm, mul_comm]
        exact Nat.mul_le_mul_right _ (by omega)
    · right
      refine ⟨⟨hlt, ?_, ?_⟩, ⟨m, hm⟩, hndvd⟩
      · rw [hm, mul_comm, pow_pred_eq hk]
        exact Nat.mul_lt_mul_of_pos_right hm_gtℓ hkpos
      · rw [hm, ← h2k, pow_pred_eq hk, ← add_mul, mul_comm (ℓ ^ (k - 1)) m]
        have h1ℓ : 1 ≤ ℓ := hℓ.one_lt.le
        exact Nat.mul_le_mul_right _ (by omega)

/-- Explicit element characterization of $P_1^{(3)} \cup P_3^{(3)}$. -/
theorem P1Part3_union_P3Part3_iff {ℓ k i : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k) :
    i ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k ↔
      i < 2 * ℓ ^ k ∧ i ≠ 0 ∧ i ≠ ℓ ^ k ∧ 2 * ℓ ^ (k - 1) ∣ i := by
  have hkpos : 0 < ℓ ^ (k - 1) := Nat.pow_pos hℓ.pos
  have h2k : ℓ ^ k + (ℓ - 1) * ℓ ^ (k - 1) = 2 * ℓ ^ k - ℓ ^ (k - 1) := sum_pred_eq hℓ hk
  rw [Finset.mem_union, mem_P1Part3_iff, mem_P3Part3_iff hℓ hℓ2 hk, mem_P1_iff, mem_P3_iff]
  constructor
  · rintro (⟨⟨hlt, h1, hle⟩, hdvd⟩ | ⟨⟨hlt, hgt, hle⟩, hdvd⟩)
    · have hpow_le : (ℓ - 1) * ℓ ^ (k - 1) < ℓ ^ k := by
        rw [pow_pred_eq hk]
        exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt hℓ.pos zero_lt_one) hkpos
      exact ⟨hlt, by omega, by omega, hdvd⟩
    · exact ⟨hlt, by omega, by omega, hdvd⟩
  · rintro ⟨hlt, hne0, hnek, ⟨q, hq⟩⟩
    have hq_pos : 0 < q := by
      by_contra! h0; have : q = 0 := by omega
      subst this; simp only [mul_zero] at hq; exact hne0 hq
    have hq_lt : q < ℓ := by
      by_contra! hge
      have h1 : 2 * ℓ * ℓ ^ (k - 1) ≤ (2 * q) * ℓ ^ (k - 1) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [mul_assoc, ← pow_pred_eq hk, show 2 * q * ℓ ^ (k - 1) = 2 * ℓ ^ (k - 1) * q by ring,
        ← hq] at h1
      omega
    rcases lt_or_gt_of_ne (show 2 * q ≠ ℓ by
      intro h; rw [hq, mul_assoc, mul_comm (ℓ ^ (k - 1)) q, ← mul_assoc, h,
        ← pow_pred_eq hk] at hnek; exact hnek rfl) with hltℓ | hgtℓ
    · left
      refine ⟨⟨hlt, ?_, ?_⟩, ⟨q, hq⟩⟩
      · rw [hq]; exact Nat.mul_pos (Nat.mul_pos two_pos hkpos) hq_pos
      · rw [hq, show 2 * ℓ ^ (k - 1) * q = (2 * q) * ℓ ^ (k - 1) by ring]
        exact Nat.mul_le_mul_right _ (by omega)
    · right
      refine ⟨⟨hlt, ?_, ?_⟩, ⟨q, hq⟩⟩
      · rw [hq, pow_pred_eq hk]
        calc ℓ * ℓ ^ (k - 1) < (2 * q) * ℓ ^ (k - 1) := Nat.mul_lt_mul_of_pos_right hgtℓ hkpos
          _ = 2 * ℓ ^ (k - 1) * q := by ring
      · rw [hq, ← h2k, pow_pred_eq hk, ← add_mul]
        have h1ℓ : 1 ≤ ℓ := hℓ.one_lt.le
        calc 2 * ℓ ^ (k - 1) * q = (2 * q) * ℓ ^ (k - 1) := by ring
          _ ≤ (ℓ + (ℓ - 1)) * ℓ ^ (k - 1) := Nat.mul_le_mul_right _ (by omega)

/-- Cardinality of $P$: $|P| = 2\ell^k$. -/
theorem card_PSet (ℓ k : ℕ) : (PSet ℓ k).card = 2 * ℓ ^ k := by
  rw [PSet_def, Finset.card_range]

/-- Cardinality of $P_1^{(2)}$: $|P_1^{(2)}| = (\ell - 1)/2$. -/
theorem card_P1Part2 {ℓ k : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k) :
    (P1Part2 ℓ k).card = (ℓ - 1) / 2 := by
  have hkpos : 0 < ℓ ^ (k - 1) := Nat.pow_pos hℓ.pos
  have hk_odd : ℓ ^ (k - 1) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (hℓ.odd_of_ne_two hℓ2))
  have hℓ_odd : ℓ % 2 = 1 := Nat.odd_iff.mp (hℓ.odd_of_ne_two hℓ2)
  have hmap : P1Part2 ℓ k =
      ((Finset.Icc 1 (ℓ - 1)).filter (fun u ↦ ¬ 2 ∣ u)).image (fun u ↦ u * ℓ ^ (k - 1)) := by
    ext i
    simp only [mem_P1Part2_iff, mem_P1_iff, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hlt, h1, hle⟩, ⟨u, rfl⟩, hndvd⟩
      refine ⟨u, ⟨⟨?_, ?_⟩, ?_⟩, mul_comm _ _⟩
      · by_contra! h0; have : u = 0 := by omega
        subst this; simp at h1
      · exact Nat.le_of_mul_le_mul_right (by rwa [mul_comm]) hkpos
      · rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, hk_odd, one_mul] at hndvd
        rw [Nat.dvd_iff_mod_eq_zero]; omega
    · rintro ⟨u, ⟨⟨hu1, hu2⟩, hndvd⟩, rfl⟩
      have hle : u * ℓ ^ (k - 1) ≤ (ℓ - 1) * ℓ ^ (k - 1) := Nat.mul_le_mul_right _ hu2
      have hlt : u * ℓ ^ (k - 1) < 2 * ℓ ^ k := by
        rw [pow_pred_eq hk, ← mul_assoc]
        exact Nat.mul_lt_mul_of_pos_right (by omega) hkpos
      refine ⟨⟨hlt, Nat.mul_pos hu1 hkpos, hle⟩, ⟨u, mul_comm _ _⟩, ?_⟩
      rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, hk_odd, mul_one]
      rw [Nat.dvd_iff_mod_eq_zero] at hndvd; omega
  rw [hmap, Finset.card_image_of_injective _ (fun a b h ↦ Nat.eq_of_mul_eq_mul_right hkpos h)]
  have hfilt : (Finset.Icc 1 (ℓ - 1)).filter (fun u ↦ ¬ 2 ∣ u) =
      (Finset.range ((ℓ - 1) / 2)).image (fun j ↦ 2 * j + 1) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hu1, hu2⟩, hndvd⟩
      rw [Nat.dvd_iff_mod_eq_zero] at hndvd
      exact ⟨u / 2, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨by omega, by omega⟩, by rw [Nat.dvd_iff_mod_eq_zero]; omega⟩
  rw [hfilt, Finset.card_image_of_injective _ (fun a b h ↦ by omega), Finset.card_range]

/-- Cardinality of $P_1^{(3)}$: $|P_1^{(3)}| = (\ell - 1)/2$. -/
theorem card_P1Part3 {ℓ k : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k) :
    (P1Part3 ℓ k).card = (ℓ - 1) / 2 := by
  have hkpos : 0 < ℓ ^ (k - 1) := Nat.pow_pos hℓ.pos
  have hℓ_odd : ℓ % 2 = 1 := Nat.odd_iff.mp (hℓ.odd_of_ne_two hℓ2)
  have hmap : P1Part3 ℓ k =
      ((Finset.range ((ℓ - 1) / 2))).image (fun j ↦ 2 * (j + 1) * ℓ ^ (k - 1)) := by
    ext i
    simp only [mem_P1Part3_iff, mem_P1_iff, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hlt, h1, hle⟩, ⟨q, rfl⟩⟩
      have hq1 : 0 < q := by
        by_contra! h0; have : q = 0 := by omega
        subst this; simp at h1
      have hq2 : 2 * q ≤ ℓ - 1 := by
        have h' : 2 * q * ℓ ^ (k - 1) ≤ (ℓ - 1) * ℓ ^ (k - 1) := by
          calc 2 * q * ℓ ^ (k - 1) = 2 * ℓ ^ (k - 1) * q := by ring
            _ ≤ (ℓ - 1) * ℓ ^ (k - 1) := hle
        exact Nat.le_of_mul_le_mul_right h' hkpos
      refine ⟨q - 1, by omega, ?_⟩
      rw [Nat.sub_add_cancel hq1]; ring
    · rintro ⟨j, hj, rfl⟩
      have hle : 2 * (j + 1) * ℓ ^ (k - 1) ≤ (ℓ - 1) * ℓ ^ (k - 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have hlt : 2 * (j + 1) * ℓ ^ (k - 1) < 2 * ℓ ^ k := by
        rw [pow_pred_eq hk, ← mul_assoc]
        exact Nat.mul_lt_mul_of_pos_right (by omega) hkpos
      refine ⟨⟨hlt, Nat.mul_pos (Nat.mul_pos two_pos (Nat.succ_pos j)) hkpos, hle⟩,
        ⟨j + 1, by ring⟩⟩
  rw [hmap, Finset.card_image_of_injective _ (fun a b h ↦ by
    have := Nat.eq_of_mul_eq_mul_right hkpos h; omega), Finset.card_range]

/-- Cardinality of $P_3^{(2)}$: $|P_3^{(2)}| = (\ell - 1)/2$. -/
theorem card_P3Part2 {ℓ k : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) :
    (P3Part2 ℓ k).card = (ℓ - 1) / 2 := by
  have hkpos : 0 < ℓ ^ (k - 1) := Nat.pow_pos hℓ.pos
  have hℓ_odd : ℓ % 2 = 1 := Nat.odd_iff.mp (hℓ.odd_of_ne_two hℓ2)
  rw [P3Part2_def, Finset.card_image_of_injective _ (fun a b h ↦
    Nat.eq_of_mul_eq_mul_right hkpos (Nat.add_left_cancel h))]
  have hfilt : (Finset.Icc 1 (ℓ - 1)).filter (fun u ↦ 2 ∣ u) =
      (Finset.range ((ℓ - 1) / 2)).image (fun j ↦ 2 * (j + 1)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hu1, hu2⟩, ⟨q, rfl⟩⟩
      exact ⟨q - 1, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨by omega, by omega⟩, ⟨j + 1, rfl⟩⟩
  rw [hfilt, Finset.card_image_of_injective _ (fun a b h ↦ by omega), Finset.card_range]

/-- Cardinality of $P_3^{(3)}$: $|P_3^{(3)}| = (\ell - 1)/2$. -/
theorem card_P3Part3 {ℓ k : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) :
    (P3Part3 ℓ k).card = (ℓ - 1) / 2 := by
  have hkpos : 0 < ℓ ^ (k - 1) := Nat.pow_pos hℓ.pos
  have hℓ_odd : ℓ % 2 = 1 := Nat.odd_iff.mp (hℓ.odd_of_ne_two hℓ2)
  rw [P3Part3_def, Finset.card_image_of_injective _ (fun a b h ↦
    Nat.eq_of_mul_eq_mul_right hkpos (Nat.add_left_cancel h))]
  have hfilt : (Finset.Icc 1 (ℓ - 1)).filter (fun u ↦ ¬ 2 ∣ u) =
      (Finset.range ((ℓ - 1) / 2)).image (fun j ↦ 2 * j + 1) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hu1, hu2⟩, hndvd⟩
      rw [Nat.dvd_iff_mod_eq_zero] at hndvd
      exact ⟨u / 2, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨by omega, by omega⟩, by rw [Nat.dvd_iff_mod_eq_zero]; omega⟩
  rw [hfilt, Finset.card_image_of_injective _ (fun a b h ↦ by omega), Finset.card_range]

/-- Disjointness of $P_1^{(2)}$ and $P_3^{(2)}$. -/
theorem disjoint_P1Part2_P3Part2 {ℓ k : ℕ} (hℓ : ℓ.Prime) (hk : 0 < k) :
    Disjoint (P1Part2 ℓ k) (P3Part2 ℓ k) := by
  rw [Finset.disjoint_left]
  intro i hi1 hi3
  rw [mem_P1Part2_iff, mem_P1_iff] at hi1
  rw [P3Part2_def, Finset.mem_image] at hi3
  obtain ⟨u, hu, rfl⟩ := hi3
  simp only [Finset.mem_filter, Finset.mem_Icc] at hu
  have h1 : (ℓ - 1) * ℓ ^ (k - 1) ≤ ℓ ^ k := by
    rw [pow_pred_eq hk]
    exact Nat.mul_le_mul_right _ (Nat.sub_le ℓ 1)
  have h2 : 0 < u * ℓ ^ (k - 1) := Nat.mul_pos (by omega) (Nat.pow_pos hℓ.pos)
  omega

/-- Disjointness of $P_1^{(3)}$ and $P_3^{(3)}$. -/
theorem disjoint_P1Part3_P3Part3 {ℓ k : ℕ} (hℓ : ℓ.Prime) (hk : 0 < k) :
    Disjoint (P1Part3 ℓ k) (P3Part3 ℓ k) := by
  rw [Finset.disjoint_left]
  intro i hi1 hi3
  rw [mem_P1Part3_iff, mem_P1_iff] at hi1
  rw [P3Part3_def, Finset.mem_image] at hi3
  obtain ⟨u, hu, rfl⟩ := hi3
  simp only [Finset.mem_filter, Finset.mem_Icc] at hu
  have h1 : (ℓ - 1) * ℓ ^ (k - 1) ≤ ℓ ^ k := by
    rw [pow_pred_eq hk]
    exact Nat.mul_le_mul_right _ (Nat.sub_le ℓ 1)
  have h2 : 0 < u * ℓ ^ (k - 1) := Nat.mul_pos (by omega) (Nat.pow_pos hℓ.pos)
  omega

/-- Disjointness of $P_1^{(2)} \cup P_3^{(2)}$ and $P_1^{(3)} \cup P_3^{(3)}$. -/
theorem disjoint_P23_P33 {ℓ k : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k) :
    Disjoint (P1Part2 ℓ k ∪ P3Part2 ℓ k) (P1Part3 ℓ k ∪ P3Part3 ℓ k) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  rw [P1Part2_union_P3Part2_iff hℓ hℓ2 hk] at h1
  rw [P1Part3_union_P3Part3_iff hℓ hℓ2 hk] at h2
  exact h1.2.2.2.2 (dvd_trans ⟨ℓ ^ (k - 1), rfl⟩ h2.2.2.2)

/-- Cardinality of $P_1^{(2)} \cup P_3^{(2)}$: $\ell - 1$. -/
theorem card_P1Part2_union_P3Part2 {ℓ k : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k) :
    (P1Part2 ℓ k ∪ P3Part2 ℓ k).card = ℓ - 1 := by
  rw [Finset.card_union_of_disjoint (disjoint_P1Part2_P3Part2 hℓ hk),
    card_P1Part2 hℓ hℓ2 hk, card_P3Part2 hℓ hℓ2]
  have hℓ_odd : ℓ % 2 = 1 := Nat.odd_iff.mp (hℓ.odd_of_ne_two hℓ2)
  omega

/-- Cardinality of $P_1^{(3)} \cup P_3^{(3)}$: $\ell - 1$. -/
theorem card_P1Part3_union_P3Part3 {ℓ k : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k) :
    (P1Part3 ℓ k ∪ P3Part3 ℓ k).card = ℓ - 1 := by
  rw [Finset.card_union_of_disjoint (disjoint_P1Part3_P3Part3 hℓ hk),
    card_P1Part3 hℓ hℓ2 hk, card_P3Part3 hℓ hℓ2]
  have hℓ_odd : ℓ % 2 = 1 := Nat.odd_iff.mp (hℓ.odd_of_ne_two hℓ2)
  omega

/-- Cardinality of $P_1^{(2)} \cup P_1^{(3)} \cup P_3^{(2)} \cup P_3^{(3)}$: $2(\ell - 1)$. -/
theorem card_P1234 {ℓ k : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k) :
    ((P1Part2 ℓ k ∪ P3Part2 ℓ k) ∪ (P1Part3 ℓ k ∪ P3Part3 ℓ k)).card = 2 * (ℓ - 1) := by
  rw [Finset.card_union_of_disjoint (disjoint_P23_P33 hℓ hℓ2 hk),
    card_P1Part2_union_P3Part2 hℓ hℓ2 hk, card_P1Part3_union_P3Part3 hℓ hℓ2 hk, two_mul]

/-- Subset inclusion of $P_1^{(2)} \cup P_3^{(2)}$ in $P$. -/
theorem P1Part2_union_P3Part2_subset {ℓ k : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k) :
    P1Part2 ℓ k ∪ P3Part2 ℓ k ⊆ PSet ℓ k := by
  intro i hi
  rw [P1Part2_union_P3Part2_iff hℓ hℓ2 hk] at hi
  exact mem_PSet_iff.mpr hi.1

/-- Subset inclusion of $P_1^{(3)} \cup P_3^{(3)}$ in $P$. -/
theorem P1Part3_union_P3Part3_subset {ℓ k : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k) :
    P1Part3 ℓ k ∪ P3Part3 ℓ k ⊆ PSet ℓ k := by
  intro i hi
  rw [P1Part3_union_P3Part3_iff hℓ hℓ2 hk] at hi
  exact mem_PSet_iff.mpr hi.1

/-- Explicit cardinality of $P \setminus (P_1^{(2)} \cup P_3^{(2)} \cup P_1^{(3)} \cup
P_3^{(3)})$: $2(\ell^k - \ell + 1)$. -/
theorem card_sdiff_P1234 {ℓ k : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k) :
    (PSet ℓ k \ ((P1Part2 ℓ k ∪ P3Part2 ℓ k) ∪ (P1Part3 ℓ k ∪ P3Part3 ℓ k))).card =
      2 * (ℓ ^ k - ℓ + 1) := by
  have hsub : (P1Part2 ℓ k ∪ P3Part2 ℓ k) ∪ (P1Part3 ℓ k ∪ P3Part3 ℓ k) ⊆ PSet ℓ k :=
    Finset.union_subset (P1Part2_union_P3Part2_subset hℓ hℓ2 hk)
      (P1Part3_union_P3Part3_subset hℓ hℓ2 hk)
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, card_PSet, card_P1234 hℓ hℓ2 hk]
  have hle : ℓ ≤ ℓ ^ k := by
    calc ℓ = ℓ ^ 1 := (pow_one ℓ).symm
      _ ≤ ℓ ^ k := Nat.pow_le_pow_right hℓ.pos hk
  have h1ℓ : 1 ≤ ℓ := hℓ.one_lt.le
  omega

/-- Explicit cardinality of $P \setminus (\{0, \ell^k\} \cup P_1^{(2)} \cup P_3^{(2)} \cup
P_1^{(3)} \cup P_3^{(3)})$: $2\ell^k - 2\ell$. -/
theorem card_sdiff_zero_lk_P1234 {ℓ k : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k) :
    (PSet ℓ k \ ({0, ℓ ^ k} ∪
      ((P1Part2 ℓ k ∪ P3Part2 ℓ k) ∪ (P1Part3 ℓ k ∪ P3Part3 ℓ k)))).card =
      2 * ℓ ^ k - 2 * ℓ := by
  have hdisj : Disjoint ({0, ℓ ^ k} : Finset ℕ)
      ((P1Part2 ℓ k ∪ P3Part2 ℓ k) ∪ (P1Part3 ℓ k ∪ P3Part3 ℓ k)) := by
    rw [Finset.disjoint_left]
    intro i hi hU
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_union, P1Part2_union_P3Part2_iff hℓ hℓ2 hk,
      P1Part3_union_P3Part3_iff hℓ hℓ2 hk] at hU
    rcases hi with rfl | rfl <;> rcases hU with h | h <;> exact absurd rfl (by tauto)
  have h0_lt : 0 < 2 * ℓ ^ k := Nat.mul_pos two_pos (Nat.pow_pos hℓ.pos)
  have hlk_lt : ℓ ^ k < 2 * ℓ ^ k := by omega
  have hsub0 : ({0, ℓ ^ k} : Finset ℕ) ⊆ PSet ℓ k := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [mem_PSet_iff]
    rcases hi with rfl | rfl <;> assumption
  have hsub : {0, ℓ ^ k} ∪ ((P1Part2 ℓ k ∪ P3Part2 ℓ k) ∪ (P1Part3 ℓ k ∪ P3Part3 ℓ k)) ⊆
      PSet ℓ k :=
    Finset.union_subset hsub0 (Finset.union_subset (P1Part2_union_P3Part2_subset hℓ hℓ2 hk)
      (P1Part3_union_P3Part3_subset hℓ hℓ2 hk))
  have hcard0 : ({0, ℓ ^ k} : Finset ℕ).card = 2 :=
    Finset.card_pair (Nat.pow_pos (n := k) hℓ.pos).ne'.symm
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_union_of_disjoint hdisj,
    hcard0, card_P1234 hℓ hℓ2 hk, card_PSet]
  have h1ℓ : 1 ≤ ℓ := hℓ.one_lt.le
  omega

end PartitionLemmas

/-! ### 2. Discrete Logarithms and Modular Index Fibers -/

/-- Discrete logarithm $\mathrm{Ind}_\alpha(b)$ with respect to base $\alpha$. -/
noncomputable def ind {Fq : Type*} [Field Fq] (α : Fqˣ) (b : Fq) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, (α : Fq) ^ n = b then Nat.find h else 0

/-- $i_b = -\mathrm{Ind}_\alpha(b) \pmod{2\ell^k}$ in $P = \{0, \dots, 2\ell^k - 1\}$. -/
noncomputable def negIndMod (ℓ k : ℕ) {Fq : Type*} [Field Fq] (α : Fqˣ) (b : Fq) : ℕ :=
  (-(ind α b : ZMod (2 * ℓ ^ k))).val

/-- Unfolding lemma for `negIndMod`. -/
theorem negIndMod_def (ℓ k : ℕ) {Fq : Type*} [Field Fq] (α : Fqˣ) (b : Fq) :
    negIndMod ℓ k α b = (-(ind α b : ZMod (2 * ℓ ^ k))).val := (rfl)

section IndexLemmas

/-- Every nonzero element $b \in \mathbb{F}_q^*$ satisfies $\alpha^{\mathrm{Ind}_\alpha(b)}
= b$ when $\alpha$ is primitive. -/
theorem pow_ind_eq {Fq : Type*} [Field Fq] [Finite Fq] {α : Fqˣ}
    (hα : Subgroup.zpowers α = ⊤) {b : Fq} (hb : b ≠ 0) :
    (α : Fq) ^ ind α b = b := by
  classical
  have hb_mem : Units.mk0 b hb ∈ Subgroup.zpowers α := by rw [hα]; trivial
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hb_mem
  have hfin : IsOfFinOrder α := isOfFinOrder_of_finite α
  have hord_pos : 0 < orderOf α := hfin.orderOf_pos
  let r : ℕ := (m % (orderOf α : ℤ)).toNat
  have hr_coe : (r : ℤ) = m % (orderOf α : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg m (Int.natCast_ne_zero.mpr hord_pos.ne'))
  have hm_eq : m = (orderOf α : ℤ) * (m / (orderOf α : ℤ)) + (r : ℤ) := by
    rw [hr_coe]; exact (Int.mul_ediv_add_emod m (orderOf α : ℤ)).symm
  have hr_pow : α ^ r = Units.mk0 b hb := by
    rw [← hm, hm_eq, zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul,
      zpow_natCast]
  have hex : ∃ n : ℕ, (α : Fq) ^ n = b := by
    refine ⟨r, ?_⟩
    rw [← Units.val_pow_eq_pow_val, hr_pow]
    rfl
  have hif : (if h : ∃ n : ℕ, (α : Fq) ^ n = b then Nat.find h else 0) = Nat.find hex := by
    split_ifs; rfl
  rw [ind, hif]
  exact Nat.find_spec hex

/-- Strict bound $\mathrm{Ind}_\alpha(b) < q - 1$ for $b \neq 0$ and primitive $\alpha$. -/
theorem ind_lt_orderOf {Fq : Type*} [Field Fq] [Finite Fq] {α : Fqˣ}
    (hα : Subgroup.zpowers α = ⊤) {b : Fq} (hb : b ≠ 0) :
    ind α b < orderOf α := by
  classical
  have hb_mem : Units.mk0 b hb ∈ Subgroup.zpowers α := by rw [hα]; trivial
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hb_mem
  have hfin : IsOfFinOrder α := isOfFinOrder_of_finite α
  have hord_pos : 0 < orderOf α := hfin.orderOf_pos
  let r : ℕ := (m % (orderOf α : ℤ)).toNat
  have hr_nn : 0 ≤ m % (orderOf α : ℤ) :=
    Int.emod_nonneg m (Int.natCast_ne_zero.mpr hord_pos.ne')
  have hr_lt : r < orderOf α := by
    have := Int.emod_lt_of_pos m (Int.natCast_pos.mpr hord_pos)
    omega
  have hr_coe : (r : ℤ) = m % (orderOf α : ℤ) := Int.toNat_of_nonneg hr_nn
  have hm_eq : m = (orderOf α : ℤ) * (m / (orderOf α : ℤ)) + (r : ℤ) := by
    rw [hr_coe]; exact (Int.mul_ediv_add_emod m (orderOf α : ℤ)).symm
  have hr_pow : α ^ r = Units.mk0 b hb := by
    rw [← hm, hm_eq, zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul,
      zpow_natCast]
  have hex : ∃ n : ℕ, (α : Fq) ^ n = b := by
    refine ⟨r, ?_⟩
    rw [← Units.val_pow_eq_pow_val, hr_pow]
    rfl
  have hif : (if h : ∃ n : ℕ, (α : Fq) ^ n = b then Nat.find h else 0) = Nat.find hex := by
    split_ifs; rfl
  have hle : ind α b ≤ r := by
    rw [ind, hif]
    exact Nat.find_min' hex (by rw [← Units.val_pow_eq_pow_val, hr_pow]; rfl)
  omega

/-- Round-trip identity $\mathrm{Ind}_\alpha(\alpha^n) = n$ for
$n < \mathrm{ord}(\alpha)$. -/
theorem ind_pow_eq {Fq : Type*} [Field Fq] (α : Fqˣ) {n : ℕ}
    (hn : n < orderOf α) :
    ind α ((α : Fq) ^ n) = n := by
  classical
  have hex : ∃ m : ℕ, (α : Fq) ^ m = (α : Fq) ^ n := ⟨n, rfl⟩
  have hif : (if h : ∃ m : ℕ, (α : Fq) ^ m = (α : Fq) ^ n then Nat.find h else 0) =
      Nat.find hex := by
    split_ifs; rfl
  rw [ind, hif]
  refine le_antisymm (Nat.find_min' hex rfl) ?_
  by_contra! hlt
  set m := Nat.find hex
  have hspec : (α : Fq) ^ m = (α : Fq) ^ n := Nat.find_spec hex
  have hmle : m ≤ n := hlt.le
  have hpow_u : α ^ m = α ^ n := Units.ext (by simpa [Units.val_pow_eq_pow_val] using hspec)
  have hsub1 : α ^ (n - m) = 1 := by
    have hm_eq : α ^ m * α ^ (n - m) = α ^ m * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' hmle, hpow_u, mul_one]
    exact mul_left_cancel hm_eq
  have hdvd : orderOf α ∣ n - m := orderOf_dvd_of_pow_eq_one hsub1
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd
  omega

/-- Inclusion $i_b \in P = \{0, \dots, 2\ell^k - 1\}$. -/
theorem negIndMod_mem_PSet {ℓ k : ℕ} (hℓ : ℓ.Prime) {Fq : Type*} [Field Fq] (α : Fqˣ) (b : Fq) :
    negIndMod ℓ k α b ∈ PSet ℓ k := by
  have : NeZero (2 * ℓ ^ k) := ⟨(Nat.mul_pos two_pos (Nat.pow_pos hℓ.pos)).ne'⟩
  rw [negIndMod_def, mem_PSet_iff]
  exact ZMod.val_lt _

/-- Order relation $\xi^{2\ell^k} = 1$ in $\mathbb{F}_q^*$. -/
theorem xiElem_pow_two_mul_pow {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k)
    {Fq : Type*} [Field Fq] [Fintype Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) (α : Fqˣ) :
    xiElem p ℓ k α ^ (2 * ℓ ^ k) = 1 := by
  classical
  rw [xiElem_def, ← pow_mul, mul_comm, two_mul_pow_mul_expN hp hp2 hℓ hℓ2 hpℓ hk hord, ← hcard,
    ← Fintype.card_units, pow_card_eq_one]

/-- Identity $b^{-N} = \xi^{i_b}$ for $b \in \mathbb{F}_q^*$ (Remark following `Le3`). -/
theorem inv_pow_expN_eq_xiElem_pow_negIndMod {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k)
    {Fq : Type*} [Field Fq] [Fintype Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤) {b : Fq} (hb : b ≠ 0) :
    b⁻¹ ^ expN p ℓ k = (xiElem p ℓ k α : Fq) ^ negIndMod ℓ k α b := by
  have : NeZero (2 * ℓ ^ k) := ⟨(Nat.mul_pos two_pos (Nat.pow_pos hℓ.pos)).ne'⟩
  have hpow_b : (α : Fq) ^ ind α b = b := pow_ind_eq hα hb
  have hxi_ord : (xiElem p ℓ k α : Fq) ^ (2 * ℓ ^ k) = 1 := by
    rw [← Units.val_pow_eq_pow_val,
      xiElem_pow_two_mul_pow hp hp2 hℓ hℓ2 hpℓ hk hord hcard α, Units.val_one]
  have hz : ((ind α b + negIndMod ℓ k α b : ℕ) : ZMod (2 * ℓ ^ k)) = 0 := by
    push_cast
    rw [negIndMod_def, ZMod.natCast_zmod_val, add_neg_cancel]
  rw [ZMod.natCast_eq_zero_iff] at hz
  obtain ⟨m, hm⟩ := hz
  have hmul : (xiElem p ℓ k α : Fq) ^ ind α b * (xiElem p ℓ k α : Fq) ^ negIndMod ℓ k α b = 1 := by
    rw [← pow_add, hm, pow_mul, hxi_ord, one_pow]
  have hinv_eq : (b : Fq)⁻¹ ^ expN p ℓ k * (xiElem p ℓ k α : Fq) ^ ind α b = 1 := by
    rw [xiElem_def, Units.val_pow_eq_pow_val, ← pow_mul, mul_comm (expN p ℓ k), pow_mul,
      ← mul_pow, hpow_b, inv_mul_cancel₀ hb, one_pow]
  calc b⁻¹ ^ expN p ℓ k = b⁻¹ ^ expN p ℓ k * 1 := (mul_one _).symm
    _ = b⁻¹ ^ expN p ℓ k *
          ((xiElem p ℓ k α : Fq) ^ ind α b * (xiElem p ℓ k α : Fq) ^ negIndMod ℓ k α b) := by
          rw [hmul]
    _ = (b⁻¹ ^ expN p ℓ k * (xiElem p ℓ k α : Fq) ^ ind α b) *
          (xiElem p ℓ k α : Fq) ^ negIndMod ℓ k α b := by ring
    _ = (xiElem p ℓ k α : Fq) ^ negIndMod ℓ k α b := by rw [hinv_eq, one_mul]

/-- Fiber count $|\{b \in \mathbb{F}_q^* : i_b \in Q\}| = \frac{q-1}{2\ell^k} |Q|$ for
$Q \subseteq P$. -/
theorem card_filter_negIndMod_mem {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k)
    {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤)
    {Q : Finset ℕ} (hQ : Q ⊆ PSet ℓ k) :
    #{b : Fq | b ≠ 0 ∧ negIndMod ℓ k α b ∈ Q} = Q.card * expN p ℓ k := by
  have : NeZero (2 * ℓ ^ k) := ⟨(Nat.mul_pos two_pos (Nat.pow_pos hℓ.pos)).ne'⟩
  have hcard_units : Fintype.card Fqˣ = 2 * ℓ ^ k * expN p ℓ k := by
    rw [Fintype.card_units, hcard, two_mul_pow_mul_expN hp hp2 hℓ hℓ2 hpℓ hk hord]
  have hord_α : orderOf α = 2 * ℓ ^ k * expN p ℓ k := by
    have h1 : Nat.card (Subgroup.zpowers α) = orderOf α := Nat.card_zpowers α
    have h2 : Nat.card (Subgroup.zpowers α) = Nat.card Fqˣ := by
      rw [hα]; exact Nat.card_congr (Equiv.Set.univ _)
    rw [← h1, h2, Nat.card_eq_fintype_card, hcard_units]
  have heq : #{b : Fq | b ≠ 0 ∧ negIndMod ℓ k α b ∈ Q} =
      #{n ∈ Finset.range (2 * ℓ ^ k * expN p ℓ k) |
        (-((n : ℕ) : ZMod (2 * ℓ ^ k))).val ∈ Q} := by
    refine Finset.card_bij (fun b _ ↦ ind α b) (fun b hb ↦ ?_) (fun b₁ hb₁ b₂ hb₂ h ↦ ?_)
      (fun n hn ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hb.2⟩
      rw [← hord_α]
      exact ind_lt_orderOf hα hb.1
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
      nth_rw 1 [← pow_ind_eq hα hb₁.1, ← pow_ind_eq hα hb₂.1]
      rw [h]
    · simp only [Finset.mem_filter, Finset.mem_range] at hn
      have hlt_ord : n < orderOf α := hord_α ▸ hn.1
      refine ⟨(α : Fq) ^ n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, pow_ne_zero n α.ne_zero, ?_⟩,
        ind_pow_eq α hlt_ord⟩
      rw [negIndMod_def, ind_pow_eq α hlt_ord]
      exact hn.2
  rw [heq]
  set M := 2 * ℓ ^ k
  have hMpos : 0 < M := Nat.mul_pos two_pos (Nat.pow_pos hℓ.pos)
  have hprod : #{n ∈ Finset.range (M * expN p ℓ k) | (-((n : ℕ) : ZMod M)).val ∈ Q} =
      (Finset.range (expN p ℓ k) ×ˢ Q).card := by
    refine Finset.card_bij (fun (n : ℕ) _ ↦ (n / M, (-((n : ℕ) : ZMod M)).val))
      (fun n hn ↦ ?_) (fun n₁ hn₁ n₂ hn₂ h ↦ ?_) (fun qr hqr ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_range] at hn
      rw [Finset.mem_product, Finset.mem_range]
      exact ⟨Nat.div_lt_of_lt_mul (mul_comm M (expN p ℓ k) ▸ hn.1), hn.2⟩
    · simp only [Finset.mem_filter, Finset.mem_range] at hn₁ hn₂
      have hdiv : n₁ / M = n₂ / M := congrArg Prod.fst h
      have hval : (-((n₁ : ℕ) : ZMod M)).val = (-((n₂ : ℕ) : ZMod M)).val := congrArg Prod.snd h
      have hz : -((n₁ : ℕ) : ZMod M) = -((n₂ : ℕ) : ZMod M) := ZMod.val_injective M hval
      have hz' : ((n₁ : ℕ) : ZMod M) = ((n₂ : ℕ) : ZMod M) := neg_inj.mp hz
      rw [ZMod.natCast_eq_natCast_iff] at hz'
      have hmod : n₁ % M = n₂ % M := hz'
      rw [← Nat.div_add_mod n₁ M, ← Nat.div_add_mod n₂ M, hdiv, hmod]
    · rw [Finset.mem_product, Finset.mem_range] at hqr
      rcases hqr with ⟨hq, hr⟩
      have hrlt : qr.2 < M := mem_PSet_iff.mp (hQ hr)
      let rem : ℕ := if qr.2 = 0 then 0 else M - qr.2
      have hrem_lt : rem < M := by dsimp [rem]; split_ifs <;> omega
      have hmod_eq : (-((qr.1 * M + rem : ℕ) : ZMod M)).val = qr.2 := by
        have hz0 : ((qr.1 * M + rem : ℕ) : ZMod M) = (rem : ZMod M) := by
          push_cast
          simp
        rw [hz0]
        dsimp [rem]
        split_ifs with hr0
        · rw [hr0]; simp
        · have hcast : ((M - qr.2 : ℕ) : ZMod M) = -(qr.2 : ZMod M) := by
            rw [Nat.cast_sub hrlt.le, ZMod.natCast_self, zero_sub]
          rw [hcast, neg_neg, ZMod.val_natCast_of_lt hrlt]
      refine ⟨qr.1 * M + rem, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, ?_⟩
      · calc qr.1 * M + rem < qr.1 * M + M := Nat.add_lt_add_left hrem_lt _
          _ = (qr.1 + 1) * M := by ring
          _ ≤ expN p ℓ k * M := Nat.mul_le_mul_right M hq
          _ = M * expN p ℓ k := mul_comm _ _
      · rwa [hmod_eq]
      · ext
        · dsimp
          rw [mul_comm qr.1 M, Nat.mul_add_div hMpos, Nat.div_eq_of_lt hrem_lt, add_zero]
        · exact hmod_eq
  rw [hprod, Finset.card_product, Finset.card_range, mul_comm]

end IndexLemmas

end Papers.arxiv_2510_25578
