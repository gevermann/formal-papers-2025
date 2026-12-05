/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wonjun Chae, Yun-seong Ji, Kisuk Kim,
   Kyoungmin Kim, Byeong-Kweon Oh, Jongheun Yoon, "Sums of squares of integers except for a
   fixed one", arXiv:2504.03467 (v1), https://arxiv.org/abs/2504.03467. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03467.PowerOfTwo
public import Papers.arxiv_2504_03467.PrimeAndThreePowTwo

/-!
# Main Results for `arXiv:2504.03467v1`

This module assembles the main theorems announced in Section 1 of
*Sums of squares of integers except for a fixed one* (`arXiv:2504.03467v1`):

1. Complete determination of $M(\rho)$ for every positive integer $\rho$:
   $$M(\rho) = \begin{cases}
     8 & \text{if } \rho = 2, \\
     6 & \text{if } \rho \in \{1, 3\}, \\
     5 & \text{if } \rho = 5,\; 2^{m+1},\; \text{or } 3 \cdot 2^m \text{ for some } m \ge 1, \\
     4 & \text{otherwise.}
   \end{cases}$$
2. Complete classification of all pairs $(\rho, n)$ of positive integers with $k_\rho(n) \ge 5$,
   together with the exact value of $k_\rho(n)$ at every level ($\infty, 8, 7, 6, 5$).
-/

public section

namespace Papers.arxiv_2504_03467

/-! ### Arithmetic Trichotomy for Positive Integers `ρ ≥ 6` -/

/-- Every positive integer `ρ` with no prime divisor `> 3` has the form `2^s * 3^t`. -/
private theorem exists_two_pow_mul_three_pow_of_no_prime_gt_three {ρ : ℕ} (hρ : 0 < ρ)
    (hno : ∀ p : ℕ, p.Prime → 3 < p → ¬ p ∣ ρ) :
    ∃ s t : ℕ, ρ = 2 ^ s * 3 ^ t := by
  induction ρ using Nat.strong_induction_on with
  | ind ρ ih =>
    by_cases h1 : ρ = 1
    · exact ⟨0, 0, by simp [h1]⟩
    · have hp : ρ.minFac.Prime := Nat.minFac_prime h1
      have hdvd : ρ.minFac ∣ ρ := Nat.minFac_dvd ρ
      have hle3 : ρ.minFac ≤ 3 := by
        by_contra hgt
        exact hno ρ.minFac hp (by omega) hdvd
      have hge2 : 2 ≤ ρ.minFac := hp.two_le
      have h23 : ρ.minFac = 2 ∨ ρ.minFac = 3 := by omega
      rcases h23 with h2 | h3
      · rw [h2] at hdvd
        obtain ⟨m, rfl⟩ := hdvd
        obtain ⟨s, t, rfl⟩ := ih m (by omega) (by omega)
          (fun p hp' h3' hpm ↦ hno p hp' h3' (dvd_mul_of_dvd_right hpm 2))
        exact ⟨s + 1, t, by ring⟩
      · rw [h3] at hdvd
        obtain ⟨m, rfl⟩ := hdvd
        obtain ⟨s, t, rfl⟩ := ih m (by omega) (by omega)
          (fun p hp' h3' hpm ↦ hno p hp' h3' (dvd_mul_of_dvd_right hpm 3))
        exact ⟨s, t + 1, by ring⟩

/-- Exhaustive structural classification of any integer `ρ ≥ 6`. -/
theorem six_le_classification {ρ : ℕ} (hρ : 6 ≤ ρ) :
    (∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ ρ) ∨
    9 ∣ ρ ∨
    (∃ a : ℕ, 2 ≤ a ∧ ρ = 2 ^ (a + 1)) ∨
    (∃ a : ℕ, ρ = 3 * 2 ^ (a + 1)) := by
  by_cases hp : ∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ ρ
  · exact Or.inl hp
  · push Not at hp
    obtain ⟨s, t, rfl⟩ := exists_two_pow_mul_three_pow_of_no_prime_gt_three (by omega) hp
    by_cases ht2 : 2 ≤ t
    · right; left
      obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le ht2
      exact ⟨2 ^ s * 3 ^ t', by ring⟩
    · have ht01 : t = 0 ∨ t = 1 := by omega
      rcases ht01 with rfl | rfl
      · right; right; left
        simp only [pow_zero, mul_one] at hρ ⊢
        have hs3 : 3 ≤ s := by
          by_contra hlt
          have hs_le : s ≤ 2 := by omega
          have : 2 ^ s ≤ 4 := by
            calc 2 ^ s ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) hs_le
              _ = 4 := by decide
          omega
        exact ⟨s - 1, by omega, by congr 1; omega⟩
      · right; right; right
        simp only [pow_one] at hρ ⊢
        have hs1 : 1 ≤ s := by
          by_contra hlt
          have hs0 : s = 0 := by omega
          subst hs0; simp at hρ
        exact ⟨s - 1, by rw [mul_comm, Nat.sub_add_cancel hs1]⟩

/-- Helper showing that `2 ^ (m + 1)` (with `m ≥ 1`) is neither `1, 2, 3, 5`, nor divisible by
`9`, nor divisible by any prime `p > 3`. -/
private theorem two_pow_disjoint {m : ℕ} (hm : 0 < m) :
    2 ^ (m + 1) ≠ 1 ∧ 2 ^ (m + 1) ≠ 2 ∧ 2 ^ (m + 1) ≠ 3 ∧ 2 ^ (m + 1) ≠ 5 ∧
    ¬ 9 ∣ 2 ^ (m + 1) ∧ ∀ p : ℕ, p.Prime → 3 < p → ¬ p ∣ 2 ^ (m + 1) := by
  have hge4 : 4 ≤ 2 ^ (m + 1) := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have heven : 2 ∣ 2 ^ (m + 1) := dvd_pow_self 2 (by omega)
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
  · intro h9
    have h3 : 3 ∣ 2 ^ (m + 1) := dvd_trans (by decide : 3 ∣ 9) h9
    have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by decide) h3
    omega
  · intro p hp h3 hdvd
    have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow hdvd
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hp2
    omega

/-- Helper showing that `3 * 2 ^ m` (with `m ≥ 1`) is neither `1, 2, 3, 5`, nor divisible by
`9`, nor divisible by any prime `p > 3`. -/
private theorem three_mul_two_pow_disjoint {m : ℕ} (hm : 0 < m) :
    3 * 2 ^ m ≠ 1 ∧ 3 * 2 ^ m ≠ 2 ∧ 3 * 2 ^ m ≠ 3 ∧ 3 * 2 ^ m ≠ 5 ∧
    ¬ 9 ∣ 3 * 2 ^ m ∧ ∀ p : ℕ, p.Prime → 3 < p → ¬ p ∣ 3 * 2 ^ m := by
  have hge6 : 6 ≤ 3 * 2 ^ m := by
    have : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    omega
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
  · intro h9
    have h3 : 3 ∣ 2 ^ m := by
      rcases h9 with ⟨q, hq⟩
      exact ⟨q, by omega⟩
    have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by decide) h3
    omega
  · intro p hp h3 hdvd
    rcases hp.dvd_mul.mp hdvd with hp3 | hp2
    · have : p ≤ 3 := Nat.le_of_dvd (by decide) hp3
      omega
    · have hp2' : p ∣ 2 := hp.dvd_of_dvd_pow hp2
      have : p ≤ 2 := Nat.le_of_dvd (by decide) hp2'
      omega

/-- Disjointness of `{2 ^ (m + 1) | m > 0}` and `{3 * 2 ^ m | m > 0}`. -/
private theorem two_pow_ne_three_mul_two_pow {m₁ m₂ : ℕ} :
    2 ^ (m₁ + 1) ≠ 3 * 2 ^ m₂ := by
  intro h
  have h3 : 3 ∣ 2 ^ (m₁ + 1) := ⟨2 ^ m₂, h⟩
  have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by decide) h3
  omega

/-! ### Main Theorem: Complete Determination of `M(ρ)` (Section 1) -/

/-- Complete determination of $M(\rho)$ for every positive integer $\rho$:
$M(\rho) = 8$ if $\rho = 2$; $6$ if $\rho \in \{1, 3\}$; $5$ if $\rho = 5$, $2^{m+1}$, or
$3 \cdot 2^m$ for some $m \ge 1$; and $4$ otherwise. -/
theorem M_classification {ρ : ℕ} (hρ : 0 < ρ) :
    (ρ = 2 → M ρ = 8) ∧
    ((ρ = 1 ∨ ρ = 3) → M ρ = 6) ∧
    ((ρ = 5 ∨ ∃ m : ℕ, 0 < m ∧ (ρ = 2 ^ (m + 1) ∨ ρ = 3 * 2 ^ m)) → M ρ = 5) ∧
    ((ρ ≠ 1 ∧ ρ ≠ 2 ∧ ρ ≠ 3 ∧ ρ ≠ 5 ∧
      ¬ ∃ m : ℕ, 0 < m ∧ (ρ = 2 ^ (m + 1) ∨ ρ = 3 * 2 ^ m)) → M ρ = 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl; exact M_two
  · rintro (rfl | rfl)
    · exact theorem_2_2.2
    · exact M_three
  · rintro (rfl | ⟨m, hm, rfl | rfl⟩)
    · exact M_five
    · exact M_two_pow hm
    · obtain ⟨a, rfl⟩ : ∃ a, m = a + 1 := ⟨m - 1, by omega⟩
      exact (theorem_3_3 a).2.2.2
  · rintro ⟨hne1, hne2, hne3, hne5, hnot5⟩
    have h6 : 6 ≤ ρ := by
      by_contra hlt
      interval_cases ρ
      · exact hne1 rfl
      · exact hne2 rfl
      · exact hne3 rfl
      · exact hnot5 ⟨1, by decide, Or.inl (by decide)⟩
      · exact hne5 rfl
    rcases six_le_classification h6 with hp | h9 | ⟨a, ha2, rfl⟩ | ⟨a, rfl⟩
    · exact theorem_3_1 h6 hp
    · exact theorem_3_6 hρ h9
    · exact absurd ⟨a, by omega, Or.inl rfl⟩ hnot5
    · exact absurd ⟨a + 1, by omega, Or.inr rfl⟩ hnot5

/-- Characterization of $M(\rho) = 8$: holds iff $\rho = 2$. -/
theorem M_eq_eight_iff {ρ : ℕ} (hρ : 0 < ρ) : M ρ = 8 ↔ ρ = 2 := by
  obtain ⟨h8, h6, h5, h4⟩ := M_classification hρ
  constructor
  · intro hM
    by_contra hne2
    by_cases h13 : ρ = 1 ∨ ρ = 3
    · rw [h6 h13] at hM; exact absurd hM (by decide)
    · by_cases h5c : ρ = 5 ∨ ∃ m : ℕ, 0 < m ∧ (ρ = 2 ^ (m + 1) ∨ ρ = 3 * 2 ^ m)
      · rw [h5 h5c] at hM; exact absurd hM (by decide)
      · rw [not_or] at h13 h5c
        rw [h4 ⟨h13.1, hne2, h13.2, h5c.1, h5c.2⟩] at hM
        exact absurd hM (by decide)
  · exact h8

/-- Characterization of $M(\rho) = 6$: holds iff $\rho = 1$ or $\rho = 3$. -/
theorem M_eq_six_iff {ρ : ℕ} (hρ : 0 < ρ) : M ρ = 6 ↔ ρ = 1 ∨ ρ = 3 := by
  obtain ⟨h8, h6, h5, h4⟩ := M_classification hρ
  constructor
  · intro hM
    by_contra h13
    by_cases h2 : ρ = 2
    · rw [h8 h2] at hM; exact absurd hM (by decide)
    · by_cases h5c : ρ = 5 ∨ ∃ m : ℕ, 0 < m ∧ (ρ = 2 ^ (m + 1) ∨ ρ = 3 * 2 ^ m)
      · rw [h5 h5c] at hM; exact absurd hM (by decide)
      · rw [not_or] at h13 h5c
        rw [h4 ⟨h13.1, h2, h13.2, h5c.1, h5c.2⟩] at hM
        exact absurd hM (by decide)
  · exact h6

/-- Characterization of $M(\rho) = 5$: holds iff $\rho = 5$, $\rho = 2^{m+1}$, or
$\rho = 3 \cdot 2^m$ for some positive integer $m$. -/
theorem M_eq_five_iff {ρ : ℕ} (hρ : 0 < ρ) :
    M ρ = 5 ↔ ρ = 5 ∨ ∃ m : ℕ, 0 < m ∧ (ρ = 2 ^ (m + 1) ∨ ρ = 3 * 2 ^ m) := by
  obtain ⟨h8, h6, h5, h4⟩ := M_classification hρ
  constructor
  · intro hM
    by_contra h5c
    by_cases h2 : ρ = 2
    · rw [h8 h2] at hM; exact absurd hM (by decide)
    · by_cases h13 : ρ = 1 ∨ ρ = 3
      · rw [h6 h13] at hM; exact absurd hM (by decide)
      · rw [not_or] at h13 h5c
        rw [h4 ⟨h13.1, h2, h13.2, h5c.1, h5c.2⟩] at hM
        exact absurd hM (by decide)
  · exact h5

/-- Characterization of $M(\rho) = 4$ as the complement of the exceptional cases
$\rho \in \{1, 2, 3, 5\}$, $2^{m+1}$, and $3 \cdot 2^m$ ($m \ge 1$). -/
theorem M_eq_four_iff_otherwise {ρ : ℕ} (hρ : 0 < ρ) :
    M ρ = 4 ↔ ρ ≠ 1 ∧ ρ ≠ 2 ∧ ρ ≠ 3 ∧ ρ ≠ 5 ∧
      ¬ ∃ m : ℕ, 0 < m ∧ (ρ = 2 ^ (m + 1) ∨ ρ = 3 * 2 ^ m) := by
  obtain ⟨h8, h6, h5, h4⟩ := M_classification hρ
  constructor
  · intro hM
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro rfl; rw [h6 (Or.inl rfl)] at hM; exact absurd hM (by decide)
    · rintro rfl; rw [h8 rfl] at hM; exact absurd hM (by decide)
    · rintro rfl; rw [h6 (Or.inr rfl)] at hM; exact absurd hM (by decide)
    · rintro rfl; rw [h5 (Or.inl rfl)] at hM; exact absurd hM (by decide)
    · intro hex; rw [h5 (Or.inr hex)] at hM; exact absurd hM (by decide)
  · exact h4

/-- Characterization of $M(\rho) = 4$: holds iff $\rho \ge 6$ and either $\rho$ has a prime
divisor greater than $3$ or $9 \mid \rho$. -/
theorem M_eq_four_iff {ρ : ℕ} (hρ : 0 < ρ) :
    M ρ = 4 ↔ 6 ≤ ρ ∧ ((∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ ρ) ∨ 9 ∣ ρ) := by
  constructor
  · intro hM4
    have h6 : 6 ≤ ρ := by
      by_contra hlt
      interval_cases ρ
      · rw [theorem_2_2.2] at hM4; exact absurd hM4 (by decide)
      · rw [M_two] at hM4; exact absurd hM4 (by decide)
      · rw [M_three] at hM4; exact absurd hM4 (by decide)
      · rw [M_four] at hM4; exact absurd hM4 (by decide)
      · rw [M_five] at hM4; exact absurd hM4 (by decide)
    refine ⟨h6, ?_⟩
    rcases six_le_classification h6 with hp | h9 | ⟨a, ha2, rfl⟩ | ⟨a, rfl⟩
    · exact Or.inl hp
    · exact Or.inr h9
    · rw [M_two_pow (by omega)] at hM4; exact absurd hM4 (by decide)
    · rw [(theorem_3_3 a).2.2.2] at hM4; exact absurd hM4 (by decide)
  · rintro ⟨h6, hp | h9⟩
    · exact theorem_3_1 h6 hp
    · exact theorem_3_6 hρ h9

/-! ### Complete Classification of Pairs `(ρ, n)` with `k_ρ(n) ≥ 5` (Section 1) -/

/-- Complete determination of all pairs `(ρ, n)` of positive integers such that `5 ≤ k ρ n`:
- `ρ = 1`: `n ∈ {1, 2, 3, 5, 6, 7, 10, 11, 14, 15, 19, 23, 30, 35, 39, 46, 51, 55}`,
- `ρ = 2`: `n ∈ {5, 6, 7, 8, 13, 14, 15, 21, 22, 23, 24, 29, 30, 31, 40, 56, 120, 184}`,
- `ρ = 3`: `n ∈ {11, 14, 15, 23, 35, 47, 59, 71, 95}`,
- `ρ = 5`: `n = 79`,
- `ρ = 2 ^ (m + 1)` (`m ≥ 1`): `n ∈ N ρ`,
- `ρ = 3 * 2 ^ m` (`m ≥ 1`): `n = 14 * 2 ^ (2 * m)`,
and for all other `(ρ, n)`, `k ρ n ≤ 4`. -/
theorem five_le_k_iff {ρ n : ℕ} (hρ : 0 < ρ) (hn : 0 < n) :
    (5 : ℕ∞) ≤ k ρ n ↔
      (ρ = 1 ∧
        n ∈ ({1, 2, 3, 5, 6, 7, 10, 11, 14, 15, 19, 23, 30, 35, 39, 46, 51, 55} : Finset ℕ)) ∨
      (ρ = 2 ∧
        n ∈ ({5, 6, 7, 8, 13, 14, 15, 21, 22, 23, 24, 29, 30, 31, 40, 56, 120, 184} : Finset ℕ)) ∨
      (ρ = 3 ∧ n ∈ ({11, 14, 15, 23, 35, 47, 59, 71, 95} : Finset ℕ)) ∨
      (ρ = 5 ∧ n = 79) ∨
      (∃ m : ℕ, 0 < m ∧ ρ = 2 ^ (m + 1) ∧ n ∈ N ρ) ∨
      (∃ m : ℕ, 0 < m ∧ ρ = 3 * 2 ^ m ∧ n = 14 * 2 ^ (2 * m)) := by
  rw [show (5 : ℕ∞) = ((4 + 1 : ℕ) : ℕ∞) by decide, succ_le_k_iff hρ]
  by_cases h6 : 6 ≤ ρ
  · have hne1 : ρ ≠ 1 := by omega
    have hne2 : ρ ≠ 2 := by omega
    have hne3 : ρ ≠ 3 := by omega
    have hne5 : ρ ≠ 5 := by omega
    simp only [hne1, hne2, hne3, hne5, false_and, false_or]
    rcases six_le_classification h6 with hp | h9 | ⟨a, ha2, rfl⟩ | ⟨a, rfl⟩
    · constructor
      · intro hnot4; exact absurd (theorem_3_1_four h6 hp hn) hnot4
      · rintro (⟨m, hm, rfl, -⟩ | ⟨m, hm, rfl, -⟩)
        · rcases hp with ⟨p, hpr, hp3, hdvd⟩
          exact absurd hdvd ((two_pow_disjoint hm).2.2.2.2.2 p hpr hp3)
        · rcases hp with ⟨p, hpr, hp3, hdvd⟩
          exact absurd hdvd ((three_mul_two_pow_disjoint hm).2.2.2.2.2 p hpr hp3)
    · constructor
      · intro hnot4; exact absurd (theorem_3_6_four hρ h9) hnot4
      · rintro (⟨m, hm, rfl, -⟩ | ⟨m, hm, rfl, -⟩)
        · exact absurd h9 (two_pow_disjoint hm).2.2.2.2.1
        · exact absurd h9 (three_mul_two_pow_disjoint hm).2.2.2.2.1
    · rw [isSumSquaresExcept_two_pow_four_iff (by omega) hn, not_not]
      constructor
      · intro hmem; exact Or.inl ⟨a, by omega, rfl, hmem⟩
      · rintro (⟨m, _, hEq, hmem⟩ | ⟨m, _, hEq, _⟩)
        · exact hmem
        · exact absurd hEq two_pow_ne_three_mul_two_pow
    · rw [isSumSquaresExcept_three_mul_two_pow_four_iff a hn, not_not]
      constructor
      · intro heq
        exact Or.inr ⟨a + 1, by omega, rfl, by simpa [mul_add] using heq⟩
      · rintro (⟨m, _, hEq, _⟩ | ⟨m, hm, hEq, heq⟩)
        · exact absurd hEq.symm two_pow_ne_three_mul_two_pow
        · have hpow : 2 ^ (a + 1) = 2 ^ m := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hEq
          have hm_eq : m = a + 1 := (Nat.pow_right_injective (by decide : 2 ≤ 2) hpow).symm
          subst hm_eq
          simpa [mul_add] using heq
  · interval_cases ρ
    · rw [isSumSquaresExcept_one_four_iff hn, not_not]
      constructor
      · intro h; exact Or.inl ⟨rfl, h⟩
      · rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨m, hm, h, -⟩ | ⟨m, hm, h, -⟩)
        · exact h
        · omega
        · omega
        · omega
        · exact absurd h.symm (two_pow_disjoint hm).1
        · exact absurd h.symm (three_mul_two_pow_disjoint hm).1
    · rw [isSumSquaresExcept_two_four_iff hn, not_not]
      constructor
      · intro h; exact Or.inr (Or.inl ⟨rfl, h⟩)
      · rintro (⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨m, hm, h, -⟩ | ⟨m, hm, h, -⟩)
        · omega
        · exact h
        · omega
        · omega
        · exact absurd h.symm (two_pow_disjoint hm).2.1
        · exact absurd h.symm (three_mul_two_pow_disjoint hm).2.1
    · rw [isSumSquaresExcept_three_four_iff hn, not_not]
      constructor
      · intro h; exact Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))
      · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨m, hm, h, -⟩ | ⟨m, hm, h, -⟩)
        · omega
        · omega
        · exact h
        · omega
        · exact absurd h.symm (two_pow_disjoint hm).2.2.1
        · exact absurd h.symm (three_mul_two_pow_disjoint hm).2.2.1
    · rw [isSumSquaresExcept_four_four_iff hn, not_not]
      constructor
      · intro h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, by decide, by decide, h⟩))))
      · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨m, hm, h, hmem⟩ | ⟨m, hm, h, -⟩)
        · omega
        · omega
        · omega
        · omega
        · exact hmem
        · exact absurd h (by simpa using (two_pow_ne_three_mul_two_pow (m₁ := 1) (m₂ := m)))
    · rw [isSumSquaresExcept_five_four_iff hn, not_not]
      constructor
      · intro h; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))
      · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨m, hm, h, -⟩ | ⟨m, hm, h, -⟩)
        · omega
        · omega
        · omega
        · exact h
        · exact absurd h.symm (two_pow_disjoint hm).2.2.2.1
        · exact absurd h.symm (three_mul_two_pow_disjoint hm).2.2.2.1

/-- Complete level-by-level characterization of every value of $k_\rho(n) \ge 5$ across all
positive integers $\rho$ and $n$:
- $k_\rho(n) = \infty \iff \rho = 1 \wedge n \in I(1)$,
- $k_\rho(n) = 8 \iff \rho = 2 \wedge n \in \{8, 24\}$,
- $k_\rho(n) = 7 \iff \rho = 2 \wedge n \in \{7, 15, 23, 31\}$,
- $k_\rho(n) = 6 \iff (\rho = 1 \wedge n \in \{39, 55\}) \vee
  (\rho = 2 \wedge n \in \{6, 14, 22, 30\}) \vee (\rho = 3 \wedge n = 15)$,
- $k_\rho(n) = 5 \iff (\rho = 1 \wedge n \in \{30, 35, 46, 51\}) \vee
  (\rho = 2 \wedge n \in \{5, 13, 21, 29, 40, 56, 120, 184\}) \vee
  (\rho = 3 \wedge n \in \{11, 14, 23, 35, 47, 59, 71, 95\}) \vee (\rho = 5 \wedge n = 79) \vee
  (\exists m \ge 1,\; \rho = 2^{m+1} \wedge n \in N(\rho)) \vee
  (\exists m \ge 1,\; \rho = 3 \cdot 2^m \wedge n = 14 \cdot 2^{2m})$. -/
theorem k_ge_five_exact_classification {ρ n : ℕ} (hρ : 0 < ρ) (hn : 0 < n) :
    (k ρ n = ⊤ ↔ ρ = 1 ∧ n ∈ ({1, 2, 3, 5, 6, 7, 10, 11, 14, 15, 19, 23} : Finset ℕ)) ∧
    (k ρ n = 8 ↔ ρ = 2 ∧ n ∈ ({8, 24} : Finset ℕ)) ∧
    (k ρ n = 7 ↔ ρ = 2 ∧ n ∈ ({7, 15, 23, 31} : Finset ℕ)) ∧
    (k ρ n = 6 ↔
      (ρ = 1 ∧ n ∈ ({39, 55} : Finset ℕ)) ∨
      (ρ = 2 ∧ n ∈ ({6, 14, 22, 30} : Finset ℕ)) ∨
      (ρ = 3 ∧ n = 15)) ∧
    (k ρ n = 5 ↔
      (ρ = 1 ∧ n ∈ ({30, 35, 46, 51} : Finset ℕ)) ∨
      (ρ = 2 ∧ n ∈ ({5, 13, 21, 29, 40, 56, 120, 184} : Finset ℕ)) ∨
      (ρ = 3 ∧ n ∈ ({11, 14, 23, 35, 47, 59, 71, 95} : Finset ℕ)) ∨
      (ρ = 5 ∧ n = 79) ∨
      (∃ m : ℕ, 0 < m ∧ ρ = 2 ^ (m + 1) ∧ n ∈ N ρ) ∨
      (∃ m : ℕ, 0 < m ∧ ρ = 3 * 2 ^ m ∧ n = 14 * 2 ^ (2 * m))) := by
  have hk5 := five_le_k_iff hρ hn
  have htop : k ρ n = ⊤ ↔
      ρ = 1 ∧ n ∈ ({1, 2, 3, 5, 6, 7, 10, 11, 14, 15, 19, 23} : Finset ℕ) := by
    constructor
    · intro h
      have hI : n ∈ I ρ := mem_I_iff.mpr ⟨hn, h⟩
      have h1 : ρ = 1 := by
        by_contra hne1
        rw [I_eq_empty_of_two_le (by omega)] at hI
        exact hI
      subst h1
      rw [I_one] at hI
      exact ⟨rfl, by simpa using hI⟩
    · rintro ⟨rfl, hmem⟩
      exact (k_one_classification hn).1 hmem
  have h8 : k ρ n = 8 ↔ ρ = 2 ∧ n ∈ ({8, 24} : Finset ℕ) := by
    constructor
    · intro h
      have hge5 : (5 : ℕ∞) ≤ k ρ n := by rw [h]; decide
      rcases hk5.mp hge5 with
        ⟨rfl, h1⟩ | ⟨rfl, h2⟩ | ⟨rfl, h3⟩ | ⟨rfl, rfl⟩ | ⟨m, hm, rfl, hmem⟩ | ⟨m, hm, rfl, rfl⟩
      · fin_cases h1
        all_goals
          have := k_one_classification hn
          first
          | (have hk := this.1 (by decide); rw [hk] at h; exact absurd h (by decide))
          | (have hk := this.2.1 (by decide); rw [hk] at h; exact absurd h (by decide))
          | (have hk := this.2.2.1 (by decide); rw [hk] at h; exact absurd h (by decide))
      · refine ⟨rfl, ?_⟩
        fin_cases h2
        all_goals
          first
          | decide
          | (have := (k_two_classification hn).2.1 (by decide); rw [this] at h;
             exact absurd h (by decide))
          | (have := (k_two_classification hn).2.2.1 (by decide); rw [this] at h;
             exact absurd h (by decide))
          | (have := (k_two_classification hn).2.2.2.1 (by decide); rw [this] at h;
             exact absurd h (by decide))
      · fin_cases h3
        all_goals
          first
          | (have := (k_three_classification hn).1 rfl; rw [this] at h;
             exact absurd h (by decide))
          | (have := (k_three_classification hn).2.1 (by decide); rw [this] at h;
             exact absurd h (by decide))
      · rw [(k_five_classification hn).1 rfl] at h; exact absurd h (by decide)
      · rw [(k_two_pow_classification hm hn).1 hmem] at h; exact absurd h (by decide)
      · obtain ⟨a, rfl⟩ : ∃ a, m = a + 1 := ⟨m - 1, by omega⟩
        have hk := (theorem_3_3 a).2.2.1
        rw [show 14 * 2 ^ (2 * (a + 1)) = 14 * 2 ^ (2 * a + 2) by ring] at h
        rw [hk] at h; exact absurd h (by decide)
    · rintro ⟨rfl, hmem⟩; exact (k_two_classification hn).1 hmem
  have h7 : k ρ n = 7 ↔ ρ = 2 ∧ n ∈ ({7, 15, 23, 31} : Finset ℕ) := by
    constructor
    · intro h
      have hge5 : (5 : ℕ∞) ≤ k ρ n := by rw [h]; decide
      rcases hk5.mp hge5 with
        ⟨rfl, h1⟩ | ⟨rfl, h2⟩ | ⟨rfl, h3⟩ | ⟨rfl, rfl⟩ | ⟨m, hm, rfl, hmem⟩ | ⟨m, hm, rfl, rfl⟩
      · fin_cases h1
        all_goals
          have := k_one_classification hn
          first
          | (have hk := this.1 (by decide); rw [hk] at h; exact absurd h (by decide))
          | (have hk := this.2.1 (by decide); rw [hk] at h; exact absurd h (by decide))
          | (have hk := this.2.2.1 (by decide); rw [hk] at h; exact absurd h (by decide))
      · refine ⟨rfl, ?_⟩
        fin_cases h2
        all_goals
          first
          | decide
          | (have := (k_two_classification hn).1 (by decide); rw [this] at h;
             exact absurd h (by decide))
          | (have := (k_two_classification hn).2.2.1 (by decide); rw [this] at h;
             exact absurd h (by decide))
          | (have := (k_two_classification hn).2.2.2.1 (by decide); rw [this] at h;
             exact absurd h (by decide))
      · fin_cases h3
        all_goals
          first
          | (have := (k_three_classification hn).1 rfl; rw [this] at h;
             exact absurd h (by decide))
          | (have := (k_three_classification hn).2.1 (by decide); rw [this] at h;
             exact absurd h (by decide))
      · rw [(k_five_classification hn).1 rfl] at h; exact absurd h (by decide)
      · rw [(k_two_pow_classification hm hn).1 hmem] at h; exact absurd h (by decide)
      · obtain ⟨a, rfl⟩ : ∃ a, m = a + 1 := ⟨m - 1, by omega⟩
        have hk := (theorem_3_3 a).2.2.1
        rw [show 14 * 2 ^ (2 * (a + 1)) = 14 * 2 ^ (2 * a + 2) by ring] at h
        rw [hk] at h; exact absurd h (by decide)
    · rintro ⟨rfl, hmem⟩; exact (k_two_classification hn).2.1 hmem
  have h6 : k ρ n = 6 ↔
      (ρ = 1 ∧ n ∈ ({39, 55} : Finset ℕ)) ∨
      (ρ = 2 ∧ n ∈ ({6, 14, 22, 30} : Finset ℕ)) ∨
      (ρ = 3 ∧ n = 15) := by
    constructor
    · intro h
      have hge5 : (5 : ℕ∞) ≤ k ρ n := by rw [h]; decide
      rcases hk5.mp hge5 with
        ⟨rfl, h1⟩ | ⟨rfl, h2⟩ | ⟨rfl, h3⟩ | ⟨rfl, rfl⟩ | ⟨m, hm, rfl, hmem⟩ | ⟨m, hm, rfl, rfl⟩
      · left; refine ⟨rfl, ?_⟩
        fin_cases h1
        all_goals
          have := k_one_classification hn
          first
          | decide
          | (have hk := this.1 (by decide); rw [hk] at h; exact absurd h (by decide))
          | (have hk := this.2.2.1 (by decide); rw [hk] at h; exact absurd h (by decide))
      · right; left; refine ⟨rfl, ?_⟩
        fin_cases h2
        all_goals
          first
          | decide
          | (have := (k_two_classification hn).1 (by decide); rw [this] at h;
             exact absurd h (by decide))
          | (have := (k_two_classification hn).2.1 (by decide); rw [this] at h;
             exact absurd h (by decide))
          | (have := (k_two_classification hn).2.2.2.1 (by decide); rw [this] at h;
             exact absurd h (by decide))
      · right; right; refine ⟨rfl, ?_⟩
        fin_cases h3
        all_goals
          first
          | rfl
          | (have := (k_three_classification hn).2.1 (by decide); rw [this] at h;
             exact absurd h (by decide))
      · rw [(k_five_classification hn).1 rfl] at h; exact absurd h (by decide)
      · rw [(k_two_pow_classification hm hn).1 hmem] at h; exact absurd h (by decide)
      · obtain ⟨a, rfl⟩ : ∃ a, m = a + 1 := ⟨m - 1, by omega⟩
        have hk := (theorem_3_3 a).2.2.1
        rw [show 14 * 2 ^ (2 * (a + 1)) = 14 * 2 ^ (2 * a + 2) by ring] at h
        rw [hk] at h; exact absurd h (by decide)
    · rintro (⟨rfl, hmem⟩ | ⟨rfl, hmem⟩ | ⟨rfl, rfl⟩)
      · exact (k_one_classification hn).2.1 hmem
      · exact (k_two_classification hn).2.2.1 hmem
      · exact (k_three_classification hn).1 rfl
  have h5 : k ρ n = 5 ↔
      (ρ = 1 ∧ n ∈ ({30, 35, 46, 51} : Finset ℕ)) ∨
      (ρ = 2 ∧ n ∈ ({5, 13, 21, 29, 40, 56, 120, 184} : Finset ℕ)) ∨
      (ρ = 3 ∧ n ∈ ({11, 14, 23, 35, 47, 59, 71, 95} : Finset ℕ)) ∨
      (ρ = 5 ∧ n = 79) ∨
      (∃ m : ℕ, 0 < m ∧ ρ = 2 ^ (m + 1) ∧ n ∈ N ρ) ∨
      (∃ m : ℕ, 0 < m ∧ ρ = 3 * 2 ^ m ∧ n = 14 * 2 ^ (2 * m)) := by
    constructor
    · intro h
      have hge5 : (5 : ℕ∞) ≤ k ρ n := by rw [h]
      rcases hk5.mp hge5 with
        ⟨rfl, h1⟩ | ⟨rfl, h2⟩ | ⟨rfl, h3⟩ | ⟨rfl, rfl⟩ | ⟨m, hm, rfl, hmem⟩ | ⟨m, hm, rfl, rfl⟩
      · left; refine ⟨rfl, ?_⟩
        fin_cases h1
        all_goals
          have := k_one_classification hn
          first
          | decide
          | (have hk := this.1 (by decide); rw [hk] at h; exact absurd h (by decide))
          | (have hk := this.2.1 (by decide); rw [hk] at h; exact absurd h (by decide))
      · right; left; refine ⟨rfl, ?_⟩
        fin_cases h2
        all_goals
          first
          | decide
          | (have := (k_two_classification hn).1 (by decide); rw [this] at h;
             exact absurd h (by decide))
          | (have := (k_two_classification hn).2.1 (by decide); rw [this] at h;
             exact absurd h (by decide))
          | (have := (k_two_classification hn).2.2.1 (by decide); rw [this] at h;
             exact absurd h (by decide))
      · right; right; left; refine ⟨rfl, ?_⟩
        fin_cases h3
        all_goals
          first
          | decide
          | (have := (k_three_classification hn).1 rfl; rw [this] at h;
             exact absurd h (by decide))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, hm, rfl, hmem⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨m, hm, rfl, rfl⟩))))
    · rintro (⟨rfl, hmem⟩ | ⟨rfl, hmem⟩ | ⟨rfl, hmem⟩ | ⟨rfl, rfl⟩ |
        ⟨m, hm, rfl, hmem⟩ | ⟨m, hm, rfl, rfl⟩)
      · exact (k_one_classification hn).2.2.1 hmem
      · exact (k_two_classification hn).2.2.2.1 hmem
      · exact (k_three_classification hn).2.1 hmem
      · exact (k_five_classification hn).1 rfl
      · exact (k_two_pow_classification hm hn).1 hmem
      · obtain ⟨a, rfl⟩ : ∃ a, m = a + 1 := ⟨m - 1, by omega⟩
        rw [show 14 * 2 ^ (2 * (a + 1)) = 14 * 2 ^ (2 * a + 2) by ring]
        exact (theorem_3_3 a).2.2.1
  exact ⟨htop, h8, h7, h6, h5⟩

end Papers.arxiv_2504_03467
