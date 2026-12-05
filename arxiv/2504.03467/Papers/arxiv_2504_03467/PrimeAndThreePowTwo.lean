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

public import Papers.arxiv_2504_03467.SmallRho
public import Papers.arxiv_2504_03467.DivNine

/-!
# Non-Multiple-of-4 Bound, Prime Divisors $p > 3$, and $\rho = 3 \cdot 2^{a+1}$

This module proves three main results of Section 3 of
*Sums of squares of integers except for a fixed one* (`arXiv:2504.03467v1`) under standard Lean
axioms:

- **Master non-multiple-of-4 theorem (`isSumSquaresExcept_four_of_not_four_dvd_of_six_le`)**:
  for every $\rho \ge 6$ and every positive integer $n$ with $4 \nmid n$, $n$ is a sum of four
  squares in $S_\rho$.
- **Theorem 3.1 (`theorem_3_1_four`, `theorem_3_1`)**: if $\rho \ge 6$ has a prime divisor
  $p > 3$, then every positive integer $n$ is a sum of four squares in $S_\rho$, so $M(\rho) = 4$.
- **Theorem 3.3 (`isSumSquaresExcept_three_mul_two_pow_four_iff`, `theorem_3_3`)**: for every
  $a \in \mathbb{N}$ and $\rho = 3 \cdot 2^{a+1}$, a positive integer $n$ is a sum of four squares
  in $S_\rho$ if and only if $n \ne 14 \cdot 2^{2a+2}$; moreover $14 \cdot 2^{2a+2}$ is a sum of
  five squares in $S_\rho$, $k_\rho(14 \cdot 2^{2a+2}) = 5$, and $M(\rho) = 5$.
-/

public section

namespace Papers.arxiv_2504_03467

/-! ### Finite Range Checker Helper -/

/-- Balanced binary-tree checker verifying `p n = true` for all `n ∈ [lo, lo + 2 ^ d)`. -/
private def allPow2 (p : ℕ → Bool) : ℕ → ℕ → Bool
  | lo, 0 => p lo
  | lo, d + 1 => allPow2 p lo d && allPow2 p (lo + 2 ^ d) d

/-- Characterization of `allPow2 p lo d = true`. -/
private theorem allPow2_eq_true {p : ℕ → Bool} {lo d : ℕ} :
    allPow2 p lo d = true ↔ ∀ n, lo ≤ n → n < lo + 2 ^ d → p n = true := by
  induction d generalizing lo with
  | zero =>
    simp only [allPow2, pow_zero]
    constructor
    · intro h n h1 h2
      have : n = lo := by omega
      rwa [this]
    · intro h
      exact h lo (le_refl _) (by omega)
  | succ d ih =>
    simp only [allPow2, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ n hn1 hn2
      by_cases hmid : n < lo + 2 ^ d
      · exact h1 n hn1 hmid
      · exact h2 n (by omega) (by rw [pow_succ] at hn2; omega)
    · intro h
      refine ⟨fun n hn1 hn2 ↦ h n hn1 (by rw [pow_succ]; omega),
        fun n hn1 hn2 ↦ h n (by omega) (by rw [pow_succ]; omega)⟩

/-! ### Algebraic Shift Lemmas for `d = 3 * m` -/

/-- Two-square replacement for `ρ² + d²` using the `+` Pythagorean rotation by `(3, 4, 5)` when
`5 ∣ 2ρ + d`, `0 < d < ρ`, and `2d ≠ ρ`. -/
private theorem isSumSquaresExcept_two_of_plus_rot {ρ d : ℕ}
    (hd_pos : 0 < d) (hd_lt : d < ρ) (hmod : (2 * ρ + d) % 5 = 0) (hne : 2 * d ≠ ρ) :
    IsSumSquaresExcept ρ (ρ ^ 2 + d ^ 2) 2 := by
  let u : ℤ := (3 * (ρ : ℤ) + 4 * (d : ℤ)) / 5
  let v : ℤ := (4 * (ρ : ℤ) - 3 * (d : ℤ)) / 5
  have hu5 : 5 * u = 3 * (ρ : ℤ) + 4 * (d : ℤ) := by dsimp only [u]; omega
  have hv5 : 5 * v = 4 * (ρ : ℤ) - 3 * (d : ℤ) := by dsimp only [v]; omega
  have hsq5 : (5 * u) ^ 2 + (5 * v) ^ 2 = 25 * ((ρ : ℤ) ^ 2 + (d : ℤ) ^ 2) := by
    rw [hu5, hv5]; ring
  have hsq : u ^ 2 + v ^ 2 = (ρ : ℤ) ^ 2 + (d : ℤ) ^ 2 := by linarith
  have hu_ne : u.natAbs ≠ ρ := by omega
  have hv_ne : v.natAbs ≠ ρ := by omega
  rw [isSumSquaresExcept_two_iff]
  refine ⟨u.natAbs, v.natAbs, hu_ne, hv_ne, ?_⟩
  zify
  simpa only [sq_abs] using hsq

/-- Two-square replacement for `ρ² + d²` using the `-` Pythagorean rotation by `(3, 4, 5)` when
`5 ∣ 2ρ - d`, `0 < d < ρ`, and `3d ≠ ρ`. -/
private theorem isSumSquaresExcept_two_of_minus_rot {ρ d : ℕ}
    (hd_pos : 0 < d) (hd_lt : d < ρ) (hmod : (2 * (ρ : ℤ) - (d : ℤ)) % 5 = 0) (hne : 3 * d ≠ ρ) :
    IsSumSquaresExcept ρ (ρ ^ 2 + d ^ 2) 2 := by
  let u : ℤ := (3 * (ρ : ℤ) - 4 * (d : ℤ)) / 5
  let v : ℤ := (4 * (ρ : ℤ) + 3 * (d : ℤ)) / 5
  have hu5 : 5 * u = 3 * (ρ : ℤ) - 4 * (d : ℤ) := by dsimp only [u]; omega
  have hv5 : 5 * v = 4 * (ρ : ℤ) + 3 * (d : ℤ) := by dsimp only [v]; omega
  have hsq5 : (5 * u) ^ 2 + (5 * v) ^ 2 = 25 * ((ρ : ℤ) ^ 2 + (d : ℤ) ^ 2) := by
    rw [hu5, hv5]; ring
  have hsq : u ^ 2 + v ^ 2 = (ρ : ℤ) ^ 2 + (d : ℤ) ^ 2 := by linarith
  have hu_ne : u.natAbs ≠ ρ := by omega
  have hv_ne : v.natAbs ≠ ρ := by omega
  rw [isSumSquaresExcept_two_iff]
  refine ⟨u.natAbs, v.natAbs, hu_ne, hv_ne, ?_⟩
  zify
  simpa only [sq_abs] using hsq

/-- Three-square replacement for `2ρ² + (3m)²` when `0 < m` and `3m < ρ`:
`(ρ + 2m)² + (ρ - 2m)² + m² = 2ρ² + (3m)²`. -/
private theorem isSumSquaresExcept_three_of_three_mul {ρ m : ℕ}
    (hm_pos : 0 < m) (h3m_lt : 3 * m < ρ) :
    IsSumSquaresExcept ρ (2 * ρ ^ 2 + (3 * m) ^ 2) 3 := by
  rw [isSumSquaresExcept_three_iff]
  refine ⟨ρ + 2 * m, ρ - 2 * m, m, by omega, by omega, by omega, ?_⟩
  have hle : 2 * m ≤ ρ := by omega
  zify [hle]
  ring

/-- Four-square replacement for `3ρ² + d²` when `d < ρ` and `ρ ≡ d (mod 2)`:
`((3ρ + d)/2)² + 3 · ((ρ - d)/2)² = 3ρ² + d²`. -/
private theorem isSumSquaresExcept_four_of_same_parity {ρ d : ℕ}
    (hd_lt : d < ρ) (hpar : ρ % 2 = d % 2) :
    IsSumSquaresExcept ρ (3 * ρ ^ 2 + d ^ 2) 4 := by
  let a : ℕ := (3 * ρ + d) / 2
  let b : ℕ := (ρ - d) / 2
  have ha2 : 2 * a = 3 * ρ + d := by dsimp only [a]; omega
  have hb2 : 2 * b = ρ - d := by dsimp only [b]; omega
  rw [isSumSquaresExcept_four_iff]
  refine ⟨a, b, b, b, by omega, by omega, by omega, by omega, ?_⟩
  have hle : d ≤ ρ := by omega
  have h4 : 4 * (a ^ 2 + b ^ 2 + b ^ 2 + b ^ 2) = 4 * (3 * ρ ^ 2 + d ^ 2) := by
    zify [hle] at hb2 ⊢
    have ha2z : (2 : ℤ) * (a : ℤ) = 3 * (ρ : ℤ) + (d : ℤ) := by exact_mod_cast ha2
    have hcalc : ((2 : ℤ) * (a : ℤ)) ^ 2 + 3 * ((2 : ℤ) * (b : ℤ)) ^ 2 =
        4 * (3 * (ρ : ℤ) ^ 2 + (d : ℤ) ^ 2) := by
      rw [ha2z, hb2]
      ring
    linarith
  omega

/-- Combined algebraic `d = 3 * m` shift lemma: if `0 < m`, `d = 3 * m < ρ`, `ρ² ≤ n`,
`(n - d²).IsSumThreeSquares`, and either the `+` or `-` mod-5 rotation applies, then:
- if `ρ % 2 = d % 2`, `n` is a sum of 4 squares in `S_ρ`;
- if `3 * ρ² + d² ≠ n`, `n` is a sum of 4 squares in `S_ρ`. -/
private theorem isSumSquaresExcept_shift_three_mul {ρ n m : ℕ}
    (hm_pos : 0 < m) (h3m_lt : 3 * m < ρ) (hle : ρ ^ 2 ≤ n)
    (h3 : (n - (3 * m) ^ 2).IsSumThreeSquares)
    (hrot : ((2 * ρ + 3 * m) % 5 = 0 ∧ 6 * m ≠ ρ) ∨
      ((2 * (ρ : ℤ) - (3 * m : ℕ)) % 5 = 0 ∧ 9 * m ≠ ρ))
    (h4cond : ρ % 2 = (3 * m) % 2 ∨ 3 * ρ ^ 2 + (3 * m) ^ 2 ≠ n) :
    IsSumSquaresExcept ρ n 4 := by
  have hd_lt : 3 * m < ρ := h3m_lt
  have hd_ne : 3 * m ≠ ρ := by omega
  have hd_le : (3 * m) ^ 2 ≤ n := by nlinarith
  have hr2 : IsSumSquaresExcept ρ (ρ ^ 2 + (3 * m) ^ 2) 2 := by
    rcases hrot with ⟨hmod, hne⟩ | ⟨hmod, hne⟩
    · exact isSumSquaresExcept_two_of_plus_rot (by omega) hd_lt hmod (by omega)
    · exact isSumSquaresExcept_two_of_minus_rot (by omega) hd_lt (by simpa using hmod) (by omega)
  have hr3 : IsSumSquaresExcept ρ (2 * ρ ^ 2 + (3 * m) ^ 2) 3 :=
    isSumSquaresExcept_three_of_three_mul hm_pos h3m_lt
  rcases h4cond with hpar | hne4
  · exact isSumSquaresExcept_four_of_shift hd_ne hd_le h3 hr2 hr3
      (isSumSquaresExcept_four_of_same_parity hd_lt hpar)
  · exact isSumSquaresExcept_four_of_shift_of_ne_three_sq hd_ne hd_le h3 hr2 hr3 hne4

/-- For any `ρ ≥ 6` outside the finite exception list `{6, 10, 11, 12, 15, 20, 24, 25, 30}` and not
divisible by `9`, there exists an even `m > 0` with `3 * m < ρ` satisfying one of the mod-5
rotation conditions. -/
private theorem exists_even_rot_witness {ρ : ℕ} (hρ : 6 ≤ ρ) (h9 : ¬ 9 ∣ ρ)
    (hnot : ρ ≠ 6 ∧ ρ ≠ 10 ∧ ρ ≠ 11 ∧ ρ ≠ 12 ∧ ρ ≠ 15 ∧ ρ ≠ 20 ∧ ρ ≠ 24 ∧ ρ ≠ 25 ∧ ρ ≠ 30) :
    ∃ m : ℕ, 0 < m ∧ m % 2 = 0 ∧ 3 * m < ρ ∧
      (((2 * ρ + 3 * m) % 5 = 0 ∧ 6 * m ≠ ρ) ∨
        ((2 * (ρ : ℤ) - (3 * m : ℕ)) % 5 = 0 ∧ 9 * m ≠ ρ)) := by
  have hmod : ρ % 5 = 0 ∨ ρ % 5 = 1 ∨ ρ % 5 = 2 ∨ ρ % 5 = 3 ∨ ρ % 5 = 4 := by omega
  rcases hmod with h0 | h1 | h2 | h3 | h4
  · by_cases h60 : ρ = 60
    · exact ⟨10, by omega, by omega, by omega, Or.inr ⟨by omega, by omega⟩⟩
    · exact ⟨10, by omega, by omega, by omega, Or.inl ⟨by omega, by omega⟩⟩
  · by_cases h36 : ρ = 36
    · exact absurd (by omega : 9 ∣ ρ) h9
    · by_cases h18 : 18 < ρ
      · exact ⟨6, by omega, by omega, by omega, Or.inl ⟨by omega, by omega⟩⟩
      · exact ⟨4, by omega, by omega, by omega, Or.inr ⟨by omega, by omega⟩⟩
  · exact ⟨2, by omega, by omega, by omega, Or.inl ⟨by omega, by omega⟩⟩
  · exact ⟨2, by omega, by omega, by omega, Or.inr ⟨by omega, by omega⟩⟩
  · exact ⟨4, by omega, by omega, by omega, Or.inl ⟨by omega, by omega⟩⟩

/-- For any odd `ρ ≥ 6` outside `{7, 11, 15}` and not divisible by `9`, there exists an odd `m > 0`
with `3 * m < ρ` satisfying one of the mod-5 rotation conditions. -/
private theorem exists_odd_rot_witness {ρ : ℕ} (hρ : 6 ≤ ρ) (hodd : ρ % 2 = 1) (h9 : ¬ 9 ∣ ρ)
    (hnot : ρ ≠ 7 ∧ ρ ≠ 11 ∧ ρ ≠ 15) :
    ∃ m : ℕ, 0 < m ∧ m % 2 = 1 ∧ 3 * m < ρ ∧
      (((2 * ρ + 3 * m) % 5 = 0 ∧ 6 * m ≠ ρ) ∨
        ((2 * (ρ : ℤ) - (3 * m : ℕ)) % 5 = 0 ∧ 9 * m ≠ ρ)) := by
  have hmod : ρ % 5 = 0 ∨ ρ % 5 = 1 ∨ ρ % 5 = 2 ∨ ρ % 5 = 3 ∨ ρ % 5 = 4 := by omega
  rcases hmod with h0 | h1 | h2 | h3 | h4
  · exact ⟨5, by omega, by omega, by omega, Or.inl ⟨by omega, by omega⟩⟩
  · exact ⟨1, by omega, by omega, by omega, Or.inl ⟨by omega, by omega⟩⟩
  · exact ⟨3, by omega, by omega, by omega, Or.inr ⟨by omega, by omega⟩⟩
  · exact ⟨3, by omega, by omega, by omega, Or.inl ⟨by omega, by omega⟩⟩
  · exact ⟨1, by omega, by omega, by omega, Or.inr ⟨by omega, by omega⟩⟩

/-! ### Explicit Small-`ρ` Cases for `¬ 4 ∣ n` -/

/-- Helper for `ρ = 6` and `¬ 4 ∣ n`. -/
private theorem not_four_dvd_rho_6 {n : ℕ} (h4 : ¬ 4 ∣ n) : IsSumSquaresExcept 6 n 4 := by
  by_cases hmod3 : n % 8 = 3
  · exact isSumSquaresExcept_four_of_mod_eight_eq_three_of_even (by decide) (by decide) hmod3
  · by_cases hmod7 : n % 8 = 7
    · exact isSumSquaresExcept_four_of_mod_eight_eq_seven_of_even (by decide) (by decide) hmod7
    · by_cases hmod26 : 49 ≤ n ∧ (n % 8 = 2 ∨ n % 8 = 6)
      · refine isSumSquaresExcept_four_of_shift_of_ne_three_sq (d := 7) (by decide) (by omega)
          ?_ ?_ ?_ (by omega)
        · exact isSumThreeSquares_of_mod_eight_good (by omega)
        · exact isSumSquaresExcept_two_iff.mpr ⟨2, 9, by decide, by decide, by decide⟩
        · exact isSumSquaresExcept_three_iff.mpr
            ⟨0, 0, 11, by decide, by decide, by decide, by decide⟩
      · by_cases hmod5 : 64 ≤ n ∧ n % 8 = 5
        · obtain ⟨x, y, z, hxyz⟩ :=
            (Nat.isSumThreeSquares_iff (n - 64)).mp (isSumThreeSquares_of_mod_eight_good (by omega))
          have hn_eq : x ^ 2 + y ^ 2 + z ^ 2 + 8 ^ 2 = n := by omega
          have hno2 : ∀ u : ℕ, u ^ 2 + 2 * 6 ^ 2 + 8 ^ 2 ≠ n := fun u hu ↦ by
            have := Nat.sq_emod_eight_mem u; omega
          by_cases hx : x = 6
          · subst hx
            by_cases hy : y = 6
            · subst hy; exfalso; exact hno2 z (by linarith)
            · by_cases hz : z = 6
              · subst hz; exfalso; exact hno2 y (by linarith)
              · exact isSumSquaresExcept_four_iff.mpr
                  ⟨y, z, 0, 10, hy, hz, by decide, by decide, by linarith⟩
          · by_cases hy : y = 6
            · subst hy
              by_cases hz : z = 6
              · subst hz; exfalso; exact hno2 x (by linarith)
              · exact isSumSquaresExcept_four_iff.mpr
                  ⟨x, z, 0, 10, hx, hz, by decide, by decide, by linarith⟩
            · by_cases hz : z = 6
              · subst hz
                exact isSumSquaresExcept_four_iff.mpr
                  ⟨x, y, 0, 10, hx, hy, by decide, by decide, by linarith⟩
              · exact isSumSquaresExcept_four_iff.mpr ⟨x, y, z, 8, hx, hy, hz, by decide, hn_eq⟩
        · by_cases hmod1 : 484 ≤ n ∧ n % 8 = 1
          · obtain ⟨x, y, z, hxyz⟩ :=
              (Nat.isSumThreeSquares_iff (n - 484)).mp
                (isSumThreeSquares_of_mod_eight_good (by omega))
            have hn_eq : x ^ 2 + y ^ 2 + z ^ 2 + 22 ^ 2 = n := by omega
            have hno2 : ∀ u : ℕ, u ^ 2 + 2 * 6 ^ 2 + 22 ^ 2 ≠ n := fun u hu ↦ by
              have := Nat.sq_emod_eight_mem u; omega
            by_cases hx : x = 6
            · subst hx
              by_cases hy : y = 6
              · subst hy; exfalso; exact hno2 z (by linarith)
              · by_cases hz : z = 6
                · subst hz; exfalso; exact hno2 y (by linarith)
                · exact isSumSquaresExcept_four_iff.mpr
                    ⟨y, z, 14, 18, hy, hz, by decide, by decide, by linarith⟩
            · by_cases hy : y = 6
              · subst hy
                by_cases hz : z = 6
                · subst hz; exfalso; exact hno2 x (by linarith)
                · exact isSumSquaresExcept_four_iff.mpr
                    ⟨x, z, 14, 18, hx, hz, by decide, by decide, by linarith⟩
              · by_cases hz : z = 6
                · subst hz
                  exact isSumSquaresExcept_four_iff.mpr
                    ⟨x, y, 14, 18, hx, hy, by decide, by decide, by linarith⟩
                · exact isSumSquaresExcept_four_iff.mpr
                    ⟨x, y, z, 22, hx, hy, hz, by decide, hn_eq⟩
          · have hlt512 : n < 512 := by omega
            have hall : allPow2
                (fun m ↦ m % 4 == 0 || m % 8 == 3 || m % 8 == 7 ||
                  (decide (49 ≤ m) && (m % 8 == 2 || m % 8 == 6)) ||
                  (decide (64 ≤ m) && m % 8 == 5) ||
                  (decide (484 ≤ m) && m % 8 == 1) ||
                  canSumSqExcept 6 m 4 0) 0 9 = true := by decide
            have hm := allPow2_eq_true.mp hall n (Nat.zero_le n) (by omega)
            have hmod4 : n % 4 ≠ 0 := by omega
            exact canSumSqExcept_sound
              (by simpa [hmod4, hmod3, hmod7, hmod26, hmod5, hmod1] using hm)

/-- Helper for `ρ = 12` and `¬ 4 ∣ n`. -/
private theorem not_four_dvd_rho_12 {n : ℕ} (h4 : ¬ 4 ∣ n) : IsSumSquaresExcept 12 n 4 := by
  by_cases hlt : n < 12 ^ 2
  · exact isSumSquaresExcept_four_of_lt_sq hlt
  · by_cases hmod3 : n % 8 = 3
    · exact isSumSquaresExcept_four_of_mod_eight_eq_three_of_even (by decide) (by decide) hmod3
    · by_cases hmod7 : n % 8 = 7
      · exact isSumSquaresExcept_four_of_mod_eight_eq_seven_of_even (by decide) (by decide) hmod7
      · by_cases hmod26 : n % 8 = 2 ∨ n % 8 = 6
        · refine isSumSquaresExcept_four_of_shift_of_ne_three_sq (d := 1) (by decide) (by omega)
            ?_ ?_ ?_ (by omega)
          · exact isSumThreeSquares_of_mod_eight_good (by omega)
          · exact isSumSquaresExcept_two_iff.mpr ⟨8, 9, by decide, by decide, by decide⟩
          · exact isSumSquaresExcept_three_iff.mpr
              ⟨0, 0, 17, by decide, by decide, by decide, by decide⟩
        · by_cases h196 : 196 ≤ n
          · refine isSumSquaresExcept_four_of_shift (d := 14) (by decide) (by omega) ?_ ?_ ?_ ?_
            · exact isSumThreeSquares_of_mod_eight_good (by omega)
            · exact isSumSquaresExcept_two_iff.mpr ⟨4, 18, by decide, by decide, by decide⟩
            · exact isSumSquaresExcept_three_iff.mpr
                ⟨0, 0, 22, by decide, by decide, by decide, by decide⟩
            · exact isSumSquaresExcept_four_iff.mpr
                ⟨0, 4, 6, 24, by decide, by decide, by decide, by decide, by decide⟩
          · have hall : allPow2
                (fun m ↦ m % 4 == 0 || decide (m < 144) || decide (196 ≤ m) ||
                  m % 8 == 3 || m % 8 == 7 || m % 8 == 2 || m % 8 == 6 ||
                  canSumSqExcept 12 m 4 0) 144 6 = true := by decide
            have hm := allPow2_eq_true.mp hall n (by omega) (by omega)
            have hmod4 : n % 4 ≠ 0 := by omega
            have hlt144 : ¬ n < 144 := by omega
            have hmod2 : n % 8 ≠ 2 := by omega
            have hmod6 : n % 8 ≠ 6 := by omega
            exact canSumSqExcept_sound
              (by simpa [hmod4, hlt144, h196, hmod3, hmod7, hmod2, hmod6] using hm)

/-- Helper for `ρ = 7`, `n ≥ 49`, `¬ 4 ∣ n`. -/
private theorem not_four_dvd_rho_7 {n : ℕ} (hle : 7 ^ 2 ≤ n) (h4 : ¬ 4 ∣ n) :
    IsSumSquaresExcept 7 n 4 := by
  by_cases h1 : n % 4 = 1
  · refine isSumSquaresExcept_four_of_shift_of_ne_three_sq (d := 4) (by decide) (by omega)
      ?_ ?_ ?_ (by omega)
    · exact isSumThreeSquares_of_mod_eight_good (by omega)
    · exact isSumSquaresExcept_two_iff.mpr ⟨1, 8, by decide, by decide, by decide⟩
    · exact isSumSquaresExcept_three_iff.mpr ⟨5, 5, 8, by decide, by decide, by decide, by decide⟩
  · refine isSumSquaresExcept_four_of_shift (d := 1) (by decide) (by omega) ?_ ?_ ?_ ?_
    · exact isSumThreeSquares_of_mod_eight_good (by omega)
    · exact isSumSquaresExcept_two_iff.mpr ⟨5, 5, by decide, by decide, by decide⟩
    · exact isSumSquaresExcept_three_iff.mpr ⟨3, 3, 9, by decide, by decide, by decide, by decide⟩
    · exact isSumSquaresExcept_four_iff.mpr
        ⟨0, 0, 2, 12, by decide, by decide, by decide, by decide, by decide⟩

/-- Helper for `ρ = 10`, `n ≥ 100`, `¬ 4 ∣ n`. -/
private theorem not_four_dvd_rho_10 {n : ℕ} (h4 : ¬ 4 ∣ n) : IsSumSquaresExcept 10 n 4 := by
  by_cases hmod3 : n % 8 = 3
  · exact isSumSquaresExcept_four_of_mod_eight_eq_three_of_even (by decide) (by decide) hmod3
  · by_cases hmod7 : n % 8 = 7
    · exact isSumSquaresExcept_four_of_mod_eight_eq_seven_of_even (by decide) (by decide) hmod7
    · refine isSumSquaresExcept_four_of_shift (d := 0) (by decide) (by omega) ?_ ?_ ?_ ?_
      · exact isSumThreeSquares_of_mod_eight_good (by omega)
      · exact isSumSquaresExcept_two_iff.mpr ⟨6, 8, by decide, by decide, by decide⟩
      · exact isSumSquaresExcept_three_iff.mpr
          ⟨0, 2, 14, by decide, by decide, by decide, by decide⟩
      · exact isSumSquaresExcept_four_iff.mpr
          ⟨1, 1, 3, 17, by decide, by decide, by decide, by decide, by decide⟩

/-- Helper for `ρ = 11`, `n ≥ 121`, `¬ 4 ∣ n`. -/
private theorem not_four_dvd_rho_11 {n : ℕ} (hle : 11 ^ 2 ≤ n) (h4 : ¬ 4 ∣ n) :
    IsSumSquaresExcept 11 n 4 := by
  by_cases h1 : n % 4 = 1
  · refine isSumSquaresExcept_four_of_shift_of_ne_three_sq (d := 2) (by decide) (by omega)
      ?_ ?_ ?_ (by omega)
    · exact isSumThreeSquares_of_mod_eight_good (by omega)
    · exact isSumSquaresExcept_two_iff.mpr ⟨5, 10, by decide, by decide, by decide⟩
    · exact isSumSquaresExcept_three_iff.mpr ⟨1, 7, 14, by decide, by decide, by decide, by decide⟩
  · refine isSumSquaresExcept_four_of_shift (d := 3) (by decide) (by omega) ?_ ?_ ?_ ?_
    · exact isSumThreeSquares_of_mod_eight_good (by omega)
    · exact isSumSquaresExcept_two_iff.mpr ⟨7, 9, by decide, by decide, by decide⟩
    · exact isSumSquaresExcept_three_iff.mpr ⟨1, 5, 15, by decide, by decide, by decide, by decide⟩
    · exact isSumSquaresExcept_four_iff.mpr
        ⟨0, 4, 10, 16, by decide, by decide, by decide, by decide, by decide⟩

/-- Helper for `ρ = 15`, `n ≥ 225`, `¬ 4 ∣ n`. -/
private theorem not_four_dvd_rho_15 {n : ℕ} (hle : 15 ^ 2 ≤ n) (h4 : ¬ 4 ∣ n) :
    IsSumSquaresExcept 15 n 4 := by
  by_cases h1 : n % 4 = 1
  · refine isSumSquaresExcept_four_of_shift_of_ne_three_sq (d := 0) (by decide) (by omega)
      ?_ ?_ ?_ (by omega)
    · exact isSumThreeSquares_of_mod_eight_good (by omega)
    · exact isSumSquaresExcept_two_iff.mpr ⟨9, 12, by decide, by decide, by decide⟩
    · exact isSumSquaresExcept_three_iff.mpr ⟨0, 3, 21, by decide, by decide, by decide, by decide⟩
  · refine isSumSquaresExcept_four_of_shift (d := 5) (by decide) (by omega) ?_ ?_ ?_ ?_
    · exact isSumThreeSquares_of_mod_eight_good (by omega)
    · exact isSumSquaresExcept_two_iff.mpr ⟨9, 13, by decide, by decide, by decide⟩
    · exact isSumSquaresExcept_three_iff.mpr ⟨3, 5, 21, by decide, by decide, by decide, by decide⟩
    · exact isSumSquaresExcept_four_iff.mpr
        ⟨1, 1, 13, 23, by decide, by decide, by decide, by decide, by decide⟩

/-- Helper for `ρ = 20`, `¬ 4 ∣ n`. -/
private theorem not_four_dvd_rho_20 {n : ℕ} (h4 : ¬ 4 ∣ n) : IsSumSquaresExcept 20 n 4 := by
  by_cases hmod3 : n % 8 = 3
  · exact isSumSquaresExcept_four_of_mod_eight_eq_three_of_even (by decide) (by decide) hmod3
  · by_cases hmod7 : n % 8 = 7
    · exact isSumSquaresExcept_four_of_mod_eight_eq_seven_of_even (by decide) (by decide) hmod7
    · refine isSumSquaresExcept_four_of_shift (d := 0) (by decide) (by omega) ?_ ?_ ?_ ?_
      · exact isSumThreeSquares_of_mod_eight_good (by omega)
      · exact isSumSquaresExcept_two_iff.mpr ⟨12, 16, by decide, by decide, by decide⟩
      · exact isSumSquaresExcept_three_iff.mpr
          ⟨0, 4, 28, by decide, by decide, by decide, by decide⟩
      · exact isSumSquaresExcept_four_iff.mpr
          ⟨2, 2, 6, 34, by decide, by decide, by decide, by decide, by decide⟩

/-- Helper for `ρ = 24`, `n ≥ 576`, `¬ 4 ∣ n`. -/
private theorem not_four_dvd_rho_24 {n : ℕ} (hle : 24 ^ 2 ≤ n) (h4 : ¬ 4 ∣ n) :
    IsSumSquaresExcept 24 n 4 := by
  by_cases hmod3 : n % 8 = 3
  · exact isSumSquaresExcept_four_of_mod_eight_eq_three_of_even (by decide) (by decide) hmod3
  · by_cases hmod7 : n % 8 = 7
    · exact isSumSquaresExcept_four_of_mod_eight_eq_seven_of_even (by decide) (by decide) hmod7
    · refine isSumSquaresExcept_four_of_shift (d := 2) (by decide) (by omega) ?_ ?_ ?_ ?_
      · exact isSumThreeSquares_of_mod_eight_good (by omega)
      · exact isSumSquaresExcept_two_iff.mpr ⟨16, 18, by decide, by decide, by decide⟩
      · exact isSumSquaresExcept_three_iff.mpr
          ⟨0, 0, 34, by decide, by decide, by decide, by decide⟩
      · exact isSumSquaresExcept_four_iff.mpr
          ⟨0, 6, 20, 36, by decide, by decide, by decide, by decide, by decide⟩

/-- Helper for `ρ = 25`, `n ≥ 625`, `¬ 4 ∣ n`. -/
private theorem not_four_dvd_rho_25 {n : ℕ} (hle : 25 ^ 2 ≤ n) (h4 : ¬ 4 ∣ n) :
    IsSumSquaresExcept 25 n 4 := by
  by_cases h1 : n % 4 = 1
  · refine isSumSquaresExcept_four_of_shift_of_ne_three_sq (d := 0) (by decide) (by omega)
      ?_ ?_ ?_ (by omega)
    · exact isSumThreeSquares_of_mod_eight_good (by omega)
    · exact isSumSquaresExcept_two_iff.mpr ⟨7, 24, by decide, by decide, by decide⟩
    · exact isSumSquaresExcept_three_iff.mpr ⟨0, 5, 35, by decide, by decide, by decide, by decide⟩
  · refine isSumSquaresExcept_four_of_shift (d := 5) (by decide) (by omega) ?_ ?_ ?_ ?_
    · exact isSumThreeSquares_of_mod_eight_good (by omega)
    · exact isSumSquaresExcept_two_iff.mpr ⟨11, 23, by decide, by decide, by decide⟩
    · exact isSumSquaresExcept_three_iff.mpr ⟨1, 7, 35, by decide, by decide, by decide, by decide⟩
    · exact isSumSquaresExcept_four_iff.mpr
        ⟨0, 6, 10, 42, by decide, by decide, by decide, by decide, by decide⟩

/-- Helper for `ρ = 30`, `¬ 4 ∣ n`. -/
private theorem not_four_dvd_rho_30 {n : ℕ} (h4 : ¬ 4 ∣ n) : IsSumSquaresExcept 30 n 4 := by
  by_cases hmod3 : n % 8 = 3
  · exact isSumSquaresExcept_four_of_mod_eight_eq_three_of_even (by decide) (by decide) hmod3
  · by_cases hmod7 : n % 8 = 7
    · exact isSumSquaresExcept_four_of_mod_eight_eq_seven_of_even (by decide) (by decide) hmod7
    · refine isSumSquaresExcept_four_of_shift (d := 0) (by decide) (by omega) ?_ ?_ ?_ ?_
      · exact isSumThreeSquares_of_mod_eight_good (by omega)
      · exact isSumSquaresExcept_two_iff.mpr ⟨18, 24, by decide, by decide, by decide⟩
      · exact isSumSquaresExcept_three_iff.mpr
          ⟨0, 6, 42, by decide, by decide, by decide, by decide⟩
      · exact isSumSquaresExcept_four_iff.mpr
          ⟨0, 2, 14, 50, by decide, by decide, by decide, by decide, by decide⟩

/-! ### Master Non-Multiple-of-4 Theorem -/

/-- Master non-multiple-of-4 theorem: for every $\rho \ge 6$ and every natural number $n$ with
$4 \nmid n$, $n$ is a sum of four squares of integers in $S_\rho$. -/
theorem isSumSquaresExcept_four_of_not_four_dvd_of_six_le {ρ n : ℕ}
    (hρ : 6 ≤ ρ) (h4 : ¬ 4 ∣ n) :
    IsSumSquaresExcept ρ n 4 := by
  by_cases hlt : n < ρ ^ 2
  · exact isSumSquaresExcept_four_of_lt_sq hlt
  · have hle : ρ ^ 2 ≤ n := Nat.not_lt.mp hlt
    by_cases h9 : 9 ∣ ρ
    · exact theorem_3_6_four (by omega) h9
    · by_cases h6 : ρ = 6
      · subst h6; exact not_four_dvd_rho_6 h4
      · by_cases h7 : ρ = 7
        · subst h7; exact not_four_dvd_rho_7 hle h4
        · by_cases h10 : ρ = 10
          · subst h10; exact not_four_dvd_rho_10 h4
          · by_cases h11 : ρ = 11
            · subst h11; exact not_four_dvd_rho_11 hle h4
            · by_cases h12 : ρ = 12
              · subst h12; exact not_four_dvd_rho_12 h4
              · by_cases h15 : ρ = 15
                · subst h15; exact not_four_dvd_rho_15 hle h4
                · by_cases h20 : ρ = 20
                  · subst h20; exact not_four_dvd_rho_20 h4
                  · by_cases h24 : ρ = 24
                    · subst h24; exact not_four_dvd_rho_24 hle h4
                    · by_cases h25 : ρ = 25
                      · subst h25; exact not_four_dvd_rho_25 hle h4
                      · by_cases h30 : ρ = 30
                        · subst h30; exact not_four_dvd_rho_30 h4
                        · by_cases heven : ρ % 2 = 0
                          · have hEv : Even ρ := Nat.even_iff.mpr heven
                            by_cases hmod3 : n % 8 = 3
                            · exact isSumSquaresExcept_four_of_mod_eight_eq_three_of_even
                                (by omega) hEv hmod3
                            · by_cases hmod7 : n % 8 = 7
                              · exact isSumSquaresExcept_four_of_mod_eight_eq_seven_of_even
                                  (by omega) hEv hmod7
                              · obtain ⟨m, hm_pos, hm_ev, h3m_lt, hrot⟩ :=
                                  exists_even_rot_witness hρ h9
                                    ⟨h6, h10, h11, h12, h15, h20, h24, h25, h30⟩
                                have hd_sq_mod : (3 * m) ^ 2 % 8 = 0 ∨ (3 * m) ^ 2 % 8 = 4 := by
                                  have h2 : 2 ∣ 3 * m := ⟨3 * (m / 2), by omega⟩
                                  rcases h2 with ⟨u, hu⟩
                                  have hsq : (3 * m) ^ 2 = 4 * u ^ 2 := by rw [hu]; ring
                                  have : u ^ 2 % 2 = 0 ∨ u ^ 2 % 2 = 1 := by omega
                                  omega
                                have hd_le : (3 * m) ^ 2 ≤ n := by nlinarith
                                exact isSumSquaresExcept_shift_three_mul hm_pos h3m_lt hle
                                  (isSumThreeSquares_of_mod_eight_good (by omega)) hrot
                                  (Or.inl (by omega))
                          · have hodd : ρ % 2 = 1 := by omega
                            by_cases h1 : n % 4 = 1
                            · obtain ⟨m, hm_pos, hm_ev, h3m_lt, hrot⟩ :=
                                exists_even_rot_witness hρ h9
                                  ⟨h6, h10, h11, h12, h15, h20, h24, h25, h30⟩
                              have hd_sq_mod : (3 * m) ^ 2 % 8 = 0 ∨ (3 * m) ^ 2 % 8 = 4 := by
                                have h2 : 2 ∣ 3 * m := ⟨3 * (m / 2), by omega⟩
                                rcases h2 with ⟨u, hu⟩
                                have hsq : (3 * m) ^ 2 = 4 * u ^ 2 := by rw [hu]; ring
                                have : u ^ 2 % 2 = 0 ∨ u ^ 2 % 2 = 1 := by omega
                                omega
                              have hρ_sq_mod : ρ ^ 2 % 4 = 1 := by
                                have := Nat.odd_sq_emod_eight (Nat.odd_iff.mpr hodd)
                                omega
                              have hd_le : (3 * m) ^ 2 ≤ n := by nlinarith
                              exact isSumSquaresExcept_shift_three_mul hm_pos h3m_lt hle
                                (isSumThreeSquares_of_mod_eight_good (by omega)) hrot
                                (Or.inr (by omega))
                            · obtain ⟨m, hm_pos, hm_odd, h3m_lt, hrot⟩ :=
                                exists_odd_rot_witness hρ hodd h9 ⟨h7, h11, h15⟩
                              have hd_sq_mod : (3 * m) ^ 2 % 8 = 1 :=
                                Nat.odd_sq_emod_eight (Nat.odd_iff.mpr (by omega))
                              have hd_le : (3 * m) ^ 2 ≤ n := by nlinarith
                              exact isSumSquaresExcept_shift_three_mul hm_pos h3m_lt hle
                                (isSumThreeSquares_of_mod_eight_good (by omega)) hrot
                                (Or.inl (by omega))

/-! ### 2-Adic Over-Scaling Helper -/

/-- If `ρ = 2 ^ k * r` with `Odd r` and `k < s`, then `4 ^ s * t` is a sum of four squares in
`S_ρ` (by scaling Lagrange's four-square representation of `t` by `2 ^ s`). -/
private theorem isSumSquaresExcept_four_of_two_adic_lt {k r s t : ℕ}
    (hr : Odd r) (hks : k < s) :
    IsSumSquaresExcept (2 ^ k * r) (4 ^ s * t) 4 := by
  obtain ⟨a, b, c, d, hsum⟩ := Nat.sum_four_squares t
  have hne : ∀ x : ℕ, 2 ^ s * x ≠ 2 ^ k * r := by
    intro x heq
    have hpow : 2 ^ s = 2 ^ k * 2 ^ (s - k) := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hks)]
    rw [hpow, mul_assoc] at heq
    have hcancel : 2 ^ (s - k) * x = r :=
      Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) k) heq
    have h2 : 2 ∣ 2 ^ (s - k) := dvd_pow_self 2 (by omega)
    have hr_even : Even r := even_iff_two_dvd.mpr (hcancel ▸ dvd_mul_of_dvd_left h2 x)
    exact Nat.not_odd_iff_even.mpr hr_even hr
  rw [isSumSquaresExcept_four_iff]
  refine ⟨2 ^ s * a, 2 ^ s * b, 2 ^ s * c, 2 ^ s * d,
    hne a, hne b, hne c, hne d, ?_⟩
  have h4s : (2 ^ s) ^ 2 = 4 ^ s := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  calc
    (2 ^ s * a) ^ 2 + (2 ^ s * b) ^ 2 + (2 ^ s * c) ^ 2 + (2 ^ s * d) ^ 2
        = (2 ^ s) ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by ring
    _ = 4 ^ s * t := by rw [h4s, hsum]

/-! ### Section 3, Theorem 3.1: Prime Divisor `p > 3` -/

/-- If $\rho \ge 6$ has a prime divisor $p > 3$, then every positive integer $n$ is a sum of four
squares of integers in $S_\rho$. -/
theorem theorem_3_1_four {ρ n : ℕ} (hρ : 6 ≤ ρ)
    (hp : ∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ ρ) (hn : 0 < n) :
    IsSumSquaresExcept ρ n 4 := by
  obtain ⟨p, hp_prime, hp_gt, hp_dvd⟩ := hp
  obtain ⟨k, r, hr_odd, hρ_eq⟩ := exists_two_pow_mul_odd (by omega : 0 < ρ)
  obtain ⟨s, t, ht_pos, ht4, hn_eq⟩ := exists_four_pow_mul_not_four_dvd hn
  have hp_dvd_r : p ∣ r := by
    have hcop : Nat.Coprime p (2 ^ k) :=
      (hp_prime.coprime_iff_not_dvd.mpr (fun h ↦ by
        have := Nat.le_of_dvd (by decide) h; omega)).pow_right k
    exact hcop.dvd_of_dvd_mul_left (hρ_eq ▸ hp_dvd)
  have hr_pos : 0 < r := by
    rcases hr_odd with ⟨u, rfl⟩
    omega
  have hr_ge : 5 ≤ r := by
    have hp_ne4 : p ≠ 4 := fun h ↦ by
      subst h
      exact absurd hp_prime (by decide)
    have := Nat.le_of_dvd hr_pos hp_dvd_r
    omega
  rw [hρ_eq, hn_eq]
  by_cases hks : k < s
  · exact isSumSquaresExcept_four_of_two_adic_lt hr_odd hks
  · have hsk : s ≤ k := Nat.not_lt.mp hks
    set ρ₁ := 2 ^ (k - s) * r
    have hρ_split : 2 ^ s * ρ₁ = 2 ^ k * r := by
      dsimp only [ρ₁]
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hsk]
    have h4s : (2 ^ s) ^ 2 = 4 ^ s := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    by_cases h6 : 6 ≤ ρ₁
    · have hbase : IsSumSquaresExcept ρ₁ t 4 :=
        isSumSquaresExcept_four_of_not_four_dvd_of_six_le h6 ht4
      have hscaled := hbase.mul_sq (s := 2 ^ s) (pow_pos (by decide : 0 < 2) s)
      rwa [hρ_split, h4s] at hscaled
    · have hks_eq : s = k := by
        by_contra hne
        have hpos : 1 ≤ k - s := by omega
        have hpow : 2 ≤ 2 ^ (k - s) := by
          calc
            2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ (k - s) := Nat.pow_le_pow_right (by decide) hpos
        have : 10 ≤ ρ₁ := by
          dsimp only [ρ₁]
          nlinarith
        omega
      have hr5 : r = 5 := by
        dsimp only [ρ₁] at h6
        rw [hks_eq, Nat.sub_self, pow_zero, one_mul] at h6
        omega
      have hk_ge : 1 ≤ k := by
        by_contra hk0
        have : k = 0 := by omega
        rw [this, hr5] at hρ_eq
        omega
      subst hks_eq hr5
      by_cases ht79 : t = 79
      · subst ht79
        have h316 : IsSumSquaresExcept 10 316 4 :=
          isSumSquaresExcept_four_iff.mpr
            ⟨17, 3, 3, 3, by decide, by decide, by decide, by decide, by decide⟩
        have hscaled := h316.mul_sq (s := 2 ^ (s - 1)) (pow_pos (by decide : 0 < 2) (s - 1))
        have hρ_eq' : 2 ^ (s - 1) * 10 = 2 ^ s * 5 := by
          have : 2 ^ s = 2 ^ (s - 1) * 2 := by
            conv_lhs => rw [show s = (s - 1) + 1 by omega]
            rw [pow_succ]
          linarith
        have hn_eq' : (2 ^ (s - 1)) ^ 2 * 316 = 4 ^ s * 79 := by
          have hpow4 : (2 ^ (s - 1)) ^ 2 = 4 ^ (s - 1) := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          have h4s' : 4 ^ s = 4 ^ (s - 1) * 4 := by
            conv_lhs => rw [show s = (s - 1) + 1 by omega]
            rw [pow_succ]
          rw [hpow4, h4s']
          ring
        rwa [hρ_eq', hn_eq'] at hscaled
      · have h5 : IsSumSquaresExcept 5 t 4 :=
          (isSumSquaresExcept_five_four_iff ht_pos).mpr ht79
        have hscaled := h5.mul_sq (s := 2 ^ s) (pow_pos (by decide : 0 < 2) s)
        rwa [h4s] at hscaled

/-- If $\rho \ge 6$ has a prime divisor $p > 3$, then $M(\rho) = 4$. -/
theorem theorem_3_1 {ρ : ℕ} (hρ : 6 ≤ ρ) (hp : ∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ ρ) :
    M ρ = 4 :=
  M_eq_four_of_forall_four (by omega) fun _ hn ↦ theorem_3_1_four hρ hp hn

/-! ### Section 3, Theorem 3.3: $\rho = 3 \cdot 2^{a+1}$ -/

/-- Exact characterization of four-square representability in $S_{3 \cdot 2^{a+1}}$ for positive
integers: a positive integer $n$ is a sum of four squares in $S_{3 \cdot 2^{a+1}}$ if and only if
$n \ne 14 \cdot 2^{2a+2}$. -/
theorem isSumSquaresExcept_three_mul_two_pow_four_iff (a : ℕ) {n : ℕ} (hn : 0 < n) :
    IsSumSquaresExcept (3 * 2 ^ (a + 1)) n 4 ↔ n ≠ 14 * 2 ^ (2 * a + 2) := by
  have hpow_exc : 14 * 2 ^ (2 * a + 2) = 4 ^ (a + 1) * 14 := by
    have : 2 ^ (2 * a + 2) = 4 ^ (a + 1) := by
      rw [show 2 * a + 2 = 2 * (a + 1) by omega, pow_mul]
      norm_num
    rw [this]
    ring
  constructor
  · intro hrep heq
    rw [heq, hpow_exc, mul_comm 3 (2 ^ (a + 1))] at hrep
    have h3 : IsSumSquaresExcept 3 14 4 :=
      (isSumSquaresExcept_four_four_pow_mul_iff (ρ := 3) (t := 14) (by decide) (a + 1)).mp hrep
    exact ((isSumSquaresExcept_three_four_iff (by decide)).mp h3) (by decide)
  · intro hne
    obtain ⟨s, t, ht_pos, ht4, hn_eq⟩ := exists_four_pow_mul_not_four_dvd hn
    rw [mul_comm 3 (2 ^ (a + 1)), hn_eq]
    by_cases hlt : a + 1 < s
    · exact isSumSquaresExcept_four_of_two_adic_lt (by decide : Odd 3) hlt
    · have h4s : (2 ^ s) ^ 2 = 4 ^ s := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      by_cases hslt : s < a + 1
      · set ρ₁ := 2 ^ (a + 1 - s) * 3
        have hρ₁_ge : 6 ≤ ρ₁ := by
          have hpos : 1 ≤ a + 1 - s := by omega
          have hpow : 2 ≤ 2 ^ (a + 1 - s) := by
            calc
              2 = 2 ^ 1 := by decide
              _ ≤ 2 ^ (a + 1 - s) := Nat.pow_le_pow_right (by decide) hpos
          dsimp only [ρ₁]
          omega
        have hbase : IsSumSquaresExcept ρ₁ t 4 :=
          isSumSquaresExcept_four_of_not_four_dvd_of_six_le hρ₁_ge ht4
        have hscaled := hbase.mul_sq (s := 2 ^ s) (pow_pos (by decide : 0 < 2) s)
        have hρ_split : 2 ^ s * ρ₁ = 2 ^ (a + 1) * 3 := by
          dsimp only [ρ₁]
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hslt)]
        rwa [hρ_split, h4s] at hscaled
      · have hs_eq : s = a + 1 := by omega
        subst hs_eq
        by_cases ht_even : 2 ∣ t
        · have ht_ne14 : t ≠ 14 := by
            intro h14
            apply hne
            rw [hn_eq, h14, hpow_exc]
          have hnot_mem : t ∉ ({11, 14, 15, 23, 35, 47, 59, 71, 95} : Finset ℕ) := by
            rcases ht_even with ⟨u, rfl⟩
            simp only [Finset.mem_insert, Finset.mem_singleton]
            omega
          have h3 : IsSumSquaresExcept 3 t 4 :=
            (isSumSquaresExcept_three_four_iff ht_pos).mpr hnot_mem
          have hscaled := h3.mul_sq (s := 2 ^ (a + 1)) (pow_pos (by decide : 0 < 2) (a + 1))
          rwa [h4s] at hscaled
        · have hmod4 : (4 * t) % 8 = 4 := by omega
          have h6 : IsSumSquaresExcept 6 (4 * t) 4 :=
            isSumSquaresExcept_four_of_mod_eight_eq_four_of_even (by decide : Even 6) hmod4
          have hscaled := h6.mul_sq (s := 2 ^ a) (pow_pos (by decide : 0 < 2) a)
          have hρ_eq' : 2 ^ a * 6 = 2 ^ (a + 1) * 3 := by
            rw [pow_succ]; ring
          have hn_eq' : (2 ^ a) ^ 2 * (4 * t) = 4 ^ (a + 1) * t := by
            have h4a : (2 ^ a) ^ 2 = 4 ^ a := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
            rw [h4a, pow_succ]
            ring
          rwa [hρ_eq', hn_eq'] at hscaled

/-- For every $a \in \mathbb{N}$ and $\rho = 3 \cdot 2^{a+1}$, every positive integer
$n \ne 14 \cdot 2^{2a+2}$ is a sum of four squares in $S_\rho$, while $14 \cdot 2^{2a+2}$ is a
sum of five squares in $S_\rho$ with $k_\rho(14 \cdot 2^{2a+2}) = 5$, and $M(\rho) = 5$. -/
theorem theorem_3_3 (a : ℕ) :
    let ρ := 3 * 2 ^ (a + 1)
    (∀ n : ℕ, 0 < n → n ≠ 14 * 2 ^ (2 * a + 2) → IsSumSquaresExcept ρ n 4) ∧
    IsSumSquaresExcept ρ (14 * 2 ^ (2 * a + 2)) 5 ∧
    k ρ (14 * 2 ^ (2 * a + 2)) = 5 ∧
    M ρ = 5 := by
  intro ρ
  have hρ_pos : 0 < ρ := by
    dsimp only [ρ]
    positivity
  have hρ_ge : 2 ≤ ρ := by
    dsimp only [ρ]
    have : 2 ≤ 2 ^ (a + 1) := by
      calc
        2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hexc_pos : 0 < 14 * 2 ^ (2 * a + 2) := by positivity
  have hfour : ∀ n : ℕ, 0 < n → n ≠ 14 * 2 ^ (2 * a + 2) → IsSumSquaresExcept ρ n 4 :=
    fun _ hn hne ↦ (isSumSquaresExcept_three_mul_two_pow_four_iff a hn).mpr hne
  have hfive : IsSumSquaresExcept ρ (14 * 2 ^ (2 * a + 2)) 5 := by
    have h56 : IsSumSquaresExcept 6 56 5 :=
      isSumSquaresExcept_five_iff.mpr
        ⟨7, 2, 1, 1, 1, by decide, by decide, by decide, by decide, by decide, by decide⟩
    have hscaled := h56.mul_sq (s := 2 ^ a) (pow_pos (by decide : 0 < 2) a)
    have hρ_eq : 2 ^ a * 6 = ρ := by dsimp only [ρ]; rw [pow_succ]; ring
    have hn_eq : (2 ^ a) ^ 2 * 56 = 14 * 2 ^ (2 * a + 2) := by
      rw [← pow_mul, mul_comm a 2, show 2 * a + 2 = 2 * a + 2 by rfl, pow_add]
      ring
    rwa [hρ_eq, hn_eq] at hscaled
  have hnot4 : ¬ IsSumSquaresExcept ρ (14 * 2 ^ (2 * a + 2)) 4 := by
    intro h4
    exact ((isSumSquaresExcept_three_mul_two_pow_four_iff a hexc_pos).mp h4) rfl
  have hk5 : k ρ (14 * 2 ^ (2 * a + 2)) = 5 :=
    (k_eq_succ_iff (m := 4) hρ_pos).mpr ⟨hfive, hnot4⟩
  have hM5 : M ρ = 5 := by
    refine M_eq_of_bounds ?_ ⟨14 * 2 ^ (2 * a + 2), hexc_pos, ?_, by rw [hk5]⟩
    · intro n hn _
      by_cases heq : n = 14 * 2 ^ (2 * a + 2)
      · rw [heq, hk5]
      · exact (k_le_of_isSumSquaresExcept (hfour n hn heq)).trans (by decide)
    · rw [I_eq_empty_of_two_le hρ_ge]
      simp
  exact ⟨hfour, hfive, hk5, hM5⟩

end Papers.arxiv_2504_03467
