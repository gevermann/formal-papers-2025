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

public import Papers.arxiv_2504_03467.Defs

/-!
# Large-Integer Four-Square Theorem for `arXiv:2504.03467v1`

This module formalizes the large-integer four-square bound from Section 2 of
*Sums of squares of integers except for a fixed one* (`arXiv:2504.03467v1`), under standard Lean
axioms: every positive integer $\rho$ and every integer $n \ge 550\rho^2$ admit a representation
of $n$ as a sum of four squares in $S_\rho$, so $k_\rho(n) \le 4$.

The proof splits into three cases via $2$-adic valuation:
1. $n \equiv 2 \pmod 4$, using a zero-sum quaternary representation of $n - 4m^2$;
2. $n$ odd, using Cauchy's lemma for sum $1$ on $n - (4m^2 + 2m)$;
3. $4 \mid n$, using $2$-adic scaling and Lagrange's four-square theorem.
-/

public section

namespace Papers.arxiv_2504_03467

/-! ### Quaternary Representations with Prescribed Linear Sum -/

/-- Every natural number `N ≡ 2 (mod 4)` admits integers `α, β, γ, δ` satisfying
`α ^ 2 + β ^ 2 + γ ^ 2 + δ ^ 2 = N` and `α + β + γ + δ = 0`. -/
theorem exists_sum_four_sq_sum_eq_zero_of_mod_four_eq_two {N : ℕ} (hN : N % 4 = 2) :
    ∃ α β γ δ : ℤ, α ^ 2 + β ^ 2 + γ ^ 2 + δ ^ 2 = (N : ℤ) ∧ α + β + γ + δ = 0 := by
  obtain ⟨u, v, w, huvw⟩ :=
    (Nat.isSumThreeSquares_iff N).mp (Nat.isSumThreeSquares_of_mod_four_eq_two hN)
  have hsq2 : ∀ x : ℕ, x ^ 2 % 2 = x % 2 := fun x ↦ by
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [pow_two, Nat.mul_mod, h]
  have hpar : (u + v + w) % 2 = 0 := by
    have hu := hsq2 u
    have hv := hsq2 v
    have hw := hsq2 w
    omega
  set U : ℤ := (u : ℤ)
  set V : ℤ := (v : ℤ)
  set W : ℤ := (w : ℤ)
  have hparZ : (U + V + W) % 2 = 0 := by omega
  set α : ℤ := (U + V + W) / 2
  set β : ℤ := (U - V - W) / 2
  set γ : ℤ := (-U + V - W) / 2
  set δ : ℤ := (-U - V + W) / 2
  refine ⟨α, β, γ, δ, ?_, ?_⟩
  · have h1 : 2 * α = U + V + W := by omega
    have h2 : 2 * β = U - V - W := by omega
    have h3 : 2 * γ = -U + V - W := by omega
    have h4 : 2 * δ = -U - V + W := by omega
    have huvwZ : U ^ 2 + V ^ 2 + W ^ 2 = (N : ℤ) := by
      simp only [U, V, W]
      exact_mod_cast huvw
    have hsq : 4 * (α ^ 2 + β ^ 2 + γ ^ 2 + δ ^ 2) = 4 * (U ^ 2 + V ^ 2 + W ^ 2) := by
      calc 4 * (α ^ 2 + β ^ 2 + γ ^ 2 + δ ^ 2)
          = (2 * α) ^ 2 + (2 * β) ^ 2 + (2 * γ) ^ 2 + (2 * δ) ^ 2 := by ring
        _ = (U + V + W) ^ 2 + (U - V - W) ^ 2 + (-U + V - W) ^ 2 + (-U - V + W) ^ 2 := by
            rw [h1, h2, h3, h4]
        _ = 4 * (U ^ 2 + V ^ 2 + W ^ 2) := by ring
    linarith
  · omega

/-- Cauchy's lemma for sum `1`: every odd natural number `N` admits integers `α, β, γ, δ`
satisfying `α ^ 2 + β ^ 2 + γ ^ 2 + δ ^ 2 = N` and `α + β + γ + δ = 1`. -/
theorem exists_sum_four_sq_sum_eq_one_of_odd {N : ℕ} (hN : Odd N) :
    ∃ α β γ δ : ℤ, α ^ 2 + β ^ 2 + γ ^ 2 + δ ^ 2 = (N : ℤ) ∧ α + β + γ + δ = 1 := by
  obtain ⟨u₀, v₀, w₀, hu₀, hv₀, hw₀, huvw₀⟩ :=
    Nat.exists_odd_sq_add_sq_add_sq_eq_eight_mul_add_three (N / 2)
  have hflip : ∀ x : ℤ, Odd x →
      (if x % 4 = 1 then x else -x) % 4 = 1 ∧ (if x % 4 = 1 then x else -x) ^ 2 = x ^ 2 := by
    intro x ⟨k, hk⟩
    split_ifs with h
    · exact ⟨h, rfl⟩
    · exact ⟨by omega, by ring⟩
  set u : ℤ := if u₀ % 4 = 1 then u₀ else -u₀
  set v : ℤ := if v₀ % 4 = 1 then v₀ else -v₀
  set w : ℤ := if w₀ % 4 = 1 then w₀ else -w₀
  obtain ⟨hu_mod, hu_sq⟩ := hflip u₀ hu₀
  obtain ⟨hv_mod, hv_sq⟩ := hflip v₀ hv₀
  obtain ⟨hw_mod, hw_sq⟩ := hflip w₀ hw₀
  have huvw : u ^ 2 + v ^ 2 + w ^ 2 = 4 * (N : ℤ) - 1 := by
    rcases hN with ⟨k, hk⟩
    have hdiv : 8 * ((N / 2 : ℕ) : ℤ) + 3 = 4 * (N : ℤ) - 1 := by omega
    linarith
  set α : ℤ := (1 + u + v + w) / 4
  set β : ℤ := (1 + u - v - w) / 4
  set γ : ℤ := (1 - u + v - w) / 4
  set δ : ℤ := (1 - u - v + w) / 4
  refine ⟨α, β, γ, δ, ?_, ?_⟩
  · have h1 : 4 * α = 1 + u + v + w := by omega
    have h2 : 4 * β = 1 + u - v - w := by omega
    have h3 : 4 * γ = 1 - u + v - w := by omega
    have h4 : 4 * δ = 1 - u - v + w := by omega
    have hsq : 16 * (α ^ 2 + β ^ 2 + γ ^ 2 + δ ^ 2) = 4 * (1 + u ^ 2 + v ^ 2 + w ^ 2) := by
      calc 16 * (α ^ 2 + β ^ 2 + γ ^ 2 + δ ^ 2)
          = (4 * α) ^ 2 + (4 * β) ^ 2 + (4 * γ) ^ 2 + (4 * δ) ^ 2 := by ring
        _ = (1 + u + v + w) ^ 2 + (1 + u - v - w) ^ 2 +
              (1 - u + v - w) ^ 2 + (1 - u - v + w) ^ 2 := by rw [h1, h2, h3, h4]
        _ = 4 * (1 + u ^ 2 + v ^ 2 + w ^ 2) := by ring
    linarith
  · omega

/-! ### Bracketing and Quadratic Margin Helpers -/

/-- Every `n ≡ 2 (mod 4)` lies strictly between `4 * m ^ 2` and `4 * (m + 1) ^ 2` for some `m`. -/
private theorem exists_between_four_sq_of_mod_four_eq_two {n : ℕ} (hn4 : n % 4 = 2) :
    ∃ m : ℕ, 4 * m ^ 2 < n ∧ n < 4 * (m + 1) ^ 2 := by
  have haux : ∀ k : ℕ, n < 4 * k ^ 2 → ∃ m : ℕ, 4 * m ^ 2 < n ∧ n < 4 * (m + 1) ^ 2 := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro hk
      by_cases hlt : 4 * k ^ 2 < n
      · exact ⟨k, hlt, hk⟩
      · exact ih (by omega)
  have hn_ge : 2 ≤ n := by omega
  exact haux n (by nlinarith)

/-- Every odd `n` lies strictly between `4 * m ^ 2 + 2 * m` and `4 * (m + 1) ^ 2 + 2 * (m + 1)`
for some `m`. -/
private theorem exists_between_four_sq_add_two_mul_of_odd {n : ℕ} (hodd : Odd n) :
    ∃ m : ℕ, 4 * m ^ 2 + 2 * m < n ∧ n < 4 * (m + 1) ^ 2 + 2 * (m + 1) := by
  have haux : ∀ k : ℕ, n < 4 * k ^ 2 + 2 * k →
      ∃ m : ℕ, 4 * m ^ 2 + 2 * m < n ∧ n < 4 * (m + 1) ^ 2 + 2 * (m + 1) := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro hk
      by_cases hlt : 4 * k ^ 2 + 2 * k < n
      · exact ⟨k, hlt, hk⟩
      · rcases hodd with ⟨t, ht⟩
        exact ih (by omega)
  rcases hodd with ⟨t, ht⟩
  exact haux n (by nlinarith)

/-- For `ρ ≥ 1` and `m ≥ 11 * ρ`, the margin `(m - ρ) ^ 2` is at least `8 * m + 6`. -/
private theorem eight_mul_add_six_le_sub_sq {ρ m : ℕ} (hρ : 0 < ρ) (hm : 11 * ρ ≤ m) :
    8 * (m : ℤ) + 6 ≤ ((m : ℤ) - (ρ : ℤ)) ^ 2 := by
  have hd : (0 : ℤ) ≤ (m : ℤ) - 11 * (ρ : ℤ) := by omega
  have hρ1 : (0 : ℤ) ≤ (ρ : ℤ) - 1 := by omega
  have hlin : (0 : ℤ) ≤ 20 * (ρ : ℤ) - 8 := by omega
  have hmul : (0 : ℤ) ≤ (20 * (ρ : ℤ) - 8) * ((m : ℤ) - 11 * (ρ : ℤ)) :=
    mul_nonneg hlin hd
  have hsq1 : (0 : ℤ) ≤ ((m : ℤ) - 11 * (ρ : ℤ)) ^ 2 := sq_nonneg _
  have hsq2 : (0 : ℤ) ≤ ((ρ : ℤ) - 1) ^ 2 := sq_nonneg _
  have hid : ((m : ℤ) - (ρ : ℤ)) ^ 2 - (8 * (m : ℤ) + 6) =
      ((m : ℤ) - 11 * (ρ : ℤ)) ^ 2 + (20 * (ρ : ℤ) - 8) * ((m : ℤ) - 11 * (ρ : ℤ)) +
      100 * ((ρ : ℤ) - 1) ^ 2 + 112 * ((ρ : ℤ) - 1) + 6 := by ring
  linarith

/-- If `ρ ≤ m` and `x ^ 2 < (m - ρ) ^ 2`, then `(m + x).natAbs ≠ ρ`. -/
private theorem natAbs_add_ne_of_sq_lt {ρ m : ℕ} {x : ℤ}
    (hρm : ρ ≤ m) (hx : x ^ 2 < ((m : ℤ) - (ρ : ℤ)) ^ 2) :
    ((m : ℤ) + x).natAbs ≠ ρ := by
  have hgt : (ρ : ℤ) < (m : ℤ) + x := by
    by_contra hle
    push Not at hle
    have h1 : (0 : ℤ) ≤ (m : ℤ) - (ρ : ℤ) := by omega
    have h2 : (m : ℤ) - (ρ : ℤ) ≤ -x := by omega
    nlinarith
  omega

/-! ### Large-Integer Four-Square Representations -/

/-- Every integer `n ≥ 550 * ρ ^ 2` with `n ≡ 2 (mod 4)` is a sum of four squares in `S_ρ`. -/
theorem isSumSquaresExcept_four_of_ge_550_of_mod_four_eq_two {ρ n : ℕ}
    (hρ : 0 < ρ) (hn4 : n % 4 = 2) (hge : 550 * ρ ^ 2 ≤ n) :
    IsSumSquaresExcept ρ n 4 := by
  obtain ⟨m, hlo, hhi⟩ := exists_between_four_sq_of_mod_four_eq_two hn4
  set N : ℕ := n - 4 * m ^ 2
  have hN_add : 4 * m ^ 2 + N = n := by omega
  have hN_mod : N % 4 = 2 := by omega
  have hN_lt : (N : ℤ) < 8 * (m : ℤ) + 4 := by
    have hN_nat : N < 8 * m + 4 := by nlinarith
    exact_mod_cast hN_nat
  obtain ⟨α, β, γ, δ, hsq, hsum0⟩ := exists_sum_four_sq_sum_eq_zero_of_mod_four_eq_two hN_mod
  have hm11 : 11 * ρ ≤ m := by
    by_contra hlt
    have hle : m + 1 ≤ 11 * ρ := by omega
    have hsq_le : (m + 1) ^ 2 ≤ (11 * ρ) ^ 2 := Nat.pow_le_pow_left hle 2
    nlinarith
  have hbound : 8 * (m : ℤ) + 4 ≤ ((m : ℤ) - (ρ : ℤ)) ^ 2 := by
    linarith [eight_mul_add_six_le_sub_sq hρ hm11]
  have hρm : ρ ≤ m := by omega
  have hα : α ^ 2 < ((m : ℤ) - (ρ : ℤ)) ^ 2 := by
    nlinarith [sq_nonneg β, sq_nonneg γ, sq_nonneg δ]
  have hβ : β ^ 2 < ((m : ℤ) - (ρ : ℤ)) ^ 2 := by
    nlinarith [sq_nonneg α, sq_nonneg γ, sq_nonneg δ]
  have hγ : γ ^ 2 < ((m : ℤ) - (ρ : ℤ)) ^ 2 := by
    nlinarith [sq_nonneg α, sq_nonneg β, sq_nonneg δ]
  have hδ : δ ^ 2 < ((m : ℤ) - (ρ : ℤ)) ^ 2 := by
    nlinarith [sq_nonneg α, sq_nonneg β, sq_nonneg γ]
  refine isSumSquaresExcept_four_of_int
    (natAbs_add_ne_of_sq_lt hρm hα)
    (natAbs_add_ne_of_sq_lt hρm hβ)
    (natAbs_add_ne_of_sq_lt hρm hγ)
    (natAbs_add_ne_of_sq_lt hρm hδ) ?_
  have hN_eq : 4 * (m : ℤ) ^ 2 + (N : ℤ) = (n : ℤ) := by exact_mod_cast hN_add
  calc ((m : ℤ) + α) ^ 2 + ((m : ℤ) + β) ^ 2 + ((m : ℤ) + γ) ^ 2 + ((m : ℤ) + δ) ^ 2
      = 4 * (m : ℤ) ^ 2 + 2 * (m : ℤ) * (α + β + γ + δ) +
          (α ^ 2 + β ^ 2 + γ ^ 2 + δ ^ 2) := by ring
    _ = 4 * (m : ℤ) ^ 2 + (N : ℤ) := by rw [hsum0, hsq]; ring
    _ = (n : ℤ) := hN_eq

/-- Every odd integer `n ≥ 550 * ρ ^ 2` is a sum of four squares in `S_ρ`. -/
theorem isSumSquaresExcept_four_of_ge_550_of_odd {ρ n : ℕ}
    (hρ : 0 < ρ) (hodd : Odd n) (hge : 550 * ρ ^ 2 ≤ n) :
    IsSumSquaresExcept ρ n 4 := by
  obtain ⟨m, hlo, hhi⟩ := exists_between_four_sq_add_two_mul_of_odd hodd
  set N : ℕ := n - (4 * m ^ 2 + 2 * m)
  have hN_add : 4 * m ^ 2 + 2 * m + N = n := by omega
  have hN_odd : Odd N := by
    rcases hodd with ⟨t, ht⟩
    rw [Nat.odd_iff]
    omega
  have hN_lt : (N : ℤ) < 8 * (m : ℤ) + 6 := by
    have hN_nat : N < 8 * m + 6 := by nlinarith
    exact_mod_cast hN_nat
  obtain ⟨α, β, γ, δ, hsq, hsum1⟩ := exists_sum_four_sq_sum_eq_one_of_odd hN_odd
  have hm11 : 11 * ρ ≤ m := by
    by_contra hlt
    have hle : m + 1 ≤ 11 * ρ := by omega
    have hsq_le : (m + 1) ^ 2 ≤ (11 * ρ) ^ 2 := Nat.pow_le_pow_left hle 2
    have hρ_le_sq : ρ ≤ ρ ^ 2 := by nlinarith
    nlinarith
  have hbound : 8 * (m : ℤ) + 6 ≤ ((m : ℤ) - (ρ : ℤ)) ^ 2 :=
    eight_mul_add_six_le_sub_sq hρ hm11
  have hρm : ρ ≤ m := by omega
  have hα : α ^ 2 < ((m : ℤ) - (ρ : ℤ)) ^ 2 := by
    nlinarith [sq_nonneg β, sq_nonneg γ, sq_nonneg δ]
  have hβ : β ^ 2 < ((m : ℤ) - (ρ : ℤ)) ^ 2 := by
    nlinarith [sq_nonneg α, sq_nonneg γ, sq_nonneg δ]
  have hγ : γ ^ 2 < ((m : ℤ) - (ρ : ℤ)) ^ 2 := by
    nlinarith [sq_nonneg α, sq_nonneg β, sq_nonneg δ]
  have hδ : δ ^ 2 < ((m : ℤ) - (ρ : ℤ)) ^ 2 := by
    nlinarith [sq_nonneg α, sq_nonneg β, sq_nonneg γ]
  refine isSumSquaresExcept_four_of_int
    (natAbs_add_ne_of_sq_lt hρm hα)
    (natAbs_add_ne_of_sq_lt hρm hβ)
    (natAbs_add_ne_of_sq_lt hρm hγ)
    (natAbs_add_ne_of_sq_lt hρm hδ) ?_
  have hN_eq : 4 * (m : ℤ) ^ 2 + 2 * (m : ℤ) + (N : ℤ) = (n : ℤ) := by exact_mod_cast hN_add
  calc ((m : ℤ) + α) ^ 2 + ((m : ℤ) + β) ^ 2 + ((m : ℤ) + γ) ^ 2 + ((m : ℤ) + δ) ^ 2
      = 4 * (m : ℤ) ^ 2 + 2 * (m : ℤ) * (α + β + γ + δ) +
          (α ^ 2 + β ^ 2 + γ ^ 2 + δ ^ 2) := by ring
    _ = 4 * (m : ℤ) ^ 2 + 2 * (m : ℤ) + (N : ℤ) := by rw [hsum1, hsq]; ring
    _ = (n : ℤ) := hN_eq

/-- For every positive integer `ρ`, every integer `n ≥ 550 * ρ ^ 2` is a sum of four squares
in `S_ρ`. -/
theorem theorem_2_1 {ρ n : ℕ} (hρ : 0 < ρ) (hge : 550 * ρ ^ 2 ≤ n) :
    IsSumSquaresExcept ρ n 4 := by
  have hn_pos : 0 < n := by nlinarith
  obtain ⟨k, ρ', hρ'_odd, hρ_eq⟩ := exists_two_pow_mul_odd hρ
  obtain ⟨e, l, hl_pos, hl4, hn_eq⟩ := exists_four_pow_mul_not_four_dvd hn_pos
  have h2pow_sq : (2 ^ e) ^ 2 = 4 ^ e := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_mul, mul_comm]
  by_cases hke : k < e
  · obtain ⟨a, b, c, d, hsum⟩ := Nat.sum_four_squares l
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hke)
    have hne : ∀ x : ℕ, 2 ^ (k + 1 + r) * x ≠ ρ := by
      intro x heq
      rw [hρ_eq] at heq
      have hlhs : 2 ^ (k + 1 + r) * x = 2 ^ k * (2 * (2 ^ r * x)) := by
        rw [pow_add, pow_add, pow_one]
        ring
      rw [hlhs] at heq
      have h2eq : 2 * (2 ^ r * x) = ρ' :=
        Nat.eq_of_mul_eq_mul_left (by positivity) heq
      rcases hρ'_odd with ⟨t, ht⟩
      omega
    rw [isSumSquaresExcept_four_iff]
    refine ⟨2 ^ (k + 1 + r) * a, 2 ^ (k + 1 + r) * b,
      2 ^ (k + 1 + r) * c, 2 ^ (k + 1 + r) * d,
      hne a, hne b, hne c, hne d, ?_⟩
    calc (2 ^ (k + 1 + r) * a) ^ 2 + (2 ^ (k + 1 + r) * b) ^ 2 +
            (2 ^ (k + 1 + r) * c) ^ 2 + (2 ^ (k + 1 + r) * d) ^ 2
        = (2 ^ (k + 1 + r)) ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by ring
      _ = 4 ^ (k + 1 + r) * l := by rw [h2pow_sq, hsum]
      _ = n := hn_eq.symm
  · have hek : e ≤ k := Nat.not_lt.mp hke
    set ρ₁ : ℕ := 2 ^ (k - e) * ρ'
    have hρ'_pos : 0 < ρ' := by
      rcases hρ'_odd with ⟨t, ht⟩
      omega
    have hρ₁_pos : 0 < ρ₁ := Nat.mul_pos (by positivity) hρ'_pos
    have hρ_scale : 2 ^ e * ρ₁ = ρ := by
      calc 2 ^ e * ρ₁ = 2 ^ e * (2 ^ (k - e) * ρ') := rfl
        _ = 2 ^ (e + (k - e)) * ρ' := by rw [← mul_assoc, ← pow_add]
        _ = 2 ^ k * ρ' := by rw [Nat.add_sub_cancel' hek]
        _ = ρ := hρ_eq.symm
    have hge₁ : 550 * ρ₁ ^ 2 ≤ l := by
      have hmul : 4 ^ e * (550 * ρ₁ ^ 2) ≤ 4 ^ e * l := by
        calc 4 ^ e * (550 * ρ₁ ^ 2) = 550 * ((2 ^ e) ^ 2 * ρ₁ ^ 2) := by rw [h2pow_sq]; ring
          _ = 550 * (2 ^ e * ρ₁) ^ 2 := by ring
          _ = 550 * ρ ^ 2 := by rw [hρ_scale]
          _ ≤ n := hge
          _ = 4 ^ e * l := hn_eq
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)
    have hl_mod : l % 4 ≠ 0 := fun h0 ↦ hl4 (Nat.dvd_of_mod_eq_zero h0)
    have hrep₁ : IsSumSquaresExcept ρ₁ l 4 := by
      by_cases hl2 : l % 4 = 2
      · exact isSumSquaresExcept_four_of_ge_550_of_mod_four_eq_two hρ₁_pos hl2 hge₁
      · have hl_odd : Odd l := Nat.odd_iff.mpr (by omega)
        exact isSumSquaresExcept_four_of_ge_550_of_odd hρ₁_pos hl_odd hge₁
    have hscaled : IsSumSquaresExcept (2 ^ e * ρ₁) ((2 ^ e) ^ 2 * l) 4 :=
      hrep₁.mul_sq (s := 2 ^ e) (by positivity)
    rwa [hρ_scale, h2pow_sq, ← hn_eq] at hscaled

/-- Corollary of the large-integer four-square bound: for every positive integer `ρ` and every
`n ≥ 550 * ρ ^ 2`, `k ρ n ≤ 4`. -/
theorem k_le_four_of_ge_550_mul_sq {ρ n : ℕ} (hρ : 0 < ρ) (hge : 550 * ρ ^ 2 ≤ n) :
    k ρ n ≤ 4 :=
  k_le_of_isSumSquaresExcept (theorem_2_1 hρ hge)

end Papers.arxiv_2504_03467
