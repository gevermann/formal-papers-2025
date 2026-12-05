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
# The Case $9 \mid \rho$ (`arXiv:2504.03467v1`)

This module proves that $M(\rho) = 4$ whenever $\rho$ is a positive multiple of $9$, under
standard Lean axioms:

- **3-primitive three-square representations** (`prop_3_4`, `prop_3_4_gcd`,
  `prop_3_4_dvd_three`): every positive sum of three squares has a representation
  $n = a^2 + b^2 + c^2$ with $\gcd(a, b, c, 3) = 1$, proved by an elementary $3$-adic
  orthogonal-matrix lifting argument; in particular, when $3 \mid n$, none of $a, b, c$ is
  divisible by $3$.
- **Ternary reflection avoiding $\pm a_0$** (`prop_3_5_pm`, `prop_3_5`,
  `exists_sum_three_sq_avoid_of_two_mod_three`): when $9 \mid a_0$ with $a_0 \ne 0$,
  $a_1 \equiv 1 \pmod 3$, and $a_2 \equiv 2 \pmod 3$, one of two reflections yields
  $b_0^2 + b_1^2 + b_2^2 = a_0^2 + a_1^2 + a_2^2$ with $\pm a_0 \notin \{b_0, b_1, b_2\}$.
- **Main theorem for $9 \mid \rho$** (`theorem_3_6_four`, `theorem_3_6`): every positive integer
  is a sum of four squares in $S_\rho$, so $M(\rho) = 4$.
-/

public section

namespace Papers.arxiv_2504_03467

/-! ### Elementary Mod-3 Square Lemmas -/

/-- Every integer square is `0` mod `3` when divisible by `3` and `1` mod `3` otherwise. -/
private theorem sq_emod_three (x : ℤ) :
    ((3 : ℤ) ∣ x ∧ x ^ 2 % 3 = 0) ∨ (¬ (3 : ℤ) ∣ x ∧ x ^ 2 % 3 = 1) := by
  have hmod : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  set q : ℤ := x / 3
  have hx : x = 3 * q + x % 3 := (Int.mul_ediv_add_emod x 3).symm
  rcases hmod with h | h | h
  · left
    refine ⟨⟨q, by omega⟩, ?_⟩
    have hsq : x ^ 2 = 3 * (3 * q ^ 2) := by rw [hx, h]; ring
    omega
  · right
    refine ⟨fun ⟨k, hk⟩ ↦ by omega, ?_⟩
    have hsq : x ^ 2 = 3 * (3 * q ^ 2 + 2 * q) + 1 := by rw [hx, h]; ring
    omega
  · right
    refine ⟨fun ⟨k, hk⟩ ↦ by omega, ?_⟩
    have hsq : x ^ 2 = 3 * (3 * q ^ 2 + 4 * q + 1) + 1 := by rw [hx, h]; ring
    omega

/-- Every natural square is `0` mod `3` when divisible by `3` and `1` mod `3` otherwise. -/
private theorem sq_mod_three_nat (x : ℕ) :
    (3 ∣ x ∧ x ^ 2 % 3 = 0) ∨ (¬ 3 ∣ x ∧ x ^ 2 % 3 = 1) := by
  have hmod : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  set q : ℕ := x / 3
  have hx : x = 3 * q + x % 3 := (Nat.div_add_mod x 3).symm
  rcases hmod with h | h | h
  · left
    refine ⟨⟨q, by omega⟩, ?_⟩
    have hsq : x ^ 2 = 3 * (3 * q ^ 2) := by rw [hx, h]; ring
    omega
  · right
    refine ⟨fun ⟨k, hk⟩ ↦ by omega, ?_⟩
    have hsq : x ^ 2 = 3 * (3 * q ^ 2 + 2 * q) + 1 := by rw [hx, h]; ring
    omega
  · right
    refine ⟨fun ⟨k, hk⟩ ↦ by omega, ?_⟩
    have hsq : x ^ 2 = 3 * (3 * q ^ 2 + 4 * q + 1) + 1 := by rw [hx, h]; ring
    omega

/-- If `9 ∣ ρ` and `¬ 3 ∣ x`, then `x.natAbs ≠ ρ`. -/
private theorem natAbs_ne_of_not_dvd_three {ρ : ℕ} {x : ℤ} (h9 : 9 ∣ ρ)
    (hx : ¬ (3 : ℤ) ∣ x) : x.natAbs ≠ ρ := by
  intro heq
  apply hx
  have h3ρ : 3 ∣ ρ := dvd_trans (by decide : 3 ∣ 9) h9
  rw [← heq] at h3ρ
  exact Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr h3ρ)

/-- If `9 ∣ ρ` and `¬ 3 ∣ x`, then `x ≠ ρ`. -/
private theorem nat_ne_of_not_dvd_three {ρ x : ℕ} (h9 : 9 ∣ ρ) (hx : ¬ 3 ∣ x) : x ≠ ρ := by
  intro heq
  exact hx (heq ▸ dvd_trans (by decide : 3 ∣ 9) h9)

/-! ### 3-Primitive Representations as Sums of Three Squares -/

/-- Orthogonal-matrix 3-primitive lifting lemma: if not all of `x, y, z` are divisible by `3`,
then `9 * (x^2 + y^2 + z^2)` is a sum of three squares of integers none of which is divisible
by `3`. -/
theorem exists_sum_three_sq_nine_mul_not_dvd_three {x y z : ℤ}
    (hnot : ¬ ((3 : ℤ) ∣ x ∧ (3 : ℤ) ∣ y ∧ (3 : ℤ) ∣ z)) :
    ∃ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = 9 * (x ^ 2 + y ^ 2 + z ^ 2) ∧
      ¬ (3 : ℤ) ∣ a ∧ ¬ (3 : ℤ) ∣ b ∧ ¬ (3 : ℤ) ∣ c := by
  have hsigns : ∃ sx sy sz : ℤ, sx ^ 2 = 1 ∧ sy ^ 2 = 1 ∧ sz ^ 2 = 1 ∧
      ¬ (3 : ℤ) ∣ (sx * x + sy * y + sz * z) := by
    by_cases hx : (3 : ℤ) ∣ x
    · by_cases hy : (3 : ℤ) ∣ y
      · have hz : ¬ (3 : ℤ) ∣ z := fun hz ↦ hnot ⟨hx, hy, hz⟩
        by_cases h1 : (3 : ℤ) ∣ (x + y + z)
        · refine ⟨1, 1, -1, by decide, by decide, by decide, ?_⟩
          intro ⟨k₂, hk₂⟩
          rcases h1 with ⟨k₁, hk₁⟩
          exact hz ⟨z / 3, by omega⟩
        · exact ⟨1, 1, 1, by decide, by decide, by decide, by simpa using h1⟩
      · by_cases h1 : (3 : ℤ) ∣ (x + y + z)
        · refine ⟨1, -1, 1, by decide, by decide, by decide, ?_⟩
          intro ⟨k₂, hk₂⟩
          rcases h1 with ⟨k₁, hk₁⟩
          exact hy ⟨y / 3, by omega⟩
        · exact ⟨1, 1, 1, by decide, by decide, by decide, by simpa using h1⟩
    · by_cases h1 : (3 : ℤ) ∣ (x + y + z)
      · refine ⟨-1, 1, 1, by decide, by decide, by decide, ?_⟩
        intro ⟨k₂, hk₂⟩
        rcases h1 with ⟨k₁, hk₁⟩
        exact hx ⟨x / 3, by omega⟩
      · exact ⟨1, 1, 1, by decide, by decide, by decide, by simpa using h1⟩
  rcases hsigns with ⟨sx, sy, sz, hsx, hsy, hsz, hsum⟩
  let x' := sx * x
  let y' := sy * y
  let z' := sz * z
  let a := -x' + 2 * y' + 2 * z'
  let b := 2 * x' - y' + 2 * z'
  let c := 2 * x' + 2 * y' - z'
  refine ⟨a, b, c, ?_, ?_, ?_, ?_⟩
  · dsimp only [a, b, c, x', y', z']
    linear_combination 9 * x ^ 2 * hsx + 9 * y ^ 2 * hsy + 9 * z ^ 2 * hsz
  · intro ⟨k, hk⟩
    exact hsum ⟨y' + z' - k, by dsimp only [a, x', y', z'] at hk; linarith⟩
  · intro ⟨k, hk⟩
    exact hsum ⟨x' + z' - k, by dsimp only [b, x', y', z'] at hk; linarith⟩
  · intro ⟨k, hk⟩
    exact hsum ⟨x' + y' - k, by dsimp only [c, x', y', z'] at hk; linarith⟩

/-- Every positive integer representable as a sum of three squares admits a representation
$n = a^2 + b^2 + c^2$ in which at least one of $a, b, c$ is not divisible by $3$. -/
theorem prop_3_4 {n : ℕ} (hn : 0 < n) (h3 : n.IsSumThreeSquares) :
    ∃ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) ∧
      (¬ (3 : ℤ) ∣ a ∨ ¬ (3 : ℤ) ∣ b ∨ ¬ (3 : ℤ) ∣ c) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨x, y, z, hxyz⟩ := (Nat.isSumThreeSquares_iff n).mp h3
    by_cases hall : 3 ∣ x ∧ 3 ∣ y ∧ 3 ∣ z
    · rcases hall with ⟨⟨x', rfl⟩, ⟨y', rfl⟩, ⟨z', rfl⟩⟩
      let m := x' ^ 2 + y' ^ 2 + z' ^ 2
      have hnm : n = 9 * m := by dsimp only [m]; linarith
      have hm_pos : 0 < m := by omega
      have hm_lt : m < n := by omega
      have hm3 : m.IsSumThreeSquares := (Nat.isSumThreeSquares_iff m).mpr ⟨x', y', z', rfl⟩
      obtain ⟨u, v, w, huvw, hnot⟩ := ih m hm_lt hm_pos hm3
      have hnot' : ¬ ((3 : ℤ) ∣ u ∧ (3 : ℤ) ∣ v ∧ (3 : ℤ) ∣ w) := by
        rintro ⟨hu, hv, hw⟩
        rcases hnot with h | h | h <;> exact h ‹_›
      obtain ⟨a, b, c, habc, ha, -, -⟩ := exists_sum_three_sq_nine_mul_not_dvd_three hnot'
      refine ⟨a, b, c, ?_, Or.inl ha⟩
      have hnm_z : (n : ℤ) = 9 * (m : ℤ) := by exact_mod_cast hnm
      linarith
    · refine ⟨(x : ℤ), (y : ℤ), (z : ℤ), by exact_mod_cast hxyz, ?_⟩
      by_cases hx : 3 ∣ x
      · by_cases hy : 3 ∣ y
        · have hz : ¬ 3 ∣ z := fun hz ↦ hall ⟨hx, hy, hz⟩
          exact Or.inr (Or.inr (fun h ↦ hz (Int.ofNat_dvd.mp h)))
        · exact Or.inr (Or.inl (fun h ↦ hy (Int.ofNat_dvd.mp h)))
      · exact Or.inl (fun h ↦ hx (Int.ofNat_dvd.mp h))

/-- GCD-phrased form of 3-primitive three-square representability: every positive sum of three
squares has a representation $n = a^2 + b^2 + c^2$ with $\gcd(a, b, c, 3) = 1$. -/
theorem prop_3_4_gcd {n : ℕ} (hn : 0 < n) (h3 : n.IsSumThreeSquares) :
    ∃ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) ∧
      Int.gcd (Int.gcd a b) (Int.gcd c 3) = 1 := by
  obtain ⟨a, b, c, hsum, hnot⟩ := prop_3_4 hn h3
  refine ⟨a, b, c, hsum, ?_⟩
  set g := Int.gcd (Int.gcd a b) (Int.gcd c 3)
  have hg_ab : (g : ℤ) ∣ (Int.gcd a b : ℤ) := Int.gcd_dvd_left (Int.gcd a b) (Int.gcd c 3)
  have hg_c3z : (g : ℤ) ∣ (Int.gcd c 3 : ℤ) := Int.gcd_dvd_right (Int.gcd a b) (Int.gcd c 3)
  have hg_c3 : g ∣ Int.gcd c 3 := Int.ofNat_dvd.mp hg_c3z
  have hc3_3 : Int.gcd c 3 ∣ 3 := Int.ofNat_dvd.mp (Int.gcd_dvd_right c 3)
  have hg3 : g ∣ 3 := Nat.dvd_trans hg_c3 hc3_3
  have hle : g ≤ 3 := Nat.le_of_dvd (by decide) hg3
  have hpos : 0 < g := Nat.pos_of_dvd_of_pos hg3 (by decide)
  interval_cases g
  · rfl
  · exfalso; exact absurd hg3 (by decide)
  · exfalso
    have h3a : (3 : ℤ) ∣ a := dvd_trans hg_ab (Int.gcd_dvd_left a b)
    have h3b : (3 : ℤ) ∣ b := dvd_trans hg_ab (Int.gcd_dvd_right a b)
    have h3c : (3 : ℤ) ∣ c := dvd_trans hg_c3z (Int.gcd_dvd_left c 3)
    rcases hnot with h | h | h <;> exact h ‹_›

/-- If a positive multiple of $3$ is a sum of three squares, then it is a sum of three squares
of integers none of which is divisible by $3$. -/
theorem prop_3_4_dvd_three {n : ℕ} (hn : 0 < n) (h3 : n.IsSumThreeSquares) (hdvd : 3 ∣ n) :
    ∃ a b c : ℤ, a ^ 2 + b ^ 2 + c ^ 2 = (n : ℤ) ∧
      ¬ (3 : ℤ) ∣ a ∧ ¬ (3 : ℤ) ∣ b ∧ ¬ (3 : ℤ) ∣ c := by
  obtain ⟨a, b, c, hsum, hnot⟩ := prop_3_4 hn h3
  have hn3 : (n : ℤ) % 3 = 0 := by
    rcases hdvd with ⟨k, rfl⟩
    omega
  rcases sq_emod_three a with ⟨ha, ha0⟩ | ⟨ha, ha1⟩ <;>
    rcases sq_emod_three b with ⟨hb, hb0⟩ | ⟨hb, hb1⟩ <;>
    rcases sq_emod_three c with ⟨hc, hc0⟩ | ⟨hc, hc1⟩
  · exfalso
    rcases hnot with h | h | h <;> exact h ‹_›
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨a, b, c, hsum, ha, hb, hc⟩

/-! ### Ternary Reflection Avoiding $\pm a_0$ -/

/-- If $a_0, a_1, a_2$ are integers with $a_0 \ne 0$, $9 \mid a_0$, $a_1 \equiv 1 \pmod 3$, and
$a_2 \equiv 2 \pmod 3$ (so $a_1, a_2 \ne 0$ automatically), then there exist integers
$b_0, b_1, b_2$ with $b_0^2 + b_1^2 + b_2^2 = a_0^2 + a_1^2 + a_2^2$ and
$\pm a_0 \notin \{b_0, b_1, b_2\}$. -/
theorem prop_3_5_pm {a₀ a₁ a₂ : ℤ} (ha₀ : a₀ ≠ 0)
    (hm₀ : (9 : ℤ) ∣ a₀) (hm₁ : a₁ % 3 = 1) (hm₂ : a₂ % 3 = 2) :
    ∃ b₀ b₁ b₂ : ℤ,
      b₀ ^ 2 + b₁ ^ 2 + b₂ ^ 2 = a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 ∧
      (b₀ ≠ a₀ ∧ b₀ ≠ -a₀) ∧ (b₁ ≠ a₀ ∧ b₁ ≠ -a₀) ∧ (b₂ ≠ a₀ ∧ b₂ ≠ -a₀) := by
  obtain ⟨k, rfl⟩ := hm₀
  have hk : k ≠ 0 := fun hk0 ↦ ha₀ (by simp [hk0])
  let A : ℤ := 3 * k
  let m : ℤ := (9 * k + a₁ + a₂) / 3
  have hm : 3 * m = 9 * k + a₁ + a₂ := by omega
  let m' : ℤ := m - 2 * A
  let b₀ : ℤ := 2 * m - 9 * k
  let b₁ : ℤ := 2 * m - a₁
  let b₂ : ℤ := 2 * m - a₂
  by_cases hgood : (b₀ ≠ 9 * k ∧ b₀ ≠ -(9 * k)) ∧
      (b₁ ≠ 9 * k ∧ b₁ ≠ -(9 * k)) ∧ (b₂ ≠ 9 * k ∧ b₂ ≠ -(9 * k))
  · refine ⟨b₀, b₁, b₂, ?_, hgood⟩
    dsimp only [b₀, b₁, b₂]
    linear_combination 4 * m * hm
  · let b₀' : ℤ := 2 * m' + 9 * k
    let b₁' : ℤ := 2 * m' - a₁
    let b₂' : ℤ := 2 * m' - a₂
    refine ⟨b₀', b₁', b₂', ?_, ?_⟩
    · dsimp only [b₀', b₁', b₂', m', A]
      linear_combination 4 * m' * hm
    · have hcase : b₀ = 9 * k ∨ b₀ = -(9 * k) ∨ b₁ = 9 * k ∨ b₁ = -(9 * k) ∨
          b₂ = 9 * k ∨ b₂ = -(9 * k) := by
        tauto
      rcases hcase with h | h | h | h | h | h <;>
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- Absolute-value formulation of the ternary reflection avoiding $\pm a_0$: if $a_0, a_1, a_2$
are integers with $a_0 \ne 0$, $9 \mid a_0$, $a_1 \equiv 1 \pmod 3$, and $a_2 \equiv 2 \pmod 3$,
then there exist integers $b_0, b_1, b_2$ with $b_0^2 + b_1^2 + b_2^2 = a_0^2 + a_1^2 + a_2^2$ and
$|b_i| \ne |a_0|$ for $i = 0, 1, 2$. -/
theorem prop_3_5 {a₀ a₁ a₂ : ℤ} (ha₀ : a₀ ≠ 0)
    (hm₀ : (9 : ℤ) ∣ a₀) (hm₁ : a₁ % 3 = 1) (hm₂ : a₂ % 3 = 2) :
    ∃ b₀ b₁ b₂ : ℤ,
      b₀ ^ 2 + b₁ ^ 2 + b₂ ^ 2 = a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 ∧
      b₀.natAbs ≠ a₀.natAbs ∧ b₁.natAbs ≠ a₀.natAbs ∧ b₂.natAbs ≠ a₀.natAbs := by
  obtain ⟨b₀, b₁, b₂, hsum, ⟨h₀, h₀'⟩, ⟨h₁, h₁'⟩, ⟨h₂, h₂'⟩⟩ :=
    prop_3_5_pm ha₀ hm₀ hm₁ hm₂
  refine ⟨b₀, b₁, b₂, hsum, ?_, ?_, ?_⟩
  · rw [ne_eq, Int.natAbs_eq_natAbs_iff]; exact not_or.mpr ⟨h₀, h₀'⟩
  · rw [ne_eq, Int.natAbs_eq_natAbs_iff]; exact not_or.mpr ⟨h₁, h₁'⟩
  · rw [ne_eq, Int.natAbs_eq_natAbs_iff]; exact not_or.mpr ⟨h₂, h₂'⟩

/-- Convenience wrapper for the ternary reflection: if $\rho > 0$ with $9 \mid \rho$,
$|a| = \rho$, and $3 \nmid b$, $3 \nmid c$, then $a^2 + b^2 + c^2$ is a sum of three squares of
integers whose absolute values all differ from $\rho$. -/
theorem exists_sum_three_sq_avoid_of_two_mod_three {ρ : ℕ} {a b c : ℤ}
    (hρ : 0 < ρ) (h9 : 9 ∣ ρ) (ha : a.natAbs = ρ)
    (hb : ¬ (3 : ℤ) ∣ b) (hc : ¬ (3 : ℤ) ∣ c) :
    ∃ b₀ b₁ b₂ : ℤ,
      b₀ ^ 2 + b₁ ^ 2 + b₂ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 ∧
      b₀.natAbs ≠ ρ ∧ b₁.natAbs ≠ ρ ∧ b₂.natAbs ≠ ρ := by
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, Int.natAbs_zero] at ha
    omega
  have ha9 : (9 : ℤ) ∣ a := by
    rw [← Int.dvd_natAbs, ha]
    exact Int.ofNat_dvd.mpr h9
  let a₁ : ℤ := if b % 3 = 1 then b else -b
  let a₂ : ℤ := if c % 3 = 2 then c else -c
  have hb_mod : b % 3 = 1 ∨ b % 3 = 2 := by
    have : b % 3 ≠ 0 := fun h ↦ hb ⟨b / 3, by omega⟩
    omega
  have hc_mod : c % 3 = 1 ∨ c % 3 = 2 := by
    have : c % 3 ≠ 0 := fun h ↦ hc ⟨c / 3, by omega⟩
    omega
  have hm₁ : a₁ % 3 = 1 := by
    dsimp only [a₁]
    split_ifs with h <;> omega
  have hm₂ : a₂ % 3 = 2 := by
    dsimp only [a₂]
    split_ifs with h <;> omega
  have hsq₁ : a₁ ^ 2 = b ^ 2 := by
    dsimp only [a₁]
    split_ifs <;> ring
  have hsq₂ : a₂ ^ 2 = c ^ 2 := by
    dsimp only [a₂]
    split_ifs <;> ring
  obtain ⟨b₀, b₁, b₂, hsum, h₀, h₁, h₂⟩ := prop_3_5 ha0 ha9 hm₁ hm₂
  refine ⟨b₀, b₁, b₂, ?_, ?_, ?_, ?_⟩
  · linarith
  · rwa [ha] at h₀
  · rwa [ha] at h₁
  · rwa [ha] at h₂

/-! ### Main Theorem for $9 \mid \rho$ -/

/-- If `m` is a sum of three squares with `3 ∣ m`, then `m` is a sum of three squares of integers
whose absolute values avoid any positive multiple `ρ` of `9`. -/
private theorem exists_sum_three_sq_avoid_of_dvd_three {ρ m : ℕ}
    (hρ : 0 < ρ) (h9 : 9 ∣ ρ) (hm3 : m.IsSumThreeSquares) (hdvd : 3 ∣ m) :
    ∃ b₀ b₁ b₂ : ℤ, b₀ ^ 2 + b₁ ^ 2 + b₂ ^ 2 = (m : ℤ) ∧
      b₀.natAbs ≠ ρ ∧ b₁.natAbs ≠ ρ ∧ b₂.natAbs ≠ ρ := by
  by_cases hm0 : m = 0
  · subst hm0
    exact ⟨0, 0, 0, by decide, by simp; omega, by simp; omega, by simp; omega⟩
  · obtain ⟨b₀, b₁, b₂, hsum, h0, h1, h2⟩ := prop_3_4_dvd_three (Nat.pos_of_ne_zero hm0) hm3 hdvd
    exact ⟨b₀, b₁, b₂, hsum, natAbs_ne_of_not_dvd_three h9 h0,
      natAbs_ne_of_not_dvd_three h9 h1, natAbs_ne_of_not_dvd_three h9 h2⟩

/-- If `x^2 + y^2 + z^2 ≡ 2 (mod 3)`, then `x^2 + y^2 + z^2` is a sum of three squares of integers
whose absolute values avoid any positive multiple `ρ` of `9`. -/
private theorem exists_sum_three_sq_avoid_of_sq_sum_mod_three_eq_two {ρ : ℕ} {x y z : ℤ}
    (hρ : 0 < ρ) (h9 : 9 ∣ ρ) (hmod : (x ^ 2 + y ^ 2 + z ^ 2) % 3 = 2) :
    ∃ b₀ b₁ b₂ : ℤ, b₀ ^ 2 + b₁ ^ 2 + b₂ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 ∧
      b₀.natAbs ≠ ρ ∧ b₁.natAbs ≠ ρ ∧ b₂.natAbs ≠ ρ := by
  have ordered : ∀ u v w : ℤ, ¬ (3 : ℤ) ∣ v → ¬ (3 : ℤ) ∣ w →
      ∃ b₀ b₁ b₂ : ℤ, b₀ ^ 2 + b₁ ^ 2 + b₂ ^ 2 = u ^ 2 + v ^ 2 + w ^ 2 ∧
        b₀.natAbs ≠ ρ ∧ b₁.natAbs ≠ ρ ∧ b₂.natAbs ≠ ρ := by
    intro u v w hv hw
    by_cases hu : u.natAbs = ρ
    · exact exists_sum_three_sq_avoid_of_two_mod_three hρ h9 hu hv hw
    · exact ⟨u, v, w, rfl, hu, natAbs_ne_of_not_dvd_three h9 hv,
        natAbs_ne_of_not_dvd_three h9 hw⟩
  rcases sq_emod_three x with ⟨-, hx⟩ | ⟨hx3, hx⟩ <;>
    rcases sq_emod_three y with ⟨-, hy⟩ | ⟨hy3, hy⟩ <;>
    rcases sq_emod_three z with ⟨-, hz⟩ | ⟨hz3, hz⟩
  · omega
  · omega
  · omega
  · exact ordered x y z hy3 hz3
  · omega
  · obtain ⟨b₀, b₁, b₂, hsum, h0, h1, h2⟩ := ordered y x z hx3 hz3
    exact ⟨b₀, b₁, b₂, by linarith, h0, h1, h2⟩
  · obtain ⟨b₀, b₁, b₂, hsum, h0, h1, h2⟩ := ordered z x y hx3 hy3
    exact ⟨b₀, b₁, b₂, by linarith, h0, h1, h2⟩
  · omega

/-- Helper for the `n % 3 = 0` case when one coordinate `w` already differs from `ρ`. -/
private theorem case_zero_of_ne {ρ n : ℕ} (x y z w : ℕ) (hρ : 0 < ρ) (h9 : 9 ∣ ρ)
    (hsum : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n) (hn3 : n % 3 = 0) (hw : w ≠ ρ) :
    IsSumSquaresExcept ρ n 4 := by
  set m := x ^ 2 + y ^ 2 + z ^ 2
  have hm3 : m.IsSumThreeSquares := (Nat.isSumThreeSquares_iff m).mpr ⟨x, y, z, rfl⟩
  rcases sq_mod_three_nat w with ⟨-, hw0⟩ | ⟨-, hw1⟩
  · have hdvd : 3 ∣ m := ⟨m / 3, by omega⟩
    obtain ⟨b₀, b₁, b₂, hb, h0, h1, h2⟩ := exists_sum_three_sq_avoid_of_dvd_three hρ h9 hm3 hdvd
    refine isSumSquaresExcept_four_of_int (d := (w : ℤ)) h0 h1 h2 (by simpa using hw) ?_
    have hmn : (m : ℤ) + (w : ℤ) ^ 2 = (n : ℤ) := by exact_mod_cast hsum
    linarith
  · have hmod : ((x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2) % 3 = 2 := by
      have hm_mod : m % 3 = 2 := by omega
      have hmz : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2 = (m : ℤ) := by
        exact_mod_cast (rfl : x ^ 2 + y ^ 2 + z ^ 2 = m)
      rw [hmz]
      omega
    obtain ⟨b₀, b₁, b₂, hb, h0, h1, h2⟩ :=
      exists_sum_three_sq_avoid_of_sq_sum_mod_three_eq_two hρ h9 hmod
    refine isSumSquaresExcept_four_of_int (d := (w : ℤ)) h0 h1 h2 (by simpa using hw) ?_
    have hmn : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2 + (w : ℤ) ^ 2 = (n : ℤ) := by
      exact_mod_cast hsum
    linarith

/-- Helper for the `n % 3 = 1` case when one coordinate `w` is not divisible by `3`. -/
private theorem case_one_of_not_dvd {ρ n : ℕ} (x y z w : ℕ) (hρ : 0 < ρ) (h9 : 9 ∣ ρ)
    (hsum : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n) (hn3 : n % 3 = 1) (hw : ¬ 3 ∣ w) :
    IsSumSquaresExcept ρ n 4 := by
  set m := x ^ 2 + y ^ 2 + z ^ 2
  have hm3 : m.IsSumThreeSquares := (Nat.isSumThreeSquares_iff m).mpr ⟨x, y, z, rfl⟩
  have hw1 : w ^ 2 % 3 = 1 := by
    rcases sq_mod_three_nat w with ⟨hd, -⟩ | ⟨-, h1⟩
    · exact absurd hd hw
    · exact h1
  have hdvd : 3 ∣ m := ⟨m / 3, by omega⟩
  obtain ⟨b₀, b₁, b₂, hb, h0, h1, h2⟩ := exists_sum_three_sq_avoid_of_dvd_three hρ h9 hm3 hdvd
  refine isSumSquaresExcept_four_of_int (d := (w : ℤ)) h0 h1 h2
    (by simpa using nat_ne_of_not_dvd_three h9 hw) ?_
  have hmn : (m : ℤ) + (w : ℤ) ^ 2 = (n : ℤ) := by exact_mod_cast hsum
  linarith

/-- Helper for the `n % 3 = 2` case with coordinates ordered so `3 ∣ x`, `¬ 3 ∣ z`,
and `¬ 3 ∣ w`. -/
private theorem case_two_ordered {ρ n : ℕ} (x y z w : ℕ) (hρ : 0 < ρ) (h9 : 9 ∣ ρ)
    (hsum : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n)
    (hx3 : 3 ∣ x) (hz3 : ¬ 3 ∣ z) (hw3 : ¬ 3 ∣ w) :
    IsSumSquaresExcept ρ n 4 := by
  have hz_ne : z ≠ ρ := nat_ne_of_not_dvd_three h9 hz3
  have hw_ne : w ≠ ρ := nat_ne_of_not_dvd_three h9 hw3
  have hz3' : ¬ (3 : ℤ) ∣ (z : ℤ) := fun h ↦ hz3 (Int.ofNat_dvd.mp h)
  have hw3' : ¬ (3 : ℤ) ∣ (w : ℤ) := fun h ↦ hw3 (Int.ofNat_dvd.mp h)
  have hsum_z : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2 + (w : ℤ) ^ 2 = (n : ℤ) := by
    exact_mod_cast hsum
  by_cases hxρ : x = ρ
  · by_cases hyρ : y = ρ
    · obtain ⟨a', c', d', h1, ha', hc', hd'⟩ :=
        exists_sum_three_sq_avoid_of_two_mod_three hρ h9 (a := (x : ℤ))
          (by simpa using hxρ) hz3' hw3'
      have hmod2 : (a' ^ 2 + c' ^ 2 + d' ^ 2) % 3 = 2 := by
        have hx0 : (x : ℤ) ^ 2 % 3 = 0 := by
          rcases hx3 with ⟨k, rfl⟩
          have : ((3 * k : ℕ) : ℤ) ^ 2 = 3 * (3 * (k : ℤ) ^ 2) := by push_cast; ring
          omega
        have hz1 : (z : ℤ) ^ 2 % 3 = 1 := by
          rcases sq_emod_three (z : ℤ) with ⟨h, -⟩ | ⟨-, h⟩
          · exact absurd h hz3'
          · exact h
        have hw1 : (w : ℤ) ^ 2 % 3 = 1 := by
          rcases sq_emod_three (w : ℤ) with ⟨h, -⟩ | ⟨-, h⟩
          · exact absurd h hw3'
          · exact h
        omega
      have step : ∀ u v t : ℤ, u ^ 2 + v ^ 2 + t ^ 2 = a' ^ 2 + c' ^ 2 + d' ^ 2 →
          u.natAbs ≠ ρ → ¬ (3 : ℤ) ∣ v → ¬ (3 : ℤ) ∣ t → IsSumSquaresExcept ρ n 4 := by
        intro u v t huvt hu hv ht
        obtain ⟨b', c'', d'', h2, hb', hc'', hd''⟩ :=
          exists_sum_three_sq_avoid_of_two_mod_three hρ h9 (a := (y : ℤ))
            (by simpa using hyρ) hv ht
        exact isSumSquaresExcept_four_of_int hu hb' hc'' hd'' (by linarith)
      rcases sq_emod_three a' with ⟨-, ha0⟩ | ⟨ha3, ha1⟩ <;>
        rcases sq_emod_three c' with ⟨-, hc0⟩ | ⟨hc3, hc1⟩ <;>
        rcases sq_emod_three d' with ⟨-, hd0⟩ | ⟨hd3, hd1⟩
      · omega
      · omega
      · omega
      · exact step a' c' d' rfl ha' hc3 hd3
      · omega
      · exact step c' a' d' (by ring) hc' ha3 hd3
      · exact step d' a' c' (by ring) hd' ha3 hc3
      · omega
    · obtain ⟨a', c', d', h1, ha', hc', hd'⟩ :=
        exists_sum_three_sq_avoid_of_two_mod_three hρ h9 (a := (x : ℤ))
          (by simpa using hxρ) hz3' hw3'
      exact isSumSquaresExcept_four_of_int (b := (y : ℤ)) ha' (by simpa using hyρ) hc' hd'
        (by linarith)
  · by_cases hyρ : y = ρ
    · obtain ⟨b', c', d', h1, hb', hc', hd'⟩ :=
        exists_sum_three_sq_avoid_of_two_mod_three hρ h9 (a := (y : ℤ))
          (by simpa using hyρ) hz3' hw3'
      exact isSumSquaresExcept_four_of_int (a := (x : ℤ)) (by simpa using hxρ) hb' hc' hd'
        (by linarith)
    · exact isSumSquaresExcept_four_iff.mpr ⟨x, y, z, w, hxρ, hyρ, hz_ne, hw_ne, hsum⟩

/-- Every natural number $n$ is a sum of four squares in $S_\rho$ whenever $\rho > 0$ and
$9 \mid \rho$. -/
private theorem isSumSquaresExcept_four_of_nine_dvd {ρ n : ℕ} (hρ : 0 < ρ) (h9 : 9 ∣ ρ) :
    IsSumSquaresExcept ρ n 4 := by
  obtain ⟨a, b, c, d, hsum⟩ := Nat.sum_four_squares n
  have hn_mod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hn_mod with hn0 | hn1 | hn2
  · by_cases ha : a = ρ
    · by_cases hb : b = ρ
      · by_cases hc : c = ρ
        · by_cases hd : d = ρ
          · rw [ha, hb, hc, hd] at hsum
            exact isSumSquaresExcept_four_iff.mpr
              ⟨2 * ρ, 0, 0, 0, by omega, by omega, by omega, by omega, by linarith⟩
          · exact case_zero_of_ne a b c d hρ h9 hsum hn0 hd
        · exact case_zero_of_ne a b d c hρ h9 (by linarith) hn0 hc
      · exact case_zero_of_ne a c d b hρ h9 (by linarith) hn0 hb
    · exact case_zero_of_ne b c d a hρ h9 (by linarith) hn0 ha
  · rcases sq_mod_three_nat a with ⟨-, ha⟩ | ⟨ha3, -⟩
    · rcases sq_mod_three_nat b with ⟨-, hb⟩ | ⟨hb3, -⟩
      · rcases sq_mod_three_nat c with ⟨-, hc⟩ | ⟨hc3, -⟩
        · rcases sq_mod_three_nat d with ⟨-, hd⟩ | ⟨hd3, -⟩
          · omega
          · exact case_one_of_not_dvd a b c d hρ h9 hsum hn1 hd3
        · exact case_one_of_not_dvd a b d c hρ h9 (by linarith) hn1 hc3
      · exact case_one_of_not_dvd a c d b hρ h9 (by linarith) hn1 hb3
    · exact case_one_of_not_dvd b c d a hρ h9 (by linarith) hn1 ha3
  · rcases sq_mod_three_nat a with ⟨ha3, ha⟩ | ⟨ha3, ha⟩ <;>
      rcases sq_mod_three_nat b with ⟨hb3, hb⟩ | ⟨hb3, hb⟩ <;>
      rcases sq_mod_three_nat c with ⟨hc3, hc⟩ | ⟨hc3, hc⟩ <;>
      rcases sq_mod_three_nat d with ⟨hd3, hd⟩ | ⟨hd3, hd⟩
    · omega
    · omega
    · omega
    · exact case_two_ordered a b c d hρ h9 hsum ha3 hc3 hd3
    · omega
    · exact case_two_ordered a c b d hρ h9 (by linarith) ha3 hb3 hd3
    · exact case_two_ordered a d b c hρ h9 (by linarith) ha3 hb3 hc3
    · omega
    · omega
    · exact case_two_ordered b c a d hρ h9 (by linarith) hb3 ha3 hd3
    · exact case_two_ordered b d a c hρ h9 (by linarith) hb3 ha3 hc3
    · omega
    · exact case_two_ordered c d a b hρ h9 (by linarith) hc3 ha3 hb3
    · omega
    · omega
    · omega

/-- Every natural number $n$ is a sum of four squares in $S_\rho$ whenever $\rho > 0$ and
$9 \mid \rho$. -/
theorem theorem_3_6_four {ρ n : ℕ} (hρ : 0 < ρ) (h9 : 9 ∣ ρ) :
    IsSumSquaresExcept ρ n 4 :=
  isSumSquaresExcept_four_of_nine_dvd hρ h9

/-- If $\rho$ is a positive multiple of $9$, then $M(\rho) = 4$. -/
theorem theorem_3_6 {ρ : ℕ} (hρ : 0 < ρ) (h9 : 9 ∣ ρ) : M ρ = 4 :=
  M_eq_four_of_forall_four (by have := Nat.le_of_dvd hρ h9; omega)
    fun _ _ ↦ theorem_3_6_four hρ h9

end Papers.arxiv_2504_03467
