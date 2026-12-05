module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild, "New
   orientable sequences", arXiv:2507.02526, https://arxiv.org/abs/2507.02526, DOI:
   https://doi.org/10.1007/s00236-026-00528-z. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02526.ExcludedEdgeIntersections
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Orientable Sequence Period Upper Bounds (Theorem 2.22)

Closed-form upper bounds across all ten $(n, k)$-parity regimes for the period $m$ of any $k$-ary
orientable sequence of order $n$ (`arXiv:2507.02526v1`, Chris J. Mitchell and Peter R. Wild,
*New orientable sequences*, Lean with standard axioms):

1. **Computable period bound (`osPeriodBoundNum`, `osPeriodBound`)**:
   explicit formula for all ten cases ($n = 2, 3, 4$ and $n \ge 5$ split by parities of $n$ and
   $k$), with exact integer cast `intCast_osPeriodBoundNum`, parity proof
   `even_osPeriodBoundNum`, and division identity `two_mul_osPeriodBound`.
2. **Main period upper bound (`period_le_osPeriodBound`, `os_period_upper_bound`)**:
   proof of Theorem 2.22 for every
   `IsOrientableSequence k n m S`, plus impossibility corollaries for binary sequences of order
   $2$ and $3$ (`not_exists_isOrientableSequence_two_two`,
   `not_exists_isOrientableSequence_two_three`).
3. **Numerical Table 1 verification (`table1_bounds_verified`)**:
   machine-checked agreement across all 56 entries ($2 \le n \le 9$, $2 \le k \le 8$) of
   `table:new_OS_periods_bounds`.

## Main declarations

- `osPeriodBoundNum`, `osPeriodBound`, `even_osPeriodBoundNum`, `two_mul_osPeriodBound`,
  `osPeriodBound_cast_rat`
- `two_mul_period_le_osPeriodBoundNum`, `period_le_osPeriodBound`, `os_period_upper_bound`
- `not_exists_isOrientableSequence_two_two`, `not_exists_isOrientableSequence_two_three`
- `table1Row`, `table1_bounds_verified`

## Source correspondence

Formalizes Section 2.7 (`\label{theorem:OS_bound_4}`, Theorem 2.22, lines 643–780) and Section 2.8
(`table:new_OS_periods_bounds`, Table 1, lines 781–813) of `arXiv:2507.02526`
(`Orientable_tuple_construction_250703_w_bbl.tex`, `arXiv:2507.02526v1`).

## Formalization notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2507_02526

/-! ### 1. Closed-Form Numerator, Truncation-Free Casts, and Parity -/

section BoundDefinitions

/-- Doubled upper bound `osPeriodBoundNum k n` for the period of a `k`-ary orientable sequence of
order `n` (`2 ≤ k`, `2 ≤ n`) across all ten `(n, k)`-parity cases. -/
def osPeriodBoundNum (k n : ℕ) : ℕ :=
  if n = 2 then
    if k % 2 = 1 then k ^ 2 - k else k ^ 2 - 2 * k
  else if n = 3 then
    if k % 2 = 1 then k ^ 3 - k ^ 2 else k ^ 3 - k ^ 2 - 2 * k
  else if n = 4 then
    if k % 2 = 1 then k ^ 4 + 2 * k - 3 * k ^ 2 else k ^ 4 - 2 * k ^ 2
  else if n % 2 = 1 then
    if k % 2 = 1 then
      k ^ n + k ^ 3 + 3 * k ^ 2 - 3 * k ^ ((n + 1) / 2) - 2 * k ^ ((n - 1) / 2)
    else
      k ^ n + k ^ 3 + k ^ 2 - 3 * k ^ ((n + 1) / 2) - 2 * k
  else
    if k % 2 = 1 then
      k ^ n + 4 * k ^ 2 - 5 * k ^ (n / 2)
    else
      k ^ n + k ^ 2 - 3 * k ^ (n / 2) - k

/-- Period upper bound `osPeriodBound k n = osPeriodBoundNum k n / 2` for a `k`-ary orientable
sequence of order `n`. -/
def osPeriodBound (k n : ℕ) : ℕ := osPeriodBoundNum k n / 2

private lemma pow_ge_mul_sq {k a : ℕ} (hk : 2 ≤ k) (ha : 2 ≤ a) : k ^ 2 ≤ k ^ a :=
  Nat.pow_le_pow_right (by omega) ha

private lemma pow_split_five_le_odd {k n : ℕ} (hk : 2 ≤ k) (hn : 5 ≤ n) (hodd : Odd n) :
    3 * k ^ ((n + 1) / 2) + 2 * k ^ ((n - 1) / 2) ≤ k ^ n := by
  obtain ⟨r, rfl⟩ := hodd
  have hr2 : 2 ≤ r := by omega
  have hpow_r : 4 ≤ k ^ r := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ k ^ 2 := Nat.pow_le_pow_left hk 2
      _ ≤ k ^ r := Nat.pow_le_pow_right (by omega) hr2
  have h1 : (2 * r + 1 + 1) / 2 = r + 1 := by omega
  have h2 : (2 * r + 1 - 1) / 2 = r := by omega
  have hmul : k ^ (2 * r + 1) = k ^ r * k ^ (r + 1) := by
    rw [← pow_add]; congr 1; omega
  have h2b : 2 * k ^ r ≤ k ^ (r + 1) := by
    rw [pow_succ']; exact Nat.mul_le_mul_right _ hk
  have h4 : 4 * k ^ (r + 1) ≤ k ^ (2 * r + 1) := by
    rw [hmul]; exact Nat.mul_le_mul_right _ hpow_r
  rw [h1, h2]
  omega

private lemma pow_split_five_le_even {k n : ℕ} (hk : 2 ≤ k) (hn : 5 ≤ n) (heven : Even n) :
    5 * k ^ (n / 2) ≤ k ^ n := by
  obtain ⟨r, rfl⟩ := heven
  have hr3 : 3 ≤ r := by omega
  have hpow_r : 5 ≤ k ^ r := by
    calc 5 ≤ 8 := by decide
      _ = 2 ^ 3 := by norm_num
      _ ≤ k ^ 3 := Nat.pow_le_pow_left hk 3
      _ ≤ k ^ r := Nat.pow_le_pow_right (by omega) hr3
  have hdiv : (r + r) / 2 = r := by omega
  have hmul : k ^ (r + r) = k ^ r * k ^ r := by rw [← pow_add]
  rw [hdiv, hmul]
  exact Nat.mul_le_mul_right _ hpow_r

/-- Exact integer identity for `(osPeriodBoundNum k n : ℤ)` when `2 ≤ k` and `2 ≤ n` (no
`ℕ`-subtraction truncation occurs in any branch). -/
theorem intCast_osPeriodBoundNum {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) :
    (osPeriodBoundNum k n : ℤ) =
      if n = 2 then
        if Odd k then (k : ℤ) ^ 2 - k else (k : ℤ) ^ 2 - 2 * k
      else if n = 3 then
        if Odd k then (k : ℤ) ^ 3 - k ^ 2 else (k : ℤ) ^ 3 - k ^ 2 - 2 * k
      else if n = 4 then
        if Odd k then (k : ℤ) ^ 4 - 3 * k ^ 2 + 2 * k else (k : ℤ) ^ 4 - 2 * k ^ 2
      else if Odd n then
        if Odd k then
          (k : ℤ) ^ n - 3 * k ^ ((n + 1) / 2) - 2 * k ^ ((n - 1) / 2) + k ^ 3 + 3 * k ^ 2
        else
          (k : ℤ) ^ n - 3 * k ^ ((n + 1) / 2) + k ^ 3 + k ^ 2 - 2 * k
      else
        if Odd k then
          (k : ℤ) ^ n - 5 * k ^ (n / 2) + 4 * k ^ 2
        else
          (k : ℤ) ^ n - 3 * k ^ (n / 2) + k ^ 2 - k := by
  have hk_odd_iff : k % 2 = 1 ↔ Odd k := by
    constructor
    · intro h; exact ⟨k / 2, by omega⟩
    · rintro ⟨q, rfl⟩; omega
  have hn_odd_iff : n % 2 = 1 ↔ Odd n := by
    constructor
    · intro h; exact ⟨n / 2, by omega⟩
    · rintro ⟨q, rfl⟩; omega
  dsimp only [osPeriodBoundNum]
  simp only [hk_odd_iff, hn_odd_iff]
  have hk2_4 : 4 ≤ k ^ 2 := by nlinarith
  have hk4_sq : k ^ 4 = k ^ 2 * k ^ 2 := by ring
  split_ifs with h2 hodd_k2 h3 hodd_k3 h4 hodd_k4 hodd_n hodd_kn hodd_ke
  · have hle : k ≤ k ^ 2 := by nlinarith
    rw [Nat.cast_sub hle]; push_cast; ring
  · have hle : 2 * k ≤ k ^ 2 := by nlinarith
    rw [Nat.cast_sub hle]; push_cast; ring
  · have hle : k ^ 2 ≤ k ^ 3 := by nlinarith
    rw [Nat.cast_sub hle]; push_cast; ring
  · have hle1 : k ^ 2 ≤ k ^ 3 := by nlinarith
    have hle2 : 2 * k ≤ k ^ 3 - k ^ 2 := by
      have : k ^ 2 + 2 * k ≤ k ^ 3 := by nlinarith
      omega
    rw [Nat.cast_sub hle2, Nat.cast_sub hle1]; push_cast; ring
  · have hle : 3 * k ^ 2 ≤ k ^ 4 + 2 * k := by nlinarith
    rw [Nat.cast_sub hle]; push_cast; ring
  · have hle : 2 * k ^ 2 ≤ k ^ 4 := by nlinarith
    rw [Nat.cast_sub hle]; push_cast; ring
  · have hn5 : 5 ≤ n := by omega
    have hs := pow_split_five_le_odd hk hn5 hodd_n
    have hle1 : 3 * k ^ ((n + 1) / 2) ≤ k ^ n + k ^ 3 + 3 * k ^ 2 := by omega
    have hle2 : 2 * k ^ ((n - 1) / 2) ≤ k ^ n + k ^ 3 + 3 * k ^ 2 - 3 * k ^ ((n + 1) / 2) := by
      omega
    rw [Nat.cast_sub hle2, Nat.cast_sub hle1]; push_cast; ring
  · have hn5 : 5 ≤ n := by omega
    have hs := pow_split_five_le_odd hk hn5 hodd_n
    have hk_le : k ≤ k ^ ((n - 1) / 2) :=
      Nat.le_self_pow (by omega : (n - 1) / 2 ≠ 0) k
    have hle1 : 3 * k ^ ((n + 1) / 2) ≤ k ^ n + k ^ 3 + k ^ 2 := by omega
    have hle2 : 2 * k ≤ k ^ n + k ^ 3 + k ^ 2 - 3 * k ^ ((n + 1) / 2) := by omega
    rw [Nat.cast_sub hle2, Nat.cast_sub hle1]; push_cast; ring
  · have hn5 : 5 ≤ n := by omega
    have heven_n : Even n := Nat.not_odd_iff_even.mp hodd_n
    have hs := pow_split_five_le_even hk hn5 heven_n
    have hle : 5 * k ^ (n / 2) ≤ k ^ n + 4 * k ^ 2 := by omega
    rw [Nat.cast_sub hle]; push_cast; ring
  · have hn5 : 5 ≤ n := by omega
    have heven_n : Even n := Nat.not_odd_iff_even.mp hodd_n
    have hs := pow_split_five_le_even hk hn5 heven_n
    have hk_le : k ≤ k ^ (n / 2) := Nat.le_self_pow (by omega : n / 2 ≠ 0) k
    have hle1 : 3 * k ^ (n / 2) ≤ k ^ n + k ^ 2 := by omega
    have hle2 : k ≤ k ^ n + k ^ 2 - 3 * k ^ (n / 2) := by omega
    rw [Nat.cast_sub hle2, Nat.cast_sub hle1]; push_cast; ring

/-- For all `2 ≤ k` and `2 ≤ n`, `osPeriodBoundNum k n` is even. -/
theorem even_osPeriodBoundNum {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) :
    Even (osPeriodBoundNum k n) := by
  rw [← Int.even_natCast, intCast_osPeriodBoundNum hk hn]
  have hcast_even : Even k → Even (k : ℤ) := fun ⟨q, hq⟩ ↦ ⟨q, by omega⟩
  have hcast_odd : Odd k → Odd (k : ℤ) := fun ⟨q, hq⟩ ↦ ⟨q, by omega⟩
  have hpow_even : ∀ a : ℕ, 1 ≤ a → Even k → Even ((k : ℤ) ^ a) := fun a ha hke ↦
    Even.pow_of_ne_zero (hcast_even hke) (by omega)
  have hpow_odd : ∀ a : ℕ, Odd k → Odd ((k : ℤ) ^ a) := fun a hko ↦
    Odd.pow (hcast_odd hko)
  split_ifs with h2 hok2 h3 hok3 h4 hok4 hon hokn hoke
  · exact (hpow_odd 2 hok2).sub_odd (hcast_odd hok2)
  · have hke := Nat.not_odd_iff_even.mp hok2
    exact (hpow_even 2 (by omega) hke).sub (by simp)
  · exact (hpow_odd 3 hok3).sub_odd (hpow_odd 2 hok3)
  · have hke := Nat.not_odd_iff_even.mp hok3
    exact ((hpow_even 3 (by omega) hke).sub (hpow_even 2 (by omega) hke)).sub (by simp)
  · exact ((hpow_odd 4 hok4).sub_odd ((by decide : Odd (3 : ℤ)).mul (hpow_odd 2 hok4))).add
      (by simp)
  · have hke := Nat.not_odd_iff_even.mp hok4
    exact (hpow_even 4 (by omega) hke).sub (Even.mul_left (hpow_even 2 (by omega) hke) 2)
  · have h1 := (hpow_odd n hokn).sub_odd
      ((by decide : Odd (3 : ℤ)).mul (hpow_odd ((n + 1) / 2) hokn))
    have h2' := h1.sub (Even.mul_right (by decide : Even (2 : ℤ)) ((k : ℤ) ^ ((n - 1) / 2)))
    have h3' := h2'.add_odd (hpow_odd 3 hokn)
    exact h3'.add_odd ((by decide : Odd (3 : ℤ)).mul (hpow_odd 2 hokn))
  · have hke := Nat.not_odd_iff_even.mp hokn
    have hn1 : 1 ≤ n := by omega
    have hnh : 1 ≤ (n + 1) / 2 := by omega
    have he1 := (hpow_even n hn1 hke).sub
      (Even.mul_left (hpow_even ((n + 1) / 2) hnh hke) 3)
    have he2 := (he1.add (hpow_even 3 (by omega) hke)).add (hpow_even 2 (by omega) hke)
    exact he2.sub (by simp)
  · have h1 := (hpow_odd n hoke).sub_odd
      ((by decide : Odd (5 : ℤ)).mul (hpow_odd (n / 2) hoke))
    exact h1.add (Even.mul_right (by decide : Even (4 : ℤ)) ((k : ℤ) ^ 2))
  · have hke := Nat.not_odd_iff_even.mp hoke
    have hn1 : 1 ≤ n := by omega
    have hnh : 1 ≤ n / 2 := by omega
    have he1 := (hpow_even n hn1 hke).sub
      (Even.mul_left (hpow_even (n / 2) hnh hke) 3)
    exact (he1.add (hpow_even 2 (by omega) hke)).sub (hcast_even hke)

/-- Exact identity `2 * osPeriodBound k n = osPeriodBoundNum k n` for `2 ≤ k`, `2 ≤ n`. -/
theorem two_mul_osPeriodBound {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) :
    2 * osPeriodBound k n = osPeriodBoundNum k n := by
  obtain ⟨q, hq⟩ := even_osPeriodBoundNum hk hn
  dsimp only [osPeriodBound]; omega

/-- Rational identity `(osPeriodBound k n : ℚ) = (osPeriodBoundNum k n : ℚ) / 2`. -/
theorem osPeriodBound_cast_rat {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) :
    (osPeriodBound k n : ℚ) = (osPeriodBoundNum k n : ℚ) / 2 := by
  have h : ((2 * osPeriodBound k n : ℕ) : ℚ) = (osPeriodBoundNum k n : ℚ) := by
    exact_mod_cast two_mul_osPeriodBound hk hn
  push_cast at h; linarith

end BoundDefinitions

/-! ### 2. Proof of Theorem 2.22 Across All Ten Cases -/

section UpperBoundProofs

private lemma two_mul_period_le_osPeriodBoundNum_five_le {k n m : ℕ} {S : ℤ → ZMod k}
    (hS : IsOrientableSequence k n m S) (hn5 : 5 ≤ n) :
    (2 : ℤ) * m ≤
      if Odd n then
        if Odd k then
          (k : ℤ) ^ n - 3 * k ^ ((n + 1) / 2) - 2 * k ^ ((n - 1) / 2) + k ^ 3 + 3 * k ^ 2
        else
          (k : ℤ) ^ n - 3 * k ^ ((n + 1) / 2) + k ^ 3 + k ^ 2 - 2 * k
      else
        if Odd k then
          (k : ℤ) ^ n - 5 * k ^ (n / 2) + 4 * k ^ 2
        else
          (k : ℤ) ^ n - 3 * k ^ (n / 2) + k ^ 2 - k := by
  have : NeZero k := hS.isWindowSequence.neZero_k
  have hk2 := hS.isWindowSequence.two_le_k
  have hbound := sequenceSubgraph_arcCount_le_general hS
  rw [arcCount_sequenceSubgraph hS, nat_ceil_div_two n,
    card_excludedOutUnequal hS (by omega), card_excludedInUnequal hS (by omega),
    card_excludedOutParity hS, card_excludedInParity hS] at hbound
  by_cases hon : Odd n
  · have hle_u : k ^ 2 ≤ k ^ ((n + 1) / 2) := pow_ge_mul_sq hk2 (by omega)
    have hle_p : k ≤ k ^ (n / 2) := Nat.le_self_pow (by omega : n / 2 ≠ 0) k
    have hsub : n / 2 = (n - 1) / 2 := by obtain ⟨r, rfl⟩ := hon; omega
    have hUI_le : (#(excludedOutUnequal hS ∩ excludedInUnequal hS) : ℤ) ≤
        (k : ℤ) ^ 3 - k ^ 2 := by
      have hle_nat := card_inter_excludedOutUnequal_excludedInUnequal_of_odd hS hn5 hon
      have h1 : k ^ 2 ≤ k ^ 3 := pow_ge_mul_sq hk2 (by decide)
      have hz : (#(excludedOutUnequal hS ∩ excludedInUnequal hS) : ℤ) ≤
          ((k ^ 3 - k ^ 2 : ℕ) : ℤ) := by exact_mod_cast hle_nat
      rw [Nat.cast_sub h1] at hz; push_cast at hz; exact hz
    by_cases hok : Odd k
    · have hne : ¬ Even k := Nat.not_even_iff_odd.mpr hok
      have hUP_le : (#(excludedOutUnequal hS ∩ excludedInParity hS) : ℤ) ≤
          (k : ℤ) ^ 2 - k := by
        have hle_nat := card_inter_excludedOutUnequal_excludedInParity_le hS hn5
        have hz : (#(excludedOutUnequal hS ∩ excludedInParity hS) : ℤ) ≤
            ((k * (k - 1) : ℕ) : ℤ) := by exact_mod_cast hle_nat
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k)] at hz
        push_cast at hz; linarith
      have hPU_le : (#(excludedOutParity hS ∩ excludedInUnequal hS) : ℤ) ≤
          (k : ℤ) ^ 2 - k := by
        have hle_nat := card_inter_excludedOutParity_excludedInUnequal_of_odd_k hS hn5 hok
        have hz : (#(excludedOutParity hS ∩ excludedInUnequal hS) : ℤ) ≤
            ((k * (k - 1) : ℕ) : ℤ) := by exact_mod_cast hle_nat
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k)] at hz
        push_cast at hz; linarith
      have hPP_0 := card_inter_excludedOutParity_excludedInParity_of_odd_n hS hn5 hon hok
      simp only [hon, hok, hne, ↓reduceIte, hPP_0, Nat.cast_zero, add_zero] at hbound ⊢
      rw [Nat.cast_sub hle_u, Nat.cast_sub hle_p, hsub] at hbound
      push_cast at hbound ⊢; linarith
    · have hke : Even k := Nat.not_odd_iff_even.mp hok
      have hUP_0 := card_inter_excludedOutUnequal_excludedInParity_of_even_k hS (by omega) hke
      have hPU_0 := card_inter_excludedOutParity_excludedInUnequal_of_even_k hS (by omega) hke
      have hPP_0 := card_inter_excludedOutParity_excludedInParity_of_even_k hS (by omega) hke
      simp only [hon, hok, hke, ↓reduceIte, hUP_0, hPU_0, hPP_0, Nat.cast_zero,
        add_zero] at hbound ⊢
      rw [Nat.cast_sub hle_u] at hbound
      push_cast at hbound ⊢; linarith
  · have heven_n : Even n := Nat.not_odd_iff_even.mp hon
    have hk_le : k ≤ k ^ (n / 2) := Nat.le_self_pow (by omega : n / 2 ≠ 0) k
    have hdiv_eq : (n + 1) / 2 = n / 2 := by obtain ⟨r, rfl⟩ := heven_n; omega
    have hUI_le : (#(excludedOutUnequal hS ∩ excludedInUnequal hS) : ℤ) ≤
        (k : ℤ) ^ 2 - k := by
      have hle_nat := card_inter_excludedOutUnequal_excludedInUnequal_of_even hS hn5 heven_n
      have hz : (#(excludedOutUnequal hS ∩ excludedInUnequal hS) : ℤ) ≤
          ((k * (k - 1) : ℕ) : ℤ) := by exact_mod_cast hle_nat
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k)] at hz
      push_cast at hz; linarith
    by_cases hok : Odd k
    · have hne : ¬ Even k := Nat.not_even_iff_odd.mpr hok
      have hUP_le : (#(excludedOutUnequal hS ∩ excludedInParity hS) : ℤ) ≤
          (k : ℤ) ^ 2 - k := by
        have hle_nat := card_inter_excludedOutUnequal_excludedInParity_le hS hn5
        have hz : (#(excludedOutUnequal hS ∩ excludedInParity hS) : ℤ) ≤
            ((k * (k - 1) : ℕ) : ℤ) := by exact_mod_cast hle_nat
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k)] at hz
        push_cast at hz; linarith
      have hPU_le : (#(excludedOutParity hS ∩ excludedInUnequal hS) : ℤ) ≤
          (k : ℤ) ^ 2 - k := by
        have hle_nat := card_inter_excludedOutParity_excludedInUnequal_of_odd_k hS hn5 hok
        have hz : (#(excludedOutParity hS ∩ excludedInUnequal hS) : ℤ) ≤
            ((k * (k - 1) : ℕ) : ℤ) := by exact_mod_cast hle_nat
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k)] at hz
        push_cast at hz; linarith
      have hPP_le : (#(excludedOutParity hS ∩ excludedInParity hS) : ℤ) ≤
          (k : ℤ) ^ 2 - k := by
        have hle_nat :=
          card_inter_excludedOutParity_excludedInParity_of_even_n_odd_k hS hn5 heven_n hok
        have hz : (#(excludedOutParity hS ∩ excludedInParity hS) : ℤ) ≤
            ((k * (k - 1) : ℕ) : ℤ) := by exact_mod_cast hle_nat
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k)] at hz
        push_cast at hz; linarith
      simp only [hon, hok, hne, ↓reduceIte, hdiv_eq] at hbound ⊢
      rw [Nat.cast_sub hk_le] at hbound
      push_cast at hbound ⊢; linarith
    · have hke : Even k := Nat.not_odd_iff_even.mp hok
      have hUP_0 := card_inter_excludedOutUnequal_excludedInParity_of_even_k hS (by omega) hke
      have hPU_0 := card_inter_excludedOutParity_excludedInUnequal_of_even_k hS (by omega) hke
      have hPP_0 := card_inter_excludedOutParity_excludedInParity_of_even_k hS (by omega) hke
      simp only [hon, hok, hke, ↓reduceIte, hdiv_eq, hUP_0, hPU_0, hPP_0, Nat.cast_zero,
        add_zero] at hbound ⊢
      rw [Nat.cast_sub hk_le] at hbound
      push_cast at hbound ⊢; linarith

/-- Main doubled integer bound: `2 * m ≤ osPeriodBoundNum k n` for any
`IsOrientableSequence k n m S`. -/
theorem two_mul_period_le_osPeriodBoundNum {k n m : ℕ} {S : ℤ → ZMod k}
    (hS : IsOrientableSequence k n m S) :
    (2 : ℤ) * m ≤ osPeriodBoundNum k n := by
  have : NeZero k := hS.isWindowSequence.neZero_k
  have hk2 := hS.isWindowSequence.two_le_k
  have hn2 := hS.isWindowSequence.two_le_n
  rw [intCast_osPeriodBoundNum hk2 hn2]
  by_cases h2 : n = 2
  · subst h2
    have hbound := sequenceSubgraph_arcCount_le_two hS
    rw [arcCount_sequenceSubgraph hS, card_excludedOutParity hS] at hbound
    simp only [↓reduceIte]
    by_cases hok : Odd k
    · have hne : ¬ Even k := Nat.not_even_iff_odd.mpr hok
      simp only [hok, hne, ↓reduceIte, Nat.div_self (by decide : 0 < 2), pow_one, Nat.sub_self,
        Nat.cast_zero, sub_zero] at hbound ⊢
      push_cast at hbound ⊢; linarith
    · have hke : Even k := Nat.not_odd_iff_even.mp hok
      simp only [hok, hke, ↓reduceIte] at hbound ⊢
      push_cast at hbound ⊢; linarith
  · by_cases h3 : n = 3
    · subst h3
      have hbound := sequenceSubgraph_arcCount_le_three hS
      rw [arcCount_sequenceSubgraph hS, card_excludedOutParity hS,
        card_excludedInParity hS] at hbound
      simp only [h2, ↓reduceIte]
      by_cases hok : Odd k
      · have hne : ¬ Even k := Nat.not_even_iff_odd.mpr hok
        have hinter0 : #(excludedOutParity hS ∩ excludedInParity hS) = 0 := by
          rw [← Nat.le_zero]
          calc #(excludedOutParity hS ∩ excludedInParity hS)
              ≤ #(excludedOutParity hS) := card_le_card inter_subset_left
            _ = 0 := by
                rw [card_excludedOutParity hS]
                simp [hne]
        simp only [hok, hne, ↓reduceIte, show (3 : ℕ) / 2 = 1 by decide, pow_one, Nat.sub_self,
          Nat.cast_zero, sub_zero, add_zero, hinter0] at hbound ⊢
        push_cast at hbound ⊢; linarith
      · have hke : Even k := Nat.not_odd_iff_even.mp hok
        have hinter0 := card_inter_excludedOutParity_excludedInParity_of_even_k hS (by decide) hke
        simp only [hok, hke, ↓reduceIte, hinter0, Nat.cast_zero, add_zero] at hbound ⊢
        push_cast at hbound ⊢; linarith
    · by_cases h4 : n = 4
      · subst h4
        have hbound := sequenceSubgraph_arcCount_le_four hS
        rw [arcCount_sequenceSubgraph hS, card_excludedOutUnequal hS (by decide),
          card_excludedOutParity hS] at hbound
        have hpow_le : k ^ 1 ≤ k ^ 2 := Nat.pow_le_pow_right (by omega) (by decide)
        simp only [h2, h3, ↓reduceIte]
        by_cases hok : Odd k
        · have hne : ¬ Even k := Nat.not_even_iff_odd.mpr hok
          simp only [hok, hne, ↓reduceIte, show ¬ Odd 4 by decide, show (4 : ℕ) / 2 = 2 by decide]
            at hbound ⊢
          rw [Nat.cast_sub (by simpa using hpow_le)] at hbound
          push_cast at hbound ⊢; linarith
        · have hke : Even k := Nat.not_odd_iff_even.mp hok
          simp only [hok, hke, ↓reduceIte, show ¬ Odd 4 by decide, show (4 : ℕ) / 2 = 2 by decide]
            at hbound ⊢
          rw [Nat.cast_sub (by simpa using hpow_le)] at hbound
          push_cast at hbound ⊢; linarith
      · simp only [h2, h3, h4, ↓reduceIte]
        exact two_mul_period_le_osPeriodBoundNum_five_le hS (by omega)

/-- Period upper bound `m ≤ osPeriodBound k n` for every `IsOrientableSequence k n m S`. -/
theorem IsOrientableSequence.period_le_osPeriodBound {k n m : ℕ} {S : ℤ → ZMod k}
    (hS : IsOrientableSequence k n m S) : m ≤ osPeriodBound k n := by
  have hk2 := hS.isWindowSequence.two_le_k
  have hn2 := hS.isWindowSequence.two_le_n
  have h2m : 2 * m ≤ osPeriodBoundNum k n := by exact_mod_cast two_mul_period_le_osPeriodBoundNum hS
  rw [← two_mul_osPeriodBound hk2 hn2] at h2m
  omega

/-- Explicit rational upper bounds on the period `m` of any `k`-ary orientable sequence of
order `n` across all ten `(n, k)`-parity cases. -/
theorem os_period_upper_bound {k n m : ℕ} {S : ℤ → ZMod k}
    (hS : IsOrientableSequence k n m S) :
    (n = 2 →
      (Odd k → (m : ℚ) ≤ ((k : ℚ) ^ 2 - k) / 2) ∧
      (Even k → (m : ℚ) ≤ ((k : ℚ) ^ 2 - 2 * k) / 2)) ∧
    (n = 3 →
      (Odd k → (m : ℚ) ≤ ((k : ℚ) ^ 3 - k ^ 2) / 2) ∧
      (Even k → (m : ℚ) ≤ ((k : ℚ) ^ 3 - k ^ 2 - 2 * k) / 2)) ∧
    (n = 4 →
      (Odd k → (m : ℚ) ≤ ((k : ℚ) ^ 4 - 3 * k ^ 2 + 2 * k) / 2) ∧
      (Even k → (m : ℚ) ≤ ((k : ℚ) ^ 4 - 2 * k ^ 2) / 2)) ∧
    (5 ≤ n →
      (Odd n → Odd k → (m : ℚ) ≤
        ((k : ℚ) ^ n - 3 * k ^ ((n + 1) / 2) - 2 * k ^ ((n - 1) / 2) + k ^ 3 + 3 * k ^ 2) /
          2) ∧
      (Odd n → Even k → (m : ℚ) ≤
        ((k : ℚ) ^ n - 3 * k ^ ((n + 1) / 2) + k ^ 3 + k ^ 2 - 2 * k) / 2) ∧
      (Even n → Odd k → (m : ℚ) ≤
        ((k : ℚ) ^ n - 5 * k ^ (n / 2) + 4 * k ^ 2) / 2) ∧
      (Even n → Even k → (m : ℚ) ≤
        ((k : ℚ) ^ n - 3 * k ^ (n / 2) + k ^ 2 - k) / 2)) := by
  have hk2 := hS.isWindowSequence.two_le_k
  have hn2 := hS.isWindowSequence.two_le_n
  have h2m : (2 : ℚ) * (m : ℚ) ≤ ((osPeriodBoundNum k n : ℤ) : ℚ) := by
    exact_mod_cast two_mul_period_le_osPeriodBoundNum hS
  rw [intCast_osPeriodBoundNum hk2 hn2] at h2m
  refine ⟨fun h2 ↦ ⟨fun hok ↦ ?_, fun hke ↦ ?_⟩,
    fun h3 ↦ ⟨fun hok ↦ ?_, fun hke ↦ ?_⟩,
    fun h4 ↦ ⟨fun hok ↦ ?_, fun hke ↦ ?_⟩,
    fun hn5 ↦ ⟨fun hon hok ↦ ?_, fun hon hke ↦ ?_, fun hen hok ↦ ?_, fun hen hke ↦ ?_⟩⟩
  all_goals
    try subst h2
    try subst h3
    try subst h4
  · simp only [↓reduceIte, hok] at h2m; push_cast at h2m; linarith
  · have hno : ¬ Odd k := Nat.not_odd_iff_even.mpr hke
    simp only [↓reduceIte, hno] at h2m; push_cast at h2m; linarith
  · simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, hok] at h2m; push_cast at h2m; linarith
  · have hno : ¬ Odd k := Nat.not_odd_iff_even.mpr hke
    simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, hno] at h2m; push_cast at h2m; linarith
  · simp only [show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte, hok] at h2m
    push_cast at h2m; linarith
  · have hno : ¬ Odd k := Nat.not_odd_iff_even.mpr hke
    simp only [show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte, hno] at h2m
    push_cast at h2m; linarith
  · simp only [show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega, hon, hok,
      ↓reduceIte] at h2m
    push_cast at h2m; linarith
  · have hno : ¬ Odd k := Nat.not_odd_iff_even.mpr hke
    simp only [show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega, hon, hno,
      ↓reduceIte] at h2m
    push_cast at h2m; linarith
  · have hno_n : ¬ Odd n := Nat.not_odd_iff_even.mpr hen
    simp only [show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega, hno_n, hok,
      ↓reduceIte] at h2m
    push_cast at h2m; linarith
  · have hno_n : ¬ Odd n := Nat.not_odd_iff_even.mpr hen
    have hno_k : ¬ Odd k := Nat.not_odd_iff_even.mpr hke
    simp only [show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega, hno_n, hno_k,
      ↓reduceIte] at h2m
    push_cast at h2m; linarith

/-- No binary (`k = 2`) orientable sequence of order `2` exists (since `osPeriodBound 2 2 = 0`). -/
theorem not_exists_isOrientableSequence_two_two :
    ¬ ∃ (m : ℕ) (S : ℤ → ZMod 2), IsOrientableSequence 2 2 m S := by
  rintro ⟨m, S, hS⟩
  have hm1 := hS.isWindowSequence.one_le_m
  have hle := hS.period_le_osPeriodBound
  have h0 : osPeriodBound 2 2 = 0 := by decide
  omega

/-- No binary (`k = 2`) orientable sequence of order `3` exists (since `osPeriodBound 2 3 = 0`). -/
theorem not_exists_isOrientableSequence_two_three :
    ¬ ∃ (m : ℕ) (S : ℤ → ZMod 2), IsOrientableSequence 2 3 m S := by
  rintro ⟨m, S, hS⟩
  have hm1 := hS.isWindowSequence.one_le_m
  have hle := hS.period_le_osPeriodBound
  have h0 : osPeriodBound 2 3 = 0 := by decide
  omega

end UpperBoundProofs

/-! ### 3. Verification of Table 1 (`table:new_OS_periods_bounds`) -/

section Table1Verification

/-- The row `[2, ..., 8]` of computed `osPeriodBound k n` values for order `n`. -/
def table1Row (n : ℕ) : List ℕ :=
  (List.range 7).map fun i ↦ osPeriodBound (i + 2) n

/-- Verification of the tabulated orientable period upper bounds `osPeriodBound k n` across all
56 entries (`2 ≤ n ≤ 9`, `2 ≤ k ≤ 8`). -/
theorem table1_bounds_verified :
    table1Row 2 = [0, 3, 4, 10, 12, 21, 24] ∧
    table1Row 3 = [0, 9, 20, 50, 84, 147, 216] ∧
    table1Row 4 = [4, 30, 112, 280, 612, 1134, 1984] ∧
    table1Row 5 = [8, 99, 452, 1450, 3684, 8085, 15896] ∧
    table1Row 6 = [21, 315, 1958, 7550, 23019, 58065, 130332] ∧
    table1Row 7 = [44, 972, 7844, 38100, 138144, 408072, 1042712] ∧
    table1Row 8 = [105, 3096, 32390, 193800, 837879, 2876496, 8382492] ∧
    table1Row 9 = [212, 9423, 129572, 971350, 5027304, 20149437, 67059992] := by
  decide

end Table1Verification

end Papers.arxiv_2507_02526
