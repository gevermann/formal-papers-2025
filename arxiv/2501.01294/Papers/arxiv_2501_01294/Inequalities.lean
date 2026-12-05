module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Reiher and Bjarne Schülke, "Minimum degree in simplicial complexes",
arXiv:2501.01294 (v1), https://arxiv.org/abs/2501.01294. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Log

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries: Inequalities (`arXiv:2501.01294v1`, Section 3.1)

Formalization of the four elementary inequalities and supporting definitions from Section 3.1 of
Christian Reiher and Bjarne Schülke, *Minimum degree in simplicial complexes*
(`main.tex`, `arXiv:2501.01294v1`).

## Main declarations

- `Papers.arxiv_2501_01294.sum_two_pow_sub_one_le`: sub-additivity of `n ↦ 2 ^ n - 1` over finite
  sums.
- `Papers.arxiv_2501_01294.exists_eq_of_sum_two_pow_sub_one_ge`,
  `Papers.arxiv_2501_01294.exists_eq_of_sum_two_pow_sub_one_ge_finset`: concentration lemma
  forcing a single summand to equal `d` and all others to vanish when `∑ (2 ^ nᵢ - 1) ≥ 2 ^ d - d`
  and `∑ nᵢ ≤ d` for `d ≥ 3`.
- `Papers.arxiv_2501_01294.two_pow_sub_one_div_two_mul_ge`: lower bound on `(2 ^ (d + 1) - 1) /
  (2 * (d + 1))` by `1 / 2 + (2 * d - 2) / 3 + (d - 2) * (d - 3) / 4` for `d ≥ 4`.
- `Papers.arxiv_2501_01294.maxExpBound` and its API (`maxExpBound_def`, `maxExpBound_zero_left`,
  `maxExpBound_zero_right`, `maxExpBound_one_right`, `maxExpBound_le_left`,
  `maxExpBound_le_log`, `two_pow_maxExpBound_le`, `le_maxExpBound_iff`, `isGreatest_maxExpBound`,
  `maxExpBound_le_of_le`, `maxExpBound_mono`, `maxExpBound_succ_le_succ`): largest exponent
  `a ≤ s` with `2 ^ a ≤ m`.
- `Papers.arxiv_2501_01294.dmqrr_first`, `Papers.arxiv_2501_01294.dmqrr_second`: the two
  rational estimates involving `r' = maxExpBound s (m - 1)` and `r = maxExpBound (s + 1) m` for
  `3 ≤ m ≤ d` and `s ≤ m - 2`.
- `Papers.arxiv_2501_01294.cor_ineq2`: rational inequality relating `(s + 1) / d + (m - 2 - s) /
  (d + 1 - r) - 1 / 2` to `(m - 2) / (d + 1)` when `r ≤ s + 1 ≤ m - 1`, `2 ^ r ≤ m`, and
  `3 ≤ m ≤ d`.

## Source correspondence

- `main.tex` (Section 3.1, lines 731–952):
  - `\label{fa:ineq1}`: `exists_eq_of_sum_two_pow_sub_one_ge`,
    `exists_eq_of_sum_two_pow_sub_one_ge_finset` (and helper `sum_two_pow_sub_one_le`).
  - `\label{fa:ineq1+1/2}`: `two_pow_sub_one_div_two_mul_ge`.
  - `\label{fa:dmqrr's}`: `maxExpBound`, `dmqrr_first`, `dmqrr_second`.
  - `\label{fa:ineq2}`: `cor_ineq2`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_01294

section SumTwoPow

private lemma two_pow_sub_one_add_le (a b : ℕ) :
    (2 ^ a - 1) + (2 ^ b - 1) ≤ 2 ^ (a + b) - 1 := by
  have ha : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hb : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  let u := 2 ^ a - 1
  let v := 2 ^ b - 1
  have hu : 2 ^ a = u + 1 := by omega
  have hv : 2 ^ b = v + 1 := by omega
  have hmul : u + v + 1 ≤ 2 ^ (a + b) := by
    rw [Nat.pow_add, hu, hv]
    nlinarith
  omega

/-- Sub-additivity of `n ↦ 2 ^ n - 1` over arbitrary finite sums of natural numbers. -/
theorem sum_two_pow_sub_one_le {ι : Type*} (s : Finset ι) (n : ι → ℕ) :
    ∑ i ∈ s, (2 ^ n i - 1) ≤ 2 ^ (∑ i ∈ s, n i) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (Nat.add_le_add_left ih _).trans (two_pow_sub_one_add_le _ _)

private lemma two_pow_eq_two_mul_pred {k : ℕ} (hk : 1 ≤ k) :
    2 ^ k = 2 * 2 ^ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp [Nat.pow_succ']

private lemma lt_two_pow_pred {d : ℕ} (hd : 3 ≤ d) : d < 2 ^ (d - 1) := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.add_sub_cancel]
    have hpow : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
    have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := two_pow_eq_two_mul_pred (by omega)
    omega

/-- If `s` is a nonempty finite set, `3 ≤ d`, `∑ i ∈ s, n i ≤ d`, and
`2 ^ d - d ≤ ∑ i ∈ s, (2 ^ n i - 1)`, then there is a unique index `i₀ ∈ s` with `n i₀ = d` and
`n i = 0` for all `i ∈ s` with `i ≠ i₀`. -/
theorem exists_eq_of_sum_two_pow_sub_one_ge_finset {ι : Type*} {s : Finset ι}
    {d : ℕ} {n : ι → ℕ} (hs : s.Nonempty) (hd : 3 ≤ d)
    (hsum : ∑ i ∈ s, n i ≤ d) (hpow : 2 ^ d - d ≤ ∑ i ∈ s, (2 ^ n i - 1)) :
    ∃ i₀ ∈ s, n i₀ = d ∧ ∀ i ∈ s, i ≠ i₀ → n i = 0 := by
  classical
  have huniq : ∃ i₀ ∈ s, ∀ i ∈ s, i ≠ i₀ → n i = 0 := by
    by_contra hnone
    push Not at hnone
    obtain ⟨i₀, hi₀⟩ := hs
    obtain ⟨i₁, hi₁, _, hn₁⟩ := hnone i₀ hi₀
    obtain ⟨i₂, hi₂, hne, hn₂⟩ := hnone i₁ hi₁
    let a := n i₁
    let b := ∑ i ∈ s.erase i₁, n i
    have ha : 1 ≤ a := Nat.pos_of_ne_zero hn₁
    have hi₂' : i₂ ∈ s.erase i₁ := Finset.mem_erase.mpr ⟨hne, hi₂⟩
    have hb_ge : n i₂ ≤ b :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi₂'
    have hb : 1 ≤ b := by omega
    have hab : a + b ≤ d := by
      simpa [a, b, Finset.add_sum_erase s n hi₁] using hsum
    have hsum_le : ∑ i ∈ s, (2 ^ n i - 1) ≤ 2 ^ (d - 1) := by
      calc
        ∑ i ∈ s, (2 ^ n i - 1)
            = (2 ^ a - 1) + ∑ i ∈ s.erase i₁, (2 ^ n i - 1) := by
              rw [← Finset.add_sum_erase s (fun i ↦ 2 ^ n i - 1) hi₁]
        _ ≤ (2 ^ a - 1) + (2 ^ b - 1) :=
              Nat.add_le_add_left (sum_two_pow_sub_one_le _ _) _
        _ = 2 * ((2 ^ (a - 1) - 1) + (2 ^ (b - 1) - 1)) + 2 := by
              have ha2 : 2 ^ a = 2 * 2 ^ (a - 1) := two_pow_eq_two_mul_pred ha
              have hb2 : 2 ^ b = 2 * 2 ^ (b - 1) := two_pow_eq_two_mul_pred hb
              have ha1 : 1 ≤ 2 ^ (a - 1) := Nat.one_le_two_pow
              have hb1 : 1 ≤ 2 ^ (b - 1) := Nat.one_le_two_pow
              omega
        _ ≤ 2 * (2 ^ (a - 1 + (b - 1)) - 1) + 2 := by
              have h2 := two_pow_sub_one_add_le (a - 1) (b - 1)
              omega
        _ = 2 ^ (a + b - 1) := by
              have hpow1 : 1 ≤ 2 ^ (a - 1 + (b - 1)) := Nat.one_le_two_pow
              have h2 : 2 ^ (a + b - 1) = 2 * 2 ^ (a - 1 + (b - 1)) := by
                have heq : a + b - 1 - 1 = a - 1 + (b - 1) := by omega
                rw [two_pow_eq_two_mul_pred (by omega), heq]
              omega
        _ ≤ 2 ^ (d - 1) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
    have hd_lt : d < 2 ^ (d - 1) := lt_two_pow_pred hd
    have hd2 : 2 ^ d = 2 * 2 ^ (d - 1) := two_pow_eq_two_mul_pred (by omega)
    omega
  obtain ⟨i₀, hi₀, hzero⟩ := huniq
  refine ⟨i₀, hi₀, ?_, hzero⟩
  have hsum_single : ∑ i ∈ s, n i = n i₀ :=
    Finset.sum_eq_single_of_mem i₀ hi₀ fun i hi hne ↦ hzero i hi hne
  have hpow_single : ∑ i ∈ s, (2 ^ n i - 1) = 2 ^ n i₀ - 1 :=
    Finset.sum_eq_single_of_mem i₀ hi₀ fun i hi hne ↦ by
      simp [hzero i hi hne]
  have hd_lt : d < 2 ^ (d - 1) := lt_two_pow_pred hd
  have hd2 : 2 ^ d = 2 * 2 ^ (d - 1) := two_pow_eq_two_mul_pred (by omega)
  have hpow_lt : 2 ^ (d - 1) < 2 ^ n i₀ := by omega
  have hlt : d - 1 < n i₀ := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hpow_lt
  omega

/-- If `3 ≤ d`, `1 ≤ t`, and `n : Fin t → ℕ` satisfies `∑ τ, n τ ≤ d` and
`2 ^ d - d ≤ ∑ τ, (2 ^ n τ - 1)`, then there exists `τ₀ : Fin t` such that `n τ₀ = d` and
`n τ = 0` for all `τ ≠ τ₀`. -/
theorem exists_eq_of_sum_two_pow_sub_one_ge {d t : ℕ} {n : Fin t → ℕ}
    (hd : 3 ≤ d) (ht : 1 ≤ t) (hsum : ∑ τ, n τ ≤ d)
    (hpow : 2 ^ d - d ≤ ∑ τ, (2 ^ n τ - 1)) :
    ∃ τ₀ : Fin t, n τ₀ = d ∧ ∀ τ ≠ τ₀, n τ = 0 := by
  have hs : (Finset.univ : Finset (Fin t)).Nonempty :=
    ⟨⟨0, ht⟩, Finset.mem_univ _⟩
  obtain ⟨τ₀, -, hτ₀, hzero⟩ :=
    exists_eq_of_sum_two_pow_sub_one_ge_finset hs hd hsum hpow
  exact ⟨τ₀, hτ₀, fun τ hne ↦ hzero τ (Finset.mem_univ τ) hne⟩

end SumTwoPow

section BinomialEstimate

private lemma poly_le_six_mul_two_pow {d : ℕ} (hd : 4 ≤ d) :
    (3 * (d : ℤ) ^ 3 - 4 * (d : ℤ) ^ 2 + 9 * d + 22) ≤ 6 * 2 ^ (d + 1) := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    push_cast
    have hk4 : (4 : ℤ) ≤ k := by exact_mod_cast hk
    have hstep :
        3 * ((k : ℤ) + 1) ^ 3 - 4 * ((k : ℤ) + 1) ^ 2 + 9 * ((k : ℤ) + 1) + 22 ≤
          2 * (3 * (k : ℤ) ^ 3 - 4 * (k : ℤ) ^ 2 + 9 * k + 22) := by
      rcases eq_or_lt_of_le hk4 with h4 | h5
      · rw [← h4]; norm_num
      · have hk5 : (5 : ℤ) ≤ k := by omega
        have hdiff :
            2 * (3 * (k : ℤ) ^ 3 - 4 * (k : ℤ) ^ 2 + 9 * k + 22) -
                (3 * ((k : ℤ) + 1) ^ 3 - 4 * ((k : ℤ) + 1) ^ 2 + 9 * ((k : ℤ) + 1) + 22) =
              (k : ℤ) ^ 2 * (3 * k - 13) + 8 * k + 14 := by
          ring
        have hpos : (0 : ℤ) ≤ (k : ℤ) ^ 2 * (3 * k - 13) :=
          mul_nonneg (sq_nonneg _) (by omega)
        linarith
    calc
      3 * ((k : ℤ) + 1) ^ 3 - 4 * ((k : ℤ) + 1) ^ 2 + 9 * ((k : ℤ) + 1) + 22
          ≤ 2 * (3 * (k : ℤ) ^ 3 - 4 * (k : ℤ) ^ 2 + 9 * k + 22) := hstep
      _ ≤ 2 * (6 * 2 ^ (k + 1)) := by linarith
      _ = 6 * 2 ^ (k + 1 + 1) := by ring

/-- For every integer `d ≥ 4`,
`1 / 2 + (2 * d - 2) / 3 + (d - 2) * (d - 3) / 4 ≤ (2 ^ (d + 1) - 1) / (2 * (d + 1))`. -/
theorem two_pow_sub_one_div_two_mul_ge {d : ℕ} (hd : 4 ≤ d) :
    ((1 : ℝ) / 2) + (2 * (d : ℝ) - 2) / 3 + ((d : ℝ) - 2) * ((d : ℝ) - 3) / 4 ≤
      ((2 : ℝ) ^ (d + 1) - 1) / (2 * ((d : ℝ) + 1)) := by
  have hint :
      (3 * (d : ℝ) ^ 3 - 4 * (d : ℝ) ^ 2 + 9 * d + 22) ≤ 6 * (2 : ℝ) ^ (d + 1) := by
    exact_mod_cast poly_le_six_mul_two_pow hd
  have heq :
      (((1 : ℝ) / 2) + (2 * (d : ℝ) - 2) / 3 + ((d : ℝ) - 2) * ((d : ℝ) - 3) / 4) *
          (2 * ((d : ℝ) + 1)) =
        (3 * (d : ℝ) ^ 3 - 4 * (d : ℝ) ^ 2 + 9 * d + 22) / 6 - 1 := by
    ring
  rw [le_div_iff₀ (by positivity)]
  linarith

end BinomialEstimate

section MaxExpBound

/-- The largest nonnegative integer `a ≤ s` with `2 ^ a ≤ m` (when `1 ≤ m`), defined as
`min s (Nat.log 2 m)`. -/
def maxExpBound (s m : ℕ) : ℕ := min s (Nat.log 2 m)

/-- Definitional unfolding of `maxExpBound`. -/
theorem maxExpBound_def (s m : ℕ) : maxExpBound s m = min s (Nat.log 2 m) := rfl

/-- `maxExpBound 0 m = 0`. -/
@[simp, grind =]
theorem maxExpBound_zero_left (m : ℕ) : maxExpBound 0 m = 0 := by
  simp [maxExpBound_def]

/-- `maxExpBound s 0 = 0`. -/
@[simp, grind =]
theorem maxExpBound_zero_right (s : ℕ) : maxExpBound s 0 = 0 := by
  simp [maxExpBound_def]

/-- `maxExpBound s 1 = 0`. -/
@[simp, grind =]
theorem maxExpBound_one_right (s : ℕ) : maxExpBound s 1 = 0 := by
  simp [maxExpBound_def]

/-- `maxExpBound s m` is at most `s`. -/
theorem maxExpBound_le_left (s m : ℕ) : maxExpBound s m ≤ s :=
  min_le_left _ _

/-- `maxExpBound s m` is at most `Nat.log 2 m`. -/
theorem maxExpBound_le_log (s m : ℕ) : maxExpBound s m ≤ Nat.log 2 m :=
  min_le_right _ _

/-- When `1 ≤ m`, `2 ^ maxExpBound s m ≤ m`. -/
theorem two_pow_maxExpBound_le {s m : ℕ} (hm : 1 ≤ m) : 2 ^ maxExpBound s m ≤ m := by
  calc
    2 ^ maxExpBound s m ≤ 2 ^ Nat.log 2 m :=
      Nat.pow_le_pow_right (by norm_num) (maxExpBound_le_log s m)
    _ ≤ m := Nat.pow_log_le_self 2 (by omega)

/-- When `1 ≤ m`, `r ≤ maxExpBound s m` if and only if `r ≤ s` and `2 ^ r ≤ m`. -/
theorem le_maxExpBound_iff {r s m : ℕ} (hm : 1 ≤ m) :
    r ≤ maxExpBound s m ↔ r ≤ s ∧ 2 ^ r ≤ m := by
  rw [maxExpBound_def, le_min_iff, Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)]

/-- When `1 ≤ m`, `maxExpBound s m` is the greatest element of `{a : ℕ | a ≤ s ∧ 2 ^ a ≤ m}`. -/
theorem isGreatest_maxExpBound {s m : ℕ} (hm : 1 ≤ m) :
    IsGreatest {a : ℕ | a ≤ s ∧ 2 ^ a ≤ m} (maxExpBound s m) :=
  ⟨⟨maxExpBound_le_left s m, two_pow_maxExpBound_le hm⟩,
    fun _ ha ↦ (le_maxExpBound_iff hm).mpr ha⟩

/-- If `1 ≤ m`, `r ≤ s`, and `2 ^ r ≤ m`, then `r ≤ maxExpBound s m`. -/
theorem maxExpBound_le_of_le {r s m : ℕ} (hm : 1 ≤ m) (h : r ≤ s) (h2 : 2 ^ r ≤ m) :
    r ≤ maxExpBound s m :=
  (le_maxExpBound_iff hm).mpr ⟨h, h2⟩

/-- `maxExpBound` is monotone in both arguments. -/
theorem maxExpBound_mono {s₁ s₂ m₁ m₂ : ℕ} (hs : s₁ ≤ s₂) (hm : m₁ ≤ m₂) :
    maxExpBound s₁ m₁ ≤ maxExpBound s₂ m₂ :=
  min_le_min hs (Nat.log_mono_right hm)

/-- For `2 ≤ m`, `maxExpBound (s + 1) m ≤ maxExpBound s (m - 1) + 1`. -/
theorem maxExpBound_succ_le_succ {s m : ℕ} (hm : 2 ≤ m) :
    maxExpBound (s + 1) m ≤ maxExpBound s (m - 1) + 1 := by
  set r := maxExpBound (s + 1) m
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · omega
  · have hr_le : r ≤ s + 1 := maxExpBound_le_left (s + 1) m
    have h2r : 2 ^ r ≤ m := two_pow_maxExpBound_le (by omega)
    have h2pred : 2 ^ (r - 1) ≤ m - 1 := by
      have hpos : 1 ≤ 2 ^ (r - 1) := Nat.one_le_two_pow
      have hmul : 2 ^ r = 2 * 2 ^ (r - 1) := two_pow_eq_two_mul_pred hrpos
      omega
    have hpred : r - 1 ≤ maxExpBound s (m - 1) :=
      maxExpBound_le_of_le (by omega) (by omega) h2pred
    omega

end MaxExpBound

section DmqrrInequalities

/-- First rational inequality for `r' = maxExpBound s (m - 1)` and `r = maxExpBound (s + 1) m`
under `3 ≤ m ≤ d` and `s ≤ m - 2`. -/
theorem dmqrr_first {d m s : ℕ} (hm : 3 ≤ m) (hmd : m ≤ d) (hs : s ≤ m - 2) :
    ((m : ℝ) - 1 - s) / ((d : ℝ) + 1 - maxExpBound (s + 1) m) - 1 / 2 ≤
      ((m : ℝ) - 2 - s) / ((d : ℝ) + 1 - maxExpBound s (m - 1)) := by
  set r' := maxExpBound s (m - 1)
  set r := maxExpBound (s + 1) m
  have hr_le : r ≤ s + 1 := maxExpBound_le_left (s + 1) m
  have hstep : r ≤ r' + 1 := maxExpBound_succ_le_succ (by omega)
  let x : ℝ := (m : ℝ) - 2 - s
  let y : ℝ := (d : ℝ) + 1 - r
  have hx : 0 ≤ x := by
    have : s + 2 ≤ m := by omega
    have : (s : ℝ) + 2 ≤ m := by exact_mod_cast this
    dsimp [x]; linarith
  have hxy : x + 2 ≤ y := by
    have hnat : (m - 2 - s) + 2 ≤ d + 1 - r := by omega
    have hcast : ((m - 2 - s : ℕ) : ℝ) + 2 ≤ ((d + 1 - r : ℕ) : ℝ) := by exact_mod_cast hnat
    have h1 : ((m - 2 - s : ℕ) : ℝ) = (m : ℝ) - 2 - s := by
      have : s + 2 ≤ m := by omega
      have : (s : ℝ) + 2 ≤ m := by exact_mod_cast this
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
    have h2 : ((d + 1 - r : ℕ) : ℝ) = (d : ℝ) + 1 - r := by
      have : r ≤ d + 1 := by omega
      rw [Nat.cast_sub this]
      push_cast; ring
    dsimp [x, y]; linarith
  have hy_pos : 0 < y := by linarith
  have hy1_pos : 0 < y + 1 := by linarith
  have hden'_pos : 0 < (d : ℝ) + 1 - r' := by
    have : (r' : ℝ) ≤ r := by exact_mod_cast (maxExpBound_mono (Nat.le_succ s) (Nat.sub_le m 1))
    linarith
  have hden'_le : (d : ℝ) + 1 - r' ≤ y + 1 := by
    have hnat : r ≤ r' + 1 := hstep
    have : (r : ℝ) ≤ r' + 1 := by exact_mod_cast hnat
    dsimp [y]; linarith
  have hfirst : (x + 1) / y - 1 / 2 ≤ x / (y + 1) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hy_pos]
    have hclear : (x + 1) * (y + 1) ≤ (x / (y + 1) + 1 / 2) * y * (y + 1) := by
      have hdiv : (x / (y + 1) + 1 / 2) * y * (y + 1) = x * y + y * (y + 1) / 2 := by
        field_simp
      rw [hdiv]
      nlinarith
    exact le_of_mul_le_mul_right hclear hy1_pos
  have hsecond : x / (y + 1) ≤ x / ((d : ℝ) + 1 - r') :=
    div_le_div_of_nonneg_left hx hden'_pos hden'_le
  have hlhs : ((m : ℝ) - 1 - s) / ((d : ℝ) + 1 - r) - 1 / 2 = (x + 1) / y - 1 / 2 := by
    dsimp [x, y]; ring
  have hrhs : ((m : ℝ) - 2 - s) / ((d : ℝ) + 1 - r') = x / ((d : ℝ) + 1 - r') := rfl
  rw [hlhs, hrhs]
  exact hfirst.trans hsecond

private lemma three_mul_le_add_one_of_ne_four_two {d r : ℕ} (hd : 3 ≤ d)
    (hpow : 2 ^ r ≤ d) (hne : ¬ (d = 4 ∧ r = 2)) : 3 * r ≤ d + 1 := by
  have haux : ∀ k : ℕ, 3 ≤ k → 3 * k - 1 ≤ 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      have hj3 : 3 ≤ 2 ^ j := le_trans (by omega : 3 ≤ 3 * j - 1) ih
      calc
        3 * (j + 1) - 1 = (3 * j - 1) + 3 := by omega
        _ ≤ 2 ^ j + 2 ^ j := Nat.add_le_add ih hj3
        _ = 2 ^ (j + 1) := by rw [← Nat.two_mul, ← Nat.pow_succ']
  match r with
  | 0 => omega
  | 1 => omega
  | 2 =>
    have h4d : 4 ≤ d := by simpa using hpow
    omega
  | k + 3 =>
    have := haux (k + 3) (by omega)
    omega

/-- Second rational inequality for `r' = maxExpBound s (m - 1)` and `r = maxExpBound (s + 1) m`
under `3 ≤ m ≤ d` and `s ≤ m - 2`. -/
theorem dmqrr_second {d m s : ℕ} (hm : 3 ≤ m) (hmd : m ≤ d) (hs : s ≤ m - 2) :
    ((s : ℝ) + 1) *
        ((s : ℝ) / d + ((m : ℝ) - 2 - s) / ((d : ℝ) + 1 - maxExpBound s (m - 1))) +
      ((d : ℝ) - s) *
        (((s : ℝ) + 1) / d + ((m : ℝ) - 2 - s) / ((d : ℝ) + 1 - maxExpBound (s + 1) m) -
          1 / 2) ≤
      (m : ℝ) - 2 := by
  set r' := maxExpBound s (m - 1)
  set r := maxExpBound (s + 1) m
  have hr_le : r ≤ s + 1 := maxExpBound_le_left (s + 1) m
  have hr'_le_r : r' ≤ r := maxExpBound_mono (Nat.le_succ s) (Nat.sub_le m 1)
  have h2r : 2 ^ r ≤ m := two_pow_maxExpBound_le (by omega)
  have h2r' : 2 ^ r' ≤ m - 1 := two_pow_maxExpBound_le (by omega)
  have hd_pos : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hden_pos : (0 : ℝ) < (d : ℝ) + 1 - r := by
    have : (r : ℝ) ≤ d := by exact_mod_cast (by omega : r ≤ d)
    linarith
  have hden'_pos : (0 : ℝ) < (d : ℝ) + 1 - r' := by
    have : (r' : ℝ) ≤ r := by exact_mod_cast hr'_le_r
    linarith
  have hkey : ((s : ℝ) + 1) / ((d : ℝ) + 1 - r') + ((d : ℝ) - s) / ((d : ℝ) + 1 - r) ≤ 3 / 2 := by
    by_cases h42 : d = 4 ∧ r = 2
    · obtain ⟨rfl, hr2⟩ := h42
      have hm4 : m = 4 := by
        have : 2 ^ 2 ≤ m := hr2 ▸ h2r
        omega
      have hs1 : 1 ≤ s := by omega
      have hr'1 : r' ≤ 1 := by
        by_contra! hr'2
        have hpow4 : 4 ≤ 2 ^ r' := by
          calc
            4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ r' := Nat.pow_le_pow_right (by norm_num) hr'2
        omega
      have hden'_ge : (4 : ℝ) ≤ (4 : ℝ) + 1 - r' := by
        have : (r' : ℝ) ≤ 1 := by exact_mod_cast hr'1
        linarith
      have h1 : ((s : ℝ) + 1) / ((4 : ℝ) + 1 - r') ≤ ((s : ℝ) + 1) / 4 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hden'_ge
      have h2 : ((4 : ℝ) - s) / ((4 : ℝ) + 1 - r) = ((4 : ℝ) - s) / 3 := by
        have : (r : ℝ) = 2 := by exact_mod_cast hr2
        rw [this]; ring
      have hs_ge1 : (1 : ℝ) ≤ s := by exact_mod_cast hs1
      linarith
    · have h3r : 3 * r ≤ d + 1 := three_mul_le_add_one_of_ne_four_two (by omega) (by omega) h42
      have hden_le_den' : (d : ℝ) + 1 - r ≤ (d : ℝ) + 1 - r' := by
        have : (r' : ℝ) ≤ r := by exact_mod_cast hr'_le_r
        linarith
      have hfrac1 : ((s : ℝ) + 1) / ((d : ℝ) + 1 - r') ≤ ((s : ℝ) + 1) / ((d : ℝ) + 1 - r) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hden_le_den'
      have hfrac2 : ((d : ℝ) + 1) / ((d : ℝ) + 1 - r) ≤ 3 / 2 := by
        rw [div_le_div_iff₀ hden_pos (by norm_num)]
        have : 3 * (r : ℝ) ≤ d + 1 := by exact_mod_cast h3r
        linarith
      have hsum_eq :
          ((s : ℝ) + 1) / ((d : ℝ) + 1 - r) + ((d : ℝ) - s) / ((d : ℝ) + 1 - r) =
            ((d : ℝ) + 1) / ((d : ℝ) + 1 - r) := by
        ring
      linarith
  have hm_sub : 0 ≤ (m : ℝ) - 2 - s := by
    have : (s : ℝ) + 2 ≤ m := by exact_mod_cast (by omega : s + 2 ≤ m)
    linarith
  have hprod :
      ((m : ℝ) - 2 - s) *
          (((s : ℝ) + 1) / ((d : ℝ) + 1 - r') + ((d : ℝ) - s) / ((d : ℝ) + 1 - r)) ≤
        ((m : ℝ) - 2 - s) * (3 / 2) :=
    mul_le_mul_of_nonneg_left hkey hm_sub
  have hmd_real : (m : ℝ) ≤ d := by exact_mod_cast hmd
  have hid :
      ((s : ℝ) + 1) * ((s : ℝ) / d + ((m : ℝ) - 2 - s) / ((d : ℝ) + 1 - r')) +
          ((d : ℝ) - s) * (((s : ℝ) + 1) / d + ((m : ℝ) - 2 - s) / ((d : ℝ) + 1 - r) - 1 / 2) =
        ((s : ℝ) + 1) +
          ((m : ℝ) - 2 - s) *
            (((s : ℝ) + 1) / ((d : ℝ) + 1 - r') + ((d : ℝ) - s) / ((d : ℝ) + 1 - r)) -
          ((d : ℝ) - s) / 2 := by
    field_simp
    ring
  rw [hid]
  linarith

end DmqrrInequalities

section CorollaryIneq2

/-- Rational bound: for integers `d, m, r, s` with `3 ≤ m ≤ d`, `r ≤ s + 1 ≤ m - 1`, and
`2 ^ r ≤ m`, we have `(s + 1) / d + (m - 2 - s) / (d + 1 - r) - 1 / 2 ≤ (m - 2) / (d + 1)`. -/
theorem cor_ineq2 {d m r s : ℕ} (hm : 3 ≤ m) (hmd : m ≤ d) (hr : r ≤ s + 1)
    (hs : s + 1 ≤ m - 1) (h2r : 2 ^ r ≤ m) :
    ((s : ℝ) + 1) / d + ((m : ℝ) - 2 - s) / ((d : ℝ) + 1 - r) - 1 / 2 ≤
      ((m : ℝ) - 2) / ((d : ℝ) + 1) := by
  have hs' : s ≤ m - 2 := by omega
  set r' := maxExpBound s (m - 1)
  set r₀ := maxExpBound (s + 1) m
  have hr_le_r₀ : r ≤ r₀ := maxExpBound_le_of_le (by omega) hr h2r
  have hr₀_le : r₀ ≤ s + 1 := maxExpBound_le_left (s + 1) m
  have hr₀_ge1 : 1 ≤ r₀ := maxExpBound_le_of_le (by omega) (by omega) (by omega)
  have hden₀_pos : (0 : ℝ) < (d : ℝ) + 1 - r₀ := by
    have : (r₀ : ℝ) ≤ d := by exact_mod_cast (by omega : r₀ ≤ d)
    linarith
  have hden₀_le_den : (d : ℝ) + 1 - r₀ ≤ (d : ℝ) + 1 - r := by
    have : (r : ℝ) ≤ r₀ := by exact_mod_cast hr_le_r₀
    linarith
  have hm_sub : 0 ≤ (m : ℝ) - 2 - s := by
    have : (s : ℝ) + 2 ≤ m := by exact_mod_cast (by omega : s + 2 ≤ m)
    linarith
  have hmono :
      ((m : ℝ) - 2 - s) / ((d : ℝ) + 1 - r) ≤ ((m : ℝ) - 2 - s) / ((d : ℝ) + 1 - r₀) :=
    div_le_div_of_nonneg_left hm_sub hden₀_pos hden₀_le_den
  have hden₀_le_d : (d : ℝ) + 1 - r₀ ≤ d := by
    have : (1 : ℝ) ≤ r₀ := by exact_mod_cast hr₀_ge1
    linarith
  have hinv_le : (1 : ℝ) / d ≤ 1 / ((d : ℝ) + 1 - r₀) :=
    div_le_div_of_nonneg_left (by norm_num) hden₀_pos hden₀_le_d
  have hfirst := dmqrr_first hm hmd hs'
  have hsecond := dmqrr_second hm hmd hs'
  let A : ℝ := (s : ℝ) / d + ((m : ℝ) - 2 - s) / ((d : ℝ) + 1 - r')
  let B : ℝ := ((s : ℝ) + 1) / d + ((m : ℝ) - 2 - s) / ((d : ℝ) + 1 - r₀) - 1 / 2
  have hBA : B ≤ A := by
    have hsplit :
        ((s : ℝ) + 1) / d + ((m : ℝ) - 2 - s) / ((d : ℝ) + 1 - r₀) - 1 / 2 =
          (s : ℝ) / d + (1 / d + ((m : ℝ) - 2 - s) / ((d : ℝ) + 1 - r₀) - 1 / 2) := by
      ring
    have hcomb :
        (1 : ℝ) / ((d : ℝ) + 1 - r₀) + ((m : ℝ) - 2 - s) / ((d : ℝ) + 1 - r₀) =
          ((m : ℝ) - 1 - s) / ((d : ℝ) + 1 - r₀) := by
      ring
    dsimp [A, B]
    linarith
  have hweighted : ((s : ℝ) + 1) * B + ((d : ℝ) - s) * B ≤ ((m : ℝ) - 2) := by
    have hs1_nonneg : (0 : ℝ) ≤ (s : ℝ) + 1 := by positivity
    have hmul : ((s : ℝ) + 1) * B ≤ ((s : ℝ) + 1) * A :=
      mul_le_mul_of_nonneg_left hBA hs1_nonneg
    dsimp [A, B] at hmul ⊢
    linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hB_le : B ≤ ((m : ℝ) - 2) / ((d : ℝ) + 1) := by
    rw [le_div_iff₀ hd1_pos]
    linarith
  dsimp [B] at hB_le
  linarith

end CorollaryIneq2

end Papers.arxiv_2501_01294
