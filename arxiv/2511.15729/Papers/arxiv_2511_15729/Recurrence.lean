module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander R. Povolotsky, "Recurrence
   Relations for k-Fold Nested Power Sums", arXiv:2511.15729, https://arxiv.org/abs/2511.15729v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Papers.arxiv_2511_15729.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recurrence Relations, Telescoping Equivalence, and Special Cases for Nested Power Sums

This module proves the main recurrence relation expressing the `k`-fold nested power sum
`F(n, m, k)` in terms of `F(n, m - 1, k)` and `F(n - 1, m - 1, k + 1)` via the binomial kernel
identity, establishes its telescoping equivalence with Cereceda's hypersum recurrence, and derives
the explicit closed formulas corresponding to classical OEIS integer sequences.

## Main declarations

* `Papers.arxiv_2511_15729.mul_choose_sub_mul_choose_eq`: core binomial kernel identity
  `n * a.choose (k - 1) - k * a.choose k = r * a.choose (k - 1)` for `a = n - r + k - 1`.
* `Papers.arxiv_2511_15729.nestedPowerSum_recurrence`: main recurrence
  `(F(n, m, k) : ℤ) = n * F(n, m - 1, k) - k * F(n - 1, m - 1, k + 1)` for `1 ≤ n`, `1 ≤ k`,
  `1 ≤ m`.
* `Papers.arxiv_2511_15729.nestedPowerSum_zero_pow_ne_recurrence_rhs_of_two_le`: general
  non-applicability of the `m ≥ 1` recurrence at `m = 0` for all `2 ≤ n` and `1 ≤ k`.
* `Papers.arxiv_2511_15729.cereceda_recurrence_pointwise_iff` and
  `Papers.arxiv_2511_15729.cereceda_recurrence_iff_recurrence`: pointwise and global
  telescoping equivalences between Cereceda's recurrence and Povolotsky's recurrence under the
  discrete difference relation.
* `Papers.arxiv_2511_15729.nestedPowerSum_cereceda_recurrence` and
  `Papers.arxiv_2511_15729.add_mul_nestedPowerSum_cereceda_eq`: Cereceda's rational recurrence
  and its cleared-denominator `ℕ` form `(n + k) * F(n, m, k) = k * F(n, m, k + 1) + F(n, m + 1, k)`
  for `1 ≤ n` and `1 ≤ k`.
* `Papers.arxiv_2511_15729.nestedPowerSum_one_pow`: binomial evaluation
  `F(n, 1, k) = (n + k).choose (k + 1)` for `1 ≤ k`.
* `Papers.arxiv_2511_15729.nestedPowerSum_one_one_rat`,
  `Papers.arxiv_2511_15729.nestedPowerSum_one_two_rat`,
  `Papers.arxiv_2511_15729.nestedPowerSum_one_three_rat`, and
  `Papers.arxiv_2511_15729.nestedPowerSum_three_one_rat` (together with their `ℕ` counterparts):
  explicit closed formulas for `(m, k) = (1, 1)`, `(1, 2)` (OEIS A000292), `(1, 3)`
  (OEIS A000332), and `(3, 1)` (OEIS A000537).
* `Papers.arxiv_2511_15729.nestedPowerSum_intended_domain_witness`: non-degenerate concrete
  witness verifying the recurrences, boundary identities, Butler–Karasik correspondence, and OEIS
  specializations at `(n, m, k) = (3, 2, 2)` and `(4, 1, 3)`.

## Source correspondence

* `nested_sums.tex` (`arXiv:2511.15729v1`):
  - Lines 29–33, 74–78: main recurrence statement (`nestedPowerSum_recurrence`,
    `nestedPowerSum_add_mul_eq`, `nestedPowerSum_recurrence_nat`, `butlerKarasikSum_recurrence`).
  - Lines 35–54: binomial-kernel proof (`sum_Icc_pred_choose_eq_sum_Icc`,
    `mul_choose_sub_mul_choose_eq`, `nestedPowerSum_recurrence`).
  - Line 60: non-applicability of the `m ≥ 1` recurrence at `m = 0`
    (`nestedPowerSum_zero_pow_ne_recurrence_rhs`,
    `nestedPowerSum_zero_pow_ne_recurrence_rhs_of_two_le`).
  - Lines 80–90: Cereceda's recurrence and telescoping equivalence
    (`cereceda_recurrence_pointwise_iff`, `cereceda_recurrence_iff_recurrence`,
    `nestedPowerSum_cereceda_recurrence`, `add_mul_nestedPowerSum_cereceda_eq`).
  - Lines 91–99: OEIS specializations (`nestedPowerSum_one_one_rat`, `nestedPowerSum_one_one`,
    `nestedPowerSum_one_two_rat`, `nestedPowerSum_one_two`, `nestedPowerSum_one_three_rat`,
    `nestedPowerSum_one_three`, `nestedPowerSum_three_one_rat`, `nestedPowerSum_three_one`,
    `nestedPowerSum_three_one_eq_sq`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_15729

/-! ### Core binomial kernel identity and main recurrence -/

private lemma mul_choose_eq_sub_mul_choose {n r k : ℕ} (hk : 1 ≤ k) :
    k * (n - r + k - 1).choose k = (n - r) * (n - r + k - 1).choose (k - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have htop : n - r + (d + 1) - 1 = n - r + d := by omega
  have hsub : d + 1 - 1 = d := by omega
  rw [htop, hsub, mul_comm (d + 1), Nat.choose_succ_right_eq (n - r + d) d]
  have hdiff : n - r + d - d = n - r := by omega
  rw [hdiff, mul_comm]

/-- Core algebraic identity on the binomial kernel: for `r ≤ n` and `1 ≤ k`, setting
`a = n - r + k - 1`, one has `n * a.choose (k - 1) - k * a.choose k = r * a.choose (k - 1)` in
`ℤ`. -/
theorem mul_choose_sub_mul_choose_eq {n r k : ℕ} (hr : r ≤ n) (hk : 1 ≤ k) :
    (n : ℤ) * ((n - r + k - 1).choose (k - 1) : ℤ) -
        (k : ℤ) * ((n - r + k - 1).choose k : ℤ) =
      (r : ℤ) * ((n - r + k - 1).choose (k - 1) : ℤ) := by
  have habs := congrArg (Nat.cast (R := ℤ)) (mul_choose_eq_sub_mul_choose (n := n) (r := r) hk)
  push_cast [Nat.cast_sub hr] at habs
  rw [habs]
  ring

/-- Upper-limit extension of the shifted binomial-power sum: for `1 ≤ n` and `1 ≤ k`, the sum
over `1 ≤ r ≤ n - 1` of `(n - 1 - r + k).choose k * r ^ s` coincides with the sum over `1 ≤ r ≤ n`
of `(n - r + k - 1).choose k * r ^ s`, since the `r = n` term carries `(k - 1).choose k = 0`. -/
theorem sum_Icc_pred_choose_eq_sum_Icc {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (s : ℕ) :
    ∑ r ∈ Finset.Icc 1 (n - 1), (n - 1 - r + k).choose k * r ^ s =
      ∑ r ∈ Finset.Icc 1 n, (n - r + k - 1).choose k * r ^ s := by
  conv_rhs => rw [← Nat.sub_add_cancel hn]
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n - 1 + 1)]
  have hzero : (n - 1 + 1 - (n - 1 + 1) + k - 1).choose k * (n - 1 + 1) ^ s = 0 := by
    have hidx : n - 1 + 1 - (n - 1 + 1) + k - 1 = k - 1 := by omega
    rw [hidx, Nat.choose_eq_zero_of_lt (by omega : k - 1 < k), zero_mul]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_Icc] at hr
  have hidx : n - 1 - r + k = n - 1 + 1 - r + k - 1 := by omega
  rw [hidx]

/-- Main recurrence relation for `k`-fold nested power sums: for `1 ≤ n`, `1 ≤ k`, and `1 ≤ m`,
`(F(n, m, k) : ℤ) = n * F(n, m - 1, k) - k * F(n - 1, m - 1, k + 1)`. -/
theorem nestedPowerSum_recurrence {n m k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (nestedPowerSum n m k : ℤ) =
      (n : ℤ) * nestedPowerSum n (m - 1) k -
        (k : ℤ) * nestedPowerSum (n - 1) (m - 1) (k + 1) := by
  rw [nestedPowerSum_eq_sum_choose n m hk, nestedPowerSum_eq_sum_choose n (m - 1) hk,
    nestedPowerSum_eq_sum_choose (n - 1) (m - 1) (by omega : 1 ≤ k + 1)]
  have hshift :
      ∑ r ∈ Finset.Icc 1 (n - 1), (n - 1 - r + (k + 1) - 1).choose (k + 1 - 1) * r ^ (m - 1) =
        ∑ r ∈ Finset.Icc 1 n, (n - r + k - 1).choose k * r ^ (m - 1) := by
    rw [← sum_Icc_pred_choose_eq_sum_Icc hn hk (m - 1)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h1 : n - 1 - r + (k + 1) - 1 = n - 1 - r + k := by omega
    rw [h1]
    rfl
  rw [hshift]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_Icc] at hr
  have hker := mul_choose_sub_mul_choose_eq hr.2 hk
  have hpow : (r : ℤ) * (r : ℤ) ^ (m - 1) = (r : ℤ) ^ m := by
    conv_rhs => rw [← Nat.sub_add_cancel hm]
    rw [pow_succ']
  calc
    (((n - r + k - 1).choose (k - 1) : ℤ) * (r : ℤ) ^ m) =
        ((r : ℤ) * ((n - r + k - 1).choose (k - 1) : ℤ)) * (r : ℤ) ^ (m - 1) := by
      rw [← hpow]
      ring
    _ = ((n : ℤ) * ((n - r + k - 1).choose (k - 1) : ℤ) -
          (k : ℤ) * ((n - r + k - 1).choose k : ℤ)) * (r : ℤ) ^ (m - 1) := by
      rw [hker]
    _ = (n : ℤ) * (((n - r + k - 1).choose (k - 1) : ℤ) * (r : ℤ) ^ (m - 1)) -
          (k : ℤ) * (((n - r + k - 1).choose k : ℤ) * (r : ℤ) ^ (m - 1)) := by
      ring

/-- Additive natural-number form of the main recurrence: for `1 ≤ n`, `1 ≤ k`, and `1 ≤ m`,
`F(n, m, k) + k * F(n - 1, m - 1, k + 1) = n * F(n, m - 1, k)`. -/
theorem nestedPowerSum_add_mul_eq {n m k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    nestedPowerSum n m k + k * nestedPowerSum (n - 1) (m - 1) (k + 1) =
      n * nestedPowerSum n (m - 1) k := by
  have h := nestedPowerSum_recurrence hn hk hm
  omega

/-- Upper-bound inequality `k * F(n - 1, m - 1, k + 1) ≤ n * F(n, m - 1, k)` ensuring that
natural-number subtraction in `nestedPowerSum_recurrence_nat` is exact (non-truncating). -/
theorem mul_nestedPowerSum_le_mul_nestedPowerSum {n m k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hm : 1 ≤ m) :
    k * nestedPowerSum (n - 1) (m - 1) (k + 1) ≤ n * nestedPowerSum n (m - 1) k := by
  have h := nestedPowerSum_add_mul_eq hn hk hm
  omega

/-- Natural-number form of the main recurrence: for `1 ≤ n`, `1 ≤ k`, and `1 ≤ m`,
`F(n, m, k) = n * F(n, m - 1, k) - k * F(n - 1, m - 1, k + 1)`. -/
theorem nestedPowerSum_recurrence_nat {n m k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    nestedPowerSum n m k =
      n * nestedPowerSum n (m - 1) k - k * nestedPowerSum (n - 1) (m - 1) (k + 1) := by
  have h := nestedPowerSum_add_mul_eq hn hk hm
  omega

/-- Main recurrence stated in Butler and Karasik's `S_k(n)` notation: for `1 ≤ n`, `1 ≤ k`, and
`1 ≤ m`, `(S_k^{(m)}(n) : ℤ) = n * S_k^{(m - 1)}(n) - k * S_{k + 1}^{(m - 1)}(n - 1)`. -/
theorem butlerKarasikSum_recurrence {n m k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (butlerKarasikSum m k n : ℤ) =
      (n : ℤ) * butlerKarasikSum (m - 1) k n -
        (k : ℤ) * butlerKarasikSum (m - 1) (k + 1) (n - 1) := by
  simp only [butlerKarasikSum_eq_nestedPowerSum]
  exact nestedPowerSum_recurrence hn hk hm

/-- Sharpness of the `1 ≤ m` hypothesis in `nestedPowerSum_recurrence`: at `m = 0` (with `n = 2`,
`k = 1`), `F(2, 0, 1) = 2`, whereas `2 * F(2, 0, 1) - 1 * F(1, 0, 2) = 3`. -/
theorem nestedPowerSum_zero_pow_ne_recurrence_rhs :
    (nestedPowerSum 2 0 1 : ℤ) ≠
      (2 : ℤ) * nestedPowerSum 2 0 1 - (1 : ℤ) * nestedPowerSum 1 0 2 := by
  rw [nestedPowerSum_zero_pow_one, nestedPowerSum_zero_left 0 0 |> fun _ ↦
    nestedPowerSum_one_left 0 (by omega : 1 ≤ 2)]
  omega

/-- General failure of the `1 ≤ m` recurrence at `m = 0`: for every `2 ≤ n` and `1 ≤ k`,
`F(n, 0, k) ≠ n * F(n, 0, k) - k * F(n - 1, 0, k + 1)` in `ℤ`, because
`F(n, 0, k) = C(n + k - 1, k)` and `F(n - 1, 0, k + 1) = C(n + k - 1, k + 1)` satisfy
`(k + 1) * ((n - 1) * C - k * C') = (n - 1) * C > 0`. -/
theorem nestedPowerSum_zero_pow_ne_recurrence_rhs_of_two_le {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    (nestedPowerSum n 0 k : ℤ) ≠
      (n : ℤ) * nestedPowerSum n 0 k - (k : ℤ) * nestedPowerSum (n - 1) 0 (k + 1) := by
  rw [nestedPowerSum_zero_pow n hk, nestedPowerSum_zero_pow (n - 1) (by omega : 1 ≤ k + 1)]
  have htop : n - 1 + (k + 1) - 1 = n + k - 1 := by omega
  rw [htop]
  intro heq
  have h1 :
      ((n - 1 : ℕ) : ℤ) * ((n + k - 1).choose k : ℤ) =
        (k : ℤ) * ((n + k - 1).choose (k + 1) : ℤ) := by
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)]
    linarith
  have hnat : (n - 1) * (n + k - 1).choose k = k * (n + k - 1).choose (k + 1) := by
    exact_mod_cast h1
  have hbinom := Nat.choose_succ_right_eq (n + k - 1) k
  have hsub : n + k - 1 - k = n - 1 := by omega
  rw [hsub] at hbinom
  have hpos_choose : 0 < (n + k - 1).choose k := Nat.choose_pos (by omega)
  have hpos_prod : 0 < (n - 1) * (n + k - 1).choose k := Nat.mul_pos (by omega) hpos_choose
  nlinarith

/-! ### Equivalence with Cereceda's hypersum recurrence -/

/-- Pointwise telescoping equivalence between Cereceda's recurrence at `(n, m, k)` and
Povolotsky's recurrence at `(n, m + 1, k)` under the discrete difference identity
`G(n, m, k + 1) - G(n - 1, m, k + 1) = G(n, m, k)`. -/
theorem cereceda_recurrence_pointwise_iff (G : ℕ → ℕ → ℕ → ℚ) {n m k : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hdiff : G n m (k + 1) - G (n - 1) m (k + 1) = G n m k) :
    G n m k =
        ((k : ℚ) / ((n : ℚ) + k)) * G n m (k + 1) +
          (1 / ((n : ℚ) + k)) * G n (m + 1) k ↔
      G n (m + 1) k = (n : ℚ) * G n m k - (k : ℚ) * G (n - 1) m (k + 1) := by
  have hnk : ((n : ℚ) + k) ≠ 0 := by
    have hn' : (1 : ℚ) ≤ n := Nat.one_le_cast.mpr hn
    have hk' : (1 : ℚ) ≤ k := Nat.one_le_cast.mpr hk
    linarith
  have hstep :
      (k : ℚ) * G n m k = (k : ℚ) * G n m (k + 1) - (k : ℚ) * G (n - 1) m (k + 1) := by
    calc
      (k : ℚ) * G n m k = (k : ℚ) * (G n m (k + 1) - G (n - 1) m (k + 1)) := by
        rw [← hdiff]
      _ = (k : ℚ) * G n m (k + 1) - (k : ℚ) * G (n - 1) m (k + 1) := by
        ring
  constructor
  · intro hCer
    have hmul :
        ((n : ℚ) + k) * G n m k = (k : ℚ) * G n m (k + 1) + G n (m + 1) k := by
      calc
        ((n : ℚ) + k) * G n m k =
            ((n : ℚ) + k) *
              (((k : ℚ) / ((n : ℚ) + k)) * G n m (k + 1) +
                (1 / ((n : ℚ) + k)) * G n (m + 1) k) := by
          rw [← hCer]
        _ = (k : ℚ) * G n m (k + 1) + G n (m + 1) k := by
          field_simp [hnk]
    rw [add_mul] at hmul
    linarith
  · intro hPov
    have hmul :
        ((n : ℚ) + k) * G n m k = (k : ℚ) * G n m (k + 1) + G n (m + 1) k := by
      rw [add_mul]
      linarith
    calc
      G n m k = (((n : ℚ) + k) * G n m k) / ((n : ℚ) + k) := by
        field_simp [hnk]
      _ = ((k : ℚ) * G n m (k + 1) + G n (m + 1) k) / ((n : ℚ) + k) := by
        rw [hmul]
      _ = ((k : ℚ) / ((n : ℚ) + k)) * G n m (k + 1) + (1 / ((n : ℚ) + k)) * G n (m + 1) k := by
        ring

/-- Structural telescoping equivalence between Cereceda's recurrence (for `1 ≤ n`, `1 ≤ k`, and
all `m`) and Povolotsky's recurrence (for `1 ≤ n`, `1 ≤ k`, and `1 ≤ m`) for any three-parameter
family `G : ℕ → ℕ → ℕ → ℚ` satisfying the discrete difference identity
`G(n, m, k) - G(n - 1, m, k) = G(n, m, k - 1)` for `1 ≤ n` and `2 ≤ k`. -/
theorem cereceda_recurrence_iff_recurrence (G : ℕ → ℕ → ℕ → ℚ)
    (hdiff : ∀ {n m k : ℕ}, 1 ≤ n → 2 ≤ k → G n m k - G (n - 1) m k = G n m (k - 1)) :
    (∀ {n k : ℕ} (m : ℕ), 1 ≤ n → 1 ≤ k →
        G n m k =
          ((k : ℚ) / ((n : ℚ) + k)) * G n m (k + 1) +
            (1 / ((n : ℚ) + k)) * G n (m + 1) k) ↔
      (∀ {n m k : ℕ}, 1 ≤ n → 1 ≤ k → 1 ≤ m →
        G n m k =
          (n : ℚ) * G n (m - 1) k - (k : ℚ) * G (n - 1) (m - 1) (k + 1)) := by
  constructor
  · intro hCer n m k hn hk hm
    have hc := hCer (m - 1) hn hk
    rw [Nat.sub_add_cancel hm] at hc
    have hd := hdiff (n := n) (m := m - 1) (k := k + 1) hn (by omega)
    simp only [Nat.add_sub_cancel] at hd
    have hnk : ((n : ℚ) + k) ≠ 0 := by
      have hn' : (1 : ℚ) ≤ n := Nat.one_le_cast.mpr hn
      have hk' : (1 : ℚ) ≤ k := Nat.one_le_cast.mpr hk
      linarith
    have hmul :
        ((n : ℚ) + k) * G n (m - 1) k = (k : ℚ) * G n (m - 1) (k + 1) + G n m k := by
      calc
        ((n : ℚ) + k) * G n (m - 1) k =
            ((n : ℚ) + k) *
              (((k : ℚ) / ((n : ℚ) + k)) * G n (m - 1) (k + 1) +
                (1 / ((n : ℚ) + k)) * G n m k) := by
          rw [← hc]
        _ = (k : ℚ) * G n (m - 1) (k + 1) + G n m k := by
          field_simp [hnk]
    have hstep : G n (m - 1) (k + 1) = G (n - 1) (m - 1) (k + 1) + G n (m - 1) k := by
      linarith [hd]
    rw [hstep] at hmul
    linarith
  · intro hPov n k m hn hk
    have hp := hPov (m := m + 1) hn hk (Nat.le_add_left 1 m)
    simp only [Nat.add_sub_cancel] at hp
    have hd := hdiff (n := n) (m := m) (k := k + 1) hn (by omega)
    simp only [Nat.add_sub_cancel] at hd
    have hnk : ((n : ℚ) + k) ≠ 0 := by
      have hn' : (1 : ℚ) ≤ n := Nat.one_le_cast.mpr hn
      have hk' : (1 : ℚ) ≤ k := Nat.one_le_cast.mpr hk
      linarith
    have hstep : G (n - 1) m (k + 1) = G n m (k + 1) - G n m k := by
      linarith [hd]
    rw [hstep] at hp
    have hmul :
        ((n : ℚ) + k) * G n m k = (k : ℚ) * G n m (k + 1) + G n (m + 1) k := by
      linarith
    calc
      G n m k = (((n : ℚ) + k) * G n m k) / ((n : ℚ) + k) := by
        field_simp [hnk]
      _ = ((k : ℚ) * G n m (k + 1) + G n (m + 1) k) / ((n : ℚ) + k) := by
        rw [hmul]
      _ = ((k : ℚ) / ((n : ℚ) + k)) * G n m (k + 1) + (1 / ((n : ℚ) + k)) * G n (m + 1) k := by
        ring

/-- Cereceda's recurrence for nested power sums: for `1 ≤ n`, `1 ≤ k`, and all `m`,
`(F(n, m, k) : ℚ) = (k / (n + k)) * F(n, m, k + 1) + (1 / (n + k)) * F(n, m + 1, k)`. -/
theorem nestedPowerSum_cereceda_recurrence {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (m : ℕ) :
    (nestedPowerSum n m k : ℚ) =
      ((k : ℚ) / ((n : ℚ) + k)) * nestedPowerSum n m (k + 1) +
        (1 / ((n : ℚ) + k)) * nestedPowerSum n (m + 1) k := by
  let G : ℕ → ℕ → ℕ → ℚ := fun a b c ↦ (nestedPowerSum a b c : ℚ)
  have hdiff : ∀ {a b c : ℕ}, 1 ≤ a → 2 ≤ c → G a b c - G (a - 1) b c = G a b (c - 1) := by
    intro a b c ha hc
    have hz := congrArg (Int.cast (R := ℚ)) (nestedPowerSum_sub_pred ha hc b)
    simpa [G] using hz
  have hPov :
      ∀ {a b c : ℕ}, 1 ≤ a → 1 ≤ c → 1 ≤ b →
        G a b c = (a : ℚ) * G a (b - 1) c - (c : ℚ) * G (a - 1) (b - 1) (c + 1) := by
    intro a b c ha hc hb
    have hz := congrArg (Int.cast (R := ℚ)) (nestedPowerSum_recurrence ha hc hb)
    simpa [G] using hz
  exact (cereceda_recurrence_iff_recurrence G hdiff).mpr hPov m hn hk

/-- Cleared-denominator natural-number form of Cereceda's recurrence: for `1 ≤ n`, `1 ≤ k`, and
all `m`, `(n + k) * F(n, m, k) = k * F(n, m, k + 1) + F(n, m + 1) k`. -/
theorem add_mul_nestedPowerSum_cereceda_eq {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (m : ℕ) :
    (n + k) * nestedPowerSum n m k =
      k * nestedPowerSum n m (k + 1) + nestedPowerSum n (m + 1) k := by
  have h1 := nestedPowerSum_add_mul_eq (n := n) (m := m + 1) (k := k) hn hk (by omega)
  simp only [Nat.add_sub_cancel] at h1
  have h2 := nestedPowerSum_add_pred_level (n := n) (k := k + 1) hn (by omega) m
  simp only [Nat.add_sub_cancel] at h2
  calc
    (n + k) * nestedPowerSum n m k =
        n * nestedPowerSum n m k + k * nestedPowerSum n m k := by ring
    _ = nestedPowerSum n (m + 1) k +
          k * (nestedPowerSum (n - 1) m (k + 1) + nestedPowerSum n m k) := by
        rw [← h1]
        ring
    _ = k * nestedPowerSum n m (k + 1) + nestedPowerSum n (m + 1) k := by
        rw [h2]
        ring

/-! ### Closed forms for `m = 1` and `m = 3` (OEIS specializations) -/

/-- Closed binomial evaluation at exponent `m = 1` for arbitrary nesting level `1 ≤ k`, derived
from `nestedPowerSum_recurrence` and the `m = 0` hockey-stick formula `nestedPowerSum_zero_pow`:
`F(n, 1, k) = (n + k).choose (k + 1)`. -/
theorem nestedPowerSum_one_pow (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    nestedPowerSum n 1 k = (n + k).choose (k + 1) := by
  cases n with
  | zero =>
    simp [Nat.choose_succ_self]
  | succ n =>
    have hrec := nestedPowerSum_add_mul_eq (n := n + 1) (m := 1) (k := k) (by omega) hk (by omega)
    simp only [Nat.sub_self, nestedPowerSum_zero_pow _ hk,
      nestedPowerSum_zero_pow _ (by omega : 1 ≤ k + 1)] at hrec
    have htop1 : n + 1 + k - 1 = n + k := by omega
    have htop2 : n + 1 - 1 + (k + 1) - 1 = n + k := by omega
    rw [htop1, htop2] at hrec
    have hpascal : (n + k + 1).choose (k + 1) = (n + k).choose k + (n + k).choose (k + 1) :=
      Nat.choose_succ_succ' (n + k) k
    have habs :
        (n + k + 1) * (n + k).choose k = (n + k + 1).choose (k + 1) * (k + 1) :=
      Nat.add_one_mul_choose_eq (n + k) k
    have hlin :
        nestedPowerSum (n + 1) 1 k = (n + 1 + k).choose (k + 1) := by
      have h1 : n + 1 + k = n + k + 1 := by omega
      rw [h1]
      nlinarith [hrec, hpascal, habs]
    exact hlin

/-- Cleared-denominator triangular identity `2 * F(n, 1, 1) = n * (n + 1)`. -/
theorem two_mul_nestedPowerSum_one_one (n : ℕ) :
    2 * nestedPowerSum n 1 1 = n * (n + 1) := by
  rw [nestedPowerSum_one_pow n (by omega : 1 ≤ 1)]
  have h := Nat.add_one_mul_choose_eq n 1
  simp only [Nat.choose_one_right] at h
  linarith

/-- Rational triangular formula `F(n, 1, 1) = n * (n + 1) / 2`. -/
theorem nestedPowerSum_one_one_rat (n : ℕ) :
    (nestedPowerSum n 1 1 : ℚ) = (n : ℚ) * (n + 1) / 2 := by
  have h := congrArg (Nat.cast (R := ℚ)) (two_mul_nestedPowerSum_one_one n)
  push_cast at h
  linarith

/-- Exact natural-number triangular formula `F(n, 1, 1) = n * (n + 1) / 2`. -/
theorem nestedPowerSum_one_one (n : ℕ) :
    nestedPowerSum n 1 1 = n * (n + 1) / 2 := by
  have h := two_mul_nestedPowerSum_one_one n
  omega

/-- Cleared-denominator tetrahedral identity `6 * F(n, 1, 2) = n * (n + 1) * (n + 2)`. -/
theorem six_mul_nestedPowerSum_one_two (n : ℕ) :
    6 * nestedPowerSum n 1 2 = n * (n + 1) * (n + 2) := by
  rw [nestedPowerSum_one_pow n (by omega : 1 ≤ 2)]
  have h2 := Nat.add_one_mul_choose_eq (n + 1) 2
  have h1 := Nat.add_one_mul_choose_eq n 1
  simp only [Nat.choose_one_right] at h1
  have hidx : n + 1 + 1 = n + 2 := by omega
  rw [hidx] at h2
  nlinarith

/-- Rational tetrahedral formula `F(n, 1, 2) = n * (n + 1) * (n + 2) / 6` (OEIS A000292). -/
theorem nestedPowerSum_one_two_rat (n : ℕ) :
    (nestedPowerSum n 1 2 : ℚ) = (n : ℚ) * (n + 1) * (n + 2) / 6 := by
  have h := congrArg (Nat.cast (R := ℚ)) (six_mul_nestedPowerSum_one_two n)
  push_cast at h
  linarith

/-- Exact natural-number tetrahedral formula `F(n, 1, 2) = n * (n + 1) * (n + 2) / 6`
(OEIS A000292). -/
theorem nestedPowerSum_one_two (n : ℕ) :
    nestedPowerSum n 1 2 = n * (n + 1) * (n + 2) / 6 := by
  have h := six_mul_nestedPowerSum_one_two n
  omega

/-- Cleared-denominator pentatope identity
`24 * F(n, 1, 3) = n * (n + 1) * (n + 2) * (n + 3)`. -/
theorem twentyFour_mul_nestedPowerSum_one_three (n : ℕ) :
    24 * nestedPowerSum n 1 3 = n * (n + 1) * (n + 2) * (n + 3) := by
  rw [nestedPowerSum_one_pow n (by omega : 1 ≤ 3)]
  have h3 := Nat.add_one_mul_choose_eq (n + 2) 3
  have h2 := Nat.add_one_mul_choose_eq (n + 1) 2
  have h1 := Nat.add_one_mul_choose_eq n 1
  simp only [Nat.choose_one_right] at h1
  have hidx3 : n + 2 + 1 = n + 3 := by omega
  have hidx2 : n + 1 + 1 = n + 2 := by omega
  rw [hidx3] at h3
  rw [hidx2] at h2
  have hstep2 : 6 * (n + 2).choose 3 = n * (n + 1) * (n + 2) := by nlinarith
  calc
    24 * (n + 3).choose 4 = 6 * ((n + 3).choose 4 * 4) := by ring
    _ = 6 * ((n + 3) * (n + 2).choose 3) := by rw [← h3]
    _ = (6 * (n + 2).choose 3) * (n + 3) := by ring
    _ = n * (n + 1) * (n + 2) * (n + 3) := by rw [hstep2]

/-- Rational pentatope formula `F(n, 1, 3) = n * (n + 1) * (n + 2) * (n + 3) / 24`
(OEIS A000332). -/
theorem nestedPowerSum_one_three_rat (n : ℕ) :
    (nestedPowerSum n 1 3 : ℚ) = (n : ℚ) * (n + 1) * (n + 2) * (n + 3) / 24 := by
  have h := congrArg (Nat.cast (R := ℚ)) (twentyFour_mul_nestedPowerSum_one_three n)
  push_cast at h
  linarith

/-- Exact natural-number pentatope formula `F(n, 1, 3) = n * (n + 1) * (n + 2) * (n + 3) / 24`
(OEIS A000332). -/
theorem nestedPowerSum_one_three (n : ℕ) :
    nestedPowerSum n 1 3 = n * (n + 1) * (n + 2) * (n + 3) / 24 := by
  have h := twentyFour_mul_nestedPowerSum_one_three n
  omega

/-- Nicomachus's identity relating `F(n, 3, 1)` to the square of `F(n, 1, 1)` (OEIS A000537). -/
theorem nestedPowerSum_three_one_eq_sq (n : ℕ) :
    nestedPowerSum n 3 1 = nestedPowerSum n 1 1 ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep3 : nestedPowerSum (n + 1) 3 1 = nestedPowerSum n 3 1 + (n + 1) ^ 3 := by
      simp [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    have hstep1 : nestedPowerSum (n + 1) 1 1 = nestedPowerSum n 1 1 + (n + 1) := by
      simp [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    have htri := two_mul_nestedPowerSum_one_one n
    rw [hstep3, ih, hstep1]
    nlinarith

/-- Rational sum-of-cubes formula `F(n, 3, 1) = (n * (n + 1) / 2) ^ 2` (OEIS A000537). -/
theorem nestedPowerSum_three_one_rat (n : ℕ) :
    (nestedPowerSum n 3 1 : ℚ) = ((n : ℚ) * (n + 1) / 2) ^ 2 := by
  rw [nestedPowerSum_three_one_eq_sq, Nat.cast_pow, nestedPowerSum_one_one_rat]

/-- Exact natural-number sum-of-cubes formula `F(n, 3, 1) = (n * (n + 1) / 2) ^ 2`
(OEIS A000537). -/
theorem nestedPowerSum_three_one (n : ℕ) :
    nestedPowerSum n 3 1 = (n * (n + 1) / 2) ^ 2 := by
  rw [nestedPowerSum_three_one_eq_sq, nestedPowerSum_one_one]

/-! ### Non-degenerate intended-domain sanity checks -/

/-- Concrete evaluation `F(3, 2, 2) = 20` on non-degenerate parameters `n = 3`, `m = 2`, `k = 2`,
jointly witnessing both the main recurrence `20 = 3 * 10 - 2 * 5` and Cereceda's recurrence
`10 = (2 / 5) * 15 + (1 / 5) * 20` at `(n, m, k) = (3, 1, 2)`. -/
theorem nestedPowerSum_three_two_two_benchmark :
    nestedPowerSum 3 2 2 = 20 ∧
      (nestedPowerSum 3 2 2 : ℤ) =
        3 * nestedPowerSum 3 1 2 - 2 * nestedPowerSum 2 1 3 ∧
      (nestedPowerSum 3 1 2 : ℚ) =
        (2 / 5 : ℚ) * nestedPowerSum 3 1 3 + (1 / 5 : ℚ) * nestedPowerSum 3 2 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [nestedPowerSum_eq_sum_choose 3 2 (by omega)]
    decide
  · simpa using nestedPowerSum_recurrence (n := 3) (m := 2) (k := 2) (by omega) (by omega)
      (by omega)
  · have h := nestedPowerSum_cereceda_recurrence (n := 3) (k := 2) (by omega) (by omega) 1
    norm_num at h ⊢
    exact h

/-- Unconditional non-degenerate joint-hypothesis witness verifying the closed binomial form,
discrete difference identity, `m = 0` hockey-stick and Pascal formulas, Butler–Karasik
correspondence, main recurrence, Cereceda's recurrence, `m = 1` binomial evaluation, and OEIS
specializations on concrete parameters `(n, m, k) = (3, 2, 2)` and `(4, 1, 3)`. -/
theorem nestedPowerSum_intended_domain_witness :
    nestedPowerSum 3 2 2 = 20 ∧
      nestedPowerSum 4 1 3 = 35 ∧
      nestedPowerSum 3 2 2 =
        ∑ r ∈ Finset.Icc 1 3, (3 - r + 2 - 1).choose (2 - 1) * r ^ 2 ∧
      nestedPowerSum 4 1 3 =
        ∑ r ∈ Finset.Icc 1 4, (4 - r + 3 - 1).choose (3 - 1) * r ^ 1 ∧
      (nestedPowerSum 3 2 2 : ℤ) - nestedPowerSum 2 2 2 = nestedPowerSum 3 2 1 ∧
      (nestedPowerSum 4 1 3 : ℤ) - nestedPowerSum 3 1 3 = nestedPowerSum 4 1 2 ∧
      nestedPowerSum 3 0 2 = (3 + 2 - 1).choose 2 ∧
      nestedPowerSum 4 0 3 = (4 + 3 - 1).choose 3 ∧
      nestedPowerSum 3 0 2 = nestedPowerSum 2 0 2 + nestedPowerSum 3 0 1 ∧
      nestedPowerSum 4 0 3 = nestedPowerSum 3 0 3 + nestedPowerSum 4 0 2 ∧
      butlerKarasikSum 2 2 3 = nestedPowerSum 3 2 2 ∧
      butlerKarasikSum 1 3 4 = nestedPowerSum 4 1 3 ∧
      (nestedPowerSum 3 2 2 : ℤ) =
        3 * nestedPowerSum 3 1 2 - 2 * nestedPowerSum 2 1 3 ∧
      (nestedPowerSum 4 1 3 : ℤ) =
        4 * nestedPowerSum 4 0 3 - 3 * nestedPowerSum 3 0 4 ∧
      (nestedPowerSum 3 2 2 : ℚ) =
        (2 / 5 : ℚ) * nestedPowerSum 3 2 3 + (1 / 5 : ℚ) * nestedPowerSum 3 3 2 ∧
      (nestedPowerSum 4 1 3 : ℚ) =
        (3 / 7 : ℚ) * nestedPowerSum 4 1 4 + (1 / 7 : ℚ) * nestedPowerSum 4 2 3 ∧
      nestedPowerSum 3 1 2 = (3 + 2).choose 3 ∧
      nestedPowerSum 4 1 3 = (4 + 3).choose 4 ∧
      nestedPowerSum 3 1 1 = 3 * (3 + 1) / 2 ∧
      nestedPowerSum 4 1 1 = 4 * (4 + 1) / 2 ∧
      nestedPowerSum 3 1 2 = 3 * (3 + 1) * (3 + 2) / 6 ∧
      nestedPowerSum 4 1 2 = 4 * (4 + 1) * (4 + 2) / 6 ∧
      nestedPowerSum 3 1 3 = 3 * (3 + 1) * (3 + 2) * (3 + 3) / 24 ∧
      nestedPowerSum 4 1 3 = 4 * (4 + 1) * (4 + 2) * (4 + 3) / 24 ∧
      nestedPowerSum 3 3 1 = (3 * (3 + 1) / 2) ^ 2 ∧
      nestedPowerSum 4 3 1 = (4 * (4 + 1) / 2) ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [nestedPowerSum_eq_sum_choose 3 2 (by omega)]
    decide
  · rw [nestedPowerSum_eq_sum_choose 4 1 (by omega)]
    decide
  · exact nestedPowerSum_eq_sum_choose 3 2 (by omega)
  · exact nestedPowerSum_eq_sum_choose 4 1 (by omega)
  · simpa using nestedPowerSum_sub_pred (n := 3) (k := 2) (by omega) (by omega) 2
  · simpa using nestedPowerSum_sub_pred (n := 4) (k := 3) (by omega) (by omega) 1
  · exact nestedPowerSum_zero_pow 3 (by omega)
  · exact nestedPowerSum_zero_pow 4 (by omega)
  · simpa using nestedPowerSum_zero_pow_recurrence (n := 3) (k := 2) (by omega) (by omega)
  · simpa using nestedPowerSum_zero_pow_recurrence (n := 4) (k := 3) (by omega) (by omega)
  · exact butlerKarasikSum_eq_nestedPowerSum 2 2 3
  · exact butlerKarasikSum_eq_nestedPowerSum 1 3 4
  · simpa using nestedPowerSum_recurrence (n := 3) (m := 2) (k := 2) (by omega) (by omega)
      (by omega)
  · simpa using nestedPowerSum_recurrence (n := 4) (m := 1) (k := 3) (by omega) (by omega)
      (by omega)
  · have h := nestedPowerSum_cereceda_recurrence (n := 3) (k := 2) (by omega) (by omega) 2
    norm_num at h ⊢
    exact h
  · have h := nestedPowerSum_cereceda_recurrence (n := 4) (k := 3) (by omega) (by omega) 1
    norm_num at h ⊢
    exact h
  · exact nestedPowerSum_one_pow 3 (by omega)
  · exact nestedPowerSum_one_pow 4 (by omega)
  · exact nestedPowerSum_one_one 3
  · exact nestedPowerSum_one_one 4
  · exact nestedPowerSum_one_two 3
  · exact nestedPowerSum_one_two 4
  · exact nestedPowerSum_one_three 3
  · exact nestedPowerSum_one_three 4
  · exact nestedPowerSum_three_one 3
  · exact nestedPowerSum_three_one 4

end Papers.arxiv_2511_15729
