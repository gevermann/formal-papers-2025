module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong-Hua Wang, Michael X. X. Zhong,
   "Congruences for sums of Delannoy numbers and polynomials", arXiv:2505.05728,
   https://arxiv.org/abs/2505.05728. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_05728/README.md.
-/

public import Mathlib.Data.Nat.ModEq
public import Papers.arxiv_2505_05728.DelannoySchroder

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-Power Supercongruences for Central Delannoy and Large Schröder Numbers

This module formalizes $2$-adic supercongruences for central Delannoy numbers $D_n$ and large
Schröder numbers $S_n$ at indices $2^a$ and $2^a \pm 1$ ($a \ge 2$) from Wang and Zhong,
*"Congruences for sums of Delannoy numbers and polynomials"* (`arXiv:2505.05728`), proved
unconditionally under standard Lean axioms.

## Main declarations

- `centralDelannoyNumber_two_pow_modEq`: Lengyel's congruence
  $D_{2^a} \equiv 1 \pmod{4^{a + 1}}$ for $a \ge 2$.
- `largeSchroderNumber_two_pow_modEq`: Lengyel's congruence
  $S_{2^a} \equiv 2 - 2^{a + 1} \pmod{2^{2a + 1}}$ for $a \ge 2$.
- `centralDelannoyNumber_two_pow_add_one_modEq`: the supercongruence
  $D_{2^a + 1} \equiv 3 + 2^{a + 2} \pmod{4^{a + 1}}$ for $a \ge 2$.
- `centralDelannoyNumber_two_pow_sub_one_modEq`: the supercongruence
  $D_{2^a - 1} \equiv -1 \pmod{4^{a + 1}}$ for $a \ge 2$.

## Source correspondence

- `Dn-20250509.tex` (Section 3):
  - `centralDelannoyNumber_two_pow_modEq` and `largeSchroderNumber_two_pow_modEq` formalize
    Lengyel's congruences for $D_{2^a}$ and $S_{2^a}$.
  - `centralDelannoyNumber_two_pow_add_one_modEq` and
    `centralDelannoyNumber_two_pow_sub_one_modEq` formalize the main supercongruences for
    $D_{2^a + 1}$ and $D_{2^a - 1}$.

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib

namespace Papers.arxiv_2505_05728

/-! ### Elementary $2$-adic Valuation and Divisibility Helpers -/

private lemma two_mul_le_two_pow (m : ℕ) : 2 * m ≤ 2 ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
    · decide
    · have h2 : 2 ≤ 2 ^ m := calc 2 = 2 * 1 := by ring
        _ ≤ 2 * m := by omega
        _ ≤ 2 ^ m := ih
      calc 2 * (m + 1) = 2 * m + 2 := by ring
        _ ≤ 2 ^ m + 2 ^ m := by omega
        _ = 2 ^ (m + 1) := by ring

private lemma four_le_two_pow {a : ℕ} (ha : 2 ≤ a) : 4 ≤ 2 ^ a :=
  calc 4 = 2 ^ 2 := by decide
    _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha

private lemma two_pow_padicValNat_le {k : ℕ} (hk : 0 < k) : 2 ^ padicValNat 2 k ≤ k := by
  rw [Nat.padicValNat_def]
  exact Nat.le_of_dvd hk (pow_multiplicity_dvd 2 k)

private lemma log_two_add_padicValNat_succ_le {k : ℕ} (hk : 1 ≤ k) :
    Nat.log 2 k + padicValNat 2 k + padicValNat 2 (k + 1) ≤ k := by
  have hL : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by omega)
  have hV : 2 ^ (padicValNat 2 k + padicValNat 2 (k + 1)) ≤ k + 1 := by
    by_cases hkEven : 2 ∣ k
    · have hv1 : padicValNat 2 (k + 1) = 0 := by
        rw [Nat.padicValNat_def]; exact multiplicity_eq_zero_of_not_dvd (by omega)
      rw [hv1, add_zero]; exact (two_pow_padicValNat_le (by omega)).trans (Nat.le_succ k)
    · have hv0 : padicValNat 2 k = 0 := by
        rw [Nat.padicValNat_def]; exact multiplicity_eq_zero_of_not_dvd hkEven
      rw [hv0, zero_add]; exact two_pow_padicValNat_le (by omega)
  set L : ℕ := Nat.log 2 k
  set V : ℕ := padicValNat 2 k + padicValNat 2 (k + 1)
  rw [add_assoc]; change L + V ≤ k
  rcases le_or_gt V L with hVL | hLV
  · calc L + V ≤ 2 * L := by omega
      _ ≤ 2 ^ L := two_mul_le_two_pow L
      _ ≤ k := hL
  · have hSub : 2 * V - 1 ≤ 2 ^ V - 1 := Nat.sub_le_sub_right (two_mul_le_two_pow V) 1
    calc L + V ≤ 2 * V - 1 := by omega
      _ ≤ 2 ^ V - 1 := hSub
      _ ≤ k := by omega

private lemma two_mul_padicValNat_add_two_le {k v : ℕ} (hk : 6 ≤ k) (hv : 2 ^ v ≤ k) :
    2 * v + 2 ≤ k := by
  rcases le_or_gt v 2 with hv2 | hv3
  · omega
  · have h1 := two_mul_le_two_pow (v - 1)
    have h2 : 2 ^ v = 2 * 2 ^ (v - 1) := by rw [← pow_succ', show v - 1 + 1 = v by omega]
    omega

private lemma odd_part_mul_two_pow {n : ℕ} (hn : 0 < n) :
    ∃ m : ℕ, m % 2 = 1 ∧ n = 2 ^ padicValNat 2 n * m := by
  rw [Nat.padicValNat_def]
  obtain ⟨m, hm⟩ := pow_multiplicity_dvd 2 n
  refine ⟨m, ?_, hm⟩
  by_contra hmEven
  obtain ⟨m', rfl⟩ : 2 ∣ m := by omega
  have hDvd : 2 ^ (multiplicity 2 n + 1) ∣ n :=
    ⟨m', by calc n = 2 ^ multiplicity 2 n * (2 * m') := hm
      _ = 2 ^ (multiplicity 2 n + 1) * m' := by rw [pow_succ]; ring⟩
  have hLe := (Nat.pow_dvd_iff_le_multiplicity (by decide) hn.ne').mp hDvd
  omega

private lemma mul_choose_eq {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    k * n.choose k = n * (n - 1).choose (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  rcases le_or_gt j m with hjm | hmj
  · have h1 := Nat.choose_succ_succ m j
    have h2 := Nat.choose_succ_right_eq m j
    calc (j + 1) * (m + 1).choose (j + 1)
        = (j + 1) * m.choose j + m.choose (j + 1) * (j + 1) := by rw [h1]; ring
      _ = (j + 1 + (m - j)) * m.choose j := by rw [h2]; ring
      _ = (m + 1) * m.choose j := by rw [show j + 1 + (m - j) = m + 1 by omega]
  · rw [Nat.choose_eq_zero_of_lt (by omega : m + 1 < j + 1),
      Nat.choose_eq_zero_of_lt (by omega : m < j)]
    ring

private lemma two_mul_choose_two {n : ℕ} (hn : 1 ≤ n) : 2 * n.choose 2 = n * (n - 1) := by
  simpa using mul_choose_eq hn (by decide : 1 ≤ 2)

private lemma six_mul_choose_three {n : ℕ} (hn : 2 ≤ n) :
    6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  calc 6 * n.choose 3 = 2 * (3 * n.choose 3) := by ring
    _ = n * (2 * (n - 1).choose 2) := by rw [mul_choose_eq (by omega) (by decide)]; ring
    _ = n * (n - 1) * (n - 2) := by
        rw [two_mul_choose_two (by omega), show n - 1 - 1 = n - 2 by omega]; ring

private lemma twentyfour_mul_choose_four {n : ℕ} (hn : 3 ≤ n) :
    24 * n.choose 4 = n * (n - 1) * (n - 2) * (n - 3) := by
  calc 24 * n.choose 4 = 6 * (4 * n.choose 4) := by ring
    _ = n * (6 * (n - 1).choose 3) := by rw [mul_choose_eq (by omega) (by decide)]; ring
    _ = n * (n - 1) * (n - 2) * (n - 3) := by
        rw [six_mul_choose_three (by omega), show n - 1 - 1 = n - 2 by omega,
          show n - 1 - 2 = n - 3 by omega]; ring

private lemma onetwenty_mul_choose_five {n : ℕ} (hn : 4 ≤ n) :
    120 * n.choose 5 = n * (n - 1) * (n - 2) * (n - 3) * (n - 4) := by
  calc 120 * n.choose 5 = 24 * (5 * n.choose 5) := by ring
    _ = n * (24 * (n - 1).choose 4) := by rw [mul_choose_eq (by omega) (by decide)]; ring
    _ = n * (n - 1) * (n - 2) * (n - 3) * (n - 4) := by
        rw [twentyfour_mul_choose_four (by omega), show n - 1 - 1 = n - 2 by omega,
          show n - 1 - 2 = n - 3 by omega, show n - 1 - 3 = n - 4 by omega]; ring

private lemma four_pow_succ_dvd_of_two_pow_mul {a k e M X Y : ℕ}
    (hEq : 2 ^ e * M * X = 2 ^ (2 * a + k) * Y) (hM : M % 2 = 1) (hek : e + 2 ≤ k) :
    4 ^ (a + 1) ∣ X := by
  have h4 : 4 ^ (a + 1) = 2 ^ (2 * a + 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]; ring_nf
  have hPow : 2 ^ (2 * a + k) = 2 ^ e * 2 ^ (2 * a + (k - e)) := by
    rw [← pow_add, show e + (2 * a + (k - e)) = 2 * a + k by omega]
  rw [hPow, mul_assoc, mul_assoc] at hEq
  have hCancel := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos e) hEq
  have hDvd1 : 2 ^ (2 * a + 2) ∣ M * X := by
    rw [hCancel]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) Y
  have hCop : Nat.Coprime M (2 ^ (2 * a + 2)) :=
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hM)).pow_right _
  exact h4 ▸ hCop.symm.dvd_of_dvd_mul_left hDvd1

private lemma odd_factor_sq_modEq {s c C Q : ℕ}
    (hEq : c * C = 2 ^ s * Q) (hc : c % 2 = 1) (hQ : Q % 2 = 1) :
    ∃ R : ℕ, R % 2 = 1 ∧ C = 2 ^ s * R ∧ (R : ℤ) ^ 2 ≡ 1 [ZMOD 4] ∧
      (R : ℤ) ^ 2 ≡ 1 [ZMOD 2] := by
  have hCop : Nat.Coprime c (2 ^ s) :=
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hc)).pow_right s
  obtain ⟨R, hC⟩ := hCop.symm.dvd_of_dvd_mul_left ⟨Q, hEq⟩
  have hcR : c * R = Q := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos s) (by
    calc 2 ^ s * (c * R) = c * (2 ^ s * R) := by ring
      _ = c * C := by rw [← hC]
      _ = 2 ^ s * Q := hEq)
  have hR : R % 2 = 1 := by
    by_contra h
    have h2 : R % 2 = 0 := by omega
    have hQ0 : Q % 2 = 0 := by rw [← hcR, Nat.mul_mod, h2, mul_zero]; omega
    omega
  have hREq : (R : ℤ) = 2 * ((R / 2 : ℕ) : ℤ) + 1 := by omega
  refine ⟨R, hR, hC, ?_, ?_⟩
  · rw [Int.modEq_iff_dvd]
    exact ⟨-((R / 2 : ℕ) : ℤ) * (((R / 2 : ℕ) : ℤ) + 1), by rw [hREq]; ring⟩
  · rw [Int.modEq_iff_dvd]
    exact ⟨-(2 * ((R / 2 : ℕ) : ℤ) * (((R / 2 : ℕ) : ℤ) + 1)), by rw [hREq]; ring⟩

private lemma choose_sq_mul_two_pow_modEq_four_pow {a k s c n Q : ℕ}
    (hEq : c * n.choose k = 2 ^ s * Q) (hc : c % 2 = 1) (hQ : Q % 2 = 1)
    (hPow : 2 * s + k = 2 * a) :
    ((n.choose k ^ 2 * 2 ^ k : ℕ) : ℤ) ≡ (4 : ℤ) ^ a [ZMOD ((4 ^ (a + 1) : ℕ) : ℤ)] := by
  obtain ⟨R, _, hCh, hR4, _⟩ := odd_factor_sq_modEq hEq hc hQ
  have hCast : ((n.choose k ^ 2 * 2 ^ k : ℕ) : ℤ) = (4 : ℤ) ^ a * (R : ℤ) ^ 2 := by
    rw [hCh]; push_cast
    have h2 : (2 : ℤ) ^ (2 * s) * (2 : ℤ) ^ k = (4 : ℤ) ^ a := by
      rw [← pow_add, hPow, pow_mul]; norm_num
    calc ((2 : ℤ) ^ s * (R : ℤ)) ^ 2 * (2 : ℤ) ^ k
        = ((2 : ℤ) ^ (2 * s) * (2 : ℤ) ^ k) * (R : ℤ) ^ 2 := by rw [mul_pow, ← pow_mul]; ring
      _ = (4 : ℤ) ^ a * (R : ℤ) ^ 2 := by rw [h2]
  rw [hCast, Int.modEq_iff_dvd]
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hR4
  refine ⟨t, ?_⟩
  have h4 : (((4 ^ (a + 1) : ℕ) : ℤ)) = (4 : ℤ) ^ a * 4 := by push_cast; ring
  rw [h4]
  calc (4 : ℤ) ^ a - (4 : ℤ) ^ a * (R : ℤ) ^ 2 = (4 : ℤ) ^ a * (1 - (R : ℤ) ^ 2) := by ring
    _ = (4 : ℤ) ^ a * 4 * t := by rw [ht]; ring

private lemma choose_sq_mul_two_pow_modEq_two_mul_four_pow {a k s c n Q : ℕ}
    (hEq : c * n.choose k = 2 ^ s * Q) (hc : c % 2 = 1) (hQ : Q % 2 = 1)
    (hPow : 2 * s + k = 2 * a + 1) :
    ((n.choose k ^ 2 * 2 ^ k : ℕ) : ℤ) ≡ 2 * (4 : ℤ) ^ a [ZMOD ((4 ^ (a + 1) : ℕ) : ℤ)] := by
  obtain ⟨R, _, hCh, _, hR2⟩ := odd_factor_sq_modEq hEq hc hQ
  have hCast : ((n.choose k ^ 2 * 2 ^ k : ℕ) : ℤ) = 2 * (4 : ℤ) ^ a * (R : ℤ) ^ 2 := by
    rw [hCh]; push_cast
    have h2 : (2 : ℤ) ^ (2 * s) * (2 : ℤ) ^ k = 2 * (4 : ℤ) ^ a := by
      rw [← pow_add, hPow, pow_succ', pow_mul]; norm_num
    calc ((2 : ℤ) ^ s * (R : ℤ)) ^ 2 * (2 : ℤ) ^ k
        = ((2 : ℤ) ^ (2 * s) * (2 : ℤ) ^ k) * (R : ℤ) ^ 2 := by rw [mul_pow, ← pow_mul]; ring
      _ = 2 * (4 : ℤ) ^ a * (R : ℤ) ^ 2 := by rw [h2]
  rw [hCast, Int.modEq_iff_dvd]
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hR2
  refine ⟨t, ?_⟩
  have h4 : (((4 ^ (a + 1) : ℕ) : ℤ)) = (4 : ℤ) ^ a * 4 := by push_cast; ring
  rw [h4]
  calc 2 * (4 : ℤ) ^ a - 2 * (4 : ℤ) ^ a * (R : ℤ) ^ 2
      = 2 * (4 : ℤ) ^ a * (1 - (R : ℤ) ^ 2) := by ring
    _ = (4 : ℤ) ^ a * 4 * t := by rw [ht]; ring

private lemma two_pow_sub_one_mod_two {m : ℕ} (hm : 1 ≤ m) : (2 ^ m - 1) % 2 = 1 := by
  have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ', show m - 1 + 1 = m by omega]
  have hPos : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow (m - 1) 2 (by decide)
  omega

private lemma two_pow_add_one_mod_two {m : ℕ} (hm : 1 ≤ m) : (2 ^ m + 1) % 2 = 1 := by
  have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ', show m - 1 + 1 = m by omega]
  omega

private lemma mul_mod_two_of_one {x y : ℕ} (hx : x % 2 = 1) (hy : y % 2 = 1) :
    (x * y) % 2 = 1 := by
  rw [Nat.mul_mod, hx, hy]

private lemma padicValRat_two_pow (n : ℕ) : padicValRat 2 ((2 : ℚ) ^ n) = (n : ℤ) := by
  have hSelf : padicValRat 2 (2 : ℚ) = 1 := by
    simpa using (@padicValRat.self 2 (by decide))
  rw [padicValRat.pow (2 : ℚ), hSelf, mul_one]

/-! ### Central Delannoy Numbers at $2^a$ and $2^a + 1$ -/

private lemma four_pow_succ_dvd_two_pow_choose_sq_mul {a k : ℕ} (hk5 : 5 ≤ k) :
    4 ^ (a + 1) ∣ (2 ^ a).choose k ^ 2 * 2 ^ k := by
  obtain ⟨m, hm, hkEq⟩ := odd_part_mul_two_pow (by omega : 0 < k)
  set v : ℕ := padicValNat 2 k
  have hvLe : 2 * v + 2 ≤ k := by
    rcases eq_or_lt_of_le hk5 with rfl | hk6
    · have hv0 : v = 0 := by
        dsimp only [v]; rw [Nat.padicValNat_def]
        exact multiplicity_eq_zero_of_not_dvd (by decide)
      rw [hv0]; decide
    · exact two_mul_padicValNat_add_two_le hk6 (two_pow_padicValNat_le (by omega))
  have hch : k * (2 ^ a).choose k = 2 ^ a * (2 ^ a - 1).choose (k - 1) :=
    mul_choose_eq (Nat.one_le_pow a 2 (by decide)) (by omega)
  have hSq : 2 ^ (2 * v) * m ^ 2 * ((2 ^ a).choose k ^ 2 * 2 ^ k) =
      2 ^ (2 * a + k) * (2 ^ a - 1).choose (k - 1) ^ 2 := by
    calc 2 ^ (2 * v) * m ^ 2 * ((2 ^ a).choose k ^ 2 * 2 ^ k)
        = (2 ^ v * m) ^ 2 * (2 ^ a).choose k ^ 2 * 2 ^ k := by rw [mul_pow, ← pow_mul]; ring
      _ = (k * (2 ^ a).choose k) ^ 2 * 2 ^ k := by rw [← hkEq]; ring
      _ = 2 ^ (2 * a + k) * (2 ^ a - 1).choose (k - 1) ^ 2 := by
            rw [hch, mul_pow, ← pow_mul, pow_add]; ring
  exact four_pow_succ_dvd_of_two_pow_mul hSq (by rw [sq]; exact mul_mod_two_of_one hm hm) hvLe

private lemma two_pow_sub_two_eq {a : ℕ} (ha : 2 ≤ a) :
    2 ^ a = 2 * 2 ^ (a - 1) ∧ 2 ^ a = 4 * 2 ^ (a - 2) ∧
      2 ^ a - 2 = 2 * (2 ^ (a - 1) - 1) := by
  have h1 : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ', show a - 1 + 1 = a by omega]
  have h2 : 2 ^ a = 4 * 2 ^ (a - 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, show 2 + (a - 2) = a by omega]
  have h3 : 2 ^ (a - 1) = 2 * 2 ^ (a - 2) := by rw [← pow_succ', show a - 2 + 1 = a - 1 by omega]
  exact ⟨h1, h2, by rw [h2, h3]; omega⟩

/-- Lengyel's congruence for central Delannoy numbers at powers of two:
`D_{2^a} ≡ 1 (mod 4^{a + 1})` for all `a ≥ 2`. -/
theorem centralDelannoyNumber_two_pow_modEq {a : ℕ} (ha : 2 ≤ a) :
    Nat.centralDelannoyNumber (2 ^ a) ≡ 1 [MOD 4 ^ (a + 1)] := by
  have h2a4 := four_le_two_pow ha
  have hTailDvd : 4 ^ (a + 1) ∣
      ∑ k ∈ Finset.Ico 5 (2 ^ a + 1), (2 ^ a).choose k ^ 2 * 2 ^ k :=
    Finset.dvd_sum fun k hk ↦ four_pow_succ_dvd_two_pow_choose_sq_mul (Finset.mem_Ico.mp hk).1
  have hSumSplit : Nat.centralDelannoyNumber (2 ^ a) =
      (∑ k ∈ Finset.range 5, (2 ^ a).choose k ^ 2 * 2 ^ k) +
        ∑ k ∈ Finset.Ico 5 (2 ^ a + 1), (2 ^ a).choose k ^ 2 * 2 ^ k := by
    rw [centralDelannoyNumber_eq_sum_sq,
      ← Finset.sum_range_add_sum_Ico _ (by omega : 5 ≤ 2 ^ a + 1)]
  rw [← Int.natCast_modEq_iff, hSumSplit, Int.natCast_add]
  have hTailZ : ((∑ k ∈ Finset.Ico 5 (2 ^ a + 1), (2 ^ a).choose k ^ 2 * 2 ^ k : ℕ) : ℤ) ≡
      0 [ZMOD ((4 ^ (a + 1) : ℕ) : ℤ)] := by
    rw [Int.modEq_zero_iff_dvd]; exact_mod_cast hTailDvd
  obtain ⟨h2a2, h2aSplit, h2Sub⟩ := two_pow_sub_two_eq ha
  have h4aZ : (2 : ℤ) ^ (2 * a) = (4 : ℤ) ^ a := by rw [pow_mul]; norm_num
  have hTerm1 : (((2 ^ a).choose 1 ^ 2 * 2 ^ 1 : ℕ) : ℤ) = 2 * (4 : ℤ) ^ a := by
    simp only [Nat.choose_one_right, pow_one]; push_cast; rw [← pow_mul, ← h4aZ]; ring
  have hTerm2 : (((2 ^ a).choose 2 ^ 2 * 2 ^ 2 : ℕ) : ℤ) ≡
      (4 : ℤ) ^ a [ZMOD ((4 ^ (a + 1) : ℕ) : ℤ)] := by
    have hDesc : 1 * (2 ^ a).choose 2 = 2 ^ (a - 1) * (2 ^ a - 1) := by
      have h := two_mul_choose_two (by omega : 1 ≤ 2 ^ a)
      nth_rw 2 [h2a2] at h; rw [one_mul]
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by rw [h]; ring)
    exact choose_sq_mul_two_pow_modEq_four_pow hDesc (by decide)
      (two_pow_sub_one_mod_two (by omega)) (by omega)
  have hTerm3 : (((2 ^ a).choose 3 ^ 2 * 2 ^ 3 : ℕ) : ℤ) ≡
      0 [ZMOD ((4 ^ (a + 1) : ℕ) : ℤ)] := by
    have hDesc : 3 * (2 ^ a).choose 3 = 2 ^ a * ((2 ^ a - 1) * (2 ^ (a - 1) - 1)) := by
      have h := six_mul_choose_three (by omega : 2 ≤ 2 ^ a); rw [h2Sub] at h
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by
        calc 2 * (3 * (2 ^ a).choose 3) = 6 * (2 ^ a).choose 3 := by ring
          _ = 2 * (2 ^ a * ((2 ^ a - 1) * (2 ^ (a - 1) - 1))) := by rw [h]; ring)
    obtain ⟨R, hCh3⟩ := ((by decide : Nat.Coprime 3 2).pow_right a).symm.dvd_of_dvd_mul_left
      ⟨(2 ^ a - 1) * (2 ^ (a - 1) - 1), hDesc⟩
    rw [Int.modEq_zero_iff_dvd]
    refine ⟨2 * (R : ℤ) ^ 2, ?_⟩
    rw [hCh3]; push_cast
    calc ((2 : ℤ) ^ a * (R : ℤ)) ^ 2 * 2 ^ 3
        = ((2 : ℤ) ^ (2 * a) * 4) * (2 * (R : ℤ) ^ 2) := by rw [mul_pow, ← pow_mul]; ring
      _ = (4 : ℤ) ^ (a + 1) * (2 * (R : ℤ) ^ 2) := by rw [h4aZ, ← pow_succ]
  have hTerm4 : (((2 ^ a).choose 4 ^ 2 * 2 ^ 4 : ℕ) : ℤ) ≡
      (4 : ℤ) ^ a [ZMOD ((4 ^ (a + 1) : ℕ) : ℤ)] := by
    have hDesc : 3 * (2 ^ a).choose 4 =
        2 ^ (a - 2) * ((2 ^ a - 1) * (2 ^ (a - 1) - 1) * (2 ^ a - 3)) := by
      have h := twentyfour_mul_choose_four (by omega : 3 ≤ 2 ^ a)
      rw [h2Sub] at h; nth_rw 2 [h2aSplit] at h
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) (by
        calc 8 * (3 * (2 ^ a).choose 4) = 24 * (2 ^ a).choose 4 := by ring
          _ = 8 * (2 ^ (a - 2) * ((2 ^ a - 1) * (2 ^ (a - 1) - 1) * (2 ^ a - 3))) := by
              rw [h]; ring)
    have hQOdd : ((2 ^ a - 1) * (2 ^ (a - 1) - 1) * (2 ^ a - 3)) % 2 = 1 :=
      mul_mod_two_of_one (mul_mod_two_of_one (two_pow_sub_one_mod_two (by omega))
        (two_pow_sub_one_mod_two (by omega))) (by omega)
    exact choose_sq_mul_two_pow_modEq_four_pow hDesc (by decide) hQOdd (by omega)
  have hHead : ((∑ k ∈ Finset.range 5, (2 ^ a).choose k ^ 2 * 2 ^ k : ℕ) : ℤ) ≡
      1 [ZMOD ((4 ^ (a + 1) : ℕ) : ℤ)] := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_add]
    have h0 : (((2 ^ a).choose 0 ^ 2 * 2 ^ 0 : ℕ) : ℤ) = 1 := by simp
    rw [h0, hTerm1]
    have hSum := (((Int.ModEq.refl (1 + 2 * (4 : ℤ) ^ a : ℤ)).add hTerm2).add hTerm3).add hTerm4
    exact hSum.trans (by rw [Int.modEq_iff_dvd]; exact ⟨-1, by push_cast; ring⟩)
  simpa [add_zero] using hHead.add hTailZ

private lemma four_pow_succ_dvd_two_pow_add_one_choose_sq_mul {a k : ℕ} (hk6 : 6 ≤ k) :
    4 ^ (a + 1) ∣ (2 ^ a + 1).choose k ^ 2 * 2 ^ k := by
  obtain ⟨m₁, hm₁, hkEq₁⟩ := odd_part_mul_two_pow (by omega : 0 < k)
  obtain ⟨m₂, hm₂, hkEq₂⟩ := odd_part_mul_two_pow (by omega : 0 < k - 1)
  set v₁ : ℕ := padicValNat 2 k
  set v₂ : ℕ := padicValNat 2 (k - 1)
  have h2PowLe : 2 ^ (v₁ + v₂) ≤ k := by
    by_cases hkEven : 2 ∣ k
    · have hv2 : v₂ = 0 := by
        dsimp only [v₂]; rw [Nat.padicValNat_def]
        exact multiplicity_eq_zero_of_not_dvd (by omega)
      rw [hv2, add_zero]; exact two_pow_padicValNat_le (by omega)
    · have hv1 : v₁ = 0 := by
        dsimp only [v₁]; rw [Nat.padicValNat_def]
        exact multiplicity_eq_zero_of_not_dvd hkEven
      have hk1Pos : 0 < k - 1 := Nat.sub_pos_of_lt (by omega)
      rw [hv1, zero_add]; exact (two_pow_padicValNat_le hk1Pos).trans (Nat.sub_le k 1)
  have hvLe : 2 * (v₁ + v₂) + 2 ≤ k := two_mul_padicValNat_add_two_le hk6 h2PowLe
  have hch1 : k * (2 ^ a + 1).choose k = (2 ^ a + 1) * (2 ^ a).choose (k - 1) :=
    mul_choose_eq (Nat.le_add_left 1 (2 ^ a)) (by omega : 1 ≤ k)
  have hch2 : (k - 1) * (2 ^ a).choose (k - 1) = 2 ^ a * (2 ^ a - 1).choose (k - 2) :=
    mul_choose_eq (Nat.one_le_pow a 2 (by decide)) (by omega)
  have hch : k * (k - 1) * (2 ^ a + 1).choose k =
      2 ^ a * ((2 ^ a + 1) * (2 ^ a - 1).choose (k - 2)) := by
    calc k * (k - 1) * (2 ^ a + 1).choose k
        = (k - 1) * (k * (2 ^ a + 1).choose k) := by ring
      _ = (2 ^ a + 1) * ((k - 1) * (2 ^ a).choose (k - 1)) := by rw [hch1]; ring
      _ = 2 ^ a * ((2 ^ a + 1) * (2 ^ a - 1).choose (k - 2)) := by rw [hch2]; ring
  have hkProd : k * (k - 1) = 2 ^ (v₁ + v₂) * (m₁ * m₂) := by
    calc k * (k - 1) = (2 ^ v₁ * m₁) * (2 ^ v₂ * m₂) := by rw [← hkEq₁, ← hkEq₂]
      _ = 2 ^ (v₁ + v₂) * (m₁ * m₂) := by rw [pow_add]; ring
  have hSq : 2 ^ (2 * (v₁ + v₂)) * (m₁ * m₂) ^ 2 * ((2 ^ a + 1).choose k ^ 2 * 2 ^ k) =
      2 ^ (2 * a + k) * ((2 ^ a + 1) * (2 ^ a - 1).choose (k - 2)) ^ 2 := by
    calc 2 ^ (2 * (v₁ + v₂)) * (m₁ * m₂) ^ 2 * ((2 ^ a + 1).choose k ^ 2 * 2 ^ k)
        = (2 ^ (v₁ + v₂) * (m₁ * m₂)) ^ 2 * (2 ^ a + 1).choose k ^ 2 * 2 ^ k := by
            rw [mul_pow, mul_pow, ← pow_mul]; ring
      _ = (k * (k - 1) * (2 ^ a + 1).choose k) ^ 2 * 2 ^ k := by rw [← hkProd]; ring
      _ = 2 ^ (2 * a + k) * ((2 ^ a + 1) * (2 ^ a - 1).choose (k - 2)) ^ 2 := by
            rw [hch, mul_pow, ← pow_mul, pow_add]; ring
  have hm12 : (m₁ * m₂) % 2 = 1 := mul_mod_two_of_one hm₁ hm₂
  exact four_pow_succ_dvd_of_two_pow_mul hSq (by rw [sq]; exact mul_mod_two_of_one hm12 hm12) hvLe

/-- Supercongruence for central Delannoy numbers at `2^a + 1`:
`D_{2^a + 1} ≡ 3 + 2^{a + 2} (mod 4^{a + 1})` for all `a ≥ 2`. -/
theorem centralDelannoyNumber_two_pow_add_one_modEq {a : ℕ} (ha : 2 ≤ a) :
    Nat.centralDelannoyNumber (2 ^ a + 1) ≡ 3 + 2 ^ (a + 2) [MOD 4 ^ (a + 1)] := by
  have h2a4 := four_le_two_pow ha
  have hTailDvd : 4 ^ (a + 1) ∣
      ∑ k ∈ Finset.Ico 6 (2 ^ a + 2), (2 ^ a + 1).choose k ^ 2 * 2 ^ k :=
    Finset.dvd_sum fun k hk ↦
      four_pow_succ_dvd_two_pow_add_one_choose_sq_mul (Finset.mem_Ico.mp hk).1
  have hSumSplit : Nat.centralDelannoyNumber (2 ^ a + 1) =
      (∑ k ∈ Finset.range 6, (2 ^ a + 1).choose k ^ 2 * 2 ^ k) +
        ∑ k ∈ Finset.Ico 6 (2 ^ a + 2), (2 ^ a + 1).choose k ^ 2 * 2 ^ k := by
    rw [centralDelannoyNumber_eq_sum_sq,
      ← Finset.sum_range_add_sum_Ico _ (by omega : 6 ≤ 2 ^ a + 2)]
  rw [← Int.natCast_modEq_iff, hSumSplit, Int.natCast_add]
  have hTailZ : ((∑ k ∈ Finset.Ico 6 (2 ^ a + 2), (2 ^ a + 1).choose k ^ 2 * 2 ^ k : ℕ) : ℤ) ≡
      0 [ZMOD ((4 ^ (a + 1) : ℕ) : ℤ)] := by
    rw [Int.modEq_zero_iff_dvd]; exact_mod_cast hTailDvd
  obtain ⟨h2a2, h2aSplit, h2Sub⟩ := two_pow_sub_two_eq ha
  have hTerm1 : (((2 ^ a + 1).choose 1 ^ 2 * 2 ^ 1 : ℕ) : ℤ) =
      2 * (4 : ℤ) ^ a + (2 : ℤ) ^ (a + 2) + 2 := by
    simp only [Nat.choose_one_right, pow_one]; push_cast
    rw [show (4 : ℤ) = (2 : ℤ) ^ 2 by norm_num, ← pow_mul, pow_add]; ring
  have hTerm2 : (((2 ^ a + 1).choose 2 ^ 2 * 2 ^ 2 : ℕ) : ℤ) ≡
      (4 : ℤ) ^ a [ZMOD ((4 ^ (a + 1) : ℕ) : ℤ)] := by
    have hDesc : 1 * (2 ^ a + 1).choose 2 = 2 ^ (a - 1) * (2 ^ a + 1) := by
      have h := two_mul_choose_two (by omega : 1 ≤ 2 ^ a + 1)
      simp only [Nat.add_sub_cancel] at h
      nth_rw 3 [h2a2] at h; rw [one_mul]
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by rw [h]; ring)
    exact choose_sq_mul_two_pow_modEq_four_pow hDesc (by decide)
      (two_pow_add_one_mod_two (by omega)) (by omega)
  have hTerm3 : (((2 ^ a + 1).choose 3 ^ 2 * 2 ^ 3 : ℕ) : ℤ) ≡
      2 * (4 : ℤ) ^ a [ZMOD ((4 ^ (a + 1) : ℕ) : ℤ)] := by
    have hDesc : 3 * (2 ^ a + 1).choose 3 = 2 ^ (a - 1) * ((2 ^ a + 1) * (2 ^ a - 1)) := by
      have h := six_mul_choose_three (by omega : 2 ≤ 2 ^ a + 1)
      simp only [Nat.add_sub_cancel, show 2 ^ a + 1 - 2 = 2 ^ a - 1 by omega] at h
      nth_rw 3 [h2a2] at h
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by
        calc 2 * (3 * (2 ^ a + 1).choose 3) = 6 * (2 ^ a + 1).choose 3 := by ring
          _ = 2 * (2 ^ (a - 1) * ((2 ^ a + 1) * (2 ^ a - 1))) := by rw [h]; ring)
    have hQOdd : ((2 ^ a + 1) * (2 ^ a - 1)) % 2 = 1 :=
      mul_mod_two_of_one (two_pow_add_one_mod_two (by omega)) (two_pow_sub_one_mod_two (by omega))
    exact choose_sq_mul_two_pow_modEq_two_mul_four_pow hDesc (by decide) hQOdd (by omega)
  have hTerm4 : (((2 ^ a + 1).choose 4 ^ 2 * 2 ^ 4 : ℕ) : ℤ) ≡
      (4 : ℤ) ^ a [ZMOD ((4 ^ (a + 1) : ℕ) : ℤ)] := by
    have hDesc : 3 * (2 ^ a + 1).choose 4 =
        2 ^ (a - 2) * ((2 ^ a + 1) * (2 ^ a - 1) * (2 ^ (a - 1) - 1)) := by
      have h := twentyfour_mul_choose_four (by omega : 3 ≤ 2 ^ a + 1)
      simp only [Nat.add_sub_cancel, show 2 ^ a + 1 - 2 = 2 ^ a - 1 by omega,
        show 2 ^ a + 1 - 3 = 2 ^ a - 2 by omega] at h
      rw [h2Sub] at h; nth_rw 3 [h2aSplit] at h
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) (by
        calc 8 * (3 * (2 ^ a + 1).choose 4) = 24 * (2 ^ a + 1).choose 4 := by ring
          _ = 8 * (2 ^ (a - 2) * ((2 ^ a + 1) * (2 ^ a - 1) * (2 ^ (a - 1) - 1))) := by
              rw [h]; ring)
    have hQOdd : ((2 ^ a + 1) * (2 ^ a - 1) * (2 ^ (a - 1) - 1)) % 2 = 1 :=
      mul_mod_two_of_one (mul_mod_two_of_one (two_pow_add_one_mod_two (by omega))
        (two_pow_sub_one_mod_two (by omega))) (two_pow_sub_one_mod_two (by omega))
    exact choose_sq_mul_two_pow_modEq_four_pow hDesc (by decide) hQOdd (by omega)
  have hTerm5 : (((2 ^ a + 1).choose 5 ^ 2 * 2 ^ 5 : ℕ) : ℤ) ≡
      2 * (4 : ℤ) ^ a [ZMOD ((4 ^ (a + 1) : ℕ) : ℤ)] := by
    have hDesc : 15 * (2 ^ a + 1).choose 5 =
        2 ^ (a - 2) * ((2 ^ a + 1) * (2 ^ a - 1) * (2 ^ (a - 1) - 1) * (2 ^ a - 3)) := by
      have h := onetwenty_mul_choose_five (by omega : 4 ≤ 2 ^ a + 1)
      simp only [Nat.add_sub_cancel, show 2 ^ a + 1 - 2 = 2 ^ a - 1 by omega,
        show 2 ^ a + 1 - 3 = 2 ^ a - 2 by omega, show 2 ^ a + 1 - 4 = 2 ^ a - 3 by omega] at h
      rw [h2Sub] at h; nth_rw 3 [h2aSplit] at h
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) (by
        calc 8 * (15 * (2 ^ a + 1).choose 5) = 120 * (2 ^ a + 1).choose 5 := by ring
          _ = 8 * (2 ^ (a - 2) *
                ((2 ^ a + 1) * (2 ^ a - 1) * (2 ^ (a - 1) - 1) * (2 ^ a - 3))) := by
              rw [h]; ring)
    have hQOdd : ((2 ^ a + 1) * (2 ^ a - 1) * (2 ^ (a - 1) - 1) * (2 ^ a - 3)) % 2 = 1 :=
      mul_mod_two_of_one (mul_mod_two_of_one (mul_mod_two_of_one
        (two_pow_add_one_mod_two (by omega)) (two_pow_sub_one_mod_two (by omega)))
        (two_pow_sub_one_mod_two (by omega))) (by omega)
    exact choose_sq_mul_two_pow_modEq_two_mul_four_pow hDesc (by decide) hQOdd (by omega)
  have hHead : ((∑ k ∈ Finset.range 6, (2 ^ a + 1).choose k ^ 2 * 2 ^ k : ℕ) : ℤ) ≡
      3 + (2 : ℤ) ^ (a + 2) [ZMOD ((4 ^ (a + 1) : ℕ) : ℤ)] := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_add]
    have h0 : (((2 ^ a + 1).choose 0 ^ 2 * 2 ^ 0 : ℕ) : ℤ) = 1 := by simp
    rw [h0, hTerm1]
    have hSum := ((((Int.ModEq.refl
      (1 + (2 * (4 : ℤ) ^ a + (2 : ℤ) ^ (a + 2) + 2) : ℤ)).add hTerm2).add hTerm3).add
      hTerm4).add hTerm5
    exact hSum.trans (by rw [Int.modEq_iff_dvd]; exact ⟨-2, by push_cast; ring⟩)
  simpa [add_zero] using hHead.add hTailZ

/-! ### Large Schröder Numbers at $2^a$ and Central Delannoy Numbers at $2^a - 1$ -/

private lemma two_pow_sub_one_choose_eq_prod (n m : ℕ) (hm : m ≤ n) :
    ((n - 1).choose m : ℚ) =
      (-1 : ℚ) ^ m * ∏ r ∈ Finset.Icc (1 : ℕ) m, (1 - (n : ℚ) / (r : ℚ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm1 : m ≤ n := by omega
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have hch : ((m + 1 : ℕ) : ℚ) * ((n - 1).choose (m + 1) : ℚ) =
        ((n - 1 - m : ℕ) : ℚ) * ((n - 1).choose m : ℚ) := by
      have hNat : (m + 1) * (n - 1).choose (m + 1) = (n - 1 - m) * (n - 1).choose m := by
        simpa [mul_comm] using Nat.choose_succ_right_eq (n - 1) m
      exact_mod_cast hNat
    have hmNe : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hSub : ((n - 1 - m : ℕ) : ℚ) = (n : ℚ) - ((m + 1 : ℕ) : ℚ) := by
      rw [show n - 1 - m = n - (m + 1) by omega, Nat.cast_sub (by omega)]
    rw [hSub] at hch
    have hDiv : ((n - 1).choose (m + 1) : ℚ) =
        (((n : ℚ) - ((m + 1 : ℕ) : ℚ)) / ((m + 1 : ℕ) : ℚ)) * ((n - 1).choose m : ℚ) := by
      field_simp [hmNe]; linarith
    rw [hDiv, ih hm1]
    have hFac : (((n : ℚ) - ((m + 1 : ℕ) : ℚ)) / ((m + 1 : ℕ) : ℚ)) =
        -(1 - (n : ℚ) / ((m + 1 : ℕ) : ℚ)) := by
      field_simp [hmNe]; ring
    rw [hFac, pow_succ']; ring

private lemma qModEq_two_pow_sub_one_choose {a m : ℕ} (hm1 : 1 ≤ m) (hm2 : m < 2 ^ a) :
    Rat.QModEq (2 ^ (a - Nat.log 2 m)) ((2 ^ a - 1).choose m : ℚ) ((-1 : ℚ) ^ m) := by
  have hLogLt : Nat.log 2 m < a := (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hm2
  have hExpPos : 1 ≤ a - Nat.log 2 m := by omega
  rw [two_pow_sub_one_choose_eq_prod (2 ^ a) m (by omega)]
  have hFactor : ∀ r ∈ Finset.Icc (1 : ℕ) m,
      Rat.QModEq (2 ^ (a - Nat.log 2 m)) (1 - (2 ^ a : ℚ) / (r : ℚ)) 1 := by
    intro r hr
    have hrMem := Finset.mem_Icc.mp hr
    rw [Rat.qModEq_prime_pow_iff_padicValRat hExpPos]
    right
    rw [show (1 - (2 ^ a : ℚ) / (r : ℚ)) - 1 = -((2 ^ a : ℚ) / (r : ℚ)) by ring,
      padicValRat.neg, padicValRat.div (by positivity) (Nat.cast_ne_zero.mpr (by omega)),
      padicValRat_two_pow a, padicValRat.of_nat]
    have hLogLe : padicValNat 2 r ≤ Nat.log 2 m :=
      Nat.le_log_of_pow_le (by decide) ((two_pow_padicValNat_le (by omega)).trans hrMem.2)
    rw [Nat.padicValNat_def] at hLogLe; omega
  have hProd := Rat.QModEq.prod (Finset.Icc (1 : ℕ) m)
    (fun r hr ↦ (hFactor r hr).isModIntegral_left (Rat.isModIntegral_one _)) hFactor
  simp only [Finset.prod_const_one] at hProd
  simpa using hProd.mul_left ((Rat.isModIntegral_one _).neg.pow m)

private lemma qModEq_two_pow_mul_of_padicValRat {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) {x y c : ℚ}
    (hxy : Rat.QModEq (2 ^ m₁) x y) (hc0 : c ≠ 0) (hcVal : (m₂ : ℤ) ≤ padicValRat 2 c) :
    Rat.QModEq (2 ^ (m₁ + m₂)) (c * x) (c * y) := by
  rcases eq_or_ne x y with rfl | hne
  · exact Rat.QModEq.refl _ _
  · rw [Rat.qModEq_prime_pow_iff_padicValRat hm₁] at hxy
    rcases hxy with rfl | hVal
    · exact (hne rfl).elim
    · rw [Rat.qModEq_prime_pow_iff_padicValRat (by omega : 1 ≤ m₁ + m₂)]
      right; rw [← mul_sub, padicValRat.mul hc0 (sub_ne_zero.mpr hne)]; omega

private lemma sum_Icc_two_pow_div_mul_succ {a : ℕ} (ha : 2 ≤ a) :
    ∑ k ∈ Finset.Icc (2 : ℕ) (2 ^ a - 1), (2 ^ k : ℚ) / ((k : ℚ) * ((k : ℚ) + 1)) =
      (∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ a - 1), (2 ^ (j - 1) : ℚ) / (j : ℚ)) -
        (2 ^ (2 ^ a - 1 - a) : ℚ) := by
  have h2a4 := four_le_two_pow ha
  have h2aSub : 2 ^ a - 1 + 1 = 2 ^ a := Nat.sub_add_cancel (by omega)
  have haLe : a ≤ 2 ^ a - 1 := by have h2a := two_mul_le_two_pow a; omega
  simp only [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one, h2aSub]
  have hPartFrac : ∀ k ∈ Finset.Ico (2 : ℕ) (2 ^ a),
      (2 ^ k : ℚ) / ((k : ℚ) * ((k : ℚ) + 1)) =
        (2 ^ k : ℚ) / (k : ℚ) - (2 ^ k : ℚ) / ((k : ℚ) + 1) := by
    intro k hk
    have hkMem := Finset.mem_Ico.mp hk
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
    field_simp [hk0, hk1]; ring
  rw [Finset.sum_congr rfl hPartFrac, Finset.sum_sub_distrib]
  set S : ℚ := ∑ j ∈ Finset.Ico (2 : ℕ) (2 ^ a), (2 ^ (j - 1) : ℚ) / (j : ℚ)
  have hFirst : (∑ k ∈ Finset.Ico (2 : ℕ) (2 ^ a), (2 ^ k : ℚ) / (k : ℚ)) = 2 * S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkMem := Finset.mem_Ico.mp hk
    conv_lhs => arg 1; rw [show k = (k - 1) + 1 by omega, pow_succ']
    ring
  have hSecond : (∑ k ∈ Finset.Ico (2 : ℕ) (2 ^ a), (2 ^ k : ℚ) / ((k : ℚ) + 1)) =
      S + (2 ^ (2 ^ a - 1 - a) : ℚ) - 1 := by
    have hShift : (∑ k ∈ Finset.Ico (2 : ℕ) (2 ^ a), (2 ^ k : ℚ) / ((k : ℚ) + 1)) =
        ∑ j ∈ Finset.Ico (3 : ℕ) (2 ^ a + 1), (2 ^ (j - 1) : ℚ) / (j : ℚ) := by
      have h := (Finset.sum_Ico_add (fun j : ℕ ↦ (2 ^ (j - 1) : ℚ) / (j : ℚ))
        (2 : ℕ) (2 ^ a) (1 : ℕ)).symm
      rw [show (2 : ℕ) + 1 = 3 by decide] at h; rw [h]
      refine Finset.sum_congr rfl fun k _hk ↦ ?_
      have hkComm : 1 + k = k + 1 := Nat.add_comm 1 k
      rw [hkComm, Nat.add_sub_cancel]; push_cast; ring
    have hBot : (∑ j ∈ Finset.Ico (2 : ℕ) (2 ^ a + 1), (2 ^ (j - 1) : ℚ) / (j : ℚ)) =
        1 + ∑ j ∈ Finset.Ico (3 : ℕ) (2 ^ a + 1), (2 ^ (j - 1) : ℚ) / (j : ℚ) := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : (2 : ℕ) < 2 ^ a + 1)]; norm_num
    have hTop : (∑ j ∈ Finset.Ico (2 : ℕ) (2 ^ a + 1), (2 ^ (j - 1) : ℚ) / (j : ℚ)) =
        S + (2 ^ (2 ^ a - 1 - a) : ℚ) := by
      rw [Finset.sum_Ico_succ_top (by omega : (2 : ℕ) ≤ 2 ^ a)]
      have hLast : (2 ^ (2 ^ a - 1) : ℚ) / ((2 ^ a : ℕ) : ℚ) = (2 ^ (2 ^ a - 1 - a) : ℚ) := by
        have hPow : (2 : ℚ) ^ (2 ^ a - 1) = (2 : ℚ) ^ (2 ^ a - 1 - a) * (2 : ℚ) ^ a := by
          rw [← pow_add, Nat.sub_add_cancel haLe]
        have h2a0 : ((2 ^ a : ℕ) : ℚ) ≠ 0 := by positivity
        push_cast; rw [hPow]; field_simp [h2a0]
      rw [hLast]
    linarith
  have hFull : (∑ j ∈ Finset.Ico (1 : ℕ) (2 ^ a), (2 ^ (j - 1) : ℚ) / (j : ℚ)) = 1 + S := by
    dsimp only [S]
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : (1 : ℕ) < 2 ^ a)]; norm_num
  linarith

private lemma sum_Icc_choose_neg_one_pow_mul_two_pow_div {a : ℕ} (ha : 2 ≤ a) :
    ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ a - 1),
      ((2 ^ a - 1).choose (j - 1) : ℚ) * (-1 : ℚ) ^ (j - 1) * ((2 ^ (j - 1) : ℚ) / (j : ℚ)) =
      (2 ^ (2 ^ a - 1 - a) : ℚ) := by
  have h2a4 := four_le_two_pow ha
  have h2aSub : 2 ^ a - 1 + 1 = 2 ^ a := Nat.sub_add_cancel (by omega)
  have haLe : a ≤ 2 ^ a - 1 := by have h2a := two_mul_le_two_pow a; omega
  have hEven : Even (2 ^ a) := (even_iff_two_dvd).mpr (dvd_pow_self 2 (by omega))
  have hBin : (-2 + 1 : ℚ) ^ (2 ^ a) = 1 := by
    rw [show (-2 + 1 : ℚ) = -1 by ring]; exact hEven.neg_one_pow
  rw [add_pow, Finset.sum_range_succ, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < 2 ^ a)] at hBin
  have hMid : (∑ j ∈ Finset.Ico (1 : ℕ) (2 ^ a),
      (-2 : ℚ) ^ j * (1 : ℚ) ^ (2 ^ a - j) * ((2 ^ a).choose j : ℚ)) =
      -(2 * (2 ^ a : ℚ)) * ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ a - 1),
        ((2 ^ a - 1).choose (j - 1) : ℚ) * (-1 : ℚ) ^ (j - 1) *
          ((2 ^ (j - 1) : ℚ) / (j : ℚ)) := by
    simp only [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one, h2aSub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjMem := Finset.mem_Ico.mp hj
    have hch : ((2 ^ a).choose j : ℚ) =
        (2 ^ a : ℚ) * ((2 ^ a - 1).choose (j - 1) : ℚ) / (j : ℚ) := by
      have hCast : (j : ℚ) * ((2 ^ a).choose j : ℚ) =
          (2 ^ a : ℚ) * ((2 ^ a - 1).choose (j - 1) : ℚ) := by
        exact_mod_cast mul_choose_eq (by omega) hjMem.1
      have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact (eq_div_iff hj0).mpr (by rw [mul_comm]; exact hCast)
    have hNeg2 : (-2 : ℚ) ^ j = -2 * (-1 : ℚ) ^ (j - 1) * (2 ^ (j - 1) : ℚ) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
      rw [show (-2 : ℚ) ^ (j - 1) = (-1 : ℚ) ^ (j - 1) * (2 ^ (j - 1) : ℚ) by
        rw [← mul_pow]; norm_num]
      ring
    rw [one_pow, mul_one, hNeg2, hch]; ring
  have hLast : (-2 : ℚ) ^ (2 ^ a) * (1 : ℚ) ^ (2 ^ a - 2 ^ a) * ((2 ^ a).choose (2 ^ a) : ℚ) =
      (2 : ℚ) ^ (2 ^ a) := by
    rw [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one, hEven.neg_pow]
  rw [hMid, hLast] at hBin
  simp only [pow_zero, Nat.sub_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one] at hBin
  set S : ℚ := ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ a - 1),
    ((2 ^ a - 1).choose (j - 1) : ℚ) * (-1 : ℚ) ^ (j - 1) * ((2 ^ (j - 1) : ℚ) / (j : ℚ))
  have hProd : 2 * (2 ^ a : ℚ) * S = (2 : ℚ) ^ (2 ^ a) := by linarith
  have hPow : (2 : ℚ) ^ (2 ^ a) = 2 * (2 : ℚ) ^ a * (2 : ℚ) ^ (2 ^ a - 1 - a) := by
    rw [show (2 : ℚ) * (2 : ℚ) ^ a = (2 : ℚ) ^ (a + 1) by rw [pow_succ]; ring, ← pow_add]
    congr 1; omega
  rw [hPow] at hProd
  exact mul_left_cancel₀ (by positivity : 2 * (2 ^ a : ℚ) ≠ 0) hProd

private lemma qModEq_sum_Icc_two_pow_div {a : ℕ} (ha : 2 ≤ a) :
    Rat.QModEq (2 ^ a)
      (∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ a - 1), (2 ^ (j - 1) : ℚ) / (j : ℚ))
      (2 ^ (2 ^ a - 1 - a) : ℚ) := by
  rw [← sum_Icc_choose_neg_one_pow_mul_two_pow_div ha]
  refine Rat.QModEq.sum (Finset.Icc (1 : ℕ) (2 ^ a - 1)) fun j hj ↦ ?_
  have hjMem := Finset.mem_Icc.mp hj
  symm
  rcases eq_or_lt_of_le hjMem.1 with rfl | hj2
  · simp
  · have hCh := qModEq_two_pow_sub_one_choose (a := a) (m := j - 1) (by omega) (by omega)
    set c : ℚ := (-1 : ℚ) ^ (j - 1) * ((2 ^ (j - 1) : ℚ) / (j : ℚ))
    have hc0 : c ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num))
      (div_ne_zero (by positivity) (Nat.cast_ne_zero.mpr (by omega)))
    have hVal : ((j - 1 - padicValNat 2 j : ℕ) : ℤ) ≤ padicValRat 2 c := by
      have h2Ne : (2 ^ (j - 1) : ℚ) ≠ 0 := by positivity
      have hjNe : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hPowNeg : padicValRat 2 ((-1 : ℚ) ^ (j - 1)) = 0 := by
        rw [padicValRat.pow (-1 : ℚ), padicValRat.neg, padicValRat.one, mul_zero]
      have hjLe : padicValNat 2 j ≤ j - 1 := by
        have h2 := two_pow_padicValNat_le (by omega : 0 < j)
        have hM := two_mul_le_two_pow (padicValNat 2 j); omega
      rw [padicValRat.mul (pow_ne_zero _ (by norm_num)) (div_ne_zero h2Ne hjNe),
        hPowNeg, zero_add, padicValRat.div h2Ne hjNe, padicValRat_two_pow, padicValRat.of_nat]
      rw [Nat.padicValNat_def] at hjLe ⊢; omega
    have hLogLt : Nat.log 2 (j - 1) < a :=
      (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr (by omega)
    have hMul := qModEq_two_pow_mul_of_padicValRat (by omega : 1 ≤ a - Nat.log 2 (j - 1))
      hCh hc0 hVal
    have hExp : a ≤ (a - Nat.log 2 (j - 1)) + (j - 1 - padicValNat 2 j) := by
      have hLe := log_two_add_padicValNat_succ_le (k := j - 1) (by omega)
      rw [show j - 1 + 1 = j by omega] at hLe; omega
    have hDvd := hMul.of_dvd (Nat.pow_dvd_pow 2 hExp)
    have hLHS : c * ((2 ^ a - 1).choose (j - 1) : ℚ) =
        ((2 ^ a - 1).choose (j - 1) : ℚ) * (-1 : ℚ) ^ (j - 1) *
          ((2 ^ (j - 1) : ℚ) / (j : ℚ)) := by dsimp only [c]; ring
    have hRHS : c * (-1 : ℚ) ^ (j - 1) = (2 ^ (j - 1) : ℚ) / (j : ℚ) := by
      dsimp only [c]
      have hSq : (-1 : ℚ) ^ (j - 1) * (-1 : ℚ) ^ (j - 1) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc (-1 : ℚ) ^ (j - 1) * ((2 ^ (j - 1) : ℚ) / (j : ℚ)) * (-1 : ℚ) ^ (j - 1)
          = ((-1 : ℚ) ^ (j - 1) * (-1 : ℚ) ^ (j - 1)) * ((2 ^ (j - 1) : ℚ) / (j : ℚ)) := by ring
        _ = (2 ^ (j - 1) : ℚ) / (j : ℚ) := by rw [hSq, one_mul]
    rwa [hLHS, hRHS] at hDvd

/-- Lengyel's congruence for large Schröder numbers at powers of two:
`S_{2^a} ≡ 2 - 2^{a + 1} (mod 2^{2a + 1})` for all `a ≥ 2`. -/
theorem largeSchroderNumber_two_pow_modEq {a : ℕ} (ha : 2 ≤ a) :
    (largeSchroderNumber (2 ^ a) : ℤ) ≡ 2 - 2 ^ (a + 1) [ZMOD 2 ^ (2 * a + 1)] := by
  have h2a4 := four_le_two_pow ha
  have h2aSub : 2 ^ a - 1 + 1 = 2 ^ a := Nat.sub_add_cancel (by omega)
  have h2aNe : ((2 ^ a : ℕ) : ℚ) ≠ 0 := by positivity
  have hSumQ : (largeSchroderNumber (2 ^ a) : ℚ) =
      (((2 : ℤ) + (2 : ℤ) ^ (2 * a + 1) - (2 : ℤ) ^ (a + 1) : ℤ) : ℚ) +
        ∑ k ∈ Finset.Icc (2 : ℕ) (2 ^ a - 1),
          (((2 ^ a - 1).choose (k - 1) * (2 ^ a - 1).choose k : ℕ) : ℚ) *
            ((2 ^ (a + k + 1) : ℚ) / ((k : ℚ) * ((k : ℚ) + 1))) := by
    rw [largeSchroderNumber_eq_sum_choose (n := 2 ^ a) (by omega), Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < 2 ^ a),
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < 2 ^ a)]
    have h0 : ((2 ^ a).choose 0 * (2 ^ a).choose 1 : ℕ) * (2 : ℚ) ^ 0 =
        ((2 ^ a : ℕ) : ℚ) := by simp
    have h1 : ((2 ^ a).choose 1 * (2 ^ a).choose 2 : ℕ) * (2 : ℚ) ^ 1 =
        ((2 ^ a : ℕ) : ℚ) * (((2 ^ a : ℕ) : ℚ) * (((2 ^ a : ℕ) : ℚ) - 1)) := by
      have hCast : (2 : ℚ) * ((2 ^ a).choose 2 : ℚ) =
          ((2 ^ a : ℕ) : ℚ) * (((2 ^ a : ℕ) : ℚ) - 1) := by
        have h := congrArg (Nat.cast : ℕ → ℚ) (two_mul_choose_two (by omega : 1 ≤ 2 ^ a))
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 ^ a)] at h; simpa using h
      simp only [Nat.choose_one_right, pow_one, Nat.cast_mul]
      calc ((2 ^ a : ℕ) : ℚ) * ((2 ^ a).choose 2 : ℚ) * 2
          = ((2 ^ a : ℕ) : ℚ) * (2 * ((2 ^ a).choose 2 : ℚ)) := by ring
        _ = ((2 ^ a : ℕ) : ℚ) * (((2 ^ a : ℕ) : ℚ) * (((2 ^ a : ℕ) : ℚ) - 1)) := by rw [hCast]
    have hHead : (2 / ((2 ^ a : ℕ) : ℚ)) * ((2 ^ a : ℕ) : ℚ) +
        (2 / ((2 ^ a : ℕ) : ℚ)) *
          (((2 ^ a : ℕ) : ℚ) * (((2 ^ a : ℕ) : ℚ) * (((2 ^ a : ℕ) : ℚ) - 1))) =
        (((2 : ℤ) + (2 : ℤ) ^ (2 * a + 1) - (2 : ℤ) ^ (a + 1) : ℤ) : ℚ) := by
      field_simp [h2aNe]; push_cast
      rw [show (2 : ℚ) ^ (2 * a + 1) = 2 * ((2 : ℚ) ^ a) ^ 2 by
        rw [← pow_mul, ← pow_succ']; congr 1; omega,
        show (2 : ℚ) ^ (a + 1) = 2 * (2 : ℚ) ^ a by rw [pow_add]; ring]; ring
    have hTail : (∑ k ∈ Finset.Ico (2 : ℕ) (2 ^ a),
        (2 / ((2 ^ a : ℕ) : ℚ)) *
          ((((2 ^ a).choose k * (2 ^ a).choose (k + 1) : ℕ) : ℚ) * 2 ^ k)) =
        ∑ k ∈ Finset.Ico (2 : ℕ) (2 ^ a),
          (((2 ^ a - 1).choose (k - 1) * (2 ^ a - 1).choose k : ℕ) : ℚ) *
            ((2 ^ (a + k + 1) : ℚ) / ((k : ℚ) * ((k : ℚ) + 1))) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkMem := Finset.mem_Ico.mp hk
      have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
      have hch1 : ((2 ^ a).choose k : ℚ) =
          ((2 ^ a : ℕ) : ℚ) * ((2 ^ a - 1).choose (k - 1) : ℚ) / (k : ℚ) := by
        have hCast : (k : ℚ) * ((2 ^ a).choose k : ℚ) =
            ((2 ^ a : ℕ) : ℚ) * ((2 ^ a - 1).choose (k - 1) : ℚ) := by
          exact_mod_cast mul_choose_eq (by omega) (by omega)
        exact (eq_div_iff hk0).mpr (by rw [mul_comm]; exact hCast)
      have hch2 : ((2 ^ a).choose (k + 1) : ℚ) =
          ((2 ^ a : ℕ) : ℚ) * ((2 ^ a - 1).choose k : ℚ) / ((k : ℚ) + 1) := by
        have hCast : ((k : ℚ) + 1) * ((2 ^ a).choose (k + 1) : ℚ) =
            ((2 ^ a : ℕ) : ℚ) * ((2 ^ a - 1).choose k : ℚ) := by
          exact_mod_cast mul_choose_eq (by omega) (by omega)
        exact (eq_div_iff hk1).mpr (by rw [mul_comm]; exact hCast)
      rw [Nat.cast_mul, hch1, hch2]; push_cast
      rw [show (2 : ℚ) ^ (a + k + 1) = 2 * (2 : ℚ) ^ a * (2 : ℚ) ^ k by
        rw [pow_add, pow_add]; ring]
      field_simp [h2aNe, hk0, hk1]
    simp only [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one, h2aSub]
    rw [show (1 : ℕ) + 1 = 2 by decide, h0, h1, mul_add, mul_add, Finset.mul_sum,
      ← add_assoc, hHead, hTail]
  have hTailZero : Rat.QModEq (2 ^ (2 * a + 1))
      (∑ k ∈ Finset.Icc (2 : ℕ) (2 ^ a - 1),
        (((2 ^ a - 1).choose (k - 1) * (2 ^ a - 1).choose k : ℕ) : ℚ) *
          ((2 ^ (a + k + 1) : ℚ) / ((k : ℚ) * ((k : ℚ) + 1)))) 0 := by
    have hTerm : ∀ k ∈ Finset.Icc (2 : ℕ) (2 ^ a - 1),
        Rat.QModEq (2 ^ (2 * a + 1))
          ((((2 ^ a - 1).choose (k - 1) * (2 ^ a - 1).choose k : ℕ) : ℚ) *
            ((2 ^ (a + k + 1) : ℚ) / ((k : ℚ) * ((k : ℚ) + 1))))
          (-((2 ^ (a + k + 1) : ℚ) / ((k : ℚ) * ((k : ℚ) + 1)))) := by
      intro k hk
      have hkMem := Finset.mem_Icc.mp hk
      have h1 := qModEq_two_pow_sub_one_choose (a := a) (m := k - 1) (by omega) (by omega)
      have h2 := qModEq_two_pow_sub_one_choose (a := a) (m := k) (by omega) (by omega)
      have hLogMono : Nat.log 2 (k - 1) ≤ Nat.log 2 k := Nat.log_mono_right (by omega)
      have h1' : Rat.QModEq (2 ^ (a - Nat.log 2 k))
          ((2 ^ a - 1).choose (k - 1) : ℚ) ((-1 : ℚ) ^ (k - 1)) :=
        h1.of_dvd (Nat.pow_dvd_pow 2 (by omega))
      have hInt1 : Rat.IsModIntegral (2 ^ (a - Nat.log 2 k))
          ((2 ^ a - 1).choose (k - 1) : ℚ) :=
        h1'.isModIntegral_left ((Rat.isModIntegral_one _).neg.pow _)
      have hProd := h1'.mul hInt1 ((Rat.isModIntegral_one _).neg.pow k) h2
      set c : ℚ := (2 ^ (a + k + 1) : ℚ) / ((k : ℚ) * ((k : ℚ) + 1))
      have hc0 : c ≠ 0 := div_ne_zero (by positivity)
        (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (by positivity))
      have hLe := log_two_add_padicValNat_succ_le (k := k) (by omega)
      have hVal : ((a + k + 1 - (padicValNat 2 k + padicValNat 2 (k + 1)) : ℕ) : ℤ) ≤
          padicValRat 2 c := by
        have hNum0 : ((2 : ℚ) ^ (a + k + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
        have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [show c = ((2 : ℚ) ^ (a + k + 1)) / ((k : ℚ) * ((k + 1 : ℕ) : ℚ)) by
          dsimp only [c]; push_cast; rfl,
          padicValRat.div hNum0 (mul_ne_zero hk0 hk1), padicValRat_two_pow,
          padicValRat.mul hk0 hk1, padicValRat.of_nat, padicValRat.of_nat]
        simp only [Nat.padicValNat_def] at hLe ⊢; omega
      have hLogLt : Nat.log 2 k < a :=
        (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr (by omega)
      have hMul := qModEq_two_pow_mul_of_padicValRat (by omega : 1 ≤ a - Nat.log 2 k)
        hProd hc0 hVal
      have hExp : 2 * a + 1 ≤
          (a - Nat.log 2 k) + (a + k + 1 - (padicValNat 2 k + padicValNat 2 (k + 1))) := by omega
      have hDvd := hMul.of_dvd (Nat.pow_dvd_pow 2 hExp)
      have hLHS : c * (((2 ^ a - 1).choose (k - 1) : ℚ) * ((2 ^ a - 1).choose k : ℚ)) =
          (((2 ^ a - 1).choose (k - 1) * (2 ^ a - 1).choose k : ℕ) : ℚ) * c := by
        push_cast; ring
      have hRHS : c * ((-1 : ℚ) ^ (k - 1) * (-1 : ℚ) ^ k) = -c := by
        have hNeg : (-1 : ℚ) ^ (k - 1) * (-1 : ℚ) ^ k = -1 := by
          rw [← pow_add, show k - 1 + k = 2 * (k - 1) + 1 by omega, pow_succ, pow_mul]; norm_num
        rw [hNeg]; ring
      rwa [hLHS, hRHS] at hDvd
    have hSum1 := Rat.QModEq.sum (Finset.Icc (2 : ℕ) (2 ^ a - 1)) hTerm
    have hSumEq : (∑ k ∈ Finset.Icc (2 : ℕ) (2 ^ a - 1),
        -((2 ^ (a + k + 1) : ℚ) / ((k : ℚ) * ((k : ℚ) + 1)))) = -(2 ^ (a + 1) : ℚ) *
          ∑ k ∈ Finset.Icc (2 : ℕ) (2 ^ a - 1), (2 ^ k : ℚ) / ((k : ℚ) * ((k : ℚ) + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _hk ↦ ?_
      rw [show (2 : ℚ) ^ (a + k + 1) = (2 : ℚ) ^ (a + 1) * (2 : ℚ) ^ k by
        rw [pow_add, pow_add]; ring]; ring
    rw [hSumEq] at hSum1
    have hSub0 : Rat.QModEq (2 ^ a)
        (∑ k ∈ Finset.Icc (2 : ℕ) (2 ^ a - 1), (2 ^ k : ℚ) / ((k : ℚ) * ((k : ℚ) + 1))) 0 := by
      rw [sum_Icc_two_pow_div_mul_succ ha, ← sub_self (2 ^ (2 ^ a - 1 - a) : ℚ)]
      exact (qModEq_sum_Icc_two_pow_div ha).sub (Rat.QModEq.refl _ _)
    have hScale : Rat.QModEq (2 ^ (a + (a + 1)))
        (-(2 ^ (a + 1) : ℚ) *
          ∑ k ∈ Finset.Icc (2 : ℕ) (2 ^ a - 1), (2 ^ k : ℚ) / ((k : ℚ) * ((k : ℚ) + 1)))
        (-(2 ^ (a + 1) : ℚ) * 0) := by
      refine qModEq_two_pow_mul_of_padicValRat (by omega : 1 ≤ a) hSub0
        (neg_ne_zero.mpr (by positivity)) ?_
      rw [padicValRat.neg, padicValRat_two_pow]
    rw [mul_zero, show a + (a + 1) = 2 * a + 1 by omega] at hScale
    exact hSum1.trans hScale
  have hQMod := (Rat.QModEq.refl (2 ^ (2 * a + 1))
    (((2 : ℤ) + (2 : ℤ) ^ (2 * a + 1) - (2 : ℤ) ^ (a + 1) : ℤ) : ℚ)).add hTailZero
  rw [add_zero, ← hSumQ, show (largeSchroderNumber (2 ^ a) : ℚ) =
    ((largeSchroderNumber (2 ^ a) : ℤ) : ℚ) by norm_cast, Rat.qModEq_intCast_iff] at hQMod
  exact hQMod.trans (by rw [Int.modEq_iff_dvd]; exact ⟨-1, by push_cast; ring⟩)

/-- Supercongruence for central Delannoy numbers at `2^a - 1`:
`D_{2^a - 1} ≡ -1 (mod 4^{a + 1})` for all `a ≥ 2`, deduced from the polynomial difference
identity `centralDelannoyPoly_succ_sub_pred` evaluated at `1` and the recurrence
`two_mul_mul_largeSchroderNumber`. -/
theorem centralDelannoyNumber_two_pow_sub_one_modEq {a : ℕ} (ha : 2 ≤ a) :
    (Nat.centralDelannoyNumber (2 ^ a - 1) : ℤ) ≡ -1 [ZMOD 4 ^ (a + 1)] := by
  have h2aPos : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
  have hPoly := congrArg (Polynomial.eval (1 : ℤ))
    (centralDelannoyPoly_succ_sub_pred (n := 2 ^ a) h2aPos)
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
    Polynomial.eval_C, centralDelannoyPoly_eval_one, largeSchroderPoly_eval_one] at hPoly
  have hRec : 2 * (2 ^ a : ℤ) * (largeSchroderNumber (2 ^ a) : ℤ) +
      3 * (Nat.centralDelannoyNumber (2 ^ a) : ℤ) =
      (Nat.centralDelannoyNumber (2 ^ a + 1) : ℤ) := by
    exact_mod_cast two_mul_mul_largeSchroderNumber (n := 2 ^ a) h2aPos
  have hRel : (Nat.centralDelannoyNumber (2 ^ a - 1) : ℤ) =
      6 * (Nat.centralDelannoyNumber (2 ^ a) : ℤ) -
        (Nat.centralDelannoyNumber (2 ^ a + 1) : ℤ) -
        2 * (largeSchroderNumber (2 ^ a) : ℤ) := by push_cast at hPoly hRec; linarith
  have hD2a : (Nat.centralDelannoyNumber (2 ^ a) : ℤ) ≡ 1 [ZMOD 4 ^ (a + 1)] := by
    exact_mod_cast centralDelannoyNumber_two_pow_modEq ha
  have hD2a1 : (Nat.centralDelannoyNumber (2 ^ a + 1) : ℤ) ≡
      3 + 2 ^ (a + 2) [ZMOD 4 ^ (a + 1)] := by
    exact_mod_cast centralDelannoyNumber_two_pow_add_one_modEq ha
  have hS2a : 2 * (largeSchroderNumber (2 ^ a) : ℤ) ≡
      4 - 2 ^ (a + 2) [ZMOD 4 ^ (a + 1)] := by
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp (largeSchroderNumber_two_pow_modEq ha)
    rw [Int.modEq_iff_dvd]
    refine ⟨t, ?_⟩
    have hPow : (4 : ℤ) ^ (a + 1) = 2 * (2 : ℤ) ^ (2 * a + 1) := by
      rw [show (4 : ℤ) = (2 : ℤ) ^ 2 by norm_num, ← pow_mul, pow_succ']; ring_nf
    rw [hPow]
    calc (4 - (2 : ℤ) ^ (a + 2)) - 2 * (largeSchroderNumber (2 ^ a) : ℤ)
        = 2 * ((2 - (2 : ℤ) ^ (a + 1)) - (largeSchroderNumber (2 ^ a) : ℤ)) := by
            rw [show (2 : ℤ) ^ (a + 2) = 2 * (2 : ℤ) ^ (a + 1) by rw [pow_succ]; ring]; ring
      _ = 2 * (2 : ℤ) ^ (2 * a + 1) * t := by rw [ht]; ring
  rw [hRel]
  simpa [show (6 : ℤ) - (3 + 2 ^ (a + 2)) - (4 - 2 ^ (a + 2)) = -1 by ring] using
    ((hD2a.mul_left 6).sub hD2a1).sub hS2a

end Papers.arxiv_2505_05728

end
