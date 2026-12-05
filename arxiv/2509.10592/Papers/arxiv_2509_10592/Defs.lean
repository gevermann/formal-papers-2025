module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Es-said En-naoui, "The Modular Energy
   Function: Exact Identities and a Primality Equivalence", arXiv:2509.10592 (v1),
   https://arxiv.org/abs/2509.10592v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Int.ModEq

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Modular Energy Function: Definitions and Exact Reformulations

This module introduces the modular energy function $E_m(n) = \sum_{k=1}^m (n \bmod k)$ for
natural numbers and integers, establishes bridges to floor division in ordered fields, verifies
the small numerical examples, and proves the three exact reformulations (floor-sum, divisor-sum,
and quotient--residue grouping).

## Main declarations

* `modularEnergy`, `intModularEnergy`: the modular energy $E_m(n) = \sum_{k=1}^m (n \bmod k)$ on
  $\mathbb{N}$ and $\mathbb{Z}$, with basic evaluation, bridge, and upper-bound lemmas.
* `quotientLevelSet`: the level set $K_j = \{1 \le k \le m : \lfloor n / k \rfloor = j\}$.
* `int_emod_eq_sub_mul_floor`, `nat_mod_eq_sub_mul_floor`: exact equivalence between remainders
  and $n - k \lfloor n / k \rfloor$ in any linearly ordered floor field.
* `example_five_twelve`, `example_six_seven`: verification of $E_5(12) = 2$ and $E_6(7) = 8$.
* `floor_sum_identity`, `intModularEnergy_floor_sum`: the floor-sum identity
  $E_m(n) = mn - \sum_{k=1}^m k \lfloor n / k \rfloor$.
* `divisor_sum_identity`: the divisor-sum identity
  $E_m(n) = mn - \sum_{d=1}^n \sum_{k \mid d,\, k \le m} k$ using `Nat.divisorsLe`.
* `quotient_grouping_identity`, `quotient_grouping_finsum`: the quotient--residue grouping
  $E_m(n) = mn - \sum_{j \ge 0} j \sum_{k \in K_j} k$.

## Source correspondence

Corresponds to Sections 2 and 3 of `Modular_energy_function.tex`
(`arXiv:2509.10592v1`):
* Section 2 definition and remark (lines 68--87): `modularEnergy`, `intModularEnergy`,
  `int_emod_eq_sub_mul_floor`, `modularEnergy_le_sum_sub_one`, `modularEnergy_le`,
  `modularEnergy_eq_upper_of_forall_modEq`.
* Section 2.1 examples (lines 90--104): `example_five_twelve`, `example_six_seven`.
* Section 3 `\label{prop:floor-sum}` (lines 107--112): `floor_sum_identity`,
  `intModularEnergy_floor_sum`.
* Section 3 `\label{prop_floor_sum}` (lines 114--119): `divisor_sum_identity`.
* Section 3 `\label{prop:quotient-grouping}` (lines 121--130): `quotientLevelSet`,
  `quotient_grouping_identity`, `quotient_grouping_finsum`.

## Formalization Notes

None in Sections 2--3.
-/

public section

namespace Nat

/-- The finite set of divisors of `n` that are at most `m`. -/
def divisorsLe (m n : ℕ) : Finset ℕ :=
  n.divisors.filter (· ≤ m)

@[simp]
theorem mem_divisorsLe {k m n : ℕ} :
    k ∈ divisorsLe m n ↔ n ≠ 0 ∧ k ∣ n ∧ k ≤ m :=
  (Finset.mem_filter.trans (and_congr_left' mem_divisors)).trans
    ⟨fun ⟨⟨hd, hn⟩, hk⟩ ↦ ⟨hn, hd, hk⟩, fun ⟨hn, hd, hk⟩ ↦ ⟨⟨hd, hn⟩, hk⟩⟩

theorem divisorsLe_of_ge {m n : ℕ} (h : n ≤ m) :
    divisorsLe m n = n.divisors :=
  Finset.filter_true_of_mem fun _ hk ↦
    let ⟨hdvd, hn0⟩ := mem_divisors.mp hk
    (le_of_dvd (pos_of_ne_zero hn0) hdvd).trans h

end Nat

namespace Papers.arxiv_2509_10592

open Finset

/-! ### Core definitions and basic API -/

/-- The modular energy function $E_m(n) = \sum_{k=1}^m (n \bmod k)$ on natural numbers. -/
def modularEnergy (m n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 m, n % k

/-- Unfolding identity for `modularEnergy`. -/
theorem modularEnergy_def (m n : ℕ) :
    modularEnergy m n = ∑ k ∈ Finset.Icc 1 m, n % k := by rfl

@[simp]
theorem modularEnergy_zero_left (n : ℕ) : modularEnergy 0 n = 0 := by
  simp [modularEnergy_def]

/-- One-step recursion in the modulus cutoff `m` for `modularEnergy`. -/
theorem modularEnergy_succ_left (m n : ℕ) :
    modularEnergy (m + 1) n = modularEnergy m n + n % (m + 1) := by
  rw [modularEnergy_def, Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), modularEnergy_def]

@[simp]
theorem modularEnergy_one_left (n : ℕ) : modularEnergy 1 n = 0 := by
  rw [modularEnergy_succ_left, modularEnergy_zero_left, zero_add, Nat.mod_one]

@[simp]
theorem modularEnergy_zero_right (m : ℕ) : modularEnergy m 0 = 0 := by
  simp [modularEnergy_def]

/-- The integer-argument modular energy $E_m(n) = \sum_{k=1}^m (n \bmod k)$ for $n \in \mathbb{Z}$,
using Euclidean remainder on $\mathbb{Z}$ so $0 \le n \bmod k < k$ for every $k \ge 1$. -/
def intModularEnergy (m : ℕ) (n : ℤ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 m, n % (k : ℤ)

/-- Unfolding identity for `intModularEnergy`. -/
theorem intModularEnergy_def (m : ℕ) (n : ℤ) :
    intModularEnergy m n = ∑ k ∈ Finset.Icc 1 m, n % (k : ℤ) := by rfl

@[simp]
theorem intModularEnergy_zero_left (n : ℤ) : intModularEnergy 0 n = 0 := by
  simp [intModularEnergy_def]

/-- One-step recursion in the modulus cutoff `m` for `intModularEnergy`. -/
theorem intModularEnergy_succ_left (m : ℕ) (n : ℤ) :
    intModularEnergy (m + 1) n = intModularEnergy m n + n % ((m + 1 : ℕ) : ℤ) := by
  rw [intModularEnergy_def, Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), intModularEnergy_def]

@[simp]
theorem intModularEnergy_one_left (n : ℤ) : intModularEnergy 1 n = 0 := by
  rw [intModularEnergy_succ_left, intModularEnergy_zero_left, zero_add]
  simp

@[simp]
theorem intModularEnergy_zero_right (m : ℕ) : intModularEnergy m 0 = 0 := by
  simp [intModularEnergy_def]

@[simp]
theorem intModularEnergy_natCast (m n : ℕ) :
    intModularEnergy m (n : ℤ) = (modularEnergy m n : ℤ) := by
  rw [intModularEnergy_def, modularEnergy_def, Nat.cast_sum]
  simp only [Int.natCast_mod]

/-- `intModularEnergy` is always nonnegative. -/
theorem intModularEnergy_nonneg (m : ℕ) (n : ℤ) : 0 ≤ intModularEnergy m n := by
  rw [intModularEnergy_def]
  refine Finset.sum_nonneg fun k hk ↦ ?_
  have hk0 : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.mpr (Finset.mem_Icc.mp hk).1
  exact Int.emod_nonneg n hk0.ne'

/-! ### Floor-division characterizations of remainders -/

private lemma int_floor_div_eq_ediv (F : Type*) [Field F] [LinearOrder F] [IsOrderedRing F]
    [FloorRing F] (n : ℤ) (k : ℕ) :
    ⌊(n : F) / (k : F)⌋ = n / (k : ℤ) := by
  rw [Int.floor_div_natCast, Int.floor_intCast]

/-- In any linearly ordered floor field, the Euclidean remainder satisfies
$n \bmod k = n - k \lfloor n / k \rfloor$ for $k \ge 1$. -/
theorem int_emod_eq_sub_mul_floor (F : Type*) [Field F] [LinearOrder F] [IsOrderedRing F]
    [FloorRing F] (n : ℤ) (k : ℕ) :
    ((n % (k : ℤ) : ℤ) : F) = (n : F) - (k : F) * (⌊(n : F) / (k : F)⌋ : F) := by
  rw [int_floor_div_eq_ediv F n k, Int.emod_def]
  push_cast
  ring

/-- For natural numbers $n$ and $k$, $n \bmod k = n - k \lfloor n / k \rfloor$ in any linearly
ordered floor field. -/
theorem nat_mod_eq_sub_mul_floor (F : Type*) [Field F] [LinearOrder F] [IsOrderedRing F]
    [FloorRing F] (n k : ℕ) :
    ((n % k : ℕ) : F) = (n : F) - (k : F) * (⌊(n : F) / (k : F)⌋ : F) := by
  have h := int_emod_eq_sub_mul_floor F (n : ℤ) k
  simpa only [← Int.natCast_mod, Int.cast_natCast] using h

/-! ### Elementary remark bounds and examples (Section 2) -/

private lemma sum_Icc_sub_one_mul_two (m : ℕ) :
    (∑ k ∈ Finset.Icc 1 m, (k - 1)) * 2 = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), add_mul, ih]
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring

private lemma sum_Icc_sub_one (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, (k - 1) = m * (m - 1) / 2 := by
  rw [← sum_Icc_sub_one_mul_two m, Nat.mul_div_cancel _ Nat.zero_lt_two]

/-- Exact closed form for $\sum_{k=1}^m ((k : \mathbb{Z}) - 1) = \frac{m(m-1)}{2}$ in
$\mathbb{Z}$. -/
theorem sum_Icc_sub_one_int (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, ((k : ℤ) - 1) = ((m * (m - 1) / 2 : ℕ) : ℤ) := by
  rw [← sum_Icc_sub_one m, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  omega

/-- Trivial upper bound $E_m(n) \le \sum_{k=1}^m (k - 1)$. -/
theorem modularEnergy_le_sum_sub_one (m n : ℕ) :
    modularEnergy m n ≤ ∑ k ∈ Finset.Icc 1 m, (k - 1) := by
  rw [modularEnergy_def]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hkpos : 0 < k := (Finset.mem_Icc.mp hk).1
  exact Nat.le_pred_of_lt (Nat.mod_lt n hkpos)

/-- Trivial upper bound $E_m(n) \le \frac{m(m-1)}{2}$ (Remark in Section 2). -/
theorem modularEnergy_le (m n : ℕ) : modularEnergy m n ≤ m * (m - 1) / 2 :=
  (modularEnergy_le_sum_sub_one m n).trans_eq (sum_Icc_sub_one m)

/-- Trivial bounds $0 \le E_m(n) \le \frac{m(m-1)}{2}$ for integer arguments. -/
theorem intModularEnergy_bounds (m : ℕ) (n : ℤ) :
    0 ≤ intModularEnergy m n ∧ intModularEnergy m n ≤ ((m * (m - 1) / 2 : ℕ) : ℤ) := by
  refine ⟨intModularEnergy_nonneg m n, ?_⟩
  rw [intModularEnergy_def, ← sum_Icc_sub_one_int m]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk0 : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.mpr (Finset.mem_Icc.mp hk).1
  have hlt : n % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos n hk0
  omega

/-- Sufficiency part of the upper-bound remark: if $n \equiv -1 \pmod k$ for all
$1 \le k \le m$, then $E_m(n) = \frac{m(m-1)}{2}$. -/
theorem intModularEnergy_eq_upper_of_forall_modEq {m : ℕ} {n : ℤ}
    (h : ∀ k ∈ Finset.Icc 1 m, n ≡ -1 [ZMOD (k : ℤ)]) :
    intModularEnergy m n = ((m * (m - 1) / 2 : ℕ) : ℤ) := by
  rw [intModularEnergy_def, ← sum_Icc_sub_one_int m]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hmod : n % (k : ℤ) = (-1 : ℤ) % (k : ℤ) := h k hk
  rw [hmod]
  have hk0 : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.mpr hk1
  have hlt : (0 : ℤ) ≤ (k : ℤ) - 1 ∧ (k : ℤ) - 1 < (k : ℤ) := by omega
  have heq : (-1 : ℤ) % (k : ℤ) = ((k : ℤ) - 1) % (k : ℤ) := by
    rw [Int.ModEq.eq]
    have hdvd : (k : ℤ) ∣ (-1 : ℤ) - ((k : ℤ) - 1) := ⟨-1, by ring⟩
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
  rw [heq, Int.emod_eq_of_lt hlt.1 hlt.2]

/-- Sufficiency of $n \equiv -1 \pmod k$ ($1 \le k \le m$) for natural-number `modularEnergy`. -/
theorem modularEnergy_eq_upper_of_forall_modEq {m n : ℕ}
    (h : ∀ k ∈ Finset.Icc 1 m, (n : ℤ) ≡ -1 [ZMOD (k : ℤ)]) :
    modularEnergy m n = m * (m - 1) / 2 := by
  exact_mod_cast (intModularEnergy_natCast m n).symm.trans
    (intModularEnergy_eq_upper_of_forall_modEq h)

/-- Example 2.1: $12 \bmod 1 = 0, \dots, 12 \bmod 5 = 2$, so $E_5(12) = 2$. -/
theorem example_five_twelve :
    12 % 1 = 0 ∧ 12 % 2 = 0 ∧ 12 % 3 = 0 ∧ 12 % 4 = 0 ∧ 12 % 5 = 2 ∧
      modularEnergy 5 12 = 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  simp only [modularEnergy_succ_left, modularEnergy_zero_left]

/-- Example 2.2: $7 \bmod 1 = 0, \dots, 7 \bmod 6 = 1$, so $E_6(7) = 8$. -/
theorem example_six_seven :
    7 % 1 = 0 ∧ 7 % 2 = 1 ∧ 7 % 3 = 1 ∧ 7 % 4 = 3 ∧ 7 % 5 = 2 ∧ 7 % 6 = 1 ∧
      modularEnergy 6 7 = 8 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  simp only [modularEnergy_succ_left, modularEnergy_zero_left]

/-! ### Exact identities and reformulations (Section 3) -/

/-- Upper bound guaranteeing exact natural-number subtraction in the floor-sum identity:
$\sum_{k=1}^m k \lfloor n / k \rfloor \le mn$. -/
theorem sum_mul_div_le (m n : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, k * (n / k) ≤ m * n := by
  calc
    ∑ k ∈ Finset.Icc 1 m, k * (n / k)
        ≤ ∑ _k ∈ Finset.Icc 1 m, n :=
          Finset.sum_le_sum fun k _ ↦ Nat.mul_div_le n k
    _ = m * n := by simp

/-- **Floor-sum identity** (`prop:floor-sum`): for all $m, n \in \mathbb{N}$ (in particular
$m, n \ge 1$), $E_m(n) = mn - \sum_{k=1}^m k \lfloor n / k \rfloor$. -/
theorem floor_sum_identity (m n : ℕ) :
    modularEnergy m n = m * n - ∑ k ∈ Finset.Icc 1 m, k * (n / k) := by
  have hadd : modularEnergy m n + ∑ k ∈ Finset.Icc 1 m, k * (n / k) = m * n := by
    rw [modularEnergy_def, ← Finset.sum_add_distrib]
    calc
      ∑ k ∈ Finset.Icc 1 m, (n % k + k * (n / k))
          = ∑ _k ∈ Finset.Icc 1 m, n := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [add_comm]
            exact Nat.div_add_mod n k
      _ = m * n := by simp
  omega

/-- Floor-sum identity expressed with real or ordered-field floor $\lfloor n / k \rfloor$. -/
theorem floor_sum_identity_floor (F : Type*) [Field F] [LinearOrder F] [IsOrderedRing F]
    [FloorRing F] (m n : ℕ) :
    (modularEnergy m n : F) =
      (m : F) * (n : F) - ∑ k ∈ Finset.Icc 1 m, (k : F) * (⌊(n : F) / (k : F)⌋ : F) := by
  rw [modularEnergy_def, Nat.cast_sum]
  have hterm :
      ∑ k ∈ Finset.Icc 1 m, ((n % k : ℕ) : F) =
        ∑ k ∈ Finset.Icc 1 m, ((n : F) - (k : F) * (⌊(n : F) / (k : F)⌋ : F)) :=
    Finset.sum_congr rfl fun k _ ↦ nat_mod_eq_sub_mul_floor F n k
  rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc]
  simp [nsmul_eq_mul]

/-- Integer-argument **floor-sum identity**:
$E_m(n) = mn - \sum_{k=1}^m k (n / k)$ using integer Euclidean division, and equivalently
with floor $\lfloor n / k \rfloor$ over any linearly ordered floor field. -/
theorem intModularEnergy_floor_sum (m : ℕ) (n : ℤ) :
    intModularEnergy m n =
      (m : ℤ) * n - ∑ k ∈ Finset.Icc 1 m, (k : ℤ) * (n / (k : ℤ)) := by
  rw [intModularEnergy_def]
  have hterm :
      ∑ k ∈ Finset.Icc 1 m, n % (k : ℤ) =
        ∑ k ∈ Finset.Icc 1 m, (n - (k : ℤ) * (n / (k : ℤ))) :=
    Finset.sum_congr rfl fun k _ ↦ Int.emod_def n (k : ℤ)
  rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc]
  simp

/-- Auxiliary double-sum swap equating $\sum_{k=1}^m k \lfloor n / k \rfloor$ with
$\sum_{d=1}^n \sum_{k \in \mathrm{divisorsLe}\ m\ d} k$. -/
theorem sum_mul_div_eq_sum_divisorsLe (m n : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, k * (n / k) =
      ∑ d ∈ Finset.Icc 1 n, ∑ k ∈ Nat.divisorsLe m d, k := by
  have hk_eq : ∀ k ∈ Finset.Icc 1 m,
      k * (n / k) = ∑ d ∈ Finset.Icc 1 n, if k ∣ d then k else 0 := by
    intro k hk
    have hkpos : 0 < k := (Finset.mem_Icc.mp hk).1
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    have hcard : ((Finset.Icc 1 n).filter (k ∣ ·)) =
        (Finset.Icc 1 (n / k)).image (k * ·) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hd1, hdn⟩, q, rfl⟩
        refine ⟨q, ⟨?_, ?_⟩, rfl⟩
        · exact Nat.pos_of_ne_zero fun hq ↦ by subst hq; simp at hd1
        · exact (Nat.le_div_iff_mul_le hkpos).mpr (by simpa [mul_comm] using hdn)
      · rintro ⟨q, ⟨hq1, hqle⟩, rfl⟩
        refine ⟨⟨Nat.mul_pos hkpos hq1, ?_⟩, dvd_mul_right k q⟩
        exact mul_comm k q ▸ (Nat.le_div_iff_mul_le hkpos).mp hqle
    rw [hcard, Finset.card_image_of_injective _ (mul_right_injective₀ hkpos.ne'), Nat.card_Icc,
      Nat.add_sub_cancel]
  rw [Finset.sum_congr rfl hk_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdpos : d ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hd).1
  rw [← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisorsLe, hdpos, ne_eq,
    not_false_eq_true, true_and]
  exact ⟨fun ⟨⟨_, hle⟩, hdvd⟩ ↦ ⟨hdvd, hle⟩,
    fun ⟨hdvd, hle⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hdpos), hle⟩, hdvd⟩⟩

/-- Upper bound $\sum_{d=1}^n \sum_{k \in \mathrm{divisorsLe}\ m\ d} k \le mn$. -/
theorem sum_divisorsLe_le (m n : ℕ) :
    ∑ d ∈ Finset.Icc 1 n, ∑ k ∈ Nat.divisorsLe m d, k ≤ m * n :=
  (sum_mul_div_eq_sum_divisorsLe m n).symm ▸ sum_mul_div_le m n

/-- **Divisor-sum identity** (`prop_floor_sum`): for all $m, n \in \mathbb{N}$ (in particular
$m, n \ge 1$), $E_m(n) = mn - \sum_{d=1}^n \sum_{k \mid d,\, k \le m} k$. -/
theorem divisor_sum_identity (m n : ℕ) :
    modularEnergy m n =
      m * n - ∑ d ∈ Finset.Icc 1 n, ∑ k ∈ Nat.divisorsLe m d, k := by
  rw [floor_sum_identity, sum_mul_div_eq_sum_divisorsLe]

/-- The quotient level set $K_j = \{1 \le k \le m : \lfloor n / k \rfloor = j\}$. -/
def quotientLevelSet (m n j : ℕ) : Finset ℕ :=
  (Finset.Icc 1 m).filter (fun k ↦ n / k = j)

/-- Unfolding identity for `quotientLevelSet`. -/
theorem quotientLevelSet_def (m n j : ℕ) :
    quotientLevelSet m n j = (Finset.Icc 1 m).filter (fun k ↦ n / k = j) := by rfl

@[simp, grind =]
theorem mem_quotientLevelSet {m n j k : ℕ} :
    k ∈ quotientLevelSet m n j ↔ 1 ≤ k ∧ k ≤ m ∧ n / k = j := by
  rw [quotientLevelSet_def, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- For $j > n$, the quotient level set $K_j$ is empty. -/
theorem quotientLevelSet_eq_empty_of_lt {m n j : ℕ} (hj : n < j) :
    quotientLevelSet m n j = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro k hk
  have hdiv : n / k = j := (mem_quotientLevelSet.mp hk).2.2
  have hle : n / k ≤ n := Nat.div_le_self n k
  omega

/-- Fiberwise grouping of $\sum_{k=1}^m k \lfloor n / k \rfloor$ over quotient level sets
$K_j$ ($0 \le j \le n$). -/
theorem sum_mul_div_eq_sum_quotientLevelSet (m n : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, k * (n / k) =
      ∑ j ∈ Finset.Icc 0 n, j * ∑ k ∈ quotientLevelSet m n j, k := by
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := Finset.Icc 1 m) (t := Finset.Icc 0 n) (g := fun k ↦ n / k)
    (fun k _ ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_self n k⟩)
    (fun k ↦ k * (n / k))
  rw [← hfiber]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, quotientLevelSet_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [(Finset.mem_filter.mp hk).2, mul_comm]

/-- **Quotient--residue grouping** (`prop:quotient-grouping`, finite interval form):
$E_m(n) = mn - \sum_{j=0}^n j \sum_{k \in K_j} k$. -/
theorem quotient_grouping_identity (m n : ℕ) :
    modularEnergy m n =
      m * n - ∑ j ∈ Finset.Icc 0 n, j * ∑ k ∈ quotientLevelSet m n j, k := by
  rw [floor_sum_identity, sum_mul_div_eq_sum_quotientLevelSet]

/-- **Quotient--residue grouping** (`prop:quotient-grouping`, infinite support form):
$E_m(n) = mn - \sum_{j \ge 0}^{\text{fin}} j \sum_{k \in K_j} k$. -/
theorem quotient_grouping_finsum (m n : ℕ) :
    modularEnergy m n =
      m * n - ∑ᶠ j : ℕ, j * ∑ k ∈ quotientLevelSet m n j, k := by
  have hsupp : Function.support (fun j : ℕ ↦ j * ∑ k ∈ quotientLevelSet m n j, k) ⊆
      ↑(Finset.Icc 0 n) := by
    intro j hj
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hj
    by_contra hnot
    have hlt : n < j := by
      simp only [Finset.mem_coe, Finset.mem_Icc, Nat.zero_le, true_and, not_le] at hnot
      exact hnot
    rw [quotientLevelSet_eq_empty_of_lt hlt, Finset.sum_empty] at hj
    exact hj.2 rfl
  rw [finsum_eq_sum_of_support_subset _ hsupp, quotient_grouping_identity]

end Papers.arxiv_2509_10592
