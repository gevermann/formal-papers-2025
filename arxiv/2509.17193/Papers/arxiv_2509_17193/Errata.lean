module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. David Christopher and M. Davamani Christober, "On asymptotic formula of the partition function
p_A(n)", arXiv:2509.17193 (v1; originally INTEGERS, Vol. 14 (2014) #A2),
https://arxiv.org/abs/2509.17193. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2509_17193.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Statement Discrepancies and Repaired Bounds for Restricted Partitions

This module records two statement discrepancies in the compiled preprint
`arXiv:2509.17193v1` (A. David Christopher and M. Davamani Christober, *On asymptotic formula of
the partition function $p_A(n)$*, `p_A_n_.tex`), together with Lean 4 counterexamples on genuine
finite sets of positive integers with $\gcd(A) = 1$ and the corresponding repaired general
statements.

## Main declarations

* `Papers.«arxiv-2509.17193».erratum_singleton_one_counterexample`: witnesses that `A = {1}`
  satisfies all standing assumptions (`A.Nonempty`, `∀ a ∈ A, 0 < a`, `A.gcd id = 1`), yet its
  product `∏ a ∈ A, a = 1` violates `1 < ∏ a ∈ A, a` and fails
  `IsPaperQuasiPolynomialOfPeriod ℚ (∏ a ∈ A, a) (fun n ↦ (partCount (A : Set ℕ) n : ℚ))`.
* `Papers.«arxiv-2509.17193».card_restricted_singleton_one`: proves that for `A = {1}`, the
  restricted partition count is identically `1` for every `n : ℕ`.
* `Papers.«arxiv-2509.17193».one_lt_prod_of_two_le_card`: repaired product lower bound showing
  `1 < ∏ a ∈ A, a` whenever `A` consists of positive integers and `2 ≤ A.card`.
* `Papers.«arxiv-2509.17193».erratum_summand_count_counterexample`: on `A = {2, 3, 5}`, shows that
  the inductive-step sum has `6 = (2 * 3) / gcd(2, 3)` summands rather than
  `(2 * 3 * 5) / gcd(2, 3) = 30`.
* `Papers.«arxiv-2509.17193».erratum_leading_coeff_product_counterexample`: on `A = {2, 3, 5}`,
  shows that multiplying the printed summand count `(a_1 a_2 a_3) / s` by each summand's leading
  coefficient does not equal the target `(a_1 a_2 a_3)^{k-2} / (k - 2)!`.
* `Papers.«arxiv-2509.17193».erratum_gcd_div_last_counterexample`: on `A = {2, 4, 3}` (with
  `gcd(A) = 1` and `s = gcd(2, 4) = 2`), shows that `s` does not divide `a_3 = 3` while
  `gcd(2 / s, 4 / s) = 1`.
* `Papers.«arxiv-2509.17193».card_filter_dvd_sub_mul`: repaired general summand-count theorem
  proving that for `0 < s`, `s ∣ P`, and `Nat.Coprime ak s`, exactly `P / s` indices
  `i ∈ Finset.range P` satisfy `(s : ℤ) ∣ (r : ℤ) - i * ak`.
* `Papers.«arxiv-2509.17193».repaired_leading_coeff_product`: repaired general
  leading-coefficient identity multiplying `(P / s)` by the common leading coefficient of the
  inductive-step summands to obtain `(P * ak) ^ (k - 2) / (k - 2)!`.

## Source correspondence

* Quasi-period `α > 1` discrepancy (`p_A_n_.tex`, lines 101, 117–122, 149–152):
  `erratum_singleton_one_counterexample`, `card_restricted_singleton_one`,
  `one_lt_prod_of_two_le_card`.
* Inductive-step summand-count and coprimality discrepancy (`p_A_n_.tex`, `\label{eqn4}`,
  lines 176–193): `erratum_summand_count_counterexample`,
  `erratum_leading_coeff_product_counterexample`, `erratum_gcd_div_last_counterexample`,
  `card_filter_dvd_sub_mul`, `repaired_leading_coeff_product`.
-/

public section

namespace Papers.arxiv_2509_17193

open scoped Finset

/-- The singleton `A = {1}` satisfies all standing assumptions (nonempty finite set of positive
integers with `A.gcd id = 1`), yet `∏ a ∈ A, a = 1` does not satisfy `1 < ∏ a ∈ A, a` and so
`partCount (A : Set ℕ)` fails `IsPaperQuasiPolynomialOfPeriod ℚ (∏ a ∈ A, a)`. -/
theorem erratum_singleton_one_counterexample :
    ∃ A : Finset ℕ, A.Nonempty ∧ (∀ a ∈ A, 0 < a) ∧ A.gcd id = 1 ∧ A.card = 1 ∧
      ¬ (1 < ∏ a ∈ A, a) ∧
      ¬ IsPaperQuasiPolynomialOfPeriod ℚ (∏ a ∈ A, a)
          (fun n ↦ (partCount (A : Set ℕ) n : ℚ)) := by
  refine ⟨{1}, Finset.singleton_nonempty 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    rw [Finset.mem_singleton.mp ha]
    exact Nat.one_pos
  · simp
  · simp
  · simp
  · intro h
    have hlt : 1 < ∏ a ∈ ({1} : Finset ℕ), a := h.1
    simp at hlt

/-- For `A = {1}`, every `n : ℕ` admits a unique partition with parts in `{1}` (namely `n` copies
of `1`), so the restricted partition count is identically `1`. -/
theorem card_restricted_singleton_one (n : ℕ) :
    #(Nat.Partition.restricted n (· ∈ ({1} : Set ℕ))) = 1 := by
  let p0 : Nat.Partition n :=
    { parts := Multiset.replicate n 1
      parts_pos := fun h ↦ by
        rw [Multiset.eq_of_mem_replicate h]
        exact Nat.one_pos
      parts_sum := by simp }
  have hmem : p0 ∈ Nat.Partition.restricted n (· ∈ ({1} : Set ℕ)) := by
    simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and, p0,
      Set.mem_singleton_iff]
    intro i hi
    exact Multiset.eq_of_mem_replicate hi
  have huniq : ∀ p ∈ Nat.Partition.restricted n (· ∈ ({1} : Set ℕ)), p = p0 := by
    intro p hp
    simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_singleton_iff] at hp
    have hrep : p.parts = Multiset.replicate (Multiset.card p.parts) 1 :=
      Multiset.eq_replicate_card.mpr hp
    have hcard : Multiset.card p.parts = n := by
      have hsum := congrArg Multiset.sum hrep
      simp only [p.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
      exact hsum.symm
    apply Nat.Partition.ext
    simpa [p0, hcard] using hrep
  have hset : Nat.Partition.restricted n (· ∈ ({1} : Set ℕ)) = {p0} := by
    ext p
    simp only [Finset.mem_singleton]
    exact ⟨huniq p, fun h ↦ h ▸ hmem⟩
  rw [hset, Finset.card_singleton]

/-- If `A` is a finite set of positive integers with at least two elements, then the product of
its elements is strictly greater than `1`. -/
theorem one_lt_prod_of_two_le_card {A : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a) (hk : 2 ≤ A.card) :
    1 < ∏ a ∈ A, a := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hk)
  have hgt : ∃ c ∈ A, 1 < c := by
    by_cases ha1 : a = 1
    · refine ⟨b, hb, ?_⟩
      have hbpos : 0 < b := hpos b hb
      have hbne : b ≠ 1 := fun h ↦ hab (ha1.trans h.symm)
      omega
    · refine ⟨a, ha, ?_⟩
      have hapos : 0 < a := hpos a ha
      omega
  obtain ⟨c, hc, hc1⟩ := hgt
  rw [← Finset.mul_prod_erase A (fun x ↦ x) hc]
  have hrest : 1 ≤ ∏ x ∈ A.erase c, x :=
    Finset.one_le_prod fun x hx ↦ hpos x (Finset.mem_of_mem_erase hx)
  exact lt_of_lt_of_le hc1 (Nat.le_mul_of_pos_right c hrest)

/-- On the genuine carrier `A = {2, 3, 5}` (of cardinality `3`, with positive elements,
`gcd(2, 3, 5) = 1`, and `s = gcd(2, 3) = 1`), the inductive-step index set has cardinality
`6 = (2 * 3) / gcd(2, 3)`, which differs from the printed count
`(2 * 3 * 5) / gcd(2, 3) = 30`. -/
theorem erratum_summand_count_counterexample :
    ({2, 3, 5} : Finset ℕ).card = 3 ∧
      (∀ a ∈ ({2, 3, 5} : Finset ℕ), 0 < a) ∧
      ({2, 3, 5} : Finset ℕ).gcd id = 1 ∧
      #{i ∈ Finset.range (2 * 3) | (Nat.gcd 2 3 : ℤ) ∣ ((0 : ℤ) - ((i : ℕ) : ℤ) * 5)} = 6 ∧
      6 ≠ (2 * 3 * 5) / Nat.gcd 2 3 := by
  decide

/-- On `A = {2, 3, 5}`, multiplying the printed summand count `(2 * 3 * 5) / gcd(2, 3)` by the
common leading coefficient of the summands does not equal `(2 * 3 * 5) ^ 1 / 1!`. -/
theorem erratum_leading_coeff_product_counterexample :
    ((2 * 3 * 5) / Nat.gcd 2 3 : ℚ) *
        ((((2 * 3 : ℚ) / (Nat.gcd 2 3 : ℚ) ^ 2) ^ 0) *
          ((5 : ℚ) ^ 1 * (Nat.gcd 2 3 : ℚ) ^ 1 / (Nat.factorial 1 : ℚ))) ≠
      ((2 * 3 * 5 : ℚ) ^ 1) / (Nat.factorial 1 : ℚ) := by
  have hgcd : Nat.gcd 2 3 = 1 := by decide
  rw [hgcd]
  norm_num [Nat.factorial]

/-- On the genuine carrier `A = {2, 4, 3}` (of cardinality `3` with positive elements),
`gcd(A) = 1` and `s = gcd(2, 4) = 2`, so `s` does not divide `3`, whereas the reduced prefix
satisfies `gcd(2 / s, 4 / s) = 1`. -/
theorem erratum_gcd_div_last_counterexample :
    ({2, 4, 3} : Finset ℕ).card = 3 ∧
      (∀ a ∈ ({2, 4, 3} : Finset ℕ), 0 < a) ∧
      ({2, 4, 3} : Finset ℕ).gcd id = 1 ∧ Nat.gcd 2 4 = 2 ∧ ¬ (Nat.gcd 2 4 ∣ 3) ∧
      Nat.gcd (2 / Nat.gcd 2 4) (4 / Nat.gcd 2 4) = 1 := by
  decide

/-- For positive `s` dividing `P` and `ak` coprime to `s`, the number of indices
`i ∈ Finset.range P` satisfying `s ∣ r - i * ak` in `ℤ` is `P / s`. -/
theorem card_filter_dvd_sub_mul {P ak s r : ℕ} (hs : 0 < s) (hsP : s ∣ P)
    (hcop : Nat.Coprime ak s) :
    #{i ∈ Finset.range P | (s : ℤ) ∣ ((r : ℤ) - ((i : ℕ) : ℤ) * (ak : ℤ))} = P / s := by
  have : NeZero s := ⟨Nat.ne_of_gt hs⟩
  obtain ⟨m, rfl⟩ := hsP
  have hmul_div : s * m / s = m := Nat.mul_div_cancel_left m hs
  rw [hmul_div]
  let akUnit : (ZMod s)ˣ := ZMod.unitOfCoprime ak hcop
  let i0 : ℕ := ((r : ZMod s) * (akUnit⁻¹ : (ZMod s)ˣ)).val
  have hi0_lt : i0 < s := ZMod.val_lt _
  have hi0_zmod : (i0 : ZMod s) * (ak : ZMod s) = (r : ZMod s) := by
    have hval : (i0 : ZMod s) = (r : ZMod s) * (akUnit⁻¹ : (ZMod s)ˣ) := by
      simp [i0]
    rw [hval, mul_assoc]
    have hunit : ((akUnit⁻¹ : (ZMod s)ˣ) : ZMod s) * (ak : ZMod s) = 1 := by
      change ((akUnit⁻¹ : (ZMod s)ˣ) : ZMod s) * (akUnit : ZMod s) = 1
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [hunit, mul_one]
  have hdvd_iff : ∀ i : ℕ, (s : ℤ) ∣ ((r : ℤ) - (i : ℤ) * (ak : ℤ)) ↔ i % s = i0 := by
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [sub_eq_zero, eq_comm]
    constructor
    · intro h
      have h1 : (i : ZMod s) * (ak : ZMod s) = (i0 : ZMod s) * (ak : ZMod s) :=
        h.trans hi0_zmod.symm
      have h2 : (i : ZMod s) = (i0 : ZMod s) := by
        have := congrArg (· * ((akUnit⁻¹ : (ZMod s)ˣ) : ZMod s)) h1
        have hright : (ak : ZMod s) * ((akUnit⁻¹ : (ZMod s)ˣ) : ZMod s) = 1 := by
          change (akUnit : ZMod s) * ((akUnit⁻¹ : (ZMod s)ˣ) : ZMod s) = 1
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        simpa [mul_assoc, hright] using this
      have hval := congrArg ZMod.val h2
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hi0_lt] using hval
    · intro hmod
      have hcast : (i : ZMod s) = (i0 : ZMod s) := by
        rw [← ZMod.natCast_mod i s, hmod]
      rw [hcast, hi0_zmod]
  let f : ℕ → ℕ := fun q ↦ q * s + i0
  have hbij : {i ∈ Finset.range (s * m) | (s : ℤ) ∣ ((r : ℤ) - ((i : ℕ) : ℤ) * (ak : ℤ))} =
      (Finset.range m).image f := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, hdvd_iff]
    constructor
    · rintro ⟨hi_lt, hmod⟩
      refine ⟨i / s, ?_, ?_⟩
      · exact (Nat.div_lt_iff_lt_mul hs).mpr (by rwa [mul_comm])
      · dsimp [f]
        rw [← hmod, mul_comm]
        exact Nat.div_add_mod i s
    · rintro ⟨q, hq, rfl⟩
      refine ⟨?_, ?_⟩
      · have hq1 : q + 1 ≤ m := hq
        have hmul : (q + 1) * s ≤ m * s := Nat.mul_le_mul_right s hq1
        have hlt : q * s + i0 < (q + 1) * s := by
          rw [add_mul, one_mul]
          exact Nat.add_lt_add_left hi0_lt (q * s)
        exact lt_of_lt_of_le hlt (by rwa [mul_comm s m])
      · dsimp [f]
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi0_lt]
  rw [hbij, Finset.card_image_of_injective]
  · exact Finset.card_range m
  · intro q1 q2 hq
    dsimp [f] at hq
    have hmul : q1 * s = q2 * s := Nat.add_right_cancel hq
    exact Nat.eq_of_mul_eq_mul_right hs hmul

/-- Repaired leading-coefficient identity for the inductive step: multiplying the true summand
count `P / s` by the common leading coefficient of the summands yields
`(P * ak) ^ (k - 2) / (k - 2)!`. -/
theorem repaired_leading_coeff_product {P ak s k : ℕ} (hs : 0 < s) (hk : 3 ≤ k) :
    ((P : ℚ) / (s : ℚ)) *
        (((P : ℚ) / (s : ℚ) ^ (k - 1)) ^ (k - 3) *
          (((ak : ℚ) ^ (k - 2) * (s : ℚ) ^ ((k - 2) ^ 2)) / ((k - 2).factorial : ℚ))) =
      ((P * ak : ℚ) ^ (k - 2)) / ((k - 2).factorial : ℚ) := by
  have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs)
  have hfac0 : ((k - 2).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 2))
  have hk2 : k - 2 = (k - 3) + 1 := by omega
  have hexp : 1 + (k - 1) * (k - 3) = (k - 2) ^ 2 := by
    have hk1 : k - 1 = (k - 3) + 2 := by omega
    rw [hk1, hk2]
    ring
  rw [div_pow, ← pow_mul]
  field_simp [hs0, hfac0]
  have hP_pow : (P : ℚ) ^ (k - 2) = (P : ℚ) * (P : ℚ) ^ (k - 3) := by
    rw [hk2, pow_add, pow_one, mul_comm]
  have hs_pow : (s : ℚ) ^ ((k - 2) ^ 2) = (s : ℚ) * (s : ℚ) ^ ((k - 1) * (k - 3)) := by
    rw [← hexp, pow_add, pow_one]
  rw [mul_pow, hP_pow, hs_pow]
  ring

end Papers.arxiv_2509_17193

end
