module

public import Papers.arxiv_2510_22259.SemiprimitiveWeights

import PaperLib.NumberTheory.GaussSum.TraceExponentialSum
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.GaussSum.Basic

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Chen, Conghui Xie, Cunsheng Ding,
   "Infinitely many families of distance-optimal binary linear codes with respect to the sphere
   packing bound", arXiv:2510.22259 (v1), https://arxiv.org/abs/2510.22259v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_22259/README.md.
-/

/-!
# Type 3 Dual Weight Enumerator (`n = (4^s - 1) / 3`)

This module establishes basic arithmetic for `n = (4^s - 1) / 3` (`s ≥ 2`) and computes the exact
Hamming weight distribution of the irreducible cyclic code `(C_{(2, n, 3, 1)})^⊥` using an order-3
multiplicative character and Gauss sums over `𝔽_{2^{2s}}`, proving unconditionally under standard
Lean axioms that its nonzero weights are `(2^{2s - 1} + (-1)^s 2^s) / 3` (multiplicity `n`) and
`(2^{2s - 1} - (-1)^s 2^{s - 1}) / 3` (multiplicity `2n`).

Main declarations:
- `three_dvd_four_pow_sub_one`, `three_mul_typeThree_n`, `typeThree_n_pos`, `typeThree_n_dvd`,
  `typeThree_n_odd`, `orderOf_two_typeThree`: length arithmetic for `n = (4^s - 1) / 3`.
- `typeThreeDualWt1`, `typeThreeDualWt2`, `three_mul_typeThreeDualWt1`,
  `three_mul_typeThreeDualWt2`, `typeThreeDualWt_pos_and_ne`: the two nonzero dual weights of
  `(C_{(2, n, 3, 1)})^⊥`.
- `weightDistribution_bchCode_typeThree_dual`: dual weight distribution for `s ≥ 2`.
-/

public section

open Finset TauCeti

namespace Papers.arxiv_2510_22259

/-! ### 1. Type 3 length arithmetic (`n = (4^s - 1) / 3`) -/

section TypeThreeArithmetic

/-- `3 ∣ 4 ^ s - 1` for every natural number `s`. -/
theorem three_dvd_four_pow_sub_one (s : ℕ) : 3 ∣ 4 ^ s - 1 := by
  induction s with
  | zero => decide
  | succ s ih =>
    have h1 : 1 ≤ 4 ^ s := Nat.one_le_pow s 4 (by decide)
    have h2 : 1 ≤ 4 ^ (s + 1) := Nat.one_le_pow (s + 1) 4 (by decide)
    have hsplit : 4 ^ (s + 1) - 1 = 4 * (4 ^ s - 1) + 3 := by
      zify [h1, h2]
      rw [pow_succ']
      ring
    rw [hsplit]
    exact dvd_add (dvd_mul_of_dvd_right ih 4) (dvd_refl 3)

/-- `3 * ((4 ^ s - 1) / 3) = 4 ^ s - 1`. -/
theorem three_mul_typeThree_n (s : ℕ) : 3 * ((4 ^ s - 1) / 3) = 4 ^ s - 1 :=
  Nat.mul_div_cancel' (three_dvd_four_pow_sub_one s)

/-- `0 < (4 ^ s - 1) / 3` for `1 ≤ s`. -/
theorem typeThree_n_pos {s : ℕ} (hs : 1 ≤ s) : 0 < (4 ^ s - 1) / 3 := by
  have h3n := three_mul_typeThree_n s
  have h4 : 4 ≤ 4 ^ s := (by decide : 4 ≤ 4 ^ 1).trans (Nat.pow_le_pow_right (by decide) hs)
  omega

private lemma four_pow_eq_two_pow_two_mul (s : ℕ) : 4 ^ s = 2 ^ (2 * s) := by
  rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]

/-- `(4 ^ s - 1) / 3 ∣ 2 ^ (2 * s) - 1`. -/
theorem typeThree_n_dvd (s : ℕ) : (4 ^ s - 1) / 3 ∣ 2 ^ (2 * s) - 1 :=
  ⟨3, by rw [mul_comm ((4 ^ s - 1) / 3) 3, three_mul_typeThree_n, four_pow_eq_two_pow_two_mul]⟩

/-- `(4 ^ s - 1) / 3` is odd (coprime to `2`) for `1 ≤ s`. -/
theorem typeThree_n_odd {s : ℕ} (hs : 1 ≤ s) : Nat.Coprime 2 ((4 ^ s - 1) / 3) := by
  have hodd : Nat.Coprime 2 (2 ^ (2 * s) - 1) := by
    rw [Nat.coprime_two_left]
    obtain ⟨k, hk⟩ := dvd_pow_self 2 (show 2 * s ≠ 0 by omega)
    have h1 : 1 ≤ 2 ^ (2 * s) := Nat.one_le_pow (2 * s) 2 (by decide)
    exact ⟨k - 1, by omega⟩
  exact hodd.coprime_dvd_right (typeThree_n_dvd s)

/-- Multiplicative order of `2` modulo `(4 ^ s - 1) / 3` is `2 * s` for `s ≥ 2`. -/
theorem orderOf_two_typeThree {s : ℕ} (hs : 2 ≤ s) :
    orderOf (2 : ZMod ((4 ^ s - 1) / 3)) = 2 * s := by
  set n := (4 ^ s - 1) / 3
  have h4s_16 : 16 ≤ 4 ^ s :=
    le_trans (by decide : 16 ≤ 4 ^ 2) (Nat.pow_le_pow_right (by decide) hs)
  have hn_pos : 0 < n := by
    have h3n := three_mul_typeThree_n s
    omega
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hpow : (2 : ZMod n) ^ (2 * s) = 1 := by
    rw [← sub_eq_zero,
      show (2 : ZMod n) ^ (2 * s) - 1 = ((2 ^ (2 * s) - 1 : ℕ) : ZMod n) by
        rw [Nat.cast_sub (Nat.one_le_pow (2 * s) 2 (by decide)), Nat.cast_pow, Nat.cast_ofNat,
          Nat.cast_one],
      ZMod.natCast_eq_zero_iff]
    exact typeThree_n_dvd s
  have hdvd : orderOf (2 : ZMod n) ∣ 2 * s := orderOf_dvd_of_pow_eq_one hpow
  by_contra hne
  have hlt : orderOf (2 : ZMod n) < 2 * s := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) hne
  have hle : orderOf (2 : ZMod n) ≤ s := by
    obtain ⟨k, hk⟩ := hdvd
    have hk2 : 2 ≤ k := by
      rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | hk2
      · omega
      · omega
      · exact hk2
    have hmul := Nat.mul_le_mul_left (orderOf (2 : ZMod n)) hk2
    omega
  have hord_pos : 0 < orderOf (2 : ZMod n) := by
    have hodd : Nat.Coprime 2 n := typeThree_n_odd (by omega)
    rw [show (2 : ZMod n) = ((ZMod.unitOfCoprime 2 hodd : (ZMod n)ˣ) : ZMod n) from rfl,
      orderOf_units]
    exact (isOfFinOrder_of_finite _).orderOf_pos
  have hndvd : n ∣ 2 ^ orderOf (2 : ZMod n) - 1 := by
    rw [← ZMod.natCast_eq_zero_iff,
      show ((2 ^ orderOf (2 : ZMod n) - 1 : ℕ) : ZMod n) =
          (2 : ZMod n) ^ orderOf (2 : ZMod n) - 1 by
        rw [Nat.cast_sub (Nat.one_le_pow _ 2 (by decide)), Nat.cast_pow, Nat.cast_ofNat,
          Nat.cast_one],
      pow_orderOf_eq_one, sub_self]
  have hle_n : n ≤ 2 ^ orderOf (2 : ZMod n) - 1 :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.one_lt_pow hord_pos.ne' (by decide))) hndvd
  have hpow_le : 2 ^ orderOf (2 : ZMod n) ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hle
  have h3n := three_mul_typeThree_n s
  have h4eq := four_pow_eq_two_pow_two_mul s
  have h2s_ge4 : 4 ≤ 2 ^ s :=
    le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hs)
  have h2sq : 4 * 2 ^ s ≤ 2 ^ (2 * s) := by
    rw [show 2 * s = s + s by ring, pow_add]
    exact Nat.mul_le_mul_right (2 ^ s) h2s_ge4
  omega

/-- First nonzero weight `(2^{2s - 1} + (-1)^s 2^s) / 3` of `(C_{(2, n, 3, 1)})^⊥`. -/
def typeThreeDualWt1 (s : ℕ) : ℕ :=
  if Even s then (2 ^ (2 * s - 1) + 2 ^ s) / 3 else (2 ^ (2 * s - 1) - 2 ^ s) / 3

/-- Second nonzero weight `(2^{2s - 1} - (-1)^s 2^{s - 1}) / 3` of `(C_{(2, n, 3, 1)})^⊥`. -/
def typeThreeDualWt2 (s : ℕ) : ℕ :=
  if Even s then (2 ^ (2 * s - 1) - 2 ^ (s - 1)) / 3 else (2 ^ (2 * s - 1) + 2 ^ (s - 1)) / 3

/-- Unfolding lemma for `typeThreeDualWt1`. -/
theorem typeThreeDualWt1_def (s : ℕ) :
    typeThreeDualWt1 s =
      if Even s then (2 ^ (2 * s - 1) + 2 ^ s) / 3 else (2 ^ (2 * s - 1) - 2 ^ s) / 3 := by
  rfl

/-- Unfolding lemma for `typeThreeDualWt2`. -/
theorem typeThreeDualWt2_def (s : ℕ) :
    typeThreeDualWt2 s =
      if Even s then (2 ^ (2 * s - 1) - 2 ^ (s - 1)) / 3
      else (2 ^ (2 * s - 1) + 2 ^ (s - 1)) / 3 := by
  rfl

private lemma three_dvd_two_pow_add_or_sub_one (k : ℕ) :
    (Even k → 3 ∣ 2 ^ k - 1) ∧ (Odd k → 3 ∣ 2 ^ k + 1) := by
  induction k with
  | zero =>
    refine ⟨fun _ ↦ by decide, fun h ↦ absurd h (by decide)⟩
  | succ k ih =>
    constructor
    · intro hk
      have hodd : Odd k := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hk)
      obtain ⟨q, hq⟩ := ih.2 hodd
      have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
      refine ⟨2 * q - 1, ?_⟩
      have hq1 : 1 ≤ 2 * q := by omega
      have hqz : (2 : ℤ) ^ k + 1 = 3 * q := by exact_mod_cast hq
      zify [h1, hq1]
      rw [pow_succ']
      linear_combination 2 * hqz
    · intro hk
      have heven : Even k := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hk)
      obtain ⟨q, hq⟩ := ih.1 heven
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      refine ⟨2 * q + 1, ?_⟩
      have hqz : (2 : ℤ) ^ k - 1 = 3 * q := by zify [h1] at hq; exact hq
      rw [pow_succ']
      zify
      linear_combination 2 * hqz

/-- `3 * typeThreeDualWt1 s` equals `2^{2s - 1} ± 2^s` for `s ≥ 2`. -/
theorem three_mul_typeThreeDualWt1 {s : ℕ} (hs : 2 ≤ s) :
    3 * typeThreeDualWt1 s =
      if Even s then 2 ^ (2 * s - 1) + 2 ^ s else 2 ^ (2 * s - 1) - 2 ^ s := by
  dsimp only [typeThreeDualWt1]
  have hexp : 2 * s - 1 = s + (s - 1) := by omega
  have hpow_fac : 2 ^ (2 * s - 1) = 2 ^ s * 2 ^ (s - 1) := by rw [hexp, pow_add]
  split_ifs with he
  · refine Nat.mul_div_cancel' ?_
    have hodd : Odd (s - 1) := by
      rcases he with ⟨k, hk⟩
      exact ⟨k - 1, by omega⟩
    obtain ⟨q, hq⟩ := (three_dvd_two_pow_add_or_sub_one (s - 1)).2 hodd
    refine ⟨2 ^ s * q, ?_⟩
    rw [hpow_fac, ← Nat.mul_add_one, hq]
    ring
  · refine Nat.mul_div_cancel' ?_
    have hev : Even (s - 1) := by
      rcases Nat.not_even_iff_odd.mp he with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    obtain ⟨q, hq⟩ := (three_dvd_two_pow_add_or_sub_one (s - 1)).1 hev
    refine ⟨2 ^ s * q, ?_⟩
    have h1 : 1 ≤ 2 ^ (s - 1) := Nat.one_le_pow (s - 1) 2 (by decide)
    rw [hpow_fac]
    zify [show 2 ^ s ≤ 2 ^ s * 2 ^ (s - 1) from Nat.le_mul_of_pos_right _ h1, h1]
    have hqz : (2 : ℤ) ^ (s - 1) - 1 = 3 * q := by zify [h1] at hq; exact hq
    linear_combination (2 : ℤ) ^ s * hqz

/-- `3 * typeThreeDualWt2 s` equals `2^{2s - 1} ∓ 2^{s - 1}` for `s ≥ 2`. -/
theorem three_mul_typeThreeDualWt2 {s : ℕ} (hs : 2 ≤ s) :
    3 * typeThreeDualWt2 s =
      if Even s then 2 ^ (2 * s - 1) - 2 ^ (s - 1) else 2 ^ (2 * s - 1) + 2 ^ (s - 1) := by
  dsimp only [typeThreeDualWt2]
  have hexp : 2 * s - 1 = (s - 1) + s := by omega
  have hpow_fac : 2 ^ (2 * s - 1) = 2 ^ (s - 1) * 2 ^ s := by rw [hexp, pow_add]
  split_ifs with he
  · refine Nat.mul_div_cancel' ?_
    obtain ⟨q, hq⟩ := (three_dvd_two_pow_add_or_sub_one s).1 he
    refine ⟨2 ^ (s - 1) * q, ?_⟩
    have h1 : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
    rw [hpow_fac]
    zify [show 2 ^ (s - 1) ≤ 2 ^ (s - 1) * 2 ^ s from Nat.le_mul_of_pos_right _ h1, h1]
    have hqz : (2 : ℤ) ^ s - 1 = 3 * q := by zify [h1] at hq; exact hq
    linear_combination (2 : ℤ) ^ (s - 1) * hqz
  · refine Nat.mul_div_cancel' ?_
    obtain ⟨q, hq⟩ := (three_dvd_two_pow_add_or_sub_one s).2 (Nat.not_even_iff_odd.mp he)
    refine ⟨2 ^ (s - 1) * q, ?_⟩
    rw [hpow_fac, ← Nat.mul_add_one, hq]
    ring

/-- Positivity and distinctness of `typeThreeDualWt1 s` and `typeThreeDualWt2 s` for `s ≥ 2`. -/
theorem typeThreeDualWt_pos_and_ne {s : ℕ} (hs : 2 ≤ s) :
    0 < typeThreeDualWt1 s ∧ 0 < typeThreeDualWt2 s ∧
      typeThreeDualWt1 s ≠ typeThreeDualWt2 s := by
  have h1 := three_mul_typeThreeDualWt1 hs
  have h2 := three_mul_typeThreeDualWt2 hs
  have hlt1 : 2 ^ s < 2 ^ (2 * s - 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hlt2 : 2 ^ (s - 1) < 2 ^ (2 * s - 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hs1 : 1 ≤ 2 ^ (s - 1) := Nat.one_le_pow (s - 1) 2 (by decide)
  have hs2 : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
  by_cases he : Even s
  · simp only [he, ↓reduceIte] at h1 h2
    exact ⟨by omega, by omega, fun heq ↦ by omega⟩
  · simp only [he, ↓reduceIte] at h1 h2
    exact ⟨by omega, by omega, fun heq ↦ by omega⟩

end TypeThreeArithmetic

/-! ### 2. Type 3 dual weight enumerator via order-3 characters and Gauss sums -/

section TypeThreeDualWeights

private lemma traceAddChar_two_apply {K : Type*} [Field K] [instAlg : Algebra (ZMod 2) K]
    [CharP K 2] (x : K) :
    FiniteField.traceAddChar 2 K x =
      if Algebra.trace (ZMod 2) K x = 0 then (1 : ℂ) else -1 := by
  rw [FiniteField.traceAddChar_eq_exp 2 x]
  have halg : instAlg = ZMod.algebra K 2 := Subsingleton.elim _ _
  rw [← halg]
  set t := Algebra.trace (ZMod 2) K x
  have hlt : t.val < 2 := ZMod.val_lt t
  rcases (show t.val = 0 ∨ t.val = 1 by omega) with h0 | h1
  · have ht0 : t = 0 := ZMod.val_injective 2 (by simpa using h0)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ht0 h, h0]
    simp
  · have ht1 : t = 1 := ZMod.val_injective 2 (h1.trans (by decide))
    have ht_ne : t ≠ 0 := by rw [ht1]; decide
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht_ne, h1]
    simp only [Nat.cast_one, Nat.cast_ofNat]
    have hexp : (2 * Real.pi * Complex.I * 1 / 2) = Real.pi * Complex.I := by ring
    rw [hexp, Complex.exp_pi_mul_I]

private lemma two_mul_hammingNorm_cyclicEvalMap {K : Type*} [Field K]
    [Algebra (ZMod 2) K] [CharP K 2] {n : ℕ} (β : K) (a : Kˣ) :
    2 * (hammingNorm (cyclicEvalMap n β (Algebra.trace (ZMod 2) K) (a : K)) : ℂ) =
      (n : ℂ) - ∑ i : Fin n, FiniteField.traceAddChar 2 K ((a : K) * β ^ i.val) := by
  have hnorm :
      (hammingNorm (cyclicEvalMap n β (Algebra.trace (ZMod 2) K) (a : K)) : ℂ) =
        ∑ i : Fin n,
          if Algebra.trace (ZMod 2) K ((a : K) * β ^ i.val) ≠ 0 then (1 : ℂ) else 0 := by
    rw [hammingNorm, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [cyclicEvalMap_apply, ne_eq]
    split_ifs <;> simp
  rw [hnorm, Finset.mul_sum]
  have hsub :
      ∑ i : Fin n,
          (if Algebra.trace (ZMod 2) K ((a : K) * β ^ i.val) ≠ 0 then (2 : ℂ) else 0) =
        ∑ i : Fin n, ((1 : ℂ) - FiniteField.traceAddChar 2 K ((a : K) * β ^ i.val)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [traceAddChar_two_apply]
    by_cases h : Algebra.trace (ZMod 2) K ((a : K) * β ^ i.val) = 0
    · simp [h]
    · simp [h]; norm_num
  calc
    ∑ i : Fin n,
        2 * (if Algebra.trace (ZMod 2) K ((a : K) * β ^ i.val) ≠ 0 then (1 : ℂ) else 0)
        = ∑ i : Fin n,
            (if Algebra.trace (ZMod 2) K ((a : K) * β ^ i.val) ≠ 0 then (2 : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> ring
    _ = ∑ i : Fin n, ((1 : ℂ) - FiniteField.traceAddChar 2 K ((a : K) * β ^ i.val)) := hsub
    _ = (n : ℂ) - ∑ i : Fin n, FiniteField.traceAddChar 2 K ((a : K) * β ^ i.val) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one]

private lemma sum_units_mulChar_eq_zero {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {χ : MulChar K ℂ} (hχ : χ ≠ 1) :
    ∑ x : Kˣ, χ (x : K) = 0 := by
  have hbij : ∑ a ∈ Finset.univ.erase (0 : K), χ a = ∑ x : Kˣ, χ (x : K) :=
    Finset.sum_bij (fun a ha ↦ Units.mk0 a (Finset.mem_erase.mp ha).1)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Units.val h)
      (fun u _ ↦ ⟨(u : K), Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩, Units.ext rfl⟩)
      (fun _ _ ↦ rfl)
  rw [← hbij]
  have hfull := MulChar.sum_eq_zero_of_ne_one hχ
  have hadd := Finset.add_sum_erase (Finset.univ : Finset K) (fun a ↦ χ a) (Finset.mem_univ (0 : K))
  rw [χ.map_zero, zero_add] at hadd
  exact hadd.trans hfull

private lemma gaussSum_eq_sum_units_mulShift {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] (χ : MulChar K ℂ) (a : Kˣ) :
    ∑ u : Kˣ, χ (u : K) * FiniteField.traceAddChar 2 K ((a : K) * (u : K)) =
      χ⁻¹ (a : K) * gaussSum χ (FiniteField.traceAddChar 2 K) := by
  have hsum :
      ∑ u : Kˣ, χ (u : K) * FiniteField.traceAddChar 2 K ((a : K) * (u : K)) =
        gaussSum χ ((FiniteField.traceAddChar 2 K).mulShift (a : K)) := by
    rw [gaussSum]
    have hadd := Finset.add_sum_erase (Finset.univ : Finset K)
      (fun x ↦ χ x * ((FiniteField.traceAddChar 2 K).mulShift (a : K)) x) (Finset.mem_univ (0 : K))
    rw [χ.map_zero, zero_mul, zero_add] at hadd
    rw [← hadd]
    refine (Finset.sum_bij (fun x hx ↦ Units.mk0 x (Finset.mem_erase.mp hx).1)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Units.val h)
      (fun u _ ↦ ⟨(u : K), Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩, Units.ext rfl⟩)
      fun x _ ↦ by simp [AddChar.mulShift_apply]).symm
  rw [hsum, gaussSum_mulShift_eq]

private lemma typeThree_image_cube_eq_filter {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {s : ℕ} (hcard : Fintype.card K = 2 ^ (2 * s)) :
    Finset.univ.image (fun x : Kˣ ↦ x ^ 3) =
      Finset.univ.filter fun u : Kˣ ↦ u ^ ((4 ^ s - 1) / 3) = 1 := by
  set n := (4 ^ s - 1) / 3
  let H : Finset Kˣ := Finset.univ.filter fun u : Kˣ ↦ u ^ n = 1
  let ker3 : Finset Kˣ := Finset.univ.filter fun z : Kˣ ↦ z ^ 3 = 1
  have h3dvd : 3 ∣ Fintype.card K - 1 := by
    rw [hcard, ← four_pow_eq_two_pow_two_mul]
    exact three_dvd_four_pow_sub_one s
  have hndvd : n ∣ Fintype.card K - 1 := hcard ▸ typeThree_n_dvd s
  have hker3_card : ker3.card = 3 := card_ker_pow_units h3dvd
  have hH_card : H.card = n := card_ker_pow_units hndvd
  have hcardU : Fintype.card Kˣ = 3 * n := by
    rw [Fintype.card_units, hcard, ← four_pow_eq_two_pow_two_mul, three_mul_typeThree_n]
  let S : Finset Kˣ := Finset.univ.image (fun x : Kˣ ↦ x ^ 3)
  let fib : Kˣ → Finset Kˣ := fun u ↦ Finset.univ.filter fun x : Kˣ ↦ x ^ 3 = u
  have himg_sub : S ⊆ H := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← pow_mul, ← hcardU]
    exact pow_card_eq_one
  have hfib_card : ∀ u ∈ S, (fib u).card = 3 := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨x₀, _, rfl⟩
    refine Eq.trans ?_ hker3_card
    refine (Finset.card_bij (fun z _ ↦ z * x₀) (fun z hz ↦ ?_)
      (fun _ _ _ _ h ↦ mul_right_cancel h) (fun x hx ↦ ?_)).symm
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [mul_pow, (Finset.mem_filter.mp hz).2, one_mul]
    · refine ⟨x * x₀⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, inv_mul_cancel_right x x₀⟩
      rw [mul_pow, inv_pow, (Finset.mem_filter.mp hx).2, mul_inv_cancel]
  have huniv_eq : (Finset.univ : Finset Kˣ) = S.biUnion fib := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_biUnion, true_iff]
    exact ⟨x ^ 3, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hdisj : (S : Set Kˣ).PairwiseDisjoint fib := fun u₁ _ u₂ _ hne ↦ by
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hS_card : S.card = n := by
    have hc : (Finset.univ : Finset Kˣ).card = 3 * S.card := by
      rw [huniv_eq, Finset.card_biUnion hdisj, Finset.sum_congr rfl hfib_card,
        Finset.sum_const, smul_eq_mul, mul_comm]
    rw [Finset.card_univ, hcardU] at hc
    exact Nat.mul_left_cancel (by decide : 0 < 3) hc.symm
  exact Finset.eq_of_subset_of_card_le himg_sub (by rw [hS_card, hH_card])

private lemma typeThree_eval_formula {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {s : ℕ} (hs : 2 ≤ s) (hcard : Fintype.card K = 2 ^ (2 * s))
    {β : K} (hβ : IsPrimitiveRoot β ((4 ^ s - 1) / 3)) (a : Kˣ) :
    hammingNorm (cyclicEvalMap ((4 ^ s - 1) / 3) β (Algebra.trace (ZMod 2) K) (a : K)) =
      if a ^ ((4 ^ s - 1) / 3) = 1 then typeThreeDualWt1 s else typeThreeDualWt2 s := by
  have : CharP K 2 := charP_two_of_algebra
  set n := (4 ^ s - 1) / 3
  let H : Finset Kˣ := Finset.univ.filter fun u : Kˣ ↦ u ^ n = 1
  have hn_pos : 0 < n := by
    have h3n := three_mul_typeThree_n s
    have h16 : 16 ≤ 4 ^ s :=
      le_trans (by decide : 16 ≤ 4 ^ 2) (Nat.pow_le_pow_right (by decide) hs)
    omega
  let βu : Kˣ := Units.mk0 β (hβ.ne_zero hn_pos.ne')
  have hβu : IsPrimitiveRoot βu n := IsPrimitiveRoot.coe_units_iff.mp hβ
  have hβu_ord : orderOf βu = n := hβu.eq_orderOf.symm
  have hH_card : H.card = n := card_ker_pow_units (hcard ▸ typeThree_n_dvd s)
  have hpow_inj : Set.InjOn (fun i : Fin n ↦ βu ^ i.val) (Finset.univ : Finset (Fin n)) := by
    intro i _ j _ heq
    exact Fin.ext ((pow_injOn_Iio_orderOf (hβu_ord.symm ▸ i.isLt)
      (hβu_ord.symm ▸ j.isLt)) heq)
  have himg_H : (Finset.univ : Finset (Fin n)).image (fun i : Fin n ↦ βu ^ i.val) = H := by
    refine Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_) ?_
    · rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← pow_mul, mul_comm, pow_mul, hβu.pow_eq_one, one_pow]
    · rw [Finset.card_image_of_injOn hpow_inj, Finset.card_univ, Fintype.card_fin, hH_card]
  have h3dvd : 3 ∣ Fintype.card K - 1 := by
    rw [hcard, ← four_pow_eq_two_pow_two_mul]
    exact three_dvd_four_pow_sub_one s
  have hζ₃ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 3)) 3 :=
    Complex.isPrimitiveRoot_exp 3 (by decide)
  obtain ⟨χ, hχ_ord⟩ := MulChar.exists_mulChar_orderOf K h3dvd hζ₃
  have hχ_ne : χ ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hχ_ord; omega
  have hχ2_ne : χ ^ 2 ≠ 1 := fun h1 ↦ by
    have hd := orderOf_dvd_of_pow_eq_one h1
    rw [hχ_ord] at hd
    omega
  have hχ3 : χ ^ 3 = 1 := hχ_ord ▸ pow_orderOf_eq_one χ
  have hχ2_inv : χ ^ 2 = χ⁻¹ := (inv_eq_of_mul_eq_one_left (by rw [← pow_succ, hχ3])).symm
  have hχ_inv2 : (χ ^ 2)⁻¹ = χ := by rw [hχ2_inv, inv_inv]
  have hχ_pow3 : ∀ x : Kˣ, χ (x : K) ^ 3 = 1 := fun x ↦ by
    rw [← MulChar.pow_apply' χ (by decide), hχ3, MulChar.one_apply x.isUnit]
  let K₀ : Finset Kˣ := Finset.univ.filter fun u : Kˣ ↦ χ (u : K) = 1
  have hH_sub_K₀ : H ⊆ K₀ := fun u hu ↦ by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have himg : u ∈ Finset.univ.image (fun x : Kˣ ↦ x ^ 3) :=
      (typeThree_image_cube_eq_filter hcard).symm ▸ hu
    rcases Finset.mem_image.mp himg with ⟨x, _, rfl⟩
    rw [Units.val_pow_eq_pow_val, map_pow, hχ_pow3 x]
  have hK₀_ind : ∀ u : Kˣ, 1 + χ (u : K) + (χ ^ 2) (u : K) =
      if χ (u : K) = 1 then (3 : ℂ) else 0 := fun u ↦ by
    rw [MulChar.pow_apply' χ (by decide)]
    by_cases h1 : χ (u : K) = 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, h1]
      ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
      have hfac : (χ (u : K) - 1) * (1 + χ (u : K) + χ (u : K) ^ 2) = 0 := by
        linear_combination hχ_pow3 u
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr h1)
  have hK₀_eq_H : K₀ = H := by
    have hsum1 : ∑ u : Kˣ, (1 + χ (u : K) + (χ ^ 2) (u : K)) = 3 * (n : ℂ) := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_units,
        hcard, nsmul_eq_mul, mul_one, sum_units_mulChar_eq_zero hχ_ne,
        sum_units_mulChar_eq_zero hχ2_ne, add_zero]
      rw [← four_pow_eq_two_pow_two_mul, ← three_mul_typeThree_n s]
      push_cast; ring
    have hsum2 : ∑ u : Kˣ, (1 + χ (u : K) + (χ ^ 2) (u : K)) = 3 * (K₀.card : ℂ) := by
      simp_rw [hK₀_ind, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul]
      change (K₀.card : ℂ) * 3 = _
      ring
    have hcard_eq : K₀.card = n := by
      have h3c : (3 : ℂ) * (K₀.card : ℂ) = 3 * (n : ℂ) := hsum2.symm.trans hsum1
      have hc : (K₀.card : ℂ) = n := mul_left_cancel₀ (by norm_num) h3c
      exact Nat.cast_injective hc
    exact (Finset.eq_of_subset_of_card_le hH_sub_K₀ (by rw [hcard_eq, hH_card])).symm
  have hH_ind : ∀ u : Kˣ, 1 + χ (u : K) + (χ ^ 2) (u : K) =
      if u ∈ H then (3 : ℂ) else 0 := fun u ↦ by
    have hmem : χ (u : K) = 1 ↔ u ∈ H := by
      rw [← hK₀_eq_H]; simp [K₀]
    rw [hK₀_ind u]
    by_cases hu : u ∈ H
    · have h1 : χ (u : K) = 1 := hmem.mpr hu
      simp [hu, h1]
    · have h1 : χ (u : K) ≠ 1 := fun hc ↦ hu (hmem.mp hc)
      simp [hu, h1]
  let ψ₀ : AddChar K ℂ := FiniteField.traceAddChar 2 K
  let G : ℂ := gaussSum χ ψ₀
  have hG_frob : gaussSum (χ ^ 2) ψ₀ = G := FiniteField.gaussSum_pow_char_traceAddChar 2 χ
  have hsum_char : ∀ c : Kˣ,
      3 * ∑ u ∈ H, ψ₀ ((c : K) * (u : K)) =
        -1 + (χ (c : K) + (χ ^ 2) (c : K)) * G := fun c ↦ by
    have h1 :
        ∑ u : Kˣ, (1 + χ (u : K) + (χ ^ 2) (u : K)) * ψ₀ ((c : K) * (u : K)) =
          3 * ∑ u ∈ H, ψ₀ ((c : K) * (u : K)) := by
      calc
        ∑ u : Kˣ, (1 + χ (u : K) + (χ ^ 2) (u : K)) * ψ₀ ((c : K) * (u : K))
            = ∑ u : Kˣ, (if u ∈ H then (3 : ℂ) * ψ₀ ((c : K) * (u : K)) else 0) := by
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [hH_ind u]
              split_ifs <;> ring
        _ = ∑ u ∈ H, (3 : ℂ) * ψ₀ ((c : K) * (u : K)) := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = 3 * ∑ u ∈ H, ψ₀ ((c : K) * (u : K)) := (Finset.mul_sum _ _ _).symm
    have h2 :
        ∑ u : Kˣ, (1 + χ (u : K) + (χ ^ 2) (u : K)) * ψ₀ ((c : K) * (u : K)) =
          -1 + (χ (c : K) + (χ ^ 2) (c : K)) * G := by
      have hexp :
          ∑ u : Kˣ, (1 + χ (u : K) + (χ ^ 2) (u : K)) * ψ₀ ((c : K) * (u : K)) =
            ∑ u : Kˣ, ψ₀ ((c : K) * (u : K)) +
              ∑ u : Kˣ, χ (u : K) * ψ₀ ((c : K) * (u : K)) +
              ∑ u : Kˣ, (χ ^ 2) (u : K) * ψ₀ ((c : K) * (u : K)) := by
        simp_rw [add_mul, one_mul, Finset.sum_add_distrib]
      rw [hexp, FiniteField.sum_units_traceAddChar_mul 2 (c : K),
        ite_eq_right_iff.mpr fun h ↦ absurd h c.ne_zero,
        gaussSum_eq_sum_units_mulShift χ c, gaussSum_eq_sum_units_mulShift (χ ^ 2) c,
        hχ_inv2, ← hχ2_inv, hG_frob]
      ring
    exact h1.symm.trans h2
  have hwt_formula : ∀ c : Kˣ,
      (6 : ℂ) * (hammingNorm (cyclicEvalMap n β (Algebra.trace (ZMod 2) K) (c : K)) : ℂ) =
        (2 : ℂ) ^ (2 * s) - (χ (c : K) + (χ ^ 2) (c : K)) * G := fun c ↦ by
    have hfin_eq_H :
        ∑ i : Fin n, ψ₀ ((c : K) * β ^ i.val) = ∑ u ∈ H, ψ₀ ((c : K) * (u : K)) := by
      rw [← himg_H, Finset.sum_image (fun i hi j hj heq ↦ hpow_inj hi hj heq)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [βu, Units.val_pow_eq_pow_val]
    have h2w := two_mul_hammingNorm_cyclicEvalMap (n := n) β c
    change 2 * (hammingNorm (cyclicEvalMap n β (Algebra.trace (ZMod 2) K) (c : K)) : ℂ) =
      (n : ℂ) - ∑ i : Fin n, ψ₀ ((c : K) * β ^ i.val) at h2w
    have h3n : (3 : ℂ) * (n : ℂ) + 1 = (2 : ℂ) ^ (2 * s) := by
      have hn : 3 * n + 1 = 2 ^ (2 * s) := by
        rw [three_mul_typeThree_n, ← four_pow_eq_two_pow_two_mul]
        have h1 : 1 ≤ 4 ^ s := Nat.one_le_pow s 4 (by decide)
        omega
      exact_mod_cast hn
    have h6 := congrArg (3 * ·) h2w
    rw [mul_sub, hfin_eq_H, hsum_char c] at h6
    linear_combination h6 + h3n
  have hG_real : star G = G := by
    dsimp only [G]
    rw [gaussSum, star_sum]
    have hsum_eq :
        ∑ x : K, star (χ x * ψ₀ x) = ∑ x : K, (χ ^ 2) x * ψ₀ x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [star_mul, MulChar.star_apply', ← hχ2_inv, mul_comm]
      congr 1
      dsimp only [ψ₀]
      rw [FiniteField.star_traceAddChar, CharTwo.neg_eq]
    exact hsum_eq.trans hG_frob
  have hG_re_coe : (G.re : ℂ) = G := Complex.conj_eq_iff_re.mp hG_real
  have hG_norm : ‖G‖ = (2 ^ s : ℝ) := by
    rw [TauCeti.norm_gaussSum hχ_ne (FiniteField.isPrimitive_traceAddChar 2 K), hcard]
    have hsq : ((2 ^ (2 * s) : ℕ) : ℝ) = ((2 ^ s : ℝ) ^ 2) := by
      push_cast; rw [← pow_mul, mul_comm s 2]
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hG_pm : G = (2 ^ s : ℂ) ∨ G = -(2 ^ s : ℂ) := by
    have habs : |G.re| = (2 ^ s : ℝ) := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, hG_re_coe, hG_norm]
    rcases abs_eq (by positivity : (0 : ℝ) ≤ 2 ^ s) |>.mp habs with hp | hn
    · left; rw [← hG_re_coe, hp]; push_cast; rfl
    · right; rw [← hG_re_coe, hn]; push_cast; rfl
  have hG_exact : G = if Even s then -((2 : ℂ) ^ s) else ((2 : ℂ) ^ s) := by
    set w0 := hammingNorm (cyclicEvalMap n β (Algebra.trace (ZMod 2) K) ((1 : Kˣ) : K))
    have hw0 := hwt_formula (1 : Kˣ)
    simp only [Units.val_one, map_one, one_add_one_eq_two] at hw0
    by_cases he : Even s
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd he h]
      rcases hG_pm with hpos | hneg
      · exfalso
        rw [hpos] at hw0
        have hint : (6 : ℤ) * (w0 : ℤ) = (2 : ℤ) ^ (2 * s) - 2 * (2 : ℤ) ^ s := by
          exact_mod_cast hw0
        have hzmod := congrArg (Int.cast : ℤ → ZMod 3) hint
        push_cast at hzmod
        rw [show (6 : ZMod 3) = 0 by decide, zero_mul] at hzmod
        have h2p : (2 : ZMod 3) ^ (2 * s) = 1 := by
          rw [pow_mul, show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow]
        rcases he with ⟨k, hk⟩
        have h2s : (2 : ZMod 3) ^ s = 1 := by
          rw [hk, ← two_mul, pow_mul, show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow]
        rw [h2p, h2s] at hzmod
        exact absurd hzmod (by decide)
      · exact hneg
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h he]
      rcases hG_pm with hpos | hneg
      · exact hpos
      · exfalso
        rw [hneg] at hw0
        have hint : (6 : ℤ) * (w0 : ℤ) = (2 : ℤ) ^ (2 * s) + 2 * (2 : ℤ) ^ s := by
          have hw0' : (6 : ℂ) * (w0 : ℂ) = (2 : ℂ) ^ (2 * s) + 2 * (2 : ℂ) ^ s := by
            linear_combination hw0
          exact_mod_cast hw0'
        have hzmod := congrArg (Int.cast : ℤ → ZMod 3) hint
        push_cast at hzmod
        rw [show (6 : ZMod 3) = 0 by decide, zero_mul] at hzmod
        have h2p : (2 : ZMod 3) ^ (2 * s) = 1 := by
          rw [pow_mul, show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow]
        rcases Nat.not_even_iff_odd.mp he with ⟨k, hk⟩
        have h2s : (2 : ZMod 3) ^ s = 2 := by
          rw [hk, pow_add, pow_one, pow_mul, show (2 : ZMod 3) ^ 2 = 1 by decide,
            one_pow, one_mul]
        rw [h2p, h2s] at hzmod
        exact absurd hzmod (by decide)
  have hw := hwt_formula a
  have h2pow_2s : 2 ^ (2 * s) = 2 * 2 ^ (2 * s - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ 2 * s by omega), pow_add, pow_one, mul_comm]
  have h2pow_s : 2 ^ s = 2 * 2 ^ (s - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ s by omega), pow_add, pow_one, mul_comm]
  have h2s_c : (2 : ℂ) ^ (2 * s) = 2 * (2 : ℂ) ^ (2 * s - 1) := by exact_mod_cast h2pow_2s
  have hs_c : (2 : ℂ) ^ s = 2 * (2 : ℂ) ^ (s - 1) := by exact_mod_cast h2pow_s
  split_ifs with haH
  · have ha_mem : a ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ _, haH⟩
    have ha_K₀ : a ∈ K₀ := hK₀_eq_H.symm ▸ ha_mem
    have hχa : χ (a : K) = 1 := (Finset.mem_filter.mp ha_K₀).2
    have hχ2a : (χ ^ 2) (a : K) = 1 := by rw [MulChar.pow_apply' χ (by decide), hχa, one_pow]
    rw [hχa, hχ2a, hG_exact] at hw
    have hmul3 := three_mul_typeThreeDualWt1 hs
    by_cases he : Even s
    · simp only [he, ↓reduceIte] at hw hmul3
      have h6_eq : 6 * hammingNorm (cyclicEvalMap n β (Algebra.trace (ZMod 2) K) (a : K)) =
          6 * typeThreeDualWt1 s := by
        have h6c :
            ((6 * hammingNorm (cyclicEvalMap n β (Algebra.trace (ZMod 2) K) (a : K)) : ℕ) : ℂ) =
              ((6 * typeThreeDualWt1 s : ℕ) : ℂ) := by
          have h1 : (6 : ℂ) *
              (hammingNorm (cyclicEvalMap n β (Algebra.trace (ZMod 2) K) (a : K)) : ℂ) =
              2 * (3 * (typeThreeDualWt1 s : ℂ)) := by
            rw [hw, h2s_c]
            have hm3c : (3 : ℂ) * (typeThreeDualWt1 s : ℂ) = (2 : ℂ) ^ (2 * s - 1) + (2 : ℂ) ^ s :=
              by exact_mod_cast hmul3
            rw [hm3c]
            ring
          push_cast; linear_combination h1
        exact Nat.cast_injective h6c
      exact Nat.mul_left_cancel (by decide : 0 < 6) h6_eq
    · simp only [he, ↓reduceIte] at hw hmul3
      have h6_eq : 6 * hammingNorm (cyclicEvalMap n β (Algebra.trace (ZMod 2) K) (a : K)) =
          6 * typeThreeDualWt1 s := by
        have hle : 2 ^ s ≤ 2 ^ (2 * s - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have h6c :
            ((6 * hammingNorm (cyclicEvalMap n β (Algebra.trace (ZMod 2) K) (a : K)) : ℕ) : ℂ) =
              ((6 * typeThreeDualWt1 s : ℕ) : ℂ) := by
          have h1 : (6 : ℂ) *
              (hammingNorm (cyclicEvalMap n β (Algebra.trace (ZMod 2) K) (a : K)) : ℂ) =
              2 * (3 * (typeThreeDualWt1 s : ℂ)) := by
            rw [hw, h2s_c]
            have hm3c : (3 : ℂ) * (typeThreeDualWt1 s : ℂ) =
                (2 : ℂ) ^ (2 * s - 1) - (2 : ℂ) ^ s := by
              have hcast : ((3 * typeThreeDualWt1 s : ℕ) : ℂ) =
                  ((2 ^ (2 * s - 1) - 2 ^ s : ℕ) : ℂ) := congrArg Nat.cast hmul3
              rw [Nat.cast_sub hle] at hcast
              push_cast at hcast
              exact hcast
            rw [hm3c]
            ring
          push_cast; linear_combination h1
        exact Nat.cast_injective h6c
      exact Nat.mul_left_cancel (by decide : 0 < 6) h6_eq
  · have ha_nmem : a ∉ H := fun h ↦ haH (Finset.mem_filter.mp h).2
    have ha_nmem_K₀ : a ∉ K₀ := hK₀_eq_H ▸ ha_nmem
    have hχa_ne : χ (a : K) ≠ 1 :=
      fun h1 ↦ ha_nmem_K₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    have hsum_neg1 : χ (a : K) + (χ ^ 2) (a : K) = -1 := by
      rw [MulChar.pow_apply' χ (by decide)]
      have hfac : (χ (a : K) - 1) * (1 + χ (a : K) + χ (a : K) ^ 2) = 0 := by
        linear_combination hχ_pow3 a
      have hz := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hχa_ne)
      linear_combination hz
    rw [hsum_neg1, hG_exact] at hw
    have hmul3 := three_mul_typeThreeDualWt2 hs
    by_cases he : Even s
    · simp only [he, ↓reduceIte] at hw hmul3
      have h6_eq : 6 * hammingNorm (cyclicEvalMap n β (Algebra.trace (ZMod 2) K) (a : K)) =
          6 * typeThreeDualWt2 s := by
        have hle : 2 ^ (s - 1) ≤ 2 ^ (2 * s - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have h6c :
            ((6 * hammingNorm (cyclicEvalMap n β (Algebra.trace (ZMod 2) K) (a : K)) : ℕ) : ℂ) =
              ((6 * typeThreeDualWt2 s : ℕ) : ℂ) := by
          have h1 : (6 : ℂ) *
              (hammingNorm (cyclicEvalMap n β (Algebra.trace (ZMod 2) K) (a : K)) : ℂ) =
              2 * (3 * (typeThreeDualWt2 s : ℂ)) := by
            rw [hw, h2s_c, hs_c]
            have hm3c : (3 : ℂ) * (typeThreeDualWt2 s : ℂ) =
                (2 : ℂ) ^ (2 * s - 1) - (2 : ℂ) ^ (s - 1) := by
              have hcast : ((3 * typeThreeDualWt2 s : ℕ) : ℂ) =
                  ((2 ^ (2 * s - 1) - 2 ^ (s - 1) : ℕ) : ℂ) := congrArg Nat.cast hmul3
              rw [Nat.cast_sub hle] at hcast
              push_cast at hcast
              exact hcast
            rw [hm3c]
            ring
          push_cast; linear_combination h1
        exact Nat.cast_injective h6c
      exact Nat.mul_left_cancel (by decide : 0 < 6) h6_eq
    · simp only [he, ↓reduceIte] at hw hmul3
      have h6_eq : 6 * hammingNorm (cyclicEvalMap n β (Algebra.trace (ZMod 2) K) (a : K)) =
          6 * typeThreeDualWt2 s := by
        have h6c :
            ((6 * hammingNorm (cyclicEvalMap n β (Algebra.trace (ZMod 2) K) (a : K)) : ℕ) : ℂ) =
              ((6 * typeThreeDualWt2 s : ℕ) : ℂ) := by
          have h1 : (6 : ℂ) *
              (hammingNorm (cyclicEvalMap n β (Algebra.trace (ZMod 2) K) (a : K)) : ℂ) =
              2 * (3 * (typeThreeDualWt2 s : ℂ)) := by
            rw [hw, h2s_c, hs_c]
            have hm3c : (3 : ℂ) * (typeThreeDualWt2 s : ℂ) =
                (2 : ℂ) ^ (2 * s - 1) + (2 : ℂ) ^ (s - 1) := by exact_mod_cast hmul3
            rw [hm3c]
            ring
          push_cast; linear_combination h1
        exact Nat.cast_injective h6c
      exact Nat.mul_left_cancel (by decide : 0 < 6) h6_eq

/-- Exact dual weight enumerator for `n = (4^s - 1) / 3` (`s ≥ 2`): for a primitive `n`-th root of
unity `β : K` (`|K| = 2^{2s}`), the dual code `(C_{(2, n, 3, 1)})^⊥` has weight distribution
`B_0 = 1`, `B_{typeThreeDualWt1 s} = n`, `B_{typeThreeDualWt2 s} = 2 * n`, and `0` elsewhere. -/
theorem weightDistribution_bchCode_typeThree_dual {K : Type*} [Field K] [Fintype K]
    [Algebra (ZMod 2) K] {s : ℕ} (hs : 2 ≤ s) (hcard : Fintype.card K = 2 ^ (2 * s))
    {β : K} (hβ : IsPrimitiveRoot β ((4 ^ s - 1) / 3)) (w : ℕ) :
    let _ : NeZero ((4 ^ s - 1) / 3) := ⟨(typeThree_n_pos (by omega)).ne'⟩
    (Submodule.euclideanDual
      (Coding.bchCode (ZMod 2) ((4 ^ s - 1) / 3) β 3 1) :
        Set (Fin ((4 ^ s - 1) / 3) → ZMod 2)).weightDistribution w =
      if w = 0 then 1
      else if w = typeThreeDualWt1 s then (4 ^ s - 1) / 3
      else if w = typeThreeDualWt2 s then 2 * ((4 ^ s - 1) / 3)
      else 0 := by
  classical
  dsimp only
  set n := (4 ^ s - 1) / 3
  have h3n := three_mul_typeThree_n s
  have h16 : 16 ≤ 4 ^ s := le_trans (by decide : 16 ≤ 4 ^ 2) (Nat.pow_le_pow_right (by decide) hs)
  have hn5 : 5 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩
  have hrank : Module.finrank (ZMod 2) K = 2 * s := card_finrank_eq_of_card_two_pow hcard
  have hinj : Function.Injective (cyclicEvalMap n β (Algebra.trace (ZMod 2) K)) :=
    cyclicEvalMap_trace_injective_of_finrank hn2 hβ
      (hrank.symm ▸ orderOf_two_typeThree hs) (typeThree_n_odd (by omega))
  rw [euclideanDual_bchCode_three_one hn2 hβ, cyclicEvalCode_def,
    weightDistribution_cyclicEvalCode_eq_card_filter _ hinj w]
  have hwt_a : ∀ a : Kˣ,
      hammingNorm (cyclicEvalMap n β (Algebra.trace (ZMod 2) K) (a : K)) =
        if a ^ n = 1 then typeThreeDualWt1 s else typeThreeDualWt2 s :=
    fun a ↦ typeThree_eval_formula hs hcard hβ a
  obtain ⟨hw1_pos, hw2_pos, hw1_ne⟩ := typeThreeDualWt_pos_and_ne hs
  have hfilt0 : (Finset.univ.filter fun a : K ↦
      hammingNorm (cyclicEvalMap n β (Algebra.trace (ZMod 2) K) a) = 0) = {0} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hnorm
      by_contra ha0
      have hwt := hwt_a (Units.mk0 a ha0)
      change hammingNorm (cyclicEvalMap n β (Algebra.trace (ZMod 2) K) a) = _ at hwt
      rw [hnorm] at hwt
      split_ifs at hwt <;> omega
    · rintro rfl; simp
  have hH_card : (Finset.univ.filter fun u : Kˣ ↦ u ^ n = 1).card = n :=
    card_ker_pow_units (hcard ▸ typeThree_n_dvd s)
  have hH_compl : (Finset.univ.filter fun u : Kˣ ↦ u ^ n ≠ 1).card = 2 * n := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Kˣ))
      (fun u : Kˣ ↦ u ^ n = 1)
    have h1 : (Finset.univ.filter fun u : Kˣ ↦ u ^ n = 1).card = n := by convert hH_card
    have htot : (Finset.univ : Finset Kˣ).card = 3 * n := by
      rw [Finset.card_univ, Fintype.card_units, hcard, ← four_pow_eq_two_pow_two_mul,
        ← three_mul_typeThree_n s]
    have hnot : (Finset.univ.filter fun u : Kˣ ↦ ¬ u ^ n = 1) =
        Finset.univ.filter fun u : Kˣ ↦ u ^ n ≠ 1 := rfl
    rw [hnot, h1, htot] at hsum
    omega
  split_ifs with hw0 hw1 hw2
  · subst hw0; rw [hfilt0, Finset.card_singleton]
  · subst hw1
    have hbij : (Finset.univ.filter fun a : K ↦
        hammingNorm (cyclicEvalMap n β (Algebra.trace (ZMod 2) K) a) =
          typeThreeDualWt1 s).card =
        (Finset.univ.filter fun u : Kˣ ↦ u ^ n = 1).card := by
      refine Finset.card_bij (fun a ha ↦ Units.mk0 a fun ha0 ↦ ?_)
        (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ congrArg Units.val h) (fun u hu ↦ ?_)
      · subst ha0
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_zero,
          hammingNorm_zero] at ha
        omega
      · have ha' := (Finset.mem_filter.mp ha).2
        have ha0 : a ≠ 0 := fun h0 ↦ by
          rw [h0, map_zero, hammingNorm_zero] at ha'
          omega
        have hwt := hwt_a (Units.mk0 a ha0)
        change hammingNorm (cyclicEvalMap n β (Algebra.trace (ZMod 2) K) a) = _ at hwt
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hne
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hwt
        exact hw1_ne (hwt.symm.trans ha').symm
      · refine ⟨(u : K), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Units.ext rfl⟩
        rw [hwt_a u, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hu).2 h]
    exact hbij.trans hH_card
  · subst hw2
    have hbij : (Finset.univ.filter fun a : K ↦
        hammingNorm (cyclicEvalMap n β (Algebra.trace (ZMod 2) K) a) =
          typeThreeDualWt2 s).card =
        (Finset.univ.filter fun u : Kˣ ↦ u ^ n ≠ 1).card := by
      refine Finset.card_bij (fun a ha ↦ Units.mk0 a fun ha0 ↦ ?_)
        (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ congrArg Units.val h) (fun u hu ↦ ?_)
      · subst ha0
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_zero,
          hammingNorm_zero] at ha
        omega
      · have ha' := (Finset.mem_filter.mp ha).2
        have ha0 : a ≠ 0 := fun h0 ↦ by
          rw [h0, map_zero, hammingNorm_zero] at ha'
          omega
        have hwt := hwt_a (Units.mk0 a ha0)
        change hammingNorm (cyclicEvalMap n β (Algebra.trace (ZMod 2) K) a) = _ at hwt
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq ↦ ?_⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h] at hwt
        exact hw1_ne (ha'.symm.trans hwt).symm
      · refine ⟨(u : K), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Units.ext rfl⟩
        rw [hwt_a u, ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hu).2]
    exact hbij.trans hH_compl
  · refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun a ha ↦ ?_)
    have hwt := (Finset.mem_filter.mp ha).2
    by_cases ha0 : a = 0
    · rw [ha0, map_zero, hammingNorm_zero] at hwt
      exact hw0 hwt.symm
    · have ha' := hwt_a (Units.mk0 a ha0)
      change hammingNorm (cyclicEvalMap n β (Algebra.trace (ZMod 2) K) a) = _ at ha'
      split_ifs at ha'
      · exact hw1 (hwt.symm.trans ha')
      · exact hw2 (hwt.symm.trans ha')

end TypeThreeDualWeights

end Papers.arxiv_2510_22259
