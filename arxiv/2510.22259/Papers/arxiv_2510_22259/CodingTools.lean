module

public import Papers.arxiv_2510_22259.Defs
public import TauCeti.InformationTheory.Coding.Puncture.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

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
# Cyclotomic Coset Bounds, Bit Polynomials, and Binary Residual Codes

This module provides Lemma 3.3 (`lem_aks`, Aly–Klappenecker–Sarvepalli 2007), the bit-encoded
`(ZMod 2)[X]` evaluator (`fromBinPoly`, `binPolyMul`, `binMulFuel`) for finite BCH examples, and
the binary residual-code dimension and lifting lemmas used in the `[21, 12, 5]` optimality proof.
-/

public section

open Finset Polynomial TauCeti

namespace Papers.arxiv_2510_22259

/-! ### 1. Lemma 3.3 (Aly–Klappenecker–Sarvepalli 2007) -/

section AKS

/-- **Aly–Klappenecker–Sarvepalli coset bound** for `s < n` and `q^⌊m/2⌋ < n ≤ q^m - 1`:
every `1 ≤ s ≤ n * q^⌈m/2⌉ / (q^m - 1)` has `|C_s| = m`, and if `q ∤ s`, `s` is a coset leader. -/
theorem lem_aks {n q s : ℕ} [NeZero n] (hq_cop : q.Coprime n) (hq2 : 2 ≤ q)
    (hn_lo : q ^ (orderOf (q : ZMod n) / 2) < n)
    (hn_hi : n ≤ q ^ orderOf (q : ZMod n) - 1)
    (hs1 : 1 ≤ s) (hs_lt : s < n)
    (hs_hi : s ≤ n * q ^ ((orderOf (q : ZMod n) + 1) / 2) / (q ^ orderOf (q : ZMod n) - 1)) :
    #(ZMod.cyclotomicCoset n q (s : ZMod n)) = orderOf (q : ZMod n) ∧
      (¬ q ∣ s → s < n ∧ ZMod.IsCosetLeader n q (s : ZMod n)) := by
  set m := orderOf (q : ZMod n)
  have hm_pos : 0 < m := by
    dsimp only [m]
    rw [← ZMod.coe_unitOfCoprime q hq_cop, orderOf_units]
    exact (isOfFinOrder_of_finite _).orderOf_pos
  have hqm_pos : 0 < q ^ m - 1 := by
    have : 2 ≤ q ^ m := le_trans hq2 (Nat.le_self_pow hm_pos.ne' q)
    omega
  have hs_mul : s * (q ^ m - 1) ≤ n * q ^ ((m + 1) / 2) :=
    (Nat.le_div_iff_mul_le hqm_pos).mp hs_hi
  have hcard_eq : #(ZMod.cyclotomicCoset n q (s : ZMod n)) = m := by
    let t := #(ZMod.cyclotomicCoset n q (s : ZMod n))
    have ht_dvd : t ∣ m := ZMod.card_cyclotomicCoset_dvd_orderOf hq_cop (s : ZMod n)
    have ht_pos : 0 < t := (ZMod.cyclotomicCoset_nonempty n q (s : ZMod n)).card_pos
    by_contra ht_ne
    have ht_lt : t < m := lt_of_le_of_ne (Nat.le_of_dvd hm_pos ht_dvd) ht_ne
    have ht_half : t ≤ m / 2 := by
      obtain ⟨k, hk⟩ := ht_dvd
      have hk2 : 2 ≤ k := by
        by_contra hklt
        have hk1 : k = 0 ∨ k = 1 := by omega
        rcases hk1 with rfl | rfl <;> omega
      have h2t : t * 2 ≤ t * k := Nat.mul_le_mul_left t hk2
      omega
    have hm2 : 2 ≤ m := by omega
    have hcard_lt : Fintype.card (ZMod.cyclotomicCoset n q (s : ZMod n)) <
        Fintype.card (Fin (t + 1)) := by
      rw [Fintype.card_coe, Fintype.card_fin]
      exact Nat.lt_succ_self t
    let f : Fin (t + 1) → ZMod.cyclotomicCoset n q (s : ZMod n) := fun i ↦
      ⟨(s : ZMod n) * (q : ZMod n) ^ i.1, ZMod.mem_cyclotomicCoset.mpr ⟨i.1, rfl⟩⟩
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
    have heq_val : (s : ZMod n) * (q : ZMod n) ^ i.1 = (s : ZMod n) * (q : ZMod n) ^ j.1 :=
      congrArg Subtype.val heq
    have hu : IsUnit (q : ZMod n) := (ZMod.isUnit_iff_coprime q n).mpr hq_cop
    obtain ⟨r, hr_pos, hr_le, hfix⟩ :
        ∃ r : ℕ, 1 ≤ r ∧ r ≤ m / 2 ∧ (s : ZMod n) * (q : ZMod n) ^ r = (s : ZMod n) := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
      · refine ⟨j.1 - i.1, by omega, by omega, ?_⟩
        apply (hu.pow i.1).mul_left_cancel
        calc
          (q : ZMod n) ^ i.1 * ((s : ZMod n) * (q : ZMod n) ^ (j.1 - i.1))
              = (s : ZMod n) * ((q : ZMod n) ^ i.1 * (q : ZMod n) ^ (j.1 - i.1)) := by ring
          _ = (s : ZMod n) * (q : ZMod n) ^ j.1 := by
            rw [← pow_add, Nat.add_sub_cancel' hlt.le]
          _ = (s : ZMod n) * (q : ZMod n) ^ i.1 := heq_val.symm
          _ = (q : ZMod n) ^ i.1 * (s : ZMod n) := mul_comm _ _
      · refine ⟨i.1 - j.1, by omega, by omega, ?_⟩
        apply (hu.pow j.1).mul_left_cancel
        calc
          (q : ZMod n) ^ j.1 * ((s : ZMod n) * (q : ZMod n) ^ (i.1 - j.1))
              = (s : ZMod n) * ((q : ZMod n) ^ j.1 * (q : ZMod n) ^ (i.1 - j.1)) := by ring
          _ = (s : ZMod n) * (q : ZMod n) ^ i.1 := by
            rw [← pow_add, Nat.add_sub_cancel' hlt.le]
          _ = (s : ZMod n) * (q : ZMod n) ^ j.1 := heq_val
          _ = (q : ZMod n) ^ j.1 * (s : ZMod n) := mul_comm _ _
    have hqr_pos : 1 ≤ q ^ r := Nat.one_le_pow r q (by omega)
    have hndiv : n ∣ s * (q ^ r - 1) := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_sub hqr_pos, mul_sub,
        Nat.cast_pow, Nat.cast_one, mul_one, hfix, sub_self]
    have hs_qr_pos : 0 < s * (q ^ r - 1) := by
      have : 2 ≤ q ^ r := le_trans hq2 (Nat.le_self_pow (by omega) q)
      exact Nat.mul_pos hs1 (by omega)
    have hn_le : n ≤ s * (q ^ r - 1) := Nat.le_of_dvd hs_qr_pos hndiv
    have hpow_le : q ^ ((m + 1) / 2 + r) ≤ q ^ m :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hhalf_ge : 2 ≤ q ^ ((m + 1) / 2) :=
      le_trans hq2 (Nat.le_self_pow (by omega) q)
    have hstrict : q ^ ((m + 1) / 2) * (q ^ r - 1) < q ^ m - 1 := by
      zify [hqr_pos, Nat.one_le_pow m q (by omega)]
      have h1 : (q : ℤ) ^ ((m + 1) / 2 + r) ≤ (q : ℤ) ^ m := by exact_mod_cast hpow_le
      have h2 : (2 : ℤ) ≤ (q : ℤ) ^ ((m + 1) / 2) := by exact_mod_cast hhalf_ge
      rw [pow_add] at h1
      linarith
    have hmul_contra : n * (q ^ m - 1) ≤ s * (q ^ r - 1) * (q ^ m - 1) :=
      Nat.mul_le_mul_right _ hn_le
    have hmul_upper : s * (q ^ r - 1) * (q ^ m - 1) ≤ n * (q ^ ((m + 1) / 2) * (q ^ r - 1)) := by
      calc
        s * (q ^ r - 1) * (q ^ m - 1) = (s * (q ^ m - 1)) * (q ^ r - 1) := by ring
        _ ≤ (n * q ^ ((m + 1) / 2)) * (q ^ r - 1) := Nat.mul_le_mul_right _ hs_mul
        _ = n * (q ^ ((m + 1) / 2) * (q ^ r - 1)) := by ring
    exact absurd (hmul_contra.trans hmul_upper)
      (not_le_of_gt (Nat.mul_lt_mul_of_pos_left hstrict (NeZero.pos n)))
  refine ⟨hcard_eq, fun hqdvd ↦ ⟨hs_lt, ZMod.isCosetLeader_iff.mpr fun x hx ↦ ?_⟩⟩
  rw [ZMod.cyclotomicCoset_eq_image_range_orderOf hq_cop] at hx
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
  have hk_lt : k < m := Finset.mem_range.mp hk
  by_cases hk0 : k = 0
  · subst hk0
    simp [ZMod.val_natCast_of_lt hs_lt]
  · have hm2 : 2 ≤ m := by
      by_contra hlt1
      have hm1 : m = 1 := by omega
      omega
    by_cases hk_half : k ≤ m / 2
    · have hsqk_lt_n : s * q ^ k < n := by
        by_contra hge
        push Not at hge
        have hnot_eq : s * q ^ k ≠ n := by
          intro heq
          have hqn : q ^ k ∣ n := ⟨s, by rw [← heq, mul_comm]⟩
          have hcopk : (q ^ k).Coprime n := hq_cop.pow_left k
          have hq1 : q ^ k = 1 := Nat.eq_one_of_dvd_coprimes hcopk (dvd_refl _) hqn
          have hq2' : 2 ≤ q ^ k := le_trans hq2 (Nat.le_self_pow hk0 q)
          omega
        have hn_lt : n + 1 ≤ s * q ^ k := by omega
        have hLHS : (n + 1) * (q ^ m - 1) ≤ s * q ^ k * (q ^ m - 1) :=
          Nat.mul_le_mul_right _ hn_lt
        have hRHS : s * q ^ k * (q ^ m - 1) ≤ n * q ^ ((m + 1) / 2 + k) := by
          calc
            s * q ^ k * (q ^ m - 1) = (s * (q ^ m - 1)) * q ^ k := by ring
            _ ≤ (n * q ^ ((m + 1) / 2)) * q ^ k := Nat.mul_le_mul_right _ hs_mul
            _ = n * q ^ ((m + 1) / 2 + k) := by rw [mul_assoc, ← pow_add]
        have hpow_le : q ^ ((m + 1) / 2 + k) ≤ q ^ m :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hcomp : (n + 1) * (q ^ m - 1) ≤ n * q ^ m :=
          (hLHS.trans hRHS).trans (Nat.mul_le_mul_left n hpow_le)
        have hqm_ge1 : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
        have hn_eq : n = q ^ m - 1 := by
          have hcomp_z : ((n : ℤ) + 1) * ((q : ℤ) ^ m - 1) ≤ (n : ℤ) * (q : ℤ) ^ m := by
            have := hcomp; zify [hqm_ge1] at this; exact this
          have hdiff : (q : ℤ) ^ m - 1 - (n : ℤ) ≤ 0 := by nlinarith
          have hn_le_z : (n : ℤ) ≤ (q : ℤ) ^ m - 1 := by
            have := hn_hi; zify [hqm_ge1] at this; exact this
          zify [hqm_ge1]; omega
        have hpow_eq : q ^ ((m + 1) / 2 + k) = q ^ m := by
          have h1 : (n + 1) * (q ^ m - 1) = n * q ^ m := by
            rw [hn_eq, Nat.sub_add_cancel hqm_ge1, mul_comm]
          have h2 : n * q ^ m ≤ n * q ^ ((m + 1) / 2 + k) :=
            h1 ▸ (hLHS.trans hRHS)
          exact le_antisymm hpow_le (Nat.le_of_mul_le_mul_left h2 (NeZero.pos n))
        have hsq_eq : s * (q ^ m - 1) = q ^ ((m + 1) / 2) * (q ^ m - 1) := by
          have h1 : (n + 1) * (q ^ m - 1) = n * q ^ ((m + 1) / 2 + k) := by
            rw [hpow_eq, hn_eq, Nat.sub_add_cancel hqm_ge1, mul_comm]
          have h_chain : s * q ^ k * (q ^ m - 1) = n * q ^ ((m + 1) / 2) * q ^ k := by
            have hR : s * q ^ k * (q ^ m - 1) ≤ n * q ^ ((m + 1) / 2) * q ^ k := by
              rw [pow_add, ← mul_assoc] at hRHS; exact hRHS
            have hL : n * q ^ ((m + 1) / 2) * q ^ k ≤ s * q ^ k * (q ^ m - 1) := by
              rw [pow_add, ← mul_assoc] at h1; rw [← h1]; exact hLHS
            exact le_antisymm hR hL
          have hqk_pos : 0 < q ^ k := pow_pos (by omega) k
          have hcancel : s * (q ^ m - 1) = n * q ^ ((m + 1) / 2) :=
            Nat.eq_of_mul_eq_mul_right hqk_pos (by
              calc
                s * (q ^ m - 1) * q ^ k = s * q ^ k * (q ^ m - 1) := by ring
                _ = n * q ^ ((m + 1) / 2) * q ^ k := h_chain)
          rw [hcancel, hn_eq, mul_comm]
        have hs_eq : s = q ^ ((m + 1) / 2) := Nat.eq_of_mul_eq_mul_right hqm_pos hsq_eq
        exact hqdvd (hs_eq ▸ dvd_pow_self q (by omega))
      have hcast : ((s : ZMod n) * (q : ZMod n) ^ k).val = s * q ^ k := by
        rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.val_natCast_of_lt hsqk_lt_n]
      rw [hcast, ZMod.val_natCast_of_lt hs_lt]
      exact Nat.le_mul_of_pos_right s (pow_pos (by omega) k)
    · let j := m - k
      have hj_pos : 1 ≤ j := by omega
      have hj_le : j ≤ m / 2 := by omega
      by_contra hlt_s
      push Not at hlt_s
      rw [ZMod.val_natCast_of_lt hs_lt] at hlt_s
      set x := ((s : ZMod n) * (q : ZMod n) ^ k).val
      have hx_ne0 : x ≠ 0 := by
        intro hx0
        have h0 : (s : ZMod n) * (q : ZMod n) ^ k = 0 := by
          rw [← ZMod.natCast_zmod_val ((s : ZMod n) * (q : ZMod n) ^ k)]; simp [x, hx0]
        have hu : IsUnit ((q : ZMod n) ^ k) := ((ZMod.isUnit_iff_coprime q n).mpr hq_cop).pow k
        have hs0 : (s : ZMod n) = 0 := by
          calc
            (s : ZMod n) = (s : ZMod n) * (q : ZMod n) ^ k * (hu.unit⁻¹ : (ZMod n)ˣ) := by
              rw [mul_assoc, hu.mul_val_inv, mul_one]
            _ = 0 := by rw [h0, zero_mul]
        have hndiv_s : n ∣ s := (ZMod.natCast_eq_zero_iff s n).mp hs0
        exact absurd (Nat.le_of_dvd hs1 hndiv_s) (not_le_of_gt hs_lt)
      have hxq_eq : (x : ZMod n) * (q : ZMod n) ^ j = (s : ZMod n) := by
        dsimp only [x]
        rw [ZMod.natCast_zmod_val, mul_assoc, ← pow_add, Nat.add_sub_cancel' hk_lt.le,
          pow_orderOf_eq_one, mul_one]
      have hxq_lt_n : x * q ^ j < n := by
        have hx_le : x ≤ s - 1 := by omega
        have hqj_ge2 : 2 ≤ q ^ j := le_trans hq2 (Nat.le_self_pow (by omega) q)
        have hqm_ge1 : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
        have h1 : x * q ^ j * (q ^ m - 1) ≤ (s - 1) * q ^ j * (q ^ m - 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hx_le)
        have h2 : ((s : ℤ) - 1) * (q : ℤ) ^ j * ((q : ℤ) ^ m - 1) =
            (s : ℤ) * ((q : ℤ) ^ m - 1) * (q : ℤ) ^ j - (q : ℤ) ^ j * ((q : ℤ) ^ m - 1) := by
          ring
        have h3 : s * (q ^ m - 1) * q ^ j ≤ n * q ^ ((m + 1) / 2 + j) := by
          calc
            s * (q ^ m - 1) * q ^ j ≤ n * q ^ ((m + 1) / 2) * q ^ j :=
              Nat.mul_le_mul_right _ hs_mul
            _ = n * q ^ ((m + 1) / 2 + j) := by rw [mul_assoc, ← pow_add]
        have hpow_le : q ^ ((m + 1) / 2 + j) ≤ q ^ m :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hlt_mul_z : ((x * q ^ j : ℕ) : ℤ) * ((q : ℤ) ^ m - 1) <
            (n : ℤ) * ((q : ℤ) ^ m - 1) := by
          have h1z : ((x * q ^ j : ℕ) : ℤ) * ((q : ℤ) ^ m - 1) ≤
              ((s : ℤ) - 1) * (q : ℤ) ^ j * ((q : ℤ) ^ m - 1) := by
            have := h1; zify [hs1, hqm_ge1] at this; exact this
          have h3z : (s : ℤ) * ((q : ℤ) ^ m - 1) * (q : ℤ) ^ j ≤
              (n : ℤ) * (q : ℤ) ^ ((m + 1) / 2 + j) := by
            have := h3; zify [hqm_ge1] at this; exact this
          have hpz : (q : ℤ) ^ ((m + 1) / 2 + j) ≤ (q : ℤ) ^ m := by exact_mod_cast hpow_le
          have hnz : (n : ℤ) ≤ (q : ℤ) ^ m - 1 := by
            have := hn_hi; zify [hqm_ge1] at this; exact this
          have hqjz : (2 : ℤ) ≤ (q : ℤ) ^ j := by exact_mod_cast hqj_ge2
          have hqmz : (1 : ℤ) ≤ (q : ℤ) ^ m - 1 := by exact_mod_cast hqm_pos
          nlinarith
        have hlt_mul : x * q ^ j * (q ^ m - 1) < n * (q ^ m - 1) := by
          zify [hqm_ge1]; exact hlt_mul_z
        exact Nat.lt_of_mul_lt_mul_right hlt_mul
      have hmod_eq : x * q ^ j = s := by
        have hcast : ((x * q ^ j : ℕ) : ZMod n) = (s : ZMod n) := by
          simpa [Nat.cast_mul, Nat.cast_pow] using hxq_eq
        have hval := congrArg ZMod.val hcast
        rwa [ZMod.val_natCast_of_lt hxq_lt_n, ZMod.val_natCast_of_lt hs_lt] at hval
      exact hqdvd (hmod_eq ▸ dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) x)

/-- Convenience version of `lem_aks` without `s < n` when `2 ≤ orderOf (q : ZMod n)`. -/
theorem lem_aks_of_two_le_orderOf {n q s : ℕ} [NeZero n] (hq_cop : q.Coprime n) (hq2 : 2 ≤ q)
    (hm2 : 2 ≤ orderOf (q : ZMod n))
    (hn_lo : q ^ (orderOf (q : ZMod n) / 2) < n)
    (hn_hi : n ≤ q ^ orderOf (q : ZMod n) - 1)
    (hs1 : 1 ≤ s)
    (hs_hi : s ≤ n * q ^ ((orderOf (q : ZMod n) + 1) / 2) / (q ^ orderOf (q : ZMod n) - 1)) :
    #(ZMod.cyclotomicCoset n q (s : ZMod n)) = orderOf (q : ZMod n) ∧
      (¬ q ∣ s → s < n ∧ ZMod.IsCosetLeader n q (s : ZMod n)) := by
  set m := orderOf (q : ZMod n)
  have hqm_pos : 0 < q ^ m - 1 := by
    have : 4 ≤ q ^ m := by
      calc 4 = 2 ^ 2 := rfl
      _ ≤ q ^ 2 := Nat.pow_le_pow_left hq2 2
      _ ≤ q ^ m := Nat.pow_le_pow_right (by omega) hm2
    omega
  have hs_mul : s * (q ^ m - 1) ≤ n * q ^ ((m + 1) / 2) :=
    (Nat.le_div_iff_mul_le hqm_pos).mp hs_hi
  have hlt_pow : q ^ ((m + 1) / 2) < q ^ m - 1 := by
    have hm_exp : (m + 1) / 2 + 1 ≤ m := by omega
    have h1 : q ^ ((m + 1) / 2) * 2 ≤ q ^ m := by
      calc
        q ^ ((m + 1) / 2) * 2 ≤ q ^ ((m + 1) / 2) * q := Nat.mul_le_mul_left _ hq2
        _ = q ^ ((m + 1) / 2 + 1) := (pow_succ q _).symm
        _ ≤ q ^ m := Nat.pow_le_pow_right (by omega) hm_exp
    have h2 : 2 ≤ q ^ ((m + 1) / 2) := le_trans hq2 (Nat.le_self_pow (by omega) q)
    omega
  have hs_lt : s < n := by
    have hn_pos : 0 < n := NeZero.pos n
    have : s * (q ^ m - 1) < n * (q ^ m - 1) :=
      hs_mul.trans_lt (Nat.mul_lt_mul_of_pos_left hlt_pow hn_pos)
    exact Nat.lt_of_mul_lt_mul_right this
  exact lem_aks hq_cop hq2 hn_lo hn_hi hs1 hs_lt hs_hi

end AKS

/-! ### 2. Bit-encoded binary polynomials for fast kernel divisibility verification -/

section BitBinaryPolynomial

/-- Decode a natural number bitmask `m` into `(ZMod 2)[X]` (`bit k` = coefficient of `X ^ k`). -/
noncomputable def fromBinPoly (m : ℕ) : (ZMod 2)[X] :=
  if m = 0 then 0 else
    Polynomial.C ((m % 2 : ℕ) : ZMod 2) + Polynomial.X * fromBinPoly (m / 2)
  termination_by m

/-- Coefficients of `fromBinPoly m` are `if m.testBit k then 1 else 0`. -/
theorem coeff_fromBinPoly (m k : ℕ) :
    (fromBinPoly m).coeff k = if m.testBit k then (1 : ZMod 2) else 0 := by
  induction m using Nat.strong_induction_on generalizing k with
  | ind m ih =>
    by_cases hm : m = 0
    · subst hm
      have h0 : fromBinPoly 0 = 0 := by unfold fromBinPoly; simp
      rw [h0]; simp
    · have hrec : fromBinPoly m =
          Polynomial.C ((m % 2 : ℕ) : ZMod 2) + Polynomial.X * fromBinPoly (m / 2) := by
        conv_lhs => unfold fromBinPoly
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
      rw [hrec]
      cases k with
      | zero =>
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero,
          add_zero, Nat.testBit_zero, decide_eq_true_eq]
        rcases Nat.mod_two_eq_zero_or_one m with h0 | h0 <;> simp [h0]
      | succ k =>
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_X_mul,
          zero_add, ih (m / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hm) Nat.one_lt_two) k,
          Nat.testBit_succ]

/-- Addition in `(ZMod 2)[X]` corresponds to bitwise XOR. -/
theorem fromBinPoly_xor (a b : ℕ) : fromBinPoly (a ^^^ b) = fromBinPoly a + fromBinPoly b := by
  ext k
  rw [Polynomial.coeff_add, coeff_fromBinPoly, coeff_fromBinPoly, coeff_fromBinPoly,
    Nat.testBit_xor]
  cases a.testBit k <;> cases b.testBit k <;> decide

/-- Left-shift `2 * m` multiplies `fromBinPoly m` by `X`. -/
theorem fromBinPoly_two_mul (m : ℕ) : fromBinPoly (2 * m) = Polynomial.X * fromBinPoly m := by
  ext k
  rw [coeff_fromBinPoly]
  cases k with
  | zero =>
    simp [Nat.testBit_zero]
  | succ k =>
    rw [Polynomial.coeff_X_mul, coeff_fromBinPoly, Nat.testBit_succ,
      Nat.mul_div_right m (by decide)]

/-- Multiplication of bit-encoded polynomials over `ZMod 2`. -/
def binPolyMul (a b : ℕ) : ℕ :=
  if a = 0 then 0 else
    (if a % 2 = 1 then b else 0) ^^^ binPolyMul (a / 2) (2 * b)
  termination_by a

/-- `binPolyMul` agrees with multiplication in `(ZMod 2)[X]`. -/
theorem fromBinPoly_mul (a b : ℕ) :
    fromBinPoly (binPolyMul a b) = fromBinPoly a * fromBinPoly b := by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    by_cases ha : a = 0
    · subst ha
      have h0 : binPolyMul 0 b = 0 := by unfold binPolyMul; simp
      have hf0 : fromBinPoly 0 = 0 := by unfold fromBinPoly; simp
      rw [h0, hf0, zero_mul]
    · have hrec : binPolyMul a b =
          (if a % 2 = 1 then b else 0) ^^^ binPolyMul (a / 2) (2 * b) := by
        conv_lhs => unfold binPolyMul
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha]
      rw [hrec, fromBinPoly_xor,
        ih (a / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero ha) Nat.one_lt_two) (2 * b),
        fromBinPoly_two_mul]
      have ha_dec : fromBinPoly a =
          Polynomial.C ((a % 2 : ℕ) : ZMod 2) + Polynomial.X * fromBinPoly (a / 2) := by
        conv_lhs => unfold fromBinPoly
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha]
      rw [ha_dec, add_mul]
      congr 1
      · rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
        · have hf0 : fromBinPoly 0 = 0 := by unfold fromBinPoly; simp
          simp [h0, hf0]
        · simp [h1]
      · ring

/-- Divisibility in `(ZMod 2)[X]` verified via an explicit quotient witness `binPolyMul p q = w`. -/
theorem fromBinPoly_dvd_of_mul_eq {p q w : ℕ} (h : binPolyMul p q = w) :
    fromBinPoly p ∣ fromBinPoly w :=
  ⟨fromBinPoly q, by rw [← fromBinPoly_mul, h]⟩

/-- `fromBinPoly 0 = 0`. -/
@[simp]
theorem fromBinPoly_zero_eq : fromBinPoly 0 = 0 := by
  ext k
  rw [coeff_fromBinPoly, Polynomial.coeff_zero]
  simp

/-- `fromBinPoly 1 = 1`. -/
@[simp]
theorem fromBinPoly_one_eq : fromBinPoly 1 = 1 := by
  ext k
  rw [coeff_fromBinPoly, Polynomial.coeff_one]
  cases k with
  | zero => simp
  | succ k => simp [Nat.testBit_succ]

/-- Recurrence equation for `fromBinPoly` on arbitrary natural numbers. -/
theorem fromBinPoly_rec_eq (m : ℕ) :
    fromBinPoly m =
      Polynomial.C ((m % 2 : ℕ) : ZMod 2) + Polynomial.X * fromBinPoly (m / 2) := by
  ext k
  rw [coeff_fromBinPoly, Polynomial.coeff_add]
  cases k with
  | zero =>
    rw [Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero, add_zero, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
    · simp [h0]
    · simp [h1]
  | succ k =>
    rw [Polynomial.coeff_C_succ, Polynomial.coeff_X_mul, zero_add, coeff_fromBinPoly,
      Nat.testBit_succ]

/-- Injectivity of bit-encoded polynomial decoding `fromBinPoly`. -/
theorem fromBinPoly_injective : Function.Injective fromBinPoly := by
  intro a b hab
  apply Nat.eq_of_testBit_eq
  intro k
  have hk := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff k) hab
  rw [coeff_fromBinPoly, coeff_fromBinPoly] at hk
  cases ha : a.testBit k <;> cases hb : b.testBit k <;> simp_all

/-- Left zero identity `binPolyMul 0 b = 0`. -/
@[simp]
theorem binPolyMul_zero_left (b : ℕ) : binPolyMul 0 b = 0 := by
  apply fromBinPoly_injective
  rw [fromBinPoly_mul, fromBinPoly_zero_eq, zero_mul]

/-- Unconditional recurrence identity for `binPolyMul`. -/
theorem binPolyMul_rec (a b : ℕ) :
    binPolyMul a b = (if a % 2 = 1 then b else 0) ^^^ binPolyMul (a / 2) (2 * b) := by
  apply fromBinPoly_injective
  rw [fromBinPoly_mul, fromBinPoly_xor, fromBinPoly_mul, fromBinPoly_two_mul]
  conv_lhs => rw [fromBinPoly_rec_eq a]
  rw [add_mul]
  congr 1
  · rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
    · simp [h0]
    · simp [h1]
  · ring

/-- Fuel-bounded structurally recursive evaluator for `binPolyMul` for kernel `decide`. -/
@[expose] def binMulFuel : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, a, b =>
    if a = 0 then 0 else
      (if a % 2 = 1 then b else 0) ^^^ binMulFuel fuel (a / 2) (2 * b)

/-- Soundness of `binMulFuel`: agrees with `binPolyMul` whenever `a < 2 ^ fuel`. -/
theorem binMulFuel_eq :
    ∀ (fuel a b : ℕ), a < 2 ^ fuel → binMulFuel fuel a b = binPolyMul a b
  | 0, a, b, ha => by
    have ha0 : a = 0 := by simpa using ha
    subst ha0
    exact (binPolyMul_zero_left b).symm
  | fuel + 1, a, b, ha => by
    dsimp [binMulFuel]
    by_cases ha0 : a = 0
    · subst ha0
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      exact (binPolyMul_zero_left b).symm
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha0]
      have ha2 : a / 2 < 2 ^ fuel := by
        rw [pow_succ'] at ha
        omega
      rw [binMulFuel_eq fuel (a / 2) (2 * b) ha2, ← binPolyMul_rec]

/-- Bit-encoded representation of `X ^ n - 1 : (ZMod 2)[X]` when `1 ≤ n`. -/
theorem fromBinPoly_two_pow_add_one {n : ℕ} (hn : 1 ≤ n) :
    fromBinPoly (2 ^ n + 1) = (Polynomial.X ^ n - 1 : (ZMod 2)[X]) := by
  ext k
  rw [coeff_fromBinPoly, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_add, pow_one, mul_comm]
  cases k with
  | zero =>
    rw [h2, Nat.testBit_zero, Nat.mul_add_mod_self_left]
    have h0n : 0 ≠ n := by omega
    simp [h0n]
  | succ k =>
    rw [h2, Nat.testBit_succ, Nat.mul_add_div (by decide : 0 < 2),
      show (1 : ℕ) / 2 = 0 by decide, add_zero, Nat.testBit_two_pow]
    have hn0 : n ≠ 0 := by omega
    by_cases hkn : k + 1 = n
    · have h1 : n - 1 = k := by omega
      simp [hkn, h1, hn0]
    · have h1 : n - 1 ≠ k := by omega
      simp [hkn, h1]

/-- Degree bound for `fromBinPoly m` when `m < 2 ^ n`. -/
theorem degree_fromBinPoly_lt {m n : ℕ} (hm : m < 2 ^ n) :
    (fromBinPoly m).degree < (n : WithBot ℕ) := by
  refine (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun k hk ↦ ?_
  rw [coeff_fromBinPoly]
  have hmk : m < 2 ^ k := lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hk)
  have hbit : m.testBit k = false := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hmk]
    decide
  simp [hbit]

/-- Hamming weight of `polyToCodeword n (fromBinPoly m)` via bit count. -/
theorem hammingNorm_polyToCodeword_fromBinPoly (m n : ℕ) :
    hammingNorm (polyToCodeword (R := ZMod 2) n (fromBinPoly m)) =
      ((Finset.range n).filter fun k ↦ m.testBit k).card := by
  rw [hammingNorm]
  refine Finset.card_bij (fun i _ ↦ (i : ℕ)) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, polyToCodeword_apply,
      coeff_fromBinPoly, ne_eq] at hi ⊢
    refine ⟨Finset.mem_range.mpr i.isLt, ?_⟩
    cases hbit : m.testBit (i : ℕ)
    · simp [hbit] at hi
    · rfl
  · simp only [Finset.mem_filter, Finset.mem_range] at hk
    refine ⟨⟨k, hk.1⟩, ?_, rfl⟩
    simp [polyToCodeword_apply, coeff_fromBinPoly, hk.2]

end BitBinaryPolynomial

/-! ### 3. Binary residual codes for minimum-distance upper bounds -/

section ResidualCode

private theorem zmod2_add_self_ne {a b : ZMod 2} (hb : b ≠ 0) :
    (if a ≠ 0 then 1 else 0) + (if a + b ≠ 0 then 1 else 0) = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl
  · exact absurd rfl hb
  · decide
  · exact absurd rfl hb
  · decide

private theorem zmod2_add_zero {a b : ZMod 2} (hb : b = 0) :
    (if a ≠ 0 then 1 else 0) + (if a + b ≠ 0 then 1 else 0) =
      2 * (if a ≠ 0 then 1 else 0) := by
  subst hb
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide

/-- Number of zero coordinates of a binary word `c` equals `card ι - hammingNorm c`. -/
theorem card_zeroLocus_eq {ι : Type*} [Fintype ι] (c : ι → ZMod 2) :
    Fintype.card {i : ι // c i = 0} = Fintype.card ι - hammingNorm c := by
  classical
  have h1 : Fintype.card {i : ι // c i = 0} = (Finset.univ.filter fun i : ι ↦ c i = 0).card :=
    Fintype.card_subtype _
  have h2 : hammingNorm c = (Finset.univ.filter fun i : ι ↦ c i ≠ 0).card := rfl
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
    (p := fun i ↦ c i = 0)
  rw [Finset.card_univ] at hsum
  have hne : (Finset.univ.filter fun i : ι ↦ ¬ c i = 0) =
      Finset.univ.filter fun i : ι ↦ c i ≠ 0 := by
    ext i; simp
  rw [hne] at hsum
  omega

/-- Every word `y` in the residual code `puncture C {i | c i = 0}` lifts to a codeword `x ∈ C`
such that `hammingNorm x + hammingNorm (x + c) = 2 * hammingNorm y + hammingNorm c`. -/
theorem exists_lift_sum_hammingNorm_eq {ι : Type*} [Fintype ι]
    (C : LinearCode (ZMod 2) ι) (c : ι → ZMod 2)
    {y : ({i : ι | c i = 0} : Set ι) → ZMod 2}
    (hy : y ∈ puncture C {i : ι | c i = 0}) :
    ∃ x ∈ C, (∀ j : ({i : ι | c i = 0} : Set ι), x j = y j) ∧
      hammingNorm x + hammingNorm (x + c) = 2 * hammingNorm y + hammingNorm c := by
  classical
  obtain ⟨x, hx, hxy⟩ := mem_puncture.mp hy
  refine ⟨x, hx, hxy, ?_⟩
  simp only [hammingNorm, Finset.card_filter]
  rw [← Finset.sum_add_distrib]
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset ι))
    (p := fun i ↦ c i = 0)
    (f := fun i ↦ (if x i ≠ 0 then 1 else 0) + (if (x + c) i ≠ 0 then 1 else 0))
  rw [← hsplit]
  have hZ : ∑ i ∈ Finset.univ.filter (fun i : ι ↦ c i = 0),
        ((if x i ≠ 0 then 1 else 0) + (if (x + c) i ≠ 0 then 1 else 0)) =
      2 * ∑ j : ({i : ι | c i = 0} : Set ι), if y j ≠ 0 then 1 else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun j _ ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Subtype.ext rfl⟩)
      fun i hi ↦ ?_
    have hci : c i = 0 := (Finset.mem_filter.mp hi).2
    have hyi : x i = y ⟨i, hci⟩ := hxy ⟨i, hci⟩
    rw [Pi.add_apply, zmod2_add_zero hci, hyi]
  have hNZ : ∑ i ∈ Finset.univ.filter (fun i : ι ↦ ¬ c i = 0),
        ((if x i ≠ 0 then 1 else 0) + (if (x + c) i ≠ 0 then 1 else 0)) =
      ∑ i : ι, if c i ≠ 0 then 1 else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hci : c i = 0
    · simp [hci]
    · have hl : (if ¬c i = 0 then (if x i ≠ 0 then 1 else 0) +
            if (x + c) i ≠ 0 then 1 else 0 else 0) =
          (if x i ≠ 0 then 1 else 0) + if x i + c i ≠ 0 then 1 else 0 := by simp [hci]
      have hr : (if c i ≠ 0 then 1 else 0) = 1 := by simp [hci]
      rw [hl, hr]
      exact zmod2_add_self_ne hci
  rw [hZ, hNZ]

/-- Minimum-distance bound for the residual code `puncture C {i | c i = 0}`: any nonzero word `y`
in the residual code satisfies `2 * d(C) ≤ 2 * hammingNorm y + hammingNorm c`. -/
theorem two_mul_hammingMinDist_le_residual {ι : Type*} [Fintype ι]
    (C : LinearCode (ZMod 2) ι) {c : ι → ZMod 2} (hc : c ∈ C)
    {y : ({i : ι | c i = 0} : Set ι) → ZMod 2}
    (hy : y ∈ puncture C {i : ι | c i = 0}) (hy0 : y ≠ 0) :
    2 * (C : Set (ι → ZMod 2)).hammingMinDist ≤ 2 * hammingNorm y + hammingNorm c := by
  obtain ⟨x, hx, hxy, hsum⟩ := exists_lift_sum_hammingNorm_eq C c hy
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy0
  have hx0 : x ≠ 0 := fun h ↦ hj ((hxy j).symm.trans (congrFun h j))
  have hxc0 : x + c ≠ 0 := fun h ↦ hj (by
    have h0 := congrFun h j
    rw [Pi.add_apply, Pi.zero_apply, show c j = 0 from j.2, add_zero] at h0
    exact (hxy j).symm.trans h0)
  have hx_ge := Set.hammingMinDist_le_hammingNorm C.zero_mem hx hx0
  have hxc_ge := Set.hammingMinDist_le_hammingNorm C.zero_mem (C.add_mem hx hc) hxc0
  omega

/-- Dimension of the residual code `puncture C {i | c i = 0}` when `hammingNorm c < 2 * d(C)`. -/
theorem finrank_puncture_zeroLocus_add_one {ι : Type*} [Fintype ι]
    (C : LinearCode (ZMod 2) ι) {c : ι → ZMod 2} (hc : c ∈ C) (hc0 : c ≠ 0)
    (hlt : hammingNorm c < 2 * (C : Set (ι → ZMod 2)).hammingMinDist) :
    Module.finrank (ZMod 2) (puncture C {i : ι | c i = 0}) + 1 =
      Module.finrank (ZMod 2) C := by
  classical
  have hcompl : ({i : ι | c i ≠ 0} : Set ι)ᶜ = {i : ι | c i = 0} := by ext i; simp
  have hrn := finrank_shorten_add_finrank_puncture_compl C {i : ι | c i ≠ 0}
  rw [hcompl] at hrn
  have hdim_sh : Module.finrank (ZMod 2) (shorten C {i : ι | c i ≠ 0}) = 1 := by
    rw [finrank_shorten_eq, hcompl]
    let S : Submodule (ZMod 2) (ι → ZMod 2) :=
      (C : Submodule (ZMod 2) (ι → ZMod 2)) ⊓
        Submodule.pi {i : ι | c i = 0} fun _ ↦ (⊥ : Submodule (ZMod 2) (ZMod 2))
    have hSeq : S = Submodule.span (ZMod 2) {c} := by
      refine le_antisymm ?_ ?_
      · intro x hx
        rw [Submodule.mem_inf, Submodule.mem_pi] at hx
        have hx0_off : ∀ i : ι, c i = 0 → x i = 0 := fun i hi ↦ by
          have h := hx.2 i hi
          rwa [Submodule.mem_bot] at h
        have hsum : hammingNorm x + hammingNorm (x + c) = hammingNorm c := by
          simp only [hammingNorm, Finset.card_filter, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hci : c i = 0
          · simp [hci, hx0_off i hci]
          · have hr : (if c i ≠ 0 then 1 else 0) = 1 := by simp [hci]
            rw [hr, Pi.add_apply]
            exact zmod2_add_self_ne hci
        have hcases : x = 0 ∨ x + c = 0 := by
          by_contra hboth
          push Not at hboth
          have hx_ge := Set.hammingMinDist_le_hammingNorm C.zero_mem hx.1 hboth.1
          have hxc_ge := Set.hammingMinDist_le_hammingNorm C.zero_mem (C.add_mem hx.1 hc) hboth.2
          omega
        rcases hcases with rfl | hxc
        · exact Submodule.zero_mem _
        · have heq : x = c := by
            ext i
            have hi := congrFun hxc i
            rw [Pi.add_apply, Pi.zero_apply] at hi
            rcases zmod2_eq_zero_or_one (x i) with hxi | hxi <;>
              rcases zmod2_eq_zero_or_one (c i) with hci | hci <;>
              rw [hxi, hci] at hi ⊢
            · exact absurd hi (by decide)
            · exact absurd hi (by decide)
          rw [heq]
          exact Submodule.subset_span (Set.mem_singleton c)
      · rw [Submodule.span_singleton_le_iff_mem]
        exact ⟨hc, Submodule.mem_pi.mpr fun i hi ↦ by rw [Submodule.mem_bot]; exact hi⟩
    change Module.finrank (ZMod 2) S = 1
    rw [hSeq, finrank_span_singleton hc0]
  omega

end ResidualCode

end Papers.arxiv_2510_22259
