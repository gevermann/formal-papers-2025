module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Camilo Barreto, Melissa Beerbower, Jennifer
   Elder, Pamela E. Harris, Lucy Martinez, José L. Ramírez, Samuel Ramírez, Grant Shirley,
   Julio C. Vásquez, "Lucky Cars in Fubini Rankings and Unit Fubini Rankings",
   arXiv:2510.27574, https://arxiv.org/abs/2510.27574. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27574.Defs
public import Papers.arxiv_2510_27574.FubiniPartitions
public import Papers.arxiv_2510_27574.UnitFubiniSums
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.RingTheory.PowerSeries.Inverse

import PaperLib.Combinatorics.Enumerative.OrderedTuplePartition.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Counting, Recurrence, Lucky Polynomial, Expected Value, and EGF for Unit Fubini Rankings

This module formalizes Section 3 (`thm:unit fubini with k lucky`, `recSec3`,
`coro: k lucky unit fub`, `cor:lucky poly for unit fubini ranking`, `teor: exp number for ufp`,
`EGFUFR`, and `corosumF`) of `arXiv:2510.27574` (*Lucky Cars in Fubini Rankings and Unit Fubini
Rankings*) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* `ufrLuckyCount_eq_card_restrictedOrderedSetPartitions`, `ufrLuckyCount_mul_two_pow`,
  `ufrLuckyCount_eq_factorial_div_mul_choose`, `ufrLuckyCount_cast_eq`,
  `ufrLuckyCount_eq_zero_of_lt`, `ufrLuckyCount_eq_zero_of_two_mul_lt`
  (`thm:unit fubini with k lucky`).
* `ufrLuckyCount_rec_int`, `ufrLuckyCount_rec` (`recSec3`).
* `card_restrictedOrderedSetPartitions_eq_factorial_mul_stirlingSecondLeTwo`,
  `ufrLuckyCount_eq_factorial_mul_stirlingSecondLeTwo` (`coro: k lucky unit fub`).
* `luckyPoly_unitFubiniRankings_eq`, `eval_luckyPoly_unitFubiniRankings`
  (`cor:lucky poly for unit fubini ranking`).
* `expectedLucky_unitFubiniRankings_eq`, `isEquivalent_expectedLucky_unitFubiniRankings`
  (`teor: exp number for ufp`).
* `coeff_pow_X_add_half_X_sq`, `ufrEgf`, `ufrEgf_mul_one_sub`, `hasSum_ufrEgf_complex`,
  `hasSum_ufrEgf_real`, `hasSum_card_unitFubiniRankings_complex`,
  `hasSum_card_unitFubiniRankings_real` (`EGFUFR`, `corosumF`).
-/

public section

namespace Papers.arxiv_2510_27574

open Finset Filter
open scoped Asymptotics Nat PowerSeries Topology

/-! ### 1. Counting unit Fubini rankings with `k` lucky cars -/

private lemma two_pow_dvd_factorial {m n : ℕ} (h : 2 * m ≤ n) : 2 ^ m ∣ n ! := by
  have hdvd : ∀ t : ℕ, 2 ^ t ∣ (2 * t)! := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.mul_add, Nat.mul_one, pow_succ', Nat.factorial_succ, Nat.factorial_succ]
      exact (Nat.mul_dvd_mul_left 2 ih).trans ⟨(t + 1) * (2 * t + 1), by ring⟩
  exact (hdvd m).trans (Nat.factorial_dvd_factorial h)

private lemma mem_fubini_of_ufr {n : ℕ} {x : Fin n → Fin n} (hx : x ∈ unitFubiniRankings n) :
    x ∈ fubiniRankings n :=
  mem_fubiniRankings.mpr (isUnitFubiniRanking_iff.mp (mem_unitFubiniRankings.mp hx)).1

private lemma isUnitFubiniRanking_iff_blocks_le_two {n k : ℕ} {x : Fin n → Fin n}
    (hx : x ∈ fubiniRankings n) (hc : luckyCount x = k) :
    x ∈ unitFubiniRankings n ↔
      ∀ ℓ : Fin k, ((fubiniEquivOrderedSetPartitions n k ⟨x, hx, hc⟩).1 ℓ).card ≤ 2 := by
  have hxF : IsFubiniRanking x := mem_fubiniRankings.mp hx
  have hk : (Finset.univ.image x).card = k := (luckyCount_of_isFubiniRanking hxF).symm.trans hc
  have hocc : ∀ ℓ : Fin k,
      ((fubiniEquivOrderedSetPartitions n k ⟨x, hx, hc⟩).1 ℓ).card =
        Combinatorics.occupationCount x ((Finset.univ.image x).orderEmbOfFin hk ℓ) := fun ℓ ↦ by
    rw [fubiniEquivOrderedSetPartitions_apply, fubiniToOrderedSetPartition_apply,
      Combinatorics.occupationCount_apply]
  rw [mem_unitFubiniRankings, isUnitFubiniRanking_iff]
  refine ⟨fun ⟨_, hle⟩ ℓ ↦ (hocc ℓ).symm ▸ hle _, fun hle ↦ ⟨hxF, fun j ↦ ?_⟩⟩
  by_cases hj : 0 < Combinatorics.occupationCount x j
  · obtain ⟨i, hi⟩ := card_pos.mp (by rwa [← Combinatorics.occupationCount_apply])
    have hrng : j ∈ Set.range ((Finset.univ.image x).orderEmbOfFin hk) := by
      rw [range_orderEmbOfFin]; exact mem_image.mpr ⟨i, mem_univ i, (mem_filter.mp hi).2⟩
    obtain ⟨ℓ, rfl⟩ := Set.mem_range.mp hrng
    exact (hocc ℓ) ▸ hle ℓ
  · omega

/-- `f_UFR(n, k)` equals the number of restricted ordered set partitions of `Fin n` into `k`
blocks of cardinality at most `2`. -/
theorem ufrLuckyCount_eq_card_restrictedOrderedSetPartitions (n k : ℕ) :
    ufrLuckyCount n k = (restrictedOrderedSetPartitions n k).card := by
  classical
  rw [ufrLuckyCount_def, ← Fintype.card_coe,
    ← Fintype.card_coe (restrictedOrderedSetPartitions n k)]
  let φ : {x : Fin n → Fin n //
        x ∈ (unitFubiniRankings n).filter fun x ↦ luckyCount x = k} →
      {B : Fin k → Finset (Fin n) // B ∈ restrictedOrderedSetPartitions n k} := fun ⟨x, hx⟩ ↦
    ⟨(fubiniEquivOrderedSetPartitions n k
        ⟨x, mem_fubini_of_ufr (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩).1,
      mem_restrictedOrderedSetPartitions.mpr
        ⟨mem_orderedSetPartitions.mp (fubiniEquivOrderedSetPartitions n k _).2,
          (isUnitFubiniRanking_iff_blocks_le_two (mem_fubini_of_ufr (mem_filter.mp hx).1)
            (mem_filter.mp hx).2).mp (mem_filter.mp hx).1⟩⟩
  refine Fintype.card_of_bijective (f := φ)
    ⟨fun ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ h ↦ Subtype.ext ?_, fun ⟨B, hB⟩ ↦ ?_⟩
  · dsimp only [φ] at h
    have hEq : fubiniEquivOrderedSetPartitions n k
          ⟨x₁, mem_fubini_of_ufr (mem_filter.mp h₁).1, (mem_filter.mp h₁).2⟩ =
        fubiniEquivOrderedSetPartitions n k
          ⟨x₂, mem_fubini_of_ufr (mem_filter.mp h₂).1, (mem_filter.mp h₂).2⟩ :=
      Subtype.ext (congrArg (fun z : {B // B ∈ restrictedOrderedSetPartitions n k} ↦ z.1) h)
    exact congrArg (fun z : {y : Fin n → Fin n // y ∈ fubiniRankings n ∧ _} ↦ z.1)
      ((fubiniEquivOrderedSetPartitions n k).injective hEq)
  · have hB' := mem_restrictedOrderedSetPartitions.mp hB
    let x := (fubiniEquivOrderedSetPartitions n k).symm ⟨B, mem_orderedSetPartitions.mpr hB'.1⟩
    have hEq : (fubiniEquivOrderedSetPartitions n k x).1 = B :=
      congrArg Subtype.val ((fubiniEquivOrderedSetPartitions n k).apply_symm_apply _)
    exact ⟨⟨x.1, mem_filter.mpr
      ⟨(isUnitFubiniRanking_iff_blocks_le_two x.2.1 x.2.2).mpr (hEq ▸ hB'.2), x.2.2⟩⟩,
      Subtype.ext hEq⟩

/-- Vanishing of `f_UFR(n, k)` when `n < k`. -/
theorem ufrLuckyCount_eq_zero_of_lt {n k : ℕ} (h : n < k) : ufrLuckyCount n k = 0 := by
  have hle : ufrLuckyCount n k ≤ fubiniLuckyCount n k := by
    rw [ufrLuckyCount_def, fubiniLuckyCount_def]
    exact card_le_card fun x hx ↦
      mem_filter.mpr ⟨mem_fubini_of_ufr (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
  exact Nat.eq_zero_of_le_zero (hle.trans (fubiniLuckyCount_eq_zero_of_lt h).le)

/-- Vanishing of `f_UFR(n, k)` when `2 * k < n`. -/
theorem ufrLuckyCount_eq_zero_of_two_mul_lt {n k : ℕ} (h : 2 * k < n) :
    ufrLuckyCount n k = 0 := by
  rw [ufrLuckyCount_eq_card_restrictedOrderedSetPartitions, card_eq_zero,
    eq_empty_iff_forall_notMem]
  intro B hB
  obtain ⟨hBo, hle⟩ := mem_restrictedOrderedSetPartitions.mp hB
  obtain ⟨_, hpw, huni⟩ := isOrderedSetPartition_iff.mp hBo
  have hc := congrArg Finset.card huni
  rw [card_biUnion (fun _ _ _ _ hne ↦ hpw hne), card_univ, Fintype.card_fin] at hc
  have hbound : ∑ ℓ : Fin k, (B ℓ).card ≤ ∑ _ℓ : Fin k, 2 := sum_le_sum fun ℓ _ ↦ hle ℓ
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hbound; omega

private lemma sum_ite_two_one {k : ℕ} (S : Finset (Fin k)) :
    ∑ ℓ : Fin k, (if ℓ ∈ S then 2 else 1) = k + S.card := by
  have h : ∀ ℓ : Fin k, (if ℓ ∈ S then 2 else 1) = 1 + if ℓ ∈ S then 1 else 0 :=
    fun ℓ ↦ by split_ifs <;> rfl
  simp [h, sum_add_distrib]

/-- Multiplicative identity `f_UFR(n, k) * 2 ^ (n - k) = n! * C(k, n - k)` for `k ≤ n`. -/
theorem ufrLuckyCount_mul_two_pow {n k : ℕ} (hk : k ≤ n) :
    ufrLuckyCount n k * 2 ^ (n - k) = n ! * k.choose (n - k) := by
  classical
  rw [ufrLuckyCount_eq_card_restrictedOrderedSetPartitions]
  let dbl : (Fin k → Finset (Fin n)) → Finset (Fin k) :=
    fun B ↦ Finset.univ.filter fun ℓ : Fin k ↦ (B ℓ).card = 2
  let w : Finset (Fin k) → Fin k → ℕ := fun S ℓ ↦ if ℓ ∈ S then 2 else 1
  have hcard_blk : ∀ (B : Fin k → Finset (Fin n)), B ∈ restrictedOrderedSetPartitions n k →
      ∀ ℓ : Fin k, (B ℓ).card = w (dbl B) ℓ := fun B hB ℓ ↦ by
    obtain ⟨hBo, hle⟩ := mem_restrictedOrderedSetPartitions.mp hB
    have hpos : 0 < (B ℓ).card := card_pos.mpr ((isOrderedSetPartition_iff.mp hBo).1 ℓ)
    have hle2 := hle ℓ; dsimp only [w, dbl]
    split_ifs with h <;> simp only [mem_filter, mem_univ, true_and] at h <;> omega
  have hmaps : ∀ B ∈ restrictedOrderedSetPartitions n k,
      dbl B ∈ (Finset.univ : Finset (Fin k)).powersetCard (n - k) := fun B hB ↦ by
    obtain ⟨_, hpw, huni⟩ :=
      isOrderedSetPartition_iff.mp (mem_restrictedOrderedSetPartitions.mp hB).1
    have hc := congrArg Finset.card huni
    rw [card_biUnion (fun _ _ _ _ hne' ↦ hpw hne'), card_univ, Fintype.card_fin] at hc
    have hsum : ∑ ℓ : Fin k, w (dbl B) ℓ = n := by simpa [hcard_blk B hB] using hc
    have hsw : ∑ ℓ : Fin k, w (dbl B) ℓ = k + (dbl B).card := sum_ite_two_one (dbl B)
    exact mem_powersetCard.mpr ⟨subset_univ _, by omega⟩
  rw [card_eq_sum_card_fiberwise hmaps, sum_mul]
  have hfib : ∀ S ∈ (Finset.univ : Finset (Fin k)).powersetCard (n - k),
      ((restrictedOrderedSetPartitions n k).filter fun B ↦ dbl B = S).card * 2 ^ (n - k) =
        n ! := fun S hS ↦ by
    have hScard : S.card = n - k := (mem_powersetCard.mp hS).2
    have hcard_fib : ((restrictedOrderedSetPartitions n k).filter fun B ↦ dbl B = S).card =
        Fintype.card (PaperLib.OrderedTuplePartition n k (w S)) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨B, hB⟩ ↦
            have hB' := mem_filter.mp hB
            have hBo :=
              isOrderedSetPartition_iff.mp (mem_restrictedOrderedSetPartitions.mp hB'.1).1
            ⟨B, hBo.2.1, hBo.2.2, fun ℓ ↦ hB'.2 ▸ hcard_blk B hB'.1 ℓ⟩
          invFun := fun I ↦
            ⟨I.parts, mem_filter.mpr ⟨mem_restrictedOrderedSetPartitions.mpr
              ⟨isOrderedSetPartition_iff.mpr
                ⟨fun ℓ ↦ card_pos.mp (by rw [I.card_parts]; dsimp [w]; split_ifs <;> omega),
                  I.pairwiseDisjoint, I.biUnion_eq_univ⟩,
                fun ℓ ↦ by rw [I.card_parts]; dsimp [w]; split_ifs <;> omega⟩,
              by ext ℓ; simp [dbl, I.card_parts, w]⟩⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ by ext ℓ j; rfl }
    have hprod_w : ∏ ℓ : Fin k, (w S ℓ)! = 2 ^ (n - k) := by
      have hfac : ∀ ℓ : Fin k, (w S ℓ)! = if ℓ ∈ S then 2 else 1 := fun ℓ ↦ by
        dsimp [w]; split_ifs <;> decide
      simp [hfac, hScard]
    rw [hcard_fib, ← hprod_w]
    exact PaperLib.OrderedTuplePartition.card_orderedTuplePartition_mul_prod_factorial
      (by rw [sum_ite_two_one S, hScard]; omega)
  rw [sum_congr rfl hfib, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
    smul_eq_mul, mul_comm]

/-- Closed-form natural formula `f_UFR(n, k) = (n! / 2 ^ (n - k)) * C(k, n - k)` for `k ≤ n`. -/
theorem ufrLuckyCount_eq_factorial_div_mul_choose {n k : ℕ} (hk : k ≤ n) :
    ufrLuckyCount n k = (n ! / 2 ^ (n - k)) * k.choose (n - k) := by
  by_cases hle : n ≤ 2 * k
  · have hmul : ufrLuckyCount n k * 2 ^ (n - k) =
        ((n ! / 2 ^ (n - k)) * k.choose (n - k)) * 2 ^ (n - k) := by
      rw [ufrLuckyCount_mul_two_pow hk, mul_right_comm,
        Nat.div_mul_cancel (two_pow_dvd_factorial (by omega))]
    exact Nat.mul_right_cancel (pow_pos (by decide : 0 < 2) (n - k)) hmul
  · rw [ufrLuckyCount_eq_zero_of_two_mul_lt (by omega),
      Nat.choose_eq_zero_of_lt (by omega), mul_zero]

/-- Cast closed form `(f_UFR(n, k) : R) = n! / 2 ^ (n - k) * C(k, n - k)` over any
characteristic-zero field `R` for `k ≤ n`. -/
theorem ufrLuckyCount_cast_eq {R : Type*} [Field R] [CharZero R] {n k : ℕ} (hk : k ≤ n) :
    (ufrLuckyCount n k : R) = (n ! : R) / 2 ^ (n - k) * (k.choose (n - k) : R) := by
  have hmul : (ufrLuckyCount n k : R) * (2 : R) ^ (n - k) =
      (n ! : R) * (k.choose (n - k) : R) := by
    exact_mod_cast ufrLuckyCount_mul_two_pow hk
  rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ (by norm_num))]; exact hmul

/-! ### 2. Recurrence relation `recSec3` -/

private lemma nat_choose_ufr_rec {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) (hjk : j ≤ k) :
    (k + j) * k.choose j = k * (k - 1).choose j + 2 * (k - j + 1) * k.choose (j - 1) := by
  rcases eq_or_lt_of_le hjk with rfl | hlt
  · rw [Nat.choose_eq_zero_of_lt (by omega : j - 1 < j), Nat.sub_self, Nat.choose_self,
      ← Nat.choose_symm (by omega : j - 1 ≤ j), show j - (j - 1) = 1 by omega,
      Nat.choose_one_right]; ring
  · refine Nat.mul_right_cancel (mul_pos (Nat.factorial_pos j) (Nat.factorial_pos (k - j))) ?_
    have hL : (k + j) * k.choose j * (j ! * (k - j)!) = (k + j) * k ! := by
      rw [mul_assoc, ← mul_assoc (k.choose j), Nat.choose_mul_factorial_mul_factorial hjk]
    have hf1 : (k - j)! = (k - j) * (k - 1 - j)! := by
      simpa [show k - j - 1 = k - 1 - j by omega] using
        (Nat.mul_factorial_pred (by omega : k - j ≠ 0)).symm
    have hf3 : (k - (j - 1))! = (k - j + 1) * (k - j)! := by
      simpa [show k - (j - 1) - 1 = k - j by omega, show k - (j - 1) = k - j + 1 by omega] using
        (Nat.mul_factorial_pred (by omega : k - (j - 1) ≠ 0)).symm
    have h1 : k * (k - 1).choose j * (j ! * (k - j)!) = (k - j) * k ! := by
      calc k * (k - 1).choose j * (j ! * (k - j)!)
          = (k - j) * k * ((k - 1).choose j * j ! * (k - 1 - j)!) := by rw [hf1]; ring
        _ = (k - j) * (k * (k - 1)!) := by
            rw [Nat.choose_mul_factorial_mul_factorial (by omega)]; ring
        _ = (k - j) * k ! := by rw [Nat.mul_factorial_pred (by omega : k ≠ 0)]
    have h2 : 2 * (k - j + 1) * k.choose (j - 1) * (j ! * (k - j)!) = 2 * j * k ! := by
      calc 2 * (k - j + 1) * k.choose (j - 1) * (j ! * (k - j)!)
          = 2 * j * (k.choose (j - 1) * (j - 1)! * (k - (j - 1))!) := by
            rw [← Nat.mul_factorial_pred (by omega : j ≠ 0), hf3]; ring
        _ = 2 * j * k ! := by rw [Nat.choose_mul_factorial_mul_factorial (by omega)]
    rw [hL, add_mul (k * (k - 1).choose j), h1, h2]; zify [hjk]; ring

/-- Integer-form recurrence for `f_UFR(n, k)` valid unconditionally for all `n, k ≥ 1`:
`f_UFR(n, k) = k * f_UFR(n - 1, k - 1) + (2 * k - n + 1) * f_UFR(n - 1, k)`. -/
theorem ufrLuckyCount_rec_int {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (ufrLuckyCount n k : ℤ) =
      (k : ℤ) * (ufrLuckyCount (n - 1) (k - 1) : ℤ) +
        (2 * (k : ℤ) - (n : ℤ) + 1) * (ufrLuckyCount (n - 1) k : ℤ) := by
  by_cases hnk : n < k
  · rw [ufrLuckyCount_eq_zero_of_lt hnk, ufrLuckyCount_eq_zero_of_lt (by omega : n - 1 < k - 1),
      ufrLuckyCount_eq_zero_of_lt (by omega : n - 1 < k)]; simp
  · by_cases h2k : 2 * k < n
    · have hterm : (2 * (k : ℤ) - (n : ℤ) + 1) * (ufrLuckyCount (n - 1) k : ℤ) = 0 := by
        rcases eq_or_lt_of_le (by omega : 2 * k + 1 ≤ n) with h | h
        · have : 2 * (k : ℤ) - (n : ℤ) + 1 = 0 := by omega
          simp [this]
        · simp [ufrLuckyCount_eq_zero_of_two_mul_lt (by omega : 2 * k < n - 1)]
      rw [ufrLuckyCount_eq_zero_of_two_mul_lt h2k,
        ufrLuckyCount_eq_zero_of_two_mul_lt (by omega : 2 * (k - 1) < n - 1), hterm]; simp
    · by_cases hnk_eq : n = k
      · subst hnk_eq; rw [ufrLuckyCount_eq_zero_of_lt (by omega : n - 1 < n)]
        have hnat : ufrLuckyCount n n = n * ufrLuckyCount (n - 1) (n - 1) := by
          have h1 := ufrLuckyCount_mul_two_pow (n := n) (k := n) le_rfl
          have h2 := ufrLuckyCount_mul_two_pow (n := n - 1) (k := n - 1) le_rfl
          simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_zero_right] at h1 h2
          rw [h1, h2, Nat.mul_factorial_pred (by omega : n ≠ 0)]
        rw [hnat]; push_cast; ring
      · set j := n - k
        have hj1 : 1 ≤ j := by omega
        have hjk : j ≤ k := by omega
        have hnat : ufrLuckyCount n k =
            k * ufrLuckyCount (n - 1) (k - 1) + (2 * k + 1 - n) * ufrLuckyCount (n - 1) k := by
          refine Nat.mul_right_cancel (pow_pos (by decide : 0 < 2) j) ?_
          have hR1 : ufrLuckyCount (n - 1) (k - 1) * 2 ^ j = (n - 1)! * (k - 1).choose j := by
            simpa [show n - 1 - (k - 1) = j by omega] using
              ufrLuckyCount_mul_two_pow (n := n - 1) (k := k - 1) (by omega)
          have hR2 : ufrLuckyCount (n - 1) k * 2 ^ (j - 1) = (n - 1)! * k.choose (j - 1) := by
            simpa [show n - 1 - k = j - 1 by omega] using
              ufrLuckyCount_mul_two_pow (n := n - 1) (k := k) (by omega)
          have h2j : 2 ^ j = 2 * 2 ^ (j - 1) := by
            simpa [show j - 1 + 1 = j by omega] using pow_succ' 2 (j - 1)
          calc ufrLuckyCount n k * 2 ^ j = n ! * k.choose j :=
              ufrLuckyCount_mul_two_pow (n := n) (k := k) (by omega)
            _ = (n - 1)! * ((k + j) * k.choose j) := by
                rw [← Nat.mul_factorial_pred (by omega : n ≠ 0), show k + j = n by omega]; ring
            _ = (n - 1)! * (k * (k - 1).choose j + 2 * (k - j + 1) * k.choose (j - 1)) := by
                rw [nat_choose_ufr_rec hk hj1 hjk]
            _ = k * (ufrLuckyCount (n - 1) (k - 1) * 2 ^ j) +
                  2 * (k - j + 1) * (ufrLuckyCount (n - 1) k * 2 ^ (j - 1)) := by
                rw [hR1, hR2]; ring
            _ = (k * ufrLuckyCount (n - 1) (k - 1) +
                  (2 * k + 1 - n) * ufrLuckyCount (n - 1) k) * 2 ^ j := by
                rw [show 2 * k + 1 - n = k - j + 1 by omega, add_mul, mul_assoc k,
                  mul_assoc (k - j + 1), h2j]; ring
        have hcast : ((2 * k + 1 - n : ℕ) : ℤ) = 2 * (k : ℤ) - (n : ℤ) + 1 := by omega
        rw [← hcast]; exact_mod_cast hnat

/-- Natural-number recurrence for `f_UFR(n, k)` when `1 ≤ n`, `1 ≤ k`, and `n ≤ 2 * k + 1`:
`f_UFR(n, k) = k * f_UFR(n - 1, k - 1) + (2 * k + 1 - n) * f_UFR(n - 1, k)`. -/
theorem ufrLuckyCount_rec {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hle : n ≤ 2 * k + 1) :
    ufrLuckyCount n k =
      k * ufrLuckyCount (n - 1) (k - 1) + (2 * k + 1 - n) * ufrLuckyCount (n - 1) k := by
  have hZ := ufrLuckyCount_rec_int hn hk
  have hcast : ((2 * k + 1 - n : ℕ) : ℤ) = 2 * (k : ℤ) - (n : ℤ) + 1 := by omega
  zify; rw [hcast]; exact hZ

/-! ### 3. Unordered restricted set partitions and `S_{≤ 2}(n, k)` -/

private noncomputable def orderedToFinpartition {n k : ℕ} (B : Fin k → Finset (Fin n))
    (hB : IsOrderedSetPartition B) : Finpartition (Finset.univ : Finset (Fin n)) where
  parts := Finset.univ.image B
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun _ hC _ hD hCD ↦ by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hC; obtain ⟨j, _, rfl⟩ := mem_image.mp hD
    exact (isOrderedSetPartition_iff.mp hB).2.1 fun h ↦ hCD (congrArg B h)
  sup_parts := by
    rw [Finset.sup_image, Finset.sup_eq_biUnion]; exact (isOrderedSetPartition_iff.mp hB).2.2
  bot_notMem := fun hbot ↦ by
    obtain ⟨i, _, hi⟩ := mem_image.mp hbot
    obtain ⟨x, hx⟩ := (isOrderedSetPartition_iff.mp hB).1 i
    exact notMem_empty x (Finset.bot_eq_empty ▸ hi ▸ hx)

/-- Relation between ordered and unordered restricted set partitions:
`|restrictedOrderedSetPartitions n k| = k! * S_{≤ 2}(n, k)`. -/
theorem card_restrictedOrderedSetPartitions_eq_factorial_mul_stirlingSecondLeTwo (n k : ℕ) :
    (restrictedOrderedSetPartitions n k).card = k ! * stirlingSecondLeTwo n k := by
  classical
  let U := {Q : Finpartition (Finset.univ : Finset (Fin n)) // Q ∈ restrictedSetPartitions n k}
  rw [stirlingSecondLeTwo_def, ← Fintype.card_coe (restrictedOrderedSetPartitions n k),
    ← Fintype.card_coe (restrictedSetPartitions n k),
    show k ! = Fintype.card (Equiv.Perm (Fin k)) by rw [Fintype.card_perm, Fintype.card_fin],
    mul_comm, ← Fintype.card_prod]
  let rep (P : U) : Fin k ≃ P.1.parts :=
    (P.1.parts.equivFinOfCardEq (mem_restrictedSetPartitions.mp P.2).1).symm
  let φ : U × Equiv.Perm (Fin k) →
      {B : Fin k → Finset (Fin n) // B ∈ restrictedOrderedSetPartitions n k} := fun ⟨P, σ⟩ ↦
    ⟨fun i ↦ (rep P (σ i)).1, mem_restrictedOrderedSetPartitions.mpr
      ⟨isOrderedSetPartition_iff.mpr
        ⟨fun i ↦ P.1.nonempty_of_mem_parts (rep P (σ i)).2,
         fun _ _ hij ↦ P.1.disjoint (rep P _).2 (rep P _).2 fun h ↦
           hij (σ.injective ((rep P).injective (Subtype.ext h))),
         by ext x; simp only [mem_biUnion, mem_univ, true_and, iff_true]
            obtain ⟨i, hi⟩ := (rep P).surjective ⟨P.1.part x, P.1.part_mem.mpr (mem_univ x)⟩
            have heq : (rep P (σ (σ.symm i))).1 = P.1.part x := by
              rw [Equiv.apply_symm_apply]; exact congrArg Subtype.val hi
            exact ⟨σ.symm i, heq ▸ P.1.mem_part (mem_univ x)⟩⟩,
        fun i ↦ (mem_restrictedSetPartitions.mp P.2).2 _ (rep P (σ i)).2⟩⟩
  refine (Fintype.card_of_bijective (f := φ) ⟨?_, ?_⟩).symm
  · rintro ⟨P₁, σ₁⟩ ⟨P₂, σ₂⟩ hEq
    have hval : (fun i ↦ (rep P₁ (σ₁ i)).1) = fun i ↦ (rep P₂ (σ₂ i)).1 :=
      congrArg Subtype.val hEq
    have himg : ∀ (P : U) (σ : Equiv.Perm (Fin k)),
        Finset.univ.image (fun i ↦ (rep P (σ i)).1) = P.1.parts := fun P σ ↦ by
      ext C; simp only [mem_image, mem_univ, true_and]
      refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ (rep P (σ i)).2, fun hC ↦ ?_⟩
      obtain ⟨j, hj⟩ := (rep P).surjective ⟨C, hC⟩
      exact ⟨σ.symm j, by rw [Equiv.apply_symm_apply]; exact congrArg Subtype.val hj⟩
    have hP : P₁ = P₂ := Subtype.ext (Finpartition.ext (by rw [← himg P₁ σ₁, ← himg P₂ σ₂, hval]))
    subst hP
    exact Prod.ext rfl (Equiv.ext fun i ↦ (rep P₁).injective (Subtype.ext (congrFun hval i)))
  · rintro ⟨B, hB⟩
    obtain ⟨hBo, hle⟩ := mem_restrictedOrderedSetPartitions.mp hB
    have hB_inj : Function.Injective B := fun i j hij ↦ by_contra fun hne ↦ by
      have hdisj : Disjoint (B i) (B j) := (isOrderedSetPartition_iff.mp hBo).2.1 hne
      rw [hij, disjoint_self, bot_eq_empty] at hdisj
      obtain ⟨x, hx⟩ := (isOrderedSetPartition_iff.mp hBo).1 j
      exact notMem_empty x (hdisj ▸ hx)
    let P : U := ⟨orderedToFinpartition B hBo, mem_restrictedSetPartitions.mpr
      ⟨by simp [orderedToFinpartition, card_image_of_injective _ hB_inj],
       fun C hC ↦ let ⟨i, _, hi⟩ := mem_image.mp hC; hi ▸ hle i⟩⟩
    let f : Fin k → Fin k := fun i ↦ (rep P).symm ⟨B i, mem_image_of_mem B (mem_univ i)⟩
    have hf_inj : Function.Injective f := fun i j hij ↦ hB_inj <| by
      simpa [f] using congrArg (fun t ↦ (rep P t).1) hij
    refine ⟨⟨P, Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, rfl⟩)⟩, Subtype.ext (funext fun i ↦ ?_)⟩
    change (rep P (f i)).1 = B i; simp [f]

/-- `f_UFR(n, k) = k! * S_{≤ 2}(n, k)`. -/
theorem ufrLuckyCount_eq_factorial_mul_stirlingSecondLeTwo (n k : ℕ) :
    ufrLuckyCount n k = k ! * stirlingSecondLeTwo n k :=
  (ufrLuckyCount_eq_card_restrictedOrderedSetPartitions n k).trans
    (card_restrictedOrderedSetPartitions_eq_factorial_mul_stirlingSecondLeTwo n k)

/-! ### 4. Lucky polynomial of unit Fubini rankings -/

/-- Expressing `luckyPoly R (unitFubiniRankings n)` as `∑ k ≤ n, f_UFR(n, k) * X ^ k`. -/
theorem luckyPoly_unitFubiniRankings_eq_sum_ufrLuckyCount (R : Type*) [CommSemiring R] (n : ℕ) :
    luckyPoly R (unitFubiniRankings n) =
      ∑ k ∈ Finset.range (n + 1),
        (ufrLuckyCount n k : Polynomial R) * (Polynomial.X : Polynomial R) ^ k := by
  rw [luckyPoly_eq_sum_filter]; simp_rw [ufrLuckyCount_def]

/-- Polynomial coefficient formula for `luckyPoly R (unitFubiniRankings n)` over any
characteristic-zero field `R`. -/
theorem luckyPoly_unitFubiniRankings_eq (R : Type*) [Field R] [CharZero R] (n : ℕ) :
    luckyPoly R (unitFubiniRankings n) =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((n ! : R) / 2 ^ (n - k) * (k.choose (n - k) : R)) *
          (Polynomial.X : Polynomial R) ^ k := by
  rw [luckyPoly_unitFubiniRankings_eq_sum_ufrLuckyCount]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← Polynomial.C_eq_natCast, ufrLuckyCount_cast_eq (Nat.lt_succ_iff.mp (mem_range.mp hk))]

/-- Closed-form evaluation of `L_{UFR_n}(q)` for real `q` with `0 < q * (q + 2)`. -/
theorem eval_luckyPoly_unitFubiniRankings {q : ℝ} (hq : 0 < q * (q + 2)) (n : ℕ) :
    (luckyPoly ℝ (unitFubiniRankings n)).eval q =
      (n ! : ℝ) / (2 ^ (n + 1) * Real.sqrt (q * (q + 2))) *
        ((q + Real.sqrt (q * (q + 2))) ^ (n + 1) -
          (q - Real.sqrt (q * (q + 2))) ^ (n + 1)) := by
  rw [eval_luckyPoly_eq_sum_filter]
  have hrew :
      ∑ k ∈ Finset.range (n + 1), ((((unitFubiniRankings n).filter fun x ↦
          luckyCount x = k).card : ℕ) : ℝ) * q ^ k =
        (n ! : ℝ) *
          ∑ k ∈ Finset.range (n + 1), ((k.choose (n - k) : ℝ) / 2 ^ (n - k)) * q ^ k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← ufrLuckyCount_def, ufrLuckyCount_cast_eq (Nat.lt_succ_iff.mp (mem_range.mp hk))]; ring
  rw [hrew, sum_choose_sub_mul_pow_q_eq_real hq n]; ring

/-! ### 5. Expected number of lucky cars in unit Fubini rankings -/

private lemma ufrLuckyCount_real_eq_div_two_pow {n k : ℕ} (hk : k ≤ n) :
    (ufrLuckyCount n k : ℝ) = (n ! : ℝ) / 2 ^ n * ((2 : ℝ) ^ k * (k.choose (n - k) : ℝ)) := by
  rw [ufrLuckyCount_cast_eq hk,
    show (2 : ℝ) ^ n = 2 ^ (n - k) * 2 ^ k by rw [← pow_add, Nat.sub_add_cancel hk]]
  field_simp

/-- Total cardinality of `unitFubiniRankings n` expressed via `∑ k ≤ n, 2 ^ k * C(k, n - k)`. -/
theorem card_unitFubiniRankings_eq (n : ℕ) :
    ((unitFubiniRankings n).card : ℝ) =
      (n ! : ℝ) / 2 ^ n * ∑ k ∈ Finset.range (n + 1), (2 : ℝ) ^ k * (k.choose (n - k) : ℝ) := by
  have h1 := eval_one_luckyPoly (R := ℝ) (unitFubiniRankings n)
  rw [eval_luckyPoly_eq_sum_filter] at h1; rw [← h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [one_pow, mul_one, ← ufrLuckyCount_def,
    ufrLuckyCount_real_eq_div_two_pow (Nat.lt_succ_iff.mp (mem_range.mp hk))]

/-- Total lucky count over `unitFubiniRankings n` expressed via
`∑ k ≤ n, 2 ^ k * k * C(k, n - k)`. -/
theorem sum_luckyCount_unitFubiniRankings_eq (n : ℕ) :
    (∑ x ∈ unitFubiniRankings n, (luckyCount x : ℝ)) =
      (n ! : ℝ) / 2 ^ n *
        ∑ k ∈ Finset.range (n + 1), (2 : ℝ) ^ k * (k : ℝ) * (k.choose (n - k) : ℝ) := by
  have h1 := eval_derivative_one_luckyPoly (R := ℝ) (unitFubiniRankings n)
  rw [luckyPoly_unitFubiniRankings_eq_sum_ufrLuckyCount, map_sum, Polynomial.eval_finsetSum] at h1
  simp only [Polynomial.derivative_mul, Polynomial.derivative_natCast, zero_mul, zero_add,
    Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_natCast,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, one_pow, mul_one] at h1
  rw [← h1, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [ufrLuckyCount_real_eq_div_two_pow (Nat.lt_succ_iff.mp (mem_range.mp hk))]; ring

/-- Closed-form expected number of lucky cars in `unitFubiniRankings n`. -/
theorem expectedLucky_unitFubiniRankings_eq (n : ℕ) :
    expectedLucky (unitFubiniRankings n) =
      (((3 * (n : ℝ) + 1) * Real.sqrt 3 + 6 * (n : ℝ)) * (1 + Real.sqrt 3) ^ n -
        ((3 * (n : ℝ) + 1) * Real.sqrt 3 - 6 * (n : ℝ)) * (1 - Real.sqrt 3) ^ n) /
          (3 * (3 + Real.sqrt 3) * (1 + Real.sqrt 3) ^ n +
            3 * (3 - Real.sqrt 3) * (1 - Real.sqrt 3) ^ n) := by
  have hc : (n ! : ℝ) / 2 ^ n ≠ 0 := by positivity
  rw [expectedLucky_def, sum_luckyCount_unitFubiniRankings_eq, card_unitFubiniRankings_eq,
    mul_div_mul_left _ _ hc, sum_two_pow_mul_choose_div_eq]

/-- Asymptotic equivalence of `expectedLucky (unitFubiniRankings n)` as `n → ∞`. -/
theorem isEquivalent_expectedLucky_unitFubiniRankings :
    (fun n : ℕ ↦ expectedLucky (unitFubiniRankings n)) ~[atTop]
      (fun n : ℕ ↦
        (3 * (2 + Real.sqrt 3) * (n : ℝ) + Real.sqrt 3) / (3 * (3 + Real.sqrt 3))) := by
  have heq : (fun n : ℕ ↦ expectedLucky (unitFubiniRankings n)) = fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1), (2 : ℝ) ^ k * (k : ℝ) * (k.choose (n - k) : ℝ)) /
        (∑ k ∈ Finset.range (n + 1), (2 : ℝ) ^ k * (k.choose (n - k) : ℝ)) := by
    ext n; have hc : (n ! : ℝ) / 2 ^ n ≠ 0 := by positivity
    rw [expectedLucky_def, sum_luckyCount_unitFubiniRankings_eq, card_unitFubiniRankings_eq,
      mul_div_mul_left _ _ hc]
  rw [heq]; exact tendsto_sum_two_pow_mul_choose_div

/-! ### 6. Formal and analytic exponential generating functions `EGFUFR` and `corosumF` -/

/-- Formal exponential generating function of `S_{≤ 2}(n, k)`:
`[X ^ n] (X + (1/2) * X ^ 2) ^ k = k! * S_{≤ 2}(n, k) / n!`. -/
theorem coeff_pow_X_add_half_X_sq {R : Type*} [CommRing R] [Algebra ℚ R] (k n : ℕ) :
    PowerSeries.coeff n
        ((PowerSeries.X + PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) * PowerSeries.X ^ 2) ^ k) =
      algebraMap ℚ R (((k ! * stirlingSecondLeTwo n k : ℕ) : ℚ) / (n ! : ℚ)) := by
  let c : R := algebraMap ℚ R (1 / 2 : ℚ)
  have hpow : (PowerSeries.X + PowerSeries.C c * PowerSeries.X ^ 2) ^ k =
      ∑ j ∈ Finset.range (k + 1),
        PowerSeries.C (c ^ j * (k.choose j : R)) * PowerSeries.X ^ (k + j) := by
    rw [add_comm, add_pow]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hpow2 : (PowerSeries.C c * PowerSeries.X ^ 2) ^ j * PowerSeries.X ^ (k - j) =
        PowerSeries.C (c ^ j) * PowerSeries.X ^ (k + j) := by
      rw [mul_pow, ← map_pow, ← pow_mul, mul_assoc, ← pow_add,
        show 2 * j + (k - j) = k + j by omega]
    rw [hpow2, ← map_natCast PowerSeries.C, map_mul]; ring
  rw [hpow, map_sum]; simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  rw [← ufrLuckyCount_eq_factorial_mul_stirlingSecondLeTwo n k]
  by_cases hrng : k ≤ n ∧ n ≤ 2 * k
  · have hsum : (∑ j ∈ Finset.range (k + 1),
        c ^ j * (k.choose j : R) * (if n = k + j then 1 else 0)) =
        c ^ (n - k) * (k.choose (n - k) : R) := by
      rw [Finset.sum_eq_single (n - k)]
      · split_ifs <;> [simp; omega]
      · intro j _ hne; split_ifs <;> [omega; simp]
      · exact fun hm ↦ absurd (mem_range.mpr (by omega)) hm
    have hrat : ((ufrLuckyCount n k : ℚ) / (n ! : ℚ)) =
        (1 / 2 : ℚ) ^ (n - k) * (k.choose (n - k) : ℚ) := by
      rw [ufrLuckyCount_cast_eq hrng.1]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
      rw [one_div, inv_pow, mul_right_comm, mul_inv_cancel₀ (by positivity), one_mul]
    rw [hsum, hrat, map_mul, map_pow, map_natCast]
  · have hzero : (∑ j ∈ Finset.range (k + 1),
        c ^ j * (k.choose j : R) * (if n = k + j then 1 else 0)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj); split_ifs <;> [omega; simp]
    have hu : ufrLuckyCount n k = 0 := (lt_or_ge n k).elim ufrLuckyCount_eq_zero_of_lt
      fun _ ↦ ufrLuckyCount_eq_zero_of_two_mul_lt (by omega)
    rw [hzero, hu]; simp

/-- The formal bivariate exponential generating series
`∑_{n ≥ 0} (∑_{k ≤ n} f_UFR(n, k) q ^ k) X ^ n / n!` over any commutative `ℚ`-algebra `R`. -/
def ufrEgf {R : Type*} [CommRing R] [Algebra ℚ R] (q : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    ∑ k ∈ Finset.range (n + 1), algebraMap ℚ R ((ufrLuckyCount n k : ℚ) / (n ! : ℚ)) * q ^ k

/-- Definitional unfolding of `ufrEgf`. -/
theorem ufrEgf_def {R : Type*} [CommRing R] [Algebra ℚ R] (q : R) :
    ufrEgf q = PowerSeries.mk fun n ↦
      ∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ R ((ufrLuckyCount n k : ℚ) / (n ! : ℚ)) * q ^ k := by rfl

/-- Coefficient of `X ^ n` in `ufrEgf q`. -/
@[simp]
theorem coeff_ufrEgf {R : Type*} [CommRing R] [Algebra ℚ R] (q : R) (n : ℕ) :
    PowerSeries.coeff n (ufrEgf q) =
      ∑ k ∈ Finset.range (n + 1), algebraMap ℚ R ((ufrLuckyCount n k : ℚ) / (n ! : ℚ)) * q ^ k :=
  PowerSeries.coeff_mk _ _

private lemma coeff_C_mul_pow_X_add_half {R : Type*} [CommRing R] [Algebra ℚ R]
    (q : R) (k n : ℕ) :
    PowerSeries.coeff n
        ((PowerSeries.C q *
          (PowerSeries.X + PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) * PowerSeries.X ^ 2)) ^ k) =
      algebraMap ℚ R ((ufrLuckyCount n k : ℚ) / (n ! : ℚ)) * q ^ k := by
  rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul, coeff_pow_X_add_half_X_sq,
    ← ufrLuckyCount_eq_factorial_mul_stirlingSecondLeTwo n k, mul_comm (q ^ k)]

/-- **Formal bivariate EGF identity** (`EGFUFR`):
`ufrEgf q * (1 - C q * (X + (1/2) * X ^ 2)) = 1` in `R⟦X⟧`. -/
theorem ufrEgf_mul_one_sub {R : Type*} [CommRing R] [Algebra ℚ R] (q : R) :
    ufrEgf q * (1 - PowerSeries.C q *
      (PowerSeries.X + PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) * PowerSeries.X ^ 2)) =
      1 := by
  set Y : R⟦X⟧ := PowerSeries.C q *
    (PowerSeries.X + PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) * PowerSeries.X ^ 2)
  ext n
  have hFY : PowerSeries.coeff n (ufrEgf q * Y) =
      ∑ k ∈ Finset.range n, PowerSeries.coeff n (Y ^ (k + 1)) := by
    rw [PowerSeries.coeff_mul]
    have hcongr : ∀ p ∈ antidiagonal n,
        PowerSeries.coeff p.1 (ufrEgf q) * PowerSeries.coeff p.2 Y =
          (∑ k ∈ Finset.range (n + 1), PowerSeries.coeff p.1 (Y ^ k)) *
            PowerSeries.coeff p.2 Y := fun p hp ↦ by
      have hp1 : p.1 ≤ n := Nat.le.intro (mem_antidiagonal.mp hp)
      rw [coeff_ufrEgf]; congr 1
      refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hp1))
        fun k _ hkp ↦ ?_).trans
        (Finset.sum_congr rfl fun k _ ↦ (coeff_C_mul_pow_X_add_half q k p.1).symm)
      rw [ufrLuckyCount_eq_zero_of_lt (by simp only [mem_range, not_lt] at hkp; omega)]; simp
    rw [Finset.sum_congr rfl hcongr]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun k _ ↦
        (PowerSeries.coeff_mul n (Y ^ k) Y).symm.trans (by rw [← pow_succ]),
      Finset.sum_range_succ, coeff_C_mul_pow_X_add_half,
      ufrLuckyCount_eq_zero_of_lt (Nat.lt_succ_self n)]; simp
  have hF : PowerSeries.coeff n (ufrEgf q) = PowerSeries.coeff n (1 : R⟦X⟧) +
      ∑ k ∈ Finset.range n, PowerSeries.coeff n (Y ^ (k + 1)) := by
    rw [coeff_ufrEgf, Finset.sum_range_succ']
    have h0 : algebraMap ℚ R ((ufrLuckyCount n 0 : ℚ) / (n ! : ℚ)) * q ^ 0 =
        PowerSeries.coeff n (1 : R⟦X⟧) := by
      cases n with
      | zero => simp [show ufrLuckyCount 0 0 = 1 by
          rw [ufrLuckyCount_eq_factorial_div_mul_choose le_rfl]; norm_num]
      | succ m => simp [ufrLuckyCount_eq_zero_of_two_mul_lt (by omega : 2 * 0 < m + 1)]
    rw [add_comm, h0]
    exact congrArg _
      (Finset.sum_congr rfl fun k _ ↦ (coeff_C_mul_pow_X_add_half q (k + 1) n).symm)
  rw [mul_sub, mul_one, map_sub, hF, hFY, add_sub_cancel_right]

private lemma sum_ufrLuckyCount_col_complex (q z : ℂ) (k : ℕ) :
    HasSum (fun n : ℕ ↦ (ufrLuckyCount n k : ℂ) * q ^ k * z ^ n / (n ! : ℂ))
      (q ^ k * (z + z ^ 2 / 2) ^ k) := by
  have hfin : HasSum (fun n : ℕ ↦ (ufrLuckyCount n k : ℂ) * q ^ k * z ^ n / (n ! : ℂ))
      (∑ n ∈ Finset.Icc k (2 * k), (ufrLuckyCount n k : ℂ) * q ^ k * z ^ n / (n ! : ℂ)) :=
    hasSum_sum_of_ne_finset_zero fun n hn ↦ by
      simp only [mem_Icc, not_and_or, not_le] at hn
      rcases hn with h | h <;> [rw [ufrLuckyCount_eq_zero_of_lt h];
        rw [ufrLuckyCount_eq_zero_of_two_mul_lt h]] <;> simp
  refine hfin.trans_eq ?_
  have hsum_eq :
      (∑ n ∈ Finset.Icc k (2 * k), (ufrLuckyCount n k : ℂ) * q ^ k * z ^ n / (n ! : ℂ)) =
        ∑ j ∈ Finset.range (k + 1),
          q ^ k * ((z ^ 2 / 2) ^ j * z ^ (k - j) * (k.choose j : ℂ)) := by
    refine Finset.sum_bij (fun n _ ↦ n - k)
      (fun _ hn ↦ mem_range.mpr (by have := mem_Icc.mp hn; omega))
      (fun _ h₁ _ h₂ h ↦ by have := mem_Icc.mp h₁; have := mem_Icc.mp h₂; omega)
      (fun j hj ↦ ⟨k + j, mem_Icc.mpr (by have := mem_range.mp hj; omega), by omega⟩)
      fun n hn ↦ ?_
    have hn' := mem_Icc.mp hn; rw [ufrLuckyCount_cast_eq hn'.1]
    have hz_pow : z ^ (k - (n - k)) * (z ^ 2) ^ (n - k) = z ^ n := by
      rw [← pow_mul, ← pow_add, show k - (n - k) + 2 * (n - k) = n by omega]
    rw [div_pow, ← hz_pow]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  rw [hsum_eq, ← Finset.mul_sum, add_comm z (z ^ 2 / 2), add_pow]

private lemma hasSum_of_complex_re {f : ℕ → ℝ} {a : ℝ}
    (h : HasSum (fun n : ℕ ↦ (f n : ℂ)) (a : ℂ)) : HasSum f a := by
  simpa [Complex.ofReal_re] using Complex.hasSum_re h

/-- **Complex convergent double bivariate EGF** (`EGFUFR`) over `ℕ × ℕ`: whenever
`‖q‖ * (‖z‖ + ‖z‖ ^ 2 / 2) < 1`, the double series of `f_UFR(n, k) q ^ k z ^ n / n!`
converges absolutely to `1 / (1 - q * (z + z ^ 2 / 2))`. -/
theorem hasSum_ufrEgf_prod_complex {z q : ℂ} (hq : ‖q‖ * (‖z‖ + ‖z‖ ^ 2 / 2) < 1) :
    HasSum (fun p : ℕ × ℕ ↦ (ufrLuckyCount p.1 p.2 : ℂ) * q ^ p.2 * z ^ p.1 / (p.1 ! : ℂ))
      (1 / (1 - q * (z + z ^ 2 / 2))) := by
  let F : ℕ × ℕ → ℂ := fun p ↦ (ufrLuckyCount p.1 p.2 : ℂ) * q ^ p.2 * z ^ p.1 / (p.1 ! : ℂ)
  let G : ℕ × ℕ → ℝ := fun p ↦ ‖F (p.2, p.1)‖
  have hG_row : ∀ k : ℕ, HasSum (fun n : ℕ ↦ G (k, n))
      (‖q‖ ^ k * (‖z‖ + ‖z‖ ^ 2 / 2) ^ k) := fun k ↦ by
    refine hasSum_of_complex_re ?_
    have hS := sum_ufrLuckyCount_col_complex (‖q‖ : ℂ) (‖z‖ : ℂ) k
    have hlim : (‖q‖ : ℂ) ^ k * ((‖z‖ : ℂ) + (‖z‖ : ℂ) ^ 2 / 2) ^ k =
        ((‖q‖ ^ k * (‖z‖ + ‖z‖ ^ 2 / 2) ^ k : ℝ) : ℂ) := by push_cast; rfl
    rw [hlim] at hS
    refine hS.congr_fun fun n ↦ ?_
    dsimp only [G, F]
    rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow,
      Complex.norm_natCast]
    push_cast; rfl
  have habs : Summable fun k : ℕ ↦ ‖q‖ ^ k * (‖z‖ + ‖z‖ ^ 2 / 2) ^ k :=
    (hasSum_geometric_of_lt_one (mul_nonneg (norm_nonneg q) (by positivity)) hq).summable.congr
      fun k ↦ mul_pow ‖q‖ _ k
  have hG_sum : Summable G := (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr
    ⟨fun k ↦ (hG_row k).summable, habs.congr fun k ↦ ((hG_row k).tsum_eq).symm⟩
  have hnorm_lt : ‖q * (z + z ^ 2 / 2)‖ < 1 :=
    (norm_mul _ _).trans_lt <| (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans_eq
      (by rw [norm_div, norm_pow, Complex.norm_ofNat])) (norm_nonneg q)).trans_lt hq
  have hc : HasSum (fun k : ℕ ↦ q ^ k * (z + z ^ 2 / 2) ^ k) (1 / (1 - q * (z + z ^ 2 / 2))) := by
    simpa only [← mul_pow, one_div] using hasSum_geometric_of_norm_lt_one hnorm_lt
  have h1 := hG_sum.of_norm.hasSum
  rw [(h1.prod_fiberwise fun k ↦ sum_ufrLuckyCount_col_complex q z k).unique hc] at h1
  exact (Equiv.prodComm ℕ ℕ).hasSum_iff.mp h1

/-- **Complex convergent bivariate EGF** (`EGFUFR`): whenever `‖q‖ * (‖z‖ + ‖z‖ ^ 2 / 2) < 1`,
`∑_{n ≥ 0} (∑_{k ≤ n} f_UFR(n, k) q ^ k) z ^ n / n! = 1 / (1 - q * (z + z ^ 2 / 2))`. -/
theorem hasSum_ufrEgf_complex {z q : ℂ} (hq : ‖q‖ * (‖z‖ + ‖z‖ ^ 2 / 2) < 1) :
    HasSum
      (fun n : ℕ ↦
        (∑ k ∈ Finset.range (n + 1), (ufrLuckyCount n k : ℂ) * q ^ k) * z ^ n / (n ! : ℂ))
      (1 / (1 - q * (z + z ^ 2 / 2))) := by
  refine (hasSum_ufrEgf_prod_complex hq).prod_fiberwise fun n ↦ ?_
  have hfin : HasSum (fun k : ℕ ↦ (ufrLuckyCount n k : ℂ) * q ^ k * z ^ n / (n ! : ℂ))
      (∑ k ∈ Finset.range (n + 1), (ufrLuckyCount n k : ℂ) * q ^ k * z ^ n / (n ! : ℂ)) :=
    hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      rw [ufrLuckyCount_eq_zero_of_lt (by simpa [mem_range] using hk)]; simp
  refine hfin.trans_eq ?_
  simp_rw [show ∀ k : ℕ, (ufrLuckyCount n k : ℂ) * q ^ k * z ^ n / (n ! : ℂ) =
      ((ufrLuckyCount n k : ℂ) * q ^ k) * (z ^ n / (n ! : ℂ)) from fun _ ↦ by ring,
    ← Finset.sum_mul, mul_div_assoc]

/-- **Real convergent bivariate EGF** (`EGFUFR`): whenever `|q| * (|t| + |t| ^ 2 / 2) < 1`,
`∑_{n ≥ 0} (∑_{k ≤ n} f_UFR(n, k) q ^ k) t ^ n / n! = 1 / (1 - q * (t + t ^ 2 / 2))`. -/
theorem hasSum_ufrEgf_real {t q : ℝ} (hq : |q| * (|t| + |t| ^ 2 / 2) < 1) :
    HasSum
      (fun n : ℕ ↦
        (∑ k ∈ Finset.range (n + 1), (ufrLuckyCount n k : ℝ) * q ^ k) * t ^ n / (n ! : ℝ))
      (1 / (1 - q * (t + t ^ 2 / 2))) := by
  refine hasSum_of_complex_re ?_
  have hC := hasSum_ufrEgf_complex (z := (t : ℂ)) (q := (q : ℂ)) (by simpa using hq)
  push_cast; exact hC

/-- **Complex convergent EGF for `|UFR_n|`** (`corosumF`): for `‖z‖ < √3 - 1`,
`∑_{n ≥ 0} |UFR_n| z ^ n / n! = 1 / (1 - z - z ^ 2 / 2)`. -/
theorem hasSum_card_unitFubiniRankings_complex {z : ℂ} (hz : ‖z‖ < Real.sqrt 3 - 1) :
    HasSum (fun n : ℕ ↦ ((unitFubiniRankings n).card : ℂ) * z ^ n / (n ! : ℂ))
      (1 / (1 - z - z ^ 2 / 2)) := by
  have hsq : (‖z‖ + 1) ^ 2 < (Real.sqrt 3) ^ 2 :=
    pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
  rw [Real.sq_sqrt (by norm_num)] at hsq
  have hq : ‖(1 : ℂ)‖ * (‖z‖ + ‖z‖ ^ 2 / 2) < 1 := by rw [norm_one, one_mul]; linarith
  have hsum := hasSum_ufrEgf_complex (z := z) (q := 1) hq
  rw [show 1 / (1 - (1 : ℂ) * (z + z ^ 2 / 2)) = 1 / (1 - z - z ^ 2 / 2) by ring] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  have hcards : ∑ k ∈ Finset.range (n + 1), ufrLuckyCount n k = (unitFubiniRankings n).card := by
    rw [card_eq_sum_card_fiberwise fun x _ ↦
      mem_range.mpr (Nat.lt_succ_of_le (luckyCount_le x))]
    exact Finset.sum_congr rfl fun k _ ↦ ufrLuckyCount_def n k
  rw [show (∑ k ∈ Finset.range (n + 1), (ufrLuckyCount n k : ℂ) * (1 : ℂ) ^ k) =
      ((unitFubiniRankings n).card : ℂ) from by
    simpa [← Nat.cast_sum] using congrArg (Nat.cast (R := ℂ)) hcards]

/-- **Real convergent EGF for `|UFR_n|`** (`corosumF`): for `|t| < √3 - 1`,
`∑_{n ≥ 0} |UFR_n| t ^ n / n! = 1 / (1 - t - t ^ 2 / 2)`. -/
theorem hasSum_card_unitFubiniRankings_real {t : ℝ} (ht : |t| < Real.sqrt 3 - 1) :
    HasSum (fun n : ℕ ↦ ((unitFubiniRankings n).card : ℝ) * t ^ n / (n ! : ℝ))
      (1 / (1 - t - t ^ 2 / 2)) := by
  refine hasSum_of_complex_re ?_
  have hC := hasSum_card_unitFubiniRankings_complex (z := (t : ℂ)) (by simpa using ht)
  push_cast; exact hC

end Papers.arxiv_2510_27574
