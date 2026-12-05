module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Kaur and M. Rana, "Partitions with unique
   largest part and their generating functions", arXiv:2506.11447 (v1),
   https://arxiv.org/abs/2506.11447v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.Combinatorics.Enumerative.WeightedPartition
public import PaperLib.Combinatorics.Enumerative.SchurPartition.ModSix

import PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic
import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Formal $q$-Series Bridges and Mod-3/Mod-6 Equinumerosity for Integer Partitions

Formal `PowerSeries` infinite-product generating functions for distinct restricted integer
partitions (`Nat.Partition`), the formal proof of the Euler--Schur mod-3 / mod-6 equinumerosity
`dp_3(m) = p_6(m)`, and the weighted-partition bridge to `PaperLib`'s weighted partition count,
formalized under standard Lean axioms in support of `arXiv:2506.11447v1`.

## Main declarations

- `Papers.arxiv_2506_11447.hasProd_powerSeriesMk_card_restricted_inter_distincts`,
  `Papers.arxiv_2506_11447.powerSeriesMk_card_restricted_inter_distincts_eq_tprod`:
  formal infinite-product generating functions for distinct restricted partitions.
- `Papers.arxiv_2506_11447.card_restricted_mod_three_inter_distincts_eq_card_modSixOneOrFive`:
  Euler--Schur equinumerosity `dp_3(m) = p_6(m)`.
- `Papers.arxiv_2506_11447.weightedPartitionCountOn_const_one_eq_card_restricted`:
  bridge between `Combinatorics.weightedPartitionCountOn` with unit weight and `#(restricted n p)`.

## Source correspondence

Supports the formal $q$-series derivations and Euler--Schur identity in
`JIS.tex` (Section 1 introduction and Section 2 proofs of
`\label{theorem2}`, and `\label{theorem5}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_11447

open Filter Nat.Partition PaperLib.Nat.Partition
open scoped BigOperators Finset Topology PowerSeries PowerSeries.WithPiTopology

/-! ### Formal `PowerSeries` and Schur/Euler Mod-3/Mod-6 Equinumerosity -/

/-- Formal infinite-product generating function for partitions of `n` into distinct parts
satisfying a predicate `p`. -/
theorem hasProd_powerSeriesMk_card_restricted_inter_distincts
    (R : Type*) [CommSemiring R] [TopologicalSpace R] [T2Space R]
    (p : ℕ → Prop) [DecidablePred p] :
    HasProd (fun i ↦ if p (i + 1) then 1 + (PowerSeries.X : R⟦X⟧) ^ (i + 1) else 1)
      (PowerSeries.mk fun n ↦ (#(restricted n p ∩ distincts n) : R)) := by
  convert hasProd_genFun (fun i c ↦ if p i ∧ c = 1 then (1 : R) else 0) using 1
  · ext1 i
    have htsum :
        (∑' j : ℕ, (if p (i + 1) ∧ j + 1 = 1 then (1 : R) else 0) •
            (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * (j + 1))) =
          if p (i + 1) then (PowerSeries.X : R⟦X⟧) ^ (i + 1) else 0 := by
      rw [tsum_eq_single 0]
      · simp
      · intro j hj; simp [hj]
    rw [htsum]
    split_ifs <;> simp
  · ext n
    rw [coeff_genFun, PowerSeries.coeff_mk]
    have hcard : (#(restricted n p ∩ distincts n) : R) =
        ∑ x : n.Partition, if (∀ i ∈ x.parts, p i) ∧ x.parts.Nodup then (1 : R) else 0 := by
      rw [Finset.sum_boole]
      congr 2
      ext x
      simp [restricted, distincts]
    rw [hcard]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finsupp.prod]
    simp only [Multiset.toFinsupp_support, Multiset.toFinsupp_apply]
    split_ifs with hx
    · symm
      refine Finset.prod_eq_one fun i hi ↦ ?_
      rw [Multiset.mem_toFinset] at hi
      have hcnt : x.parts.count i = 1 :=
        Nat.le_antisymm (Multiset.nodup_iff_count_le_one.mp hx.2 i)
          (Multiset.count_pos.mpr hi)
      simp [hx.1 i hi, hcnt]
    · symm
      have hex : ∃ i ∈ x.parts.toFinset, ¬ (p i ∧ x.parts.count i = 1) := by
        by_contra h
        push Not at h
        apply hx
        refine ⟨fun i hi ↦ (h i (Multiset.mem_toFinset.mpr hi)).1,
          Multiset.nodup_iff_count_le_one.mpr fun i ↦ ?_⟩
        by_cases hi : i ∈ x.parts
        · exact (h i (Multiset.mem_toFinset.mpr hi)).2.le
        · rw [Multiset.count_eq_zero.mpr hi]; exact Nat.zero_le 1
      obtain ⟨i, hi, hni⟩ := hex
      exact Finset.prod_eq_zero hi (by simp [hni])

/-- Infinite `tprod` form of the generating function for partitions into distinct parts satisfying
a predicate `p`. -/
theorem powerSeriesMk_card_restricted_inter_distincts_eq_tprod
    (R : Type*) [CommSemiring R] [TopologicalSpace R] [T2Space R]
    (p : ℕ → Prop) [DecidablePred p] :
    (PowerSeries.mk fun n ↦ (#(restricted n p ∩ distincts n) : R)) =
      ∏' i : ℕ, if p (i + 1) then 1 + (PowerSeries.X : R⟦X⟧) ^ (i + 1) else 1 :=
  (hasProd_powerSeriesMk_card_restricted_inter_distincts R p).tprod_eq.symm

private lemma dvd_one_add_X_pow_step {R : Type*} [CommRing R] (c b : ℕ) (hc : c ≠ 0) :
    ∀ d, ∃ B, ∀ i, B ≤ i →
      (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ 1 + PowerSeries.X ^ (c * i + b) - 1 :=
  fun d ↦ ⟨d + 1, fun i hi ↦ by
    have := Nat.le_mul_of_pos_left i (Nat.pos_of_ne_zero hc)
    rw [add_sub_cancel_left]; exact pow_dvd_pow _ (by omega)⟩

private lemma dvd_one_sub_X_pow_step {R : Type*} [CommRing R] (c b : ℕ) (hc : c ≠ 0) :
    ∀ d, ∃ B, ∀ i, B ≤ i →
      (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ 1 - PowerSeries.X ^ (c * i + b) - 1 :=
  fun d ↦ ⟨d + 1, fun i hi ↦ by
    have := Nat.le_mul_of_pos_left i (Nat.pos_of_ne_zero hc)
    rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow _ (by omega))⟩

private lemma dvd_tsum_X_pow_step {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [T2Space R] (c b : ℕ) (hc : c ≠ 0) (hb : 0 < b) :
    ∀ d, ∃ B, ∀ i, B ≤ i →
      (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣
        (∑' j : ℕ, PowerSeries.X ^ ((c * i + b) * j)) - 1 :=
  fun d ↦ ⟨d + 1, fun i hi ↦ by
    have hle : d + 1 ≤ c * i + b := by
      have := Nat.le_mul_of_pos_left i (Nat.pos_of_ne_zero hc); omega
    have hcb : c * i + b ≠ 0 := by omega
    have hmul : (∑' j : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((c * i + b) * j)) *
        (1 - (PowerSeries.X : R⟦X⟧) ^ (c * i + b)) = 1 := by
      simp_rw [pow_mul]
      exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero
        (by rw [map_pow, PowerSeries.constantCoeff_X, zero_pow hcb])
    rw [mul_sub, mul_one, sub_eq_iff_eq_add] at hmul
    rw [hmul, add_sub_cancel_left]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ hle) _⟩

/-- Equinumerosity of partitions of `m` into distinct parts congruent to `1` or `2` modulo `3`
and partitions of `m` into parts congruent to `1` or `5` modulo `6` (`dp_3(m) = p_6(m)`). -/
theorem card_restricted_mod_three_inter_distincts_eq_card_modSixOneOrFive (m : ℕ) :
    #(restricted m (fun x ↦ x % 3 = 1 ∨ x % 3 = 2) ∩ distincts m) = #(modSixOneOrFive m) := by
  let instTopInt : TopologicalSpace ℤ := ⊥
  have instDiscInt : DiscreteTopology ℤ := ⟨rfl⟩
  let L : ℤ⟦X⟧ := PowerSeries.mk fun n ↦
    (#(restricted n (fun x ↦ x % 3 = 1 ∨ x % 3 = 2) ∩ distincts n) : ℤ)
  let R : ℤ⟦X⟧ := PowerSeries.mk fun n ↦ (#(modSixOneOrFive n) : ℤ)
  have hL_prod :
      L = (∏' k : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (3 * k + 1))) *
        (∏' k : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (3 * k + 2))) := by
    dsimp only [L]
    rw [powerSeriesMk_card_restricted_inter_distincts_eq_tprod ℤ
      (fun x ↦ x % 3 = 1 ∨ x % 3 = 2)]
    have hg : ∀ d, ∃ B, ∀ i, B ≤ i →
        (PowerSeries.X : ℤ⟦X⟧) ^ (d + 1) ∣
          (if (i + 1) % 3 = 1 ∨ (i + 1) % 3 = 2 then 1 + PowerSeries.X ^ (i + 1) else 1) - 1 :=
      fun d ↦ ⟨d + 1, fun i hi ↦ by
        split_ifs
        · rw [add_sub_cancel_left]; exact pow_dvd_pow _ (by omega)
        · simp⟩
    rw [PowerSeries.tprod_eq_prod_range_tprod_mul_add (NeZero.ne 3) hg,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
    have h0 : (∏' k : ℕ, if (3 * k + 0 + 1) % 3 = 1 ∨ (3 * k + 0 + 1) % 3 = 2 then
        1 + (PowerSeries.X : ℤ⟦X⟧) ^ (3 * k + 0 + 1) else 1) =
        ∏' k : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (3 * k + 1)) :=
      tprod_congr fun k ↦ by split_ifs with h <;> [simp; omega]
    have h1 : (∏' k : ℕ, if (3 * k + 1 + 1) % 3 = 1 ∨ (3 * k + 1 + 1) % 3 = 2 then
        1 + (PowerSeries.X : ℤ⟦X⟧) ^ (3 * k + 1 + 1) else 1) =
        ∏' k : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (3 * k + 2)) :=
      tprod_congr fun k ↦ by split_ifs with h <;> [rfl; omega]
    have h2 : (∏' k : ℕ, if (3 * k + 2 + 1) % 3 = 1 ∨ (3 * k + 2 + 1) % 3 = 2 then
        1 + (PowerSeries.X : ℤ⟦X⟧) ^ (3 * k + 2 + 1) else 1) = (1 : ℤ⟦X⟧) := by
      have hcon : (fun k : ℕ ↦ if (3 * k + 2 + 1) % 3 = 1 ∨ (3 * k + 2 + 1) % 3 = 2 then
          1 + (PowerSeries.X : ℤ⟦X⟧) ^ (3 * k + 2 + 1) else 1) = fun _ ↦ 1 := by
        funext k; split_ifs with h <;> [omega; rfl]
      rw [hcon, tprod_one]
    rw [h0, h1, h2, mul_one]
  let P1 : ℤ⟦X⟧ := ∏' k : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (3 * k + 1))
  let P2 : ℤ⟦X⟧ := ∏' k : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (3 * k + 2))
  let P3 : ℤ⟦X⟧ := ∏' k : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (3 * k + 3))
  let Q1 : ℤ⟦X⟧ := ∏' k : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (6 * k + 1))
  let Q3 : ℤ⟦X⟧ := ∏' k : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (6 * k + 3))
  let Q5 : ℤ⟦X⟧ := ∏' k : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (6 * k + 5))
  have hP_all : P1 * P2 * P3 = ∏' n : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (n + 1)) := by
    have hsplit := PowerSeries.tprod_eq_prod_range_tprod_mul_add (R := ℤ) (NeZero.ne 3)
      (g := fun i : ℕ ↦ 1 + (PowerSeries.X : ℤ⟦X⟧) ^ (i + 1))
      (by simpa only [one_mul] using dvd_one_add_X_pow_step (R := ℤ) 1 1 one_ne_zero)
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at hsplit
    rw [hsplit]
  have hQ_all : Q1 * Q3 * Q5 = ∏' n : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * n + 1)) := by
    have hsplit := PowerSeries.tprod_eq_prod_range_tprod_mul_add (R := ℤ) (NeZero.ne 3)
      (g := fun i : ℕ ↦ 1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * i + 1))
      (dvd_one_sub_X_pow_step (R := ℤ) 2 1 two_ne_zero)
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at hsplit
    rw [hsplit]
    congr 1
    · congr 1
      · exact tprod_congr fun k ↦ by congr 2; omega
      · exact tprod_congr fun k ↦ by congr 2; omega
    · exact tprod_congr fun k ↦ by congr 2; omega
  have hP3Q3 : P3 * Q3 = 1 := by
    have heuler := congrArg (PowerSeries.expand 3 (NeZero.ne 3))
      (PowerSeries.tprod_one_add_succ_mul_tprod_one_sub_odd (R := ℤ))
    have hm_add : Multipliable fun n : ℕ ↦ (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (n + 1)) :=
      (PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
        (fun d ↦ Finset.range (d + 1)) fun d i hi ↦ by
          rw [Finset.mem_range, not_lt] at hi
          rw [add_sub_cancel_left]; exact pow_dvd_pow _ (by omega)).multipliable
    have hm_sub : Multipliable fun n : ℕ ↦ (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * n + 1)) :=
      (PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
        (fun d ↦ Finset.range (d + 1)) fun d i hi ↦ by
          rw [Finset.mem_range, not_lt] at hi
          rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow _ (by omega))).multipliable
    rw [map_mul, map_one, PowerSeries.expand_tprod hm_add,
      PowerSeries.expand_tprod hm_sub] at heuler
    have hP3_eq : (∏' n : ℕ, PowerSeries.expand 3 (NeZero.ne 3)
        (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (n + 1))) = P3 :=
      tprod_congr fun k ↦ by
        rw [map_add, map_one, map_pow, PowerSeries.expand_X, ← pow_mul,
          show 3 * (k + 1) = 3 * k + 3 by omega]
    have hQ3_eq : (∏' n : ℕ, PowerSeries.expand 3 (NeZero.ne 3)
        (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * n + 1))) = Q3 :=
      tprod_congr fun k ↦ by
        rw [map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul,
          show 3 * (2 * k + 1) = 6 * k + 3 by omega]
    rwa [hP3_eq, hQ3_eq] at heuler
  have hL_inv : L * (Q1 * Q5) = 1 := by
    calc L * (Q1 * Q5)
        = (P1 * P2) * (Q1 * Q5) * (P3 * Q3) := by rw [hL_prod, hP3Q3, mul_one]
      _ = (P1 * P2 * P3) * (Q1 * Q3 * Q5) := by ring
      _ = 1 := by rw [hP_all, hQ_all]; exact PowerSeries.tprod_one_add_succ_mul_tprod_one_sub_odd
  let R1 : ℤ⟦X⟧ := ∏' k : ℕ, (∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((6 * k + 1) * j))
  let R5 : ℤ⟦X⟧ := ∏' k : ℕ, (∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((6 * k + 5) * j))
  have hR_prod : R = R1 * R5 := by
    dsimp only [R]
    simp_rw [modSixOneOrFive_eq_restricted]
    rw [powerSeriesMk_card_restricted_eq_tprod ℤ (fun c ↦ c % 6 = 1 ∨ c % 6 = 5)]
    have hg : ∀ d, ∃ B, ∀ i, B ≤ i →
        (PowerSeries.X : ℤ⟦X⟧) ^ (d + 1) ∣
          (if (i + 1) % 6 = 1 ∨ (i + 1) % 6 = 5 then
            ∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * j) else 1) - 1 := by
      intro d
      obtain ⟨B, hB⟩ := dvd_tsum_X_pow_step (R := ℤ) 1 1 one_ne_zero zero_lt_one d
      refine ⟨B, fun i hi ↦ ?_⟩
      split_ifs
      · simpa only [one_mul] using hB i hi
      · simp
    rw [PowerSeries.tprod_eq_prod_range_tprod_mul_add (NeZero.ne 6) hg]
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
    have hfac : ∀ r ∈ ({1, 2, 3, 5} : Finset ℕ),
        (∏' k : ℕ, if (6 * k + r + 1) % 6 = 1 ∨ (6 * k + r + 1) % 6 = 5 then
          ∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((6 * k + r + 1) * j) else 1) = (1 : ℤ⟦X⟧) := by
      intro r hr
      have hcon : (fun k : ℕ ↦ if (6 * k + r + 1) % 6 = 1 ∨ (6 * k + r + 1) % 6 = 5 then
          ∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((6 * k + r + 1) * j) else 1) = fun _ ↦ 1 := by
        funext k
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> split_ifs with h <;> first | omega | rfl
      rw [hcon, tprod_one]
    have h0 : (∏' k : ℕ, if (6 * k + 0 + 1) % 6 = 1 ∨ (6 * k + 0 + 1) % 6 = 5 then
        ∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((6 * k + 0 + 1) * j) else 1) = R1 :=
      tprod_congr fun k ↦ by split_ifs with h <;> [simp; omega]
    have h4 : (∏' k : ℕ, if (6 * k + 4 + 1) % 6 = 1 ∨ (6 * k + 4 + 1) % 6 = 5 then
        ∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((6 * k + 4 + 1) * j) else 1) = R5 :=
      tprod_congr fun k ↦ by split_ifs with h <;> [rfl; omega]
    rw [h0, h4, hfac 1 (by decide), hfac 2 (by decide), hfac 3 (by decide), hfac 5 (by decide)]
    ring
  have hR1Q1 : R1 * Q1 = 1 := by
    dsimp only [R1, Q1]
    rw [PowerSeries.tprod_mul_tprod
      (dvd_tsum_X_pow_step (R := ℤ) 6 1 (by decide) (by decide))
      (dvd_one_sub_X_pow_step (R := ℤ) 6 1 (by decide))]
    have hcon : (fun k : ℕ ↦ (∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((6 * k + 1) * j)) *
        (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (6 * k + 1))) = fun _ ↦ 1 := by
      funext k
      simp_rw [pow_mul]
      exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero
        (by rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)])
    rw [hcon, tprod_one]
  have hR5Q5 : R5 * Q5 = 1 := by
    dsimp only [R5, Q5]
    rw [PowerSeries.tprod_mul_tprod
      (dvd_tsum_X_pow_step (R := ℤ) 6 5 (by decide) (by decide))
      (dvd_one_sub_X_pow_step (R := ℤ) 6 5 (by decide))]
    have hcon : (fun k : ℕ ↦ (∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((6 * k + 5) * j)) *
        (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (6 * k + 5))) = fun _ ↦ 1 := by
      funext k
      simp_rw [pow_mul]
      exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero
        (by rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega)])
    rw [hcon, tprod_one]
  have hR_inv : R * (Q1 * Q5) = 1 := by
    calc R * (Q1 * Q5) = (R1 * Q1) * (R5 * Q5) := by rw [hR_prod]; ring
      _ = 1 := by rw [hR1Q1, hR5Q5, mul_one]
  have hLR : L = R := by
    calc L = L * (R * (Q1 * Q5)) := by rw [hR_inv, mul_one]
      _ = R * (L * (Q1 * Q5)) := by ring
      _ = R := by rw [hL_inv, mul_one]
  have hcoeff := congrArg (PowerSeries.coeff m) hLR
  simp only [L, R, PowerSeries.coeff_mk] at hcoeff
  exact Nat.cast_injective (R := ℤ) hcoeff

/-- Restricting constant weight `1` to `{k | 1 ≤ k ∧ p k}` recovers `#(restricted n p)`. -/
theorem weightedPartitionCountOn_const_one_eq_card_restricted
    (p : ℕ → Prop) [DecidablePred p] (n : ℕ) :
    Combinatorics.weightedPartitionCountOn {k : ℕ | 1 ≤ k ∧ p k} (fun _ ↦ 1) n =
      #(restricted n p) := by
  let instTopInt : TopologicalSpace ℤ := ⊥
  have instDiscInt : DiscreteTopology ℤ := ⟨rfl⟩
  let S : Set ℕ := {k : ℕ | 1 ≤ k ∧ p k}
  have h1 := PowerSeries.hasProd_weightedPartitionSeries (R := ℤ) (S.indicator (fun _ ↦ 1))
  have h2 := hasProd_powerSeriesMk_card_restricted ℤ p
  have hterm :
      (fun i : ℕ ↦ if p (i + 1) then ∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * j) else 1) =
        fun m : ℕ ↦
          (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ ^
            (S.indicator (fun _ ↦ 1) (m + 1)) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
    ext1 m
    by_cases hm : p (m + 1)
    · have hmem : m + 1 ∈ S := ⟨Nat.succ_pos m, hm⟩
      simp only [hm, ↓reduceIte, Set.indicator_of_mem hmem, pow_one]
      have hmul : (∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((m + 1) * j)) *
          ((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) = 1 := by
        rw [PowerSeries.val_oneSubXPowUnit]; simp_rw [pow_mul]
        exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
      calc (∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((m + 1) * j))
          = (∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((m + 1) * j)) *
              (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) *
                (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)) := by
              rw [Units.mul_inv, mul_one]
        _ = (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
              rw [← mul_assoc, hmul, one_mul]
    · have hnmem : m + 1 ∉ S := fun h ↦ hm h.2
      simp only [hm, ↓reduceIte, Set.indicator_of_notMem hnmem, pow_zero, Units.val_one]
  rw [hterm] at h2
  have heq := h1.unique h2
  have hcoeff := congrArg (PowerSeries.coeff n) heq
  rw [PowerSeries.coeff_weightedPartitionSeries, PowerSeries.coeff_mk] at hcoeff
  rw [Combinatorics.weightedPartitionCountOn_def]
  exact Nat.cast_injective (R := ℤ) hcoeff

end Papers.arxiv_2506_11447
