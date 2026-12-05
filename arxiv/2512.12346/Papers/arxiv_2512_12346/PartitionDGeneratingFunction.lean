module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Aritram Dhar, "On
   Glaisher's Partition Theorem", arXiv:2512.12346, https://arxiv.org/abs/2512.12346. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2512_12346.Partitions

import TauCeti.RingTheory.PowerSeries.PiTopology

/-!
# Generating Function for D_m(n)

This module formalizes the formal power series generating function for
`glaisherD` in `ℤ⟦X⟧` and concrete small evaluations of `glaisherD 3` and `glaisherD 4 2` from
George E. Andrews and Aritram Dhar, *On Glaisher's Partition Theorem* (`arXiv:2512.12346v3`).

## Main declarations

* `glaisherD_eq_sum_range_coeff`, `hasSum_glaisherD_powerSeries`, `summable_glaisherD_powerSeries`,
  `powerSeries_glaisherD_eq`, `powerSeries_glaisherD_eq_geom`: generating series of `glaisherD m`
  in `ℤ⟦X⟧`.
* `glaisherD_three_two`, `glaisherD_three_three`, `glaisherD_three_four`, `glaisherD_four_two`:
  concrete generating-function evaluations.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_12346

open Finset
open scoped PowerSeries PowerSeries.WithPiTopology

private def dRemFinset (m j k : ℕ) : Finset k.Partition :=
  (Nat.Partition.countRestricted k m).filter fun p ↦ ∀ x ∈ p.parts, j < x

private theorem hasProd_one_sub_X_pow_shift (c : ℕ) (hc : 1 ≤ c) (j : ℕ) :
    HasProd (fun i : ℕ ↦ (1 : ℤ⟦X⟧) - (PowerSeries.X : ℤ⟦X⟧) ^ (c * (j + 1 + i)))
      (PowerSeries.mk fun d ↦ PowerSeries.coeff d
        (∏ i ∈ Finset.range (d + 1),
          ((1 : ℤ⟦X⟧) - (PowerSeries.X : ℤ⟦X⟧) ^ (c * (j + 1 + i))))) := by
  refine PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (fun d ↦ Finset.range (d + 1)) fun d i hi ↦ ?_
  rw [Finset.mem_range, not_lt] at hi
  rw [sub_sub_cancel_left, dvd_neg]
  exact pow_dvd_pow _ (le_trans (by omega : d + 1 ≤ j + 1 + i) (Nat.le_mul_of_pos_left _ hc))

private theorem tsum_lt_geom_act {m : ℕ} (hm : 1 ≤ m) (s : ℕ) :
    (1 : ℤ⟦X⟧) + ∑' c : ℕ,
        (if c + 1 < m then (1 : ℤ) else 0) • (PowerSeries.X : ℤ⟦X⟧) ^ (s * (c + 1)) =
      ∑ r ∈ Finset.range m, (PowerSeries.X : ℤ⟦X⟧) ^ (s * r) := by
  rw [Finset.sum_range_eq_add_Ico _ hm, Finset.sum_Ico_eq_sum_range, mul_zero, pow_zero]
  congr 1
  rw [tsum_eq_sum (s := Finset.range (m - 1))]
  · refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hcm : c + 1 < m := by
      rw [Finset.mem_range] at hc
      omega
    simp [hcm, add_comm 1 c]
  · intro c hc
    have hncm : ¬ c + 1 < m := by
      rw [Finset.mem_range, not_lt] at hc
      omega
    simp [hncm]

private theorem hasProd_dRemFinset_geom {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    HasProd (fun i : ℕ ↦ ∑ r ∈ Finset.range m, (PowerSeries.X : ℤ⟦X⟧) ^ ((j + 1 + i) * r))
      (PowerSeries.mk fun k ↦ (#(dRemFinset m j k) : ℤ)) := by
  let f : ℕ → ℕ → ℤ := fun i c ↦ if j < i ∧ c < m then 1 else 0
  have hgen : (PowerSeries.mk fun k ↦ (#(dRemFinset m j k) : ℤ)) = Nat.Partition.genFun f := by
    ext k
    simp only [PowerSeries.coeff_mk, Nat.Partition.coeff_genFun, dRemFinset,
      Nat.Partition.countRestricted, Finset.filter_filter, Finset.card_filter,
      Finsupp.prod, Multiset.toFinsupp_support, Multiset.toFinsupp_apply]
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [f, Finset.prod_boole, forall_and, and_comm]
  rw [hgen]
  let F : ℕ → ℤ⟦X⟧ := fun i ↦
    1 + ∑' c : ℕ, f (i + 1) (c + 1) • (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * (c + 1))
  have hp : HasProd (fun i : ℕ ↦ F (j + i)) (Nat.Partition.genFun f) := by
    refine ((add_right_injective j).hasProd_iff ?_).mpr (Nat.Partition.hasProd_genFun f)
    intro a ha
    have halt : a < j := by
      by_contra hge
      exact ha ⟨a - j, Nat.add_sub_of_le (Nat.le_of_not_lt hge)⟩
    have hf0 : ∀ c : ℕ, f (a + 1) (c + 1) = 0 := fun _ ↦ by
      have hnot : ¬ j < a + 1 := by omega
      simp [f, hnot]
    simp [hf0, PowerSeries.smul_eq_C_mul]
  have hfun : (fun i : ℕ ↦ F (j + i)) =
      fun i : ℕ ↦ ∑ r ∈ Finset.range m, (PowerSeries.X : ℤ⟦X⟧) ^ ((j + 1 + i) * r) := by
    ext1 i
    have hgt : j < j + 1 + i := by omega
    have hshift : j + i + 1 = j + 1 + i := by omega
    simp only [F, hshift, f, hgt, true_and]
    exact tsum_lt_geom_act hm (j + 1 + i)
  rwa [hfun] at hp

private theorem tprod_dRemFinset_eq_invOfUnit {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    (PowerSeries.mk fun k ↦ (#(dRemFinset m j k) : ℤ)) =
      (∏' i : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (m * (j + 1 + i)))) *
        PowerSeries.invOfUnit (∏' i : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (j + 1 + i))) 1 := by
  have hp_geom := hasProd_dRemFinset_geom hm j
  have hp1 := hasProd_one_sub_X_pow_shift 1 le_rfl j
  simp only [one_mul] at hp1
  have hconst : PowerSeries.constantCoeff
      (∏' i : ℕ, ((1 : ℤ⟦X⟧) - (PowerSeries.X : ℤ⟦X⟧) ^ (j + 1 + i))) = 1 := by
    rw [hp1.tprod_eq, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
      Finset.range_one, Finset.prod_singleton, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), sub_zero]
  have hmul : (∏' i : ℕ, ∑ r ∈ Finset.range m, (PowerSeries.X : ℤ⟦X⟧) ^ ((j + 1 + i) * r)) *
      (∏' i : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (j + 1 + i))) =
      ∏' i : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (m * (j + 1 + i))) := by
    rw [← hp_geom.multipliable.tprod_mul hp1.multipliable]
    refine tprod_congr fun i ↦ ?_
    have hpow : ∑ r ∈ Finset.range m, (PowerSeries.X : ℤ⟦X⟧) ^ ((j + 1 + i) * r) =
        ∑ r ∈ Finset.range m, ((PowerSeries.X : ℤ⟦X⟧) ^ (j + 1 + i)) ^ r :=
      Finset.sum_congr rfl fun r _ ↦ by rw [pow_mul]
    rw [hpow, geom_sum_mul_neg, ← pow_mul, mul_comm (j + 1 + i) m]
  rw [← hp_geom.tprod_eq, ← hmul, mul_assoc,
    PowerSeries.mul_invOfUnit _ 1 (by simpa using hconst), mul_one]

private theorem hasSum_powerSeries_of_range_coeff {m : ℕ} (hm : 2 ≤ m)
    (F : ℕ → ℤ⟦X⟧) (c : ℕ → ℤ) (hdvd : ∀ j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ (m * j) ∣ F j)
    (hsum : ∀ d : ℕ, c d = ∑ j ∈ Finset.range (d / m + 1), PowerSeries.coeff d (F j)) :
    HasSum F (PowerSeries.mk c) := by
  rw [HasSum, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  refine fun d ↦ tendsto_atTop_of_eventually_const (i₀ := Finset.range (d / m + 1)) fun s hs ↦ ?_
  rw [PowerSeries.coeff_mk, map_sum, hsum d]
  refine (Finset.sum_subset hs fun j _ hj ↦ ?_).symm
  rw [Finset.mem_range, not_lt] at hj
  have hgt : d + 1 ≤ m * j := by
    have hdiv := Nat.div_add_mod d m
    have hmod := Nat.mod_lt d (Nat.zero_lt_of_lt hm)
    have hmul := Nat.mul_le_mul_left m hj
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  exact (PowerSeries.X_pow_dvd_iff.mp ((pow_dvd_pow _ hgt).trans (hdvd j))) d (Nat.lt_succ_self d)

/-- Degree-`d` finite sum truncation of the generating series of `glaisherD m` in `ℤ⟦X⟧`. -/
theorem glaisherD_eq_sum_range_coeff {m : ℕ} (hm : 2 ≤ m) (d : ℕ) :
    (glaisherD m d : ℤ) = ∑ j ∈ Finset.range (d / m + 1), PowerSeries.coeff d
      ((PowerSeries.X : ℤ⟦X⟧) ^ (m * j) *
        (∏' i : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (m * (j + 1 + i)))) *
        PowerSeries.invOfUnit (∏' i : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (j + 1 + i))) 1) := by
  have hm₁ : 1 ≤ m := by omega
  rw [glaisherD_eq_sum_range hm₁ d, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hmj : m * j ≤ d := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (Nat.zero_lt_of_lt hm)).mp
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  rw [mul_assoc, ← tprod_dRemFinset_eq_invOfUnit hm₁ j, PowerSeries.coeff_X_pow_mul']
  simp [hmj, dRemFinset]

/-- `HasSum` form of the formal power series generating function for `glaisherD m` in `ℤ⟦X⟧`. -/
theorem hasSum_glaisherD_powerSeries {m : ℕ} (hm : 2 ≤ m) :
    HasSum (fun j : ℕ ↦ (PowerSeries.X : ℤ⟦X⟧) ^ (m * j) *
        (∏' i : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (m * (j + 1 + i)))) *
        PowerSeries.invOfUnit (∏' i : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (j + 1 + i))) 1)
      (PowerSeries.mk fun n ↦ (glaisherD m n : ℤ)) :=
  hasSum_powerSeries_of_range_coeff hm _ _
    (fun _ ↦ dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (glaisherD_eq_sum_range_coeff hm)

/-- Summability of the formal power series summands for `glaisherD m` in `ℤ⟦X⟧`. -/
theorem summable_glaisherD_powerSeries {m : ℕ} (hm : 2 ≤ m) :
    Summable fun j : ℕ ↦ (PowerSeries.X : ℤ⟦X⟧) ^ (m * j) *
      (∏' i : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (m * (j + 1 + i)))) *
      PowerSeries.invOfUnit (∏' i : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (j + 1 + i))) 1 :=
  (hasSum_glaisherD_powerSeries hm).summable

/-- Formal power series generating function for `glaisherD m` in `ℤ⟦X⟧` ($m \ge 2$). -/
theorem powerSeries_glaisherD_eq {m : ℕ} (hm : 2 ≤ m) :
    (PowerSeries.mk fun n ↦ (glaisherD m n : ℤ)) = ∑' j : ℕ,
      (PowerSeries.X : ℤ⟦X⟧) ^ (m * j) *
        (∏' i : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (m * (j + 1 + i)))) *
        PowerSeries.invOfUnit (∏' i : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (j + 1 + i))) 1 :=
  (hasSum_glaisherD_powerSeries hm).tsum_eq.symm

/-- Geometric-sum infinite-product form of the generating function for `glaisherD m` in `ℤ⟦X⟧`. -/
theorem powerSeries_glaisherD_eq_geom {m : ℕ} (hm : 2 ≤ m) :
    (PowerSeries.mk fun n ↦ (glaisherD m n : ℤ)) = ∑' j : ℕ,
      (PowerSeries.X : ℤ⟦X⟧) ^ (m * j) *
        ∏' i : ℕ, ∑ r ∈ Finset.range m, (PowerSeries.X : ℤ⟦X⟧) ^ ((j + 1 + i) * r) := by
  rw [powerSeries_glaisherD_eq hm]
  refine tsum_congr fun j ↦ ?_
  have hm₁ : 1 ≤ m := by omega
  rw [mul_assoc, ← tprod_dRemFinset_eq_invOfUnit hm₁ j, (hasProd_dRemFinset_geom hm₁ j).tprod_eq]

private theorem card_dRemFinset_three_eq {j k v : ℕ}
    (h : PowerSeries.coeff k (∏ i ∈ Finset.range k, ∑ r ∈ Finset.range 3,
      (PowerSeries.X : ℤ⟦X⟧) ^ ((j + 1 + i) * r)) = v) :
    #(dRemFinset 3 j k) = v := by
  have hp₁ := hasProd_dRemFinset_geom (m := 3) (by omega) j
  have hp₂ : HasProd
      (fun i : ℕ ↦ ∑ r ∈ Finset.range 3, (PowerSeries.X : ℤ⟦X⟧) ^ ((j + 1 + i) * r))
      (PowerSeries.mk fun d ↦ PowerSeries.coeff d
        (∏ i ∈ Finset.range d, ∑ r ∈ Finset.range 3,
          (PowerSeries.X : ℤ⟦X⟧) ^ ((j + 1 + i) * r))) := by
    refine PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range d)
      fun d i hi ↦ ?_
    rw [Finset.mem_range, not_lt] at hi
    rw [Finset.sum_range_eq_add_Ico _ (by omega), mul_zero, pow_zero, add_sub_cancel_left]
    exact Finset.dvd_sum fun r hr ↦ pow_dvd_pow _ (le_trans (by omega : d + 1 ≤ j + 1 + i)
      (Nat.le_mul_of_pos_right _ (Finset.mem_Ico.mp hr).1))
  have hc : (#(dRemFinset 3 j k) : ℤ) = v := by
    simpa [h] using congrArg (PowerSeries.coeff k) (hp₁.unique hp₂)
  exact_mod_cast hc

@[simp, grind =]
theorem glaisherD_three_two : glaisherD 3 2 = 2 := by
  rw [glaisherD_eq_sum_range (by omega) 2, show 2 / 3 + 1 = 1 from rfl, Finset.range_one,
    Finset.sum_singleton]
  exact card_dRemFinset_three_eq (j := 0) (k := 2) (by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, Finset.sum_range_succ,
      Finset.sum_range_zero]
    ring_nf
    simp [PowerSeries.coeff_X])

@[simp, grind =]
theorem glaisherD_three_three : glaisherD 3 3 = 3 := by
  rw [glaisherD_eq_sum_range (by omega) 3, show 3 / 3 + 1 = 2 from rfl, Finset.sum_range_succ,
    Finset.range_one, Finset.sum_singleton]
  have h₀ : #(dRemFinset 3 0 3) = 2 := card_dRemFinset_three_eq (by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, Finset.sum_range_succ,
      Finset.sum_range_zero]
    ring_nf
    simp [PowerSeries.coeff_X])
  exact congrArg₂ (· + ·) h₀ (card_dRemFinset_three_eq (v := 1) (by simp))

@[simp, grind =]
theorem glaisherD_three_four : glaisherD 3 4 = 4 := by
  rw [glaisherD_eq_sum_range (by omega) 4, show 4 / 3 + 1 = 2 from rfl, Finset.sum_range_succ,
    Finset.range_one, Finset.sum_singleton]
  have h₀ : #(dRemFinset 3 0 4) = 4 := card_dRemFinset_three_eq (by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, Finset.sum_range_succ,
      Finset.sum_range_zero]
    ring_nf
    simp [PowerSeries.coeff_X])
  have h₁ : #(dRemFinset 3 1 1) = 0 := card_dRemFinset_three_eq (by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, Finset.sum_range_succ,
      Finset.sum_range_zero]
    ring_nf
    simp)
  exact congrArg₂ (· + ·) h₀ h₁

@[simp, grind =]
theorem glaisherD_four_two : glaisherD 4 2 = 2 := by
  rw [glaisherD_eq_sum_range (by omega) 2, show 2 / 4 + 1 = 1 from rfl, Finset.range_one,
    Finset.sum_singleton]
  have hp₁ := hasProd_dRemFinset_geom (m := 4) (by omega) 0
  have hp₂ : HasProd
      (fun i : ℕ ↦ ∑ r ∈ Finset.range 4, (PowerSeries.X : ℤ⟦X⟧) ^ ((0 + 1 + i) * r))
      (PowerSeries.mk fun d ↦ PowerSeries.coeff d
        (∏ i ∈ Finset.range d, ∑ r ∈ Finset.range 4,
          (PowerSeries.X : ℤ⟦X⟧) ^ ((0 + 1 + i) * r))) := by
    refine PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range d)
      fun d i hi ↦ ?_
    rw [Finset.mem_range, not_lt] at hi
    rw [Finset.sum_range_eq_add_Ico _ (by omega), mul_zero, pow_zero, add_sub_cancel_left]
    exact Finset.dvd_sum fun r hr ↦ pow_dvd_pow _ (le_trans (by omega : d + 1 ≤ 0 + 1 + i)
      (Nat.le_mul_of_pos_right _ (Finset.mem_Ico.mp hr).1))
  have hval : PowerSeries.coeff 2 (∏ i ∈ Finset.range 2, ∑ r ∈ Finset.range 4,
      (PowerSeries.X : ℤ⟦X⟧) ^ ((0 + 1 + i) * r)) = 2 := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, Finset.sum_range_succ,
      Finset.sum_range_zero]
    ring_nf
    simp [PowerSeries.coeff_X]
  have hc : (#(dRemFinset 4 0 2) : ℤ) = 2 := by
    simpa [hval] using congrArg (PowerSeries.coeff 2) (hp₁.unique hp₂)
  exact_mod_cast hc

end Papers.arxiv_2512_12346
