module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. S. Gireesh, HemanthKumar B, "On
   $7^k$-regular partitions modulo powers of $7$", arXiv:2503.02366,
   https://arxiv.org/abs/2503.02366. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02366.Defs
public import Papers.arxiv_2503_02366.GarvanGenFuns

import Papers.arxiv_2503_02366.Valuations

/-!
# Generating Functions and Congruences for $7^k$-Regular Partitions (`arXiv:2503.02366`)

This module establishes the arithmetic-progression generating functions for the $7^{2k-1}$-regular
and $7^{2k}$-regular partition counts $b_{7^{2k-1}}(n)$ and $b_{7^{2k}}(n)$, proves Watson's
congruences for $p(n)$ together with Chowla's counterexample $p(243) \not\equiv 0 \pmod{7^3}$,
and derives the main Ramanujan-type congruences modulo arbitrary powers of $7$ along with their
$k = 1$ specializations and benchmark sanity checks, under standard Lean axioms.

## Main declarations

* **Regular-partition progression generating series**: `regPartitionProgOddA`,
  `regPartitionProgOddB`, `regPartitionProgEven`, with `_def` and `coeff_*` lemmas, together with
  `regPartition_genfun_odd_evenStep`, `regPartition_genfun_odd_oddStep`, and
  `regPartition_genfun_even` (in both `Finset.Icc` and `finsum` forms).
* **Watson's congruences and Chowla's counterexample**: `seven_pow_dvd_card_partition_odd`,
  `watson_congruence_odd`, `seven_pow_dvd_card_partition_even`, `watson_congruence_even`,
  `card_partition_243_eq_garvanX_three_one`, `card_partition_243_mod`, and
  `chowla_counterexample_243`.
* **Main $7^k$-regular partition congruences and $k = 1$ specializations**:
  `seven_pow_dvd_regPartition_odd`, `regPartition_seven_pow_odd_congruence`,
  `seven_pow_dvd_regPartition_odd_mid`, `regPartition_seven_pow_odd_mid_congruence`,
  `seven_pow_dvd_regPartition_even`, `regPartition_seven_pow_even_congruence`,
  `seven_pow_dvd_regPartition_seven_wang`, `wang_seven_regular_congruence`,
  `seven_pow_dvd_regPartition_fortyNine_adiga`, `adiga_dasappa_fortyNine_regular_congruence`.
* **Benchmark partition checks**: `card_partition_five`, `regPartitionCount_seven_five`,
  `seven_pow_dvd_regPartitionCount_seven_five`, `regPartitionCount_fortyNine_five`, and
  `seven_pow_dvd_regPartitionCount_fortyNine_five`.

## Source correspondence

* `main.tex`:
  - Section 1 (`\label{intro}`, lines 69--77, `\eqref{pc11}`--`\eqref{pc12}`):
    `watson_congruence_odd`, `watson_congruence_even`,
    `card_partition_243_eq_garvanX_three_one`, `card_partition_243_mod`,
    `chowla_counterexample_243`.
  - Section 1 (`\label{intro}`, lines 141--166, Theorem `\label{th1}`, `\eqref{c1}`, `\eqref{c3}`,
    `\eqref{W1}`, `\eqref{AR2}`) and Section 4 (lines 402--405):
    `regPartition_seven_pow_odd_congruence`, `regPartition_seven_pow_even_congruence`,
    `wang_seven_regular_congruence`, `adiga_dasappa_fortyNine_regular_congruence`.
  - Section 3 (`Generating functions`, lines 205--314, Theorem `\label{T1}`, `\eqref{G1}`--
    `\eqref{G2}`, Theorem `\label{T2}`, `\eqref{G3}`): `regPartitionProgOddA`,
    `regPartitionProgOddB`, `regPartitionProgEven`, `regPartition_genfun_odd_evenStep`,
    `regPartition_genfun_odd_oddStep`, `regPartition_genfun_even`.

## Formalization Notes

None.
-/

public section

open scoped PowerSeries

namespace Papers.arxiv_2503_02366

/-! ### 1. Regular-Partition Progression Series and Generating Functions -/

/-- Generating series $\sum_{n \ge 0} b_{7^{2k-1}}(7^{2k+2\beta-1} n +
(18 \cdot 7^{2k+2\beta-1} - 7^{2k-1} + 1) / 24) q^n$ in `ℤ⟦X⟧`. -/
@[expose] noncomputable def regPartitionProgOddA (k β : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦
    (regPartitionCount (7 ^ (2 * k - 1))
      (7 ^ (2 * k + 2 * β - 1) * n +
        (18 * 7 ^ (2 * k + 2 * β - 1) - 7 ^ (2 * k - 1) + 1) / 24) : ℤ)

/-- Definitional unfolding of `regPartitionProgOddA`. -/
theorem regPartitionProgOddA_def (k β : ℕ) :
    regPartitionProgOddA k β = PowerSeries.mk fun n ↦
      (regPartitionCount (7 ^ (2 * k - 1))
        (7 ^ (2 * k + 2 * β - 1) * n +
          (18 * 7 ^ (2 * k + 2 * β - 1) - 7 ^ (2 * k - 1) + 1) / 24) : ℤ) := rfl

/-- Coefficient extraction for `regPartitionProgOddA`. -/
@[simp, grind =]
theorem coeff_regPartitionProgOddA (k β n : ℕ) :
    (regPartitionProgOddA k β).coeff n =
      (regPartitionCount (7 ^ (2 * k - 1))
        (7 ^ (2 * k + 2 * β - 1) * n +
          (18 * 7 ^ (2 * k + 2 * β - 1) - 7 ^ (2 * k - 1) + 1) / 24) : ℤ) :=
  PowerSeries.coeff_mk n _

/-- Generating series $\sum_{n \ge 0} b_{7^{2k-1}}(7^{2k+2\beta} n +
(6 \cdot 7^{2k+2\beta} - 7^{2k-1} + 1) / 24) q^n$ in `ℤ⟦X⟧`. -/
@[expose] noncomputable def regPartitionProgOddB (k β : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦
    (regPartitionCount (7 ^ (2 * k - 1))
      (7 ^ (2 * k + 2 * β) * n +
        (6 * 7 ^ (2 * k + 2 * β) - 7 ^ (2 * k - 1) + 1) / 24) : ℤ)

/-- Definitional unfolding of `regPartitionProgOddB`. -/
theorem regPartitionProgOddB_def (k β : ℕ) :
    regPartitionProgOddB k β = PowerSeries.mk fun n ↦
      (regPartitionCount (7 ^ (2 * k - 1))
        (7 ^ (2 * k + 2 * β) * n +
          (6 * 7 ^ (2 * k + 2 * β) - 7 ^ (2 * k - 1) + 1) / 24) : ℤ) := rfl

/-- Coefficient extraction for `regPartitionProgOddB`. -/
@[simp, grind =]
theorem coeff_regPartitionProgOddB (k β n : ℕ) :
    (regPartitionProgOddB k β).coeff n =
      (regPartitionCount (7 ^ (2 * k - 1))
        (7 ^ (2 * k + 2 * β) * n +
          (6 * 7 ^ (2 * k + 2 * β) - 7 ^ (2 * k - 1) + 1) / 24) : ℤ) :=
  PowerSeries.coeff_mk n _

/-- Generating series $\sum_{n \ge 0} b_{7^{2k}}(7^{2k+\beta-1}(n+1) - (7^{2k} - 1) / 24) q^n$
in `ℤ⟦X⟧`. -/
@[expose] noncomputable def regPartitionProgEven (k β : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦
    (regPartitionCount (7 ^ (2 * k))
      (7 ^ (2 * k + β - 1) * (n + 1) - (7 ^ (2 * k) - 1) / 24) : ℤ)

/-- Definitional unfolding of `regPartitionProgEven`. -/
theorem regPartitionProgEven_def (k β : ℕ) :
    regPartitionProgEven k β = PowerSeries.mk fun n ↦
      (regPartitionCount (7 ^ (2 * k))
        (7 ^ (2 * k + β - 1) * (n + 1) - (7 ^ (2 * k) - 1) / 24) : ℤ) := rfl

/-- Coefficient extraction for `regPartitionProgEven`. -/
@[simp, grind =]
theorem coeff_regPartitionProgEven (k β n : ℕ) :
    (regPartitionProgEven k β).coeff n =
      (regPartitionCount (7 ^ (2 * k))
        (7 ^ (2 * k + β - 1) * (n + 1) - (7 ^ (2 * k) - 1) / 24) : ℤ) :=
  PowerSeries.coeff_mk n _

private lemma finsum_Icc_eq_sum_of_vanish {R : Type*} [AddCommMonoid R] (N : ℕ)
    (f : ℕ → R) (hzero : ∀ j : ℕ, N < j → f j = 0) :
    (∑ᶠ j : ℕ, if 1 ≤ j then f j else 0) = ∑ j ∈ Finset.Icc 1 N, f j := by
  refine Eq.trans (finsum_eq_sum_of_support_subset _ (s := Finset.Icc 1 N) fun j hj ↦ ?_)
    (Finset.sum_congr rfl fun j hj ↦ ite_eq_left (Finset.mem_Icc.mp hj).1)
  rw [Function.mem_support, ne_eq] at hj
  rw [Finset.coe_Icc, Set.mem_Icc]
  split_ifs at hj with hj1
  · refine ⟨hj1, ?_⟩
    by_contra! hgt
    exact hj (hzero j hgt)
  · exact absurd rfl hj

private lemma dissect_sum {ι : Type*} (m r : ℕ) (s : Finset ι) (f : ι → ℤ⟦X⟧) :
    PowerSeries.dissect m r (∑ i ∈ s, f i) = ∑ i ∈ s, PowerSeries.dissect m r (f i) := by
  ext n; simp [map_sum]

private lemma dissect_intCast_mul (m r : ℕ) (c : ℤ) (f : ℤ⟦X⟧) :
    PowerSeries.dissect m r ((c : ℤ⟦X⟧) * f) = (c : ℤ⟦X⟧) * PowerSeries.dissect m r f := by
  ext n; simp [PowerSeries.coeff_dissect]

private lemma etaProd_congr {R : Type*} [CommRing R] {r s : ℕ} (hrs : r = s)
    (hr : r ≠ 0) (hs : s ≠ 0) : etaProd R r hr = etaProd R s hs := by
  subst hrs; rfl

private lemma etaUnit_one_mul_garvan_odd_term {j : ℕ} (hj : 1 ≤ j) :
    ((etaUnit 1 one_ne_zero : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) *
      ((etaUnit 7 ^ (4 * (j : ℤ) - 1) * etaUnit 1 ^ (-(4 * (j : ℤ))) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) =
    (((etaUnit 7 * (etaUnit 1)⁻¹) ^ (4 * j - 1) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
  rw [← Units.val_mul]
  congr 1
  rw [mul_pow, inv_pow, ← zpow_natCast (etaUnit 7), ← zpow_natCast (etaUnit 1), ← zpow_neg,
    show ((4 * j - 1 : ℕ) : ℤ) = 4 * (j : ℤ) - 1 by omega, mul_left_comm,
    ← zpow_one_add (etaUnit 1 one_ne_zero)]
  congr 2
  ring

private lemma etaUnit_seven_mul_garvan_odd_term (i : ℕ) :
    ((etaUnit 7 (NeZero.ne 7) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) *
      ((etaUnit 7 ^ (4 * (i : ℤ) - 1) * etaUnit 1 ^ (-(4 * (i : ℤ))) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) =
    (((etaUnit 7 * (etaUnit 1)⁻¹) ^ (4 * i) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
  rw [← Units.val_mul]
  congr 1
  rw [mul_pow, inv_pow, ← zpow_natCast (etaUnit 7), ← zpow_natCast (etaUnit 1), ← zpow_neg,
    ← mul_assoc, ← zpow_one_add (etaUnit 7 (NeZero.ne 7))]
  congr 2; push_cast; ring

private lemma dissect_regPartitionSeries_odd {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.dissect (7 ^ (2 * k - 1)) (lambdaRecip (2 * k - 1))
        (regPartitionSeries ℤ (7 ^ (2 * k - 1))) =
      regPartitionProgOddA k 0 := by
  ext n
  rw [PowerSeries.coeff_dissect, coeff_regPartitionSeries, coeff_regPartitionProgOddA]
  simp only [mul_zero, add_zero, shiftOdd_zero hk]

private lemma dissect_partitionSeries_odd {k : ℕ} :
    PowerSeries.dissect (7 ^ (2 * k - 1)) (lambdaRecip (2 * k - 1))
        (Nat.Partition.partitionSeries ℤ) =
      partitionProgOdd k := by
  ext n
  rw [PowerSeries.coeff_dissect, Nat.Partition.coeff_partitionSeries, coeff_partitionProgOdd]

private lemma dissect_seven_one_regPartitionProgOddA {k : ℕ} (hk : 1 ≤ k) (β : ℕ) :
    PowerSeries.dissect 7 1 (regPartitionProgOddA k β) = regPartitionProgOddB k β := by
  ext n
  rw [PowerSeries.coeff_dissect, coeff_regPartitionProgOddA, coeff_regPartitionProgOddB,
    shiftOdd_step_odd hk]

private lemma dissect_seven_five_regPartitionProgOddB {k : ℕ} (hk : 1 ≤ k) (β : ℕ) :
    PowerSeries.dissect 7 5 (regPartitionProgOddB k β) = regPartitionProgOddA k (β + 1) := by
  ext n
  rw [PowerSeries.coeff_dissect, coeff_regPartitionProgOddB, coeff_regPartitionProgOddA]
  have he : 2 * k + 2 * (β + 1) - 1 = 2 * k + 2 * β + 1 := by omega
  rw [he, shiftOdd_step_even hk]

private lemma regPartition_genfun_odd_base {k : ℕ} (hk : 1 ≤ k) :
    regPartitionProgOddA k 0 =
      ∑ j ∈ Finset.Icc 1 (7 ^ (2 * k + 2 * 0 - 1)),
        (coeffYOdd k (2 * 0 + 1) j : ℤ⟦X⟧) * PowerSeries.X ^ (j - 1) *
          (((etaUnit 7 * (etaUnit 1)⁻¹) ^ (4 * j - 1) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
  have hmne : 7 ^ (2 * k - 1) ≠ 0 := pow_ne_zero _ (NeZero.ne 7)
  have h1le : 1 ≤ 7 ^ (2 * k - 1) := Nat.one_le_pow _ _ (by omega)
  have hlt : lambdaRecip (2 * k - 1) < 7 ^ (2 * k - 1) := lambdaRecip_lt (by omega)
  have hexp : etaProd ℤ (7 ^ (2 * k - 1)) (Nat.ne_of_gt h1le) =
      PowerSeries.expand (7 ^ (2 * k - 1)) hmne (etaProd ℤ 1 one_ne_zero) := by
    rw [expand_etaProd ℤ (7 ^ (2 * k - 1)) 1 hmne one_ne_zero]
    exact etaProd_congr (mul_one _).symm _ _
  rw [← dissect_regPartitionSeries_odd hk,
    regPartitionSeries_eq_etaProd_mul_partitionSeries ℤ h1le, hexp,
    PowerSeries.dissect_expand_mul hmne hlt, dissect_partitionSeries_odd,
    garvan_partition_genfun_odd hk, ← val_etaUnit 1 one_ne_zero, Finset.mul_sum]
  simp only [mul_zero, add_zero, zero_add, coeffYOdd_one]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [mul_left_comm ((etaUnit 1 one_ne_zero : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)]
  congr 1
  exact etaUnit_one_mul_garvan_odd_term hj1

private lemma dissect_regPartition_step {r N N' : ℕ} {f_lhs f_rhs : ℤ⟦X⟧}
    {c c' : ℕ → ℤ} {u v : ℕ → ℤ⟦X⟧} {m : ℕ → ℕ → ℤ}
    (hdis_lhs : PowerSeries.dissect 7 r f_lhs = f_rhs)
    (hf : f_lhs = ∑ i ∈ Finset.Icc 1 N, (c i : ℤ⟦X⟧) * PowerSeries.X ^ (i - 1) * u i)
    (hpow : 7 * N = N')
    (hdis : ∀ {i : ℕ}, 1 ≤ i →
      PowerSeries.dissect 7 r (PowerSeries.X ^ (i - 1) * u i) =
        ∑ j ∈ Finset.Icc 1 (7 * i), (m i j : ℤ⟦X⟧) * PowerSeries.X ^ (j - 1) * v j)
    (hm_gt : ∀ {i j : ℕ}, 1 ≤ i → i ≤ N → 7 * i < j → j ≤ N' → m i j = 0)
    (hc_rec : ∀ {j : ℕ}, 1 ≤ j → j ≤ N' → c' j = ∑ i ∈ Finset.Icc 1 (7 * j), c i * m i j)
    (hc_zero : ∀ i : ℕ, N < i → c i = 0)
    (hm_lt : ∀ {i j : ℕ}, 1 ≤ j → j ≤ N' → 7 * j < i → m i j = 0) :
    f_rhs = ∑ j ∈ Finset.Icc 1 N', (c' j : ℤ⟦X⟧) * PowerSeries.X ^ (j - 1) * v j := by
  rw [← hdis_lhs, hf, dissect_sum]
  have hstep : ∀ i ∈ Finset.Icc 1 N,
      PowerSeries.dissect 7 r ((c i : ℤ⟦X⟧) * PowerSeries.X ^ (i - 1) * u i) =
        ∑ j ∈ Finset.Icc 1 N',
          ((c i * m i j : ℤ) : ℤ⟦X⟧) * PowerSeries.X ^ (j - 1) * v j := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hile : i ≤ N := (Finset.mem_Icc.mp hi).2
    rw [mul_assoc (c i : ℤ⟦X⟧), dissect_intCast_mul, hdis hi1, Finset.mul_sum]
    have hsub : Finset.Icc 1 (7 * i) ⊆ Finset.Icc 1 N' :=
      Finset.Icc_subset_Icc_right (by rw [← hpow]; exact Nat.mul_le_mul_left 7 hile)
    rw [Finset.sum_subset hsub fun j hj hjnot ↦ by
      rw [Finset.mem_Icc] at hj hjnot
      rw [hm_gt hi1 hile (by omega) hj.2]; simp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, ← mul_assoc, ← Int.cast_mul]
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjN' : j ≤ N' := (Finset.mem_Icc.mp hj).2
  have hcoeff : ∑ i ∈ Finset.Icc 1 N, ((c i * m i j : ℤ) : ℤ⟦X⟧) = (c' j : ℤ⟦X⟧) := by
    rw [← Int.cast_sum, hc_rec hj1 hjN']
    congr 1
    let M := max N (7 * j)
    have hL : ∑ i ∈ Finset.Icc 1 N, c i * m i j = ∑ i ∈ Finset.Icc 1 M, c i * m i j :=
      Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_left _ _)) fun i hi hinot ↦ by
        rw [Finset.mem_Icc] at hi hinot
        rw [hc_zero i (by omega), zero_mul]
    have hR : ∑ i ∈ Finset.Icc 1 (7 * j), c i * m i j = ∑ i ∈ Finset.Icc 1 M, c i * m i j :=
      Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_right _ _)) fun i hi hinot ↦ by
        rw [Finset.mem_Icc] at hi hinot
        rw [hm_lt hj1 hjN' (by omega), mul_zero]
    rw [hL, hR]
  simp_rw [← Finset.sum_mul]
  rw [hcoeff]

private lemma regPartition_genfun_odd_step_odd {k β : ℕ} (hk : 1 ≤ k)
    (hA : regPartitionProgOddA k β =
      ∑ j ∈ Finset.Icc 1 (7 ^ (2 * k + 2 * β - 1)),
        (coeffYOdd k (2 * β + 1) j : ℤ⟦X⟧) * PowerSeries.X ^ (j - 1) *
          (((etaUnit 7 * (etaUnit 1)⁻¹) ^ (4 * j - 1) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)) :
    regPartitionProgOddB k β =
      ∑ j ∈ Finset.Icc 1 (7 ^ (2 * k + 2 * β)),
        (coeffYOdd k (2 * β + 2) j : ℤ⟦X⟧) * PowerSeries.X ^ (j - 1) *
          (((etaUnit 7 * (etaUnit 1)⁻¹) ^ (4 * j - 3) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
  refine dissect_regPartition_step (dissect_seven_one_regPartitionProgOddA hk β) hA
    (by conv_rhs => rw [show 2 * k + 2 * β = (2 * k + 2 * β - 1) + 1 by omega, pow_succ'])
    (fun hi1 ↦ dissect_seven_one_X_pow_mul_eta_four_mul_sub_one hi1)
    (fun hi1 _ hlt _ ↦ garvanM_eq_zero_of_gt (by omega))
    (fun hj1 _ ↦ by
      rw [show 2 * β + 2 = (2 * β + 1) + 1 by omega]
      exact coeffYOdd_succ_of_odd_eq_sum (by omega) ⟨β, rfl⟩ hj1)
    (fun i hlt ↦ by
      have hle : 7 ^ (2 * k + (2 * β + 1) - 2) ≤ i := by
        rw [show 2 * k + (2 * β + 1) - 2 = 2 * k + 2 * β - 1 by omega]; omega
      exact coeffYOdd_eq_zero_of_pow_le hk (by omega) hle)
    (fun hj1 _ hlt ↦ garvanM_eq_zero_of_lt (by omega))

private lemma regPartition_genfun_odd_step_even {k β : ℕ} (hk : 1 ≤ k)
    (hB : regPartitionProgOddB k β =
      ∑ j ∈ Finset.Icc 1 (7 ^ (2 * k + 2 * β)),
        (coeffYOdd k (2 * β + 2) j : ℤ⟦X⟧) * PowerSeries.X ^ (j - 1) *
          (((etaUnit 7 * (etaUnit 1)⁻¹) ^ (4 * j - 3) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)) :
    regPartitionProgOddA k (β + 1) =
      ∑ j ∈ Finset.Icc 1 (7 ^ (2 * k + 2 * (β + 1) - 1)),
        (coeffYOdd k (2 * (β + 1) + 1) j : ℤ⟦X⟧) * PowerSeries.X ^ (j - 1) *
          (((etaUnit 7 * (etaUnit 1)⁻¹) ^ (4 * j - 1) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
  refine dissect_regPartition_step (dissect_seven_five_regPartitionProgOddB hk β) hB
    (by conv_rhs =>
      rw [show 2 * k + 2 * (β + 1) - 1 = (2 * k + 2 * β) + 1 by omega, pow_succ'])
    (fun hi1 ↦ dissect_seven_five_X_pow_mul_eta_four_mul_sub_three hi1)
    (fun hi1 _ hlt _ ↦ garvanM_eq_zero_of_gt (by omega))
    (fun hj1 _ ↦ by
      rw [show 2 * (β + 1) + 1 = (2 * β + 2) + 1 by omega]
      exact coeffYOdd_succ_of_even_eq_sum (by omega) ⟨β + 1, by omega⟩ hj1)
    (fun i hlt ↦ by
      have hle : 7 ^ (2 * k + (2 * β + 2) - 2) ≤ i := by
        rw [show 2 * k + (2 * β + 2) - 2 = 2 * k + 2 * β by omega]; omega
      exact coeffYOdd_eq_zero_of_pow_le hk (by omega) hle)
    (fun hj1 _ hlt ↦ garvanM_eq_zero_of_lt (by omega))

private lemma regPartition_genfun_odd_both {k : ℕ} (hk : 1 ≤ k) (β : ℕ) :
    (regPartitionProgOddA k β =
      ∑ j ∈ Finset.Icc 1 (7 ^ (2 * k + 2 * β - 1)),
        (coeffYOdd k (2 * β + 1) j : ℤ⟦X⟧) * PowerSeries.X ^ (j - 1) *
          (((etaUnit 7 * (etaUnit 1)⁻¹) ^ (4 * j - 1) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)) ∧
    (regPartitionProgOddB k β =
      ∑ j ∈ Finset.Icc 1 (7 ^ (2 * k + 2 * β)),
        (coeffYOdd k (2 * β + 2) j : ℤ⟦X⟧) * PowerSeries.X ^ (j - 1) *
          (((etaUnit 7 * (etaUnit 1)⁻¹) ^ (4 * j - 3) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)) := by
  induction β with
  | zero =>
    have hA0 := regPartition_genfun_odd_base hk
    exact ⟨hA0, regPartition_genfun_odd_step_odd hk hA0⟩
  | succ β ih =>
    have hA' := regPartition_genfun_odd_step_even hk ih.2
    exact ⟨hA', regPartition_genfun_odd_step_odd hk hA'⟩

/-- Even-step generating function for $b_{7^{2k-1}}$ along the progression
$7^{2k+2\beta-1} n + (18 \cdot 7^{2k+2\beta-1} - 7^{2k-1} + 1) / 24$ (`Finset.Icc` form),
for all `k ≥ 1` and `β ≥ 0`. -/
theorem regPartition_genfun_odd_evenStep {k : ℕ} (hk : 1 ≤ k) (β : ℕ) :
    regPartitionProgOddA k β =
      ∑ j ∈ Finset.Icc 1 (7 ^ (2 * k + 2 * β - 1)),
        (coeffYOdd k (2 * β + 1) j : ℤ⟦X⟧) * PowerSeries.X ^ (j - 1) *
          (((etaUnit 7 * (etaUnit 1)⁻¹) ^ (4 * j - 1) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) :=
  (regPartition_genfun_odd_both hk β).1

/-- Even-step generating function for $b_{7^{2k-1}}$ (`finsum` form). -/
theorem regPartition_genfun_odd_evenStep_finsum {k : ℕ} (hk : 1 ≤ k) (β : ℕ) :
    regPartitionProgOddA k β =
      ∑ᶠ j : ℕ, if 1 ≤ j then
        (coeffYOdd k (2 * β + 1) j : ℤ⟦X⟧) * PowerSeries.X ^ (j - 1) *
          (((etaUnit 7 * (etaUnit 1)⁻¹) ^ (4 * j - 1) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)
      else 0 := by
  rw [regPartition_genfun_odd_evenStep hk β, finsum_Icc_eq_sum_of_vanish _ _ fun j hj ↦ ?_]
  have hle : 7 ^ (2 * k + (2 * β + 1) - 2) ≤ j := by
    rw [show 2 * k + (2 * β + 1) - 2 = 2 * k + 2 * β - 1 by omega]; omega
  rw [coeffYOdd_eq_zero_of_pow_le hk (by omega) hle]; simp

/-- Odd-step generating function for $b_{7^{2k-1}}$ along the progression
$7^{2k+2\beta} n + (6 \cdot 7^{2k+2\beta} - 7^{2k-1} + 1) / 24$ (`Finset.Icc` form),
for all `k ≥ 1` and `β ≥ 0`. -/
theorem regPartition_genfun_odd_oddStep {k : ℕ} (hk : 1 ≤ k) (β : ℕ) :
    regPartitionProgOddB k β =
      ∑ j ∈ Finset.Icc 1 (7 ^ (2 * k + 2 * β)),
        (coeffYOdd k (2 * β + 2) j : ℤ⟦X⟧) * PowerSeries.X ^ (j - 1) *
          (((etaUnit 7 * (etaUnit 1)⁻¹) ^ (4 * j - 3) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) :=
  (regPartition_genfun_odd_both hk β).2

/-- Odd-step generating function for $b_{7^{2k-1}}$ (`finsum` form). -/
theorem regPartition_genfun_odd_oddStep_finsum {k : ℕ} (hk : 1 ≤ k) (β : ℕ) :
    regPartitionProgOddB k β =
      ∑ᶠ j : ℕ, if 1 ≤ j then
        (coeffYOdd k (2 * β + 2) j : ℤ⟦X⟧) * PowerSeries.X ^ (j - 1) *
          (((etaUnit 7 * (etaUnit 1)⁻¹) ^ (4 * j - 3) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)
      else 0 := by
  rw [regPartition_genfun_odd_oddStep hk β, finsum_Icc_eq_sum_of_vanish _ _ fun j hj ↦ ?_]
  have hle : 7 ^ (2 * k + (2 * β + 2) - 2) ≤ j := by
    rw [show 2 * k + (2 * β + 2) - 2 = 2 * k + 2 * β by omega]; omega
  rw [coeffYOdd_eq_zero_of_pow_le hk (by omega) hle]; simp

private lemma dissect_regPartitionSeries_even {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.dissect (7 ^ (2 * k - 1)) (lambdaRecip (2 * k - 1))
        (regPartitionSeries ℤ (7 ^ (2 * k))) =
      regPartitionProgEven k 0 := by
  ext n
  rw [PowerSeries.coeff_dissect, coeff_regPartitionSeries, coeff_regPartitionProgEven,
    add_zero, shiftEven_zero hk]

private lemma dissect_seven_six_regPartitionProgEven {k : ℕ} (hk : 1 ≤ k) (β : ℕ) :
    PowerSeries.dissect 7 6 (regPartitionProgEven k β) = regPartitionProgEven k (β + 1) := by
  ext n
  rw [PowerSeries.coeff_dissect, coeff_regPartitionProgEven, coeff_regPartitionProgEven,
    show 2 * k + (β + 1) - 1 = 2 * k + β by omega, shiftEven_step hk]

private lemma regPartition_genfun_even_base {k : ℕ} (hk : 1 ≤ k) :
    regPartitionProgEven k 0 =
      ∑ i ∈ Finset.Icc 1 (7 ^ (2 * k + 0 - 1)),
        (coeffYEven k (0 + 1) i : ℤ⟦X⟧) * PowerSeries.X ^ (i - 1) *
          (((etaUnit 7 * (etaUnit 1)⁻¹) ^ (4 * i) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
  have hmne : 7 ^ (2 * k - 1) ≠ 0 := pow_ne_zero _ (NeZero.ne 7)
  have h1le : 1 ≤ 7 ^ (2 * k) := Nat.one_le_pow _ _ (by omega)
  have hlt : lambdaRecip (2 * k - 1) < 7 ^ (2 * k - 1) := lambdaRecip_lt (by omega)
  have hpow : 7 ^ (2 * k) = 7 ^ (2 * k - 1) * 7 := by
    conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ]
  have hexp : etaProd ℤ (7 ^ (2 * k)) (Nat.ne_of_gt h1le) =
      PowerSeries.expand (7 ^ (2 * k - 1)) hmne (etaProd ℤ 7 (NeZero.ne 7)) := by
    rw [expand_etaProd ℤ (7 ^ (2 * k - 1)) 7 hmne (NeZero.ne 7)]
    exact etaProd_congr hpow _ _
  rw [← dissect_regPartitionSeries_even hk,
    regPartitionSeries_eq_etaProd_mul_partitionSeries ℤ h1le, hexp,
    PowerSeries.dissect_expand_mul hmne hlt, dissect_partitionSeries_odd,
    garvan_partition_genfun_odd hk, ← val_etaUnit 7 (NeZero.ne 7), Finset.mul_sum]
  simp only [add_zero, zero_add, coeffYEven_one]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_left_comm ((etaUnit 7 (NeZero.ne 7) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)]
  congr 1
  exact etaUnit_seven_mul_garvan_odd_term i

private lemma regPartition_genfun_even_step {k β : ℕ} (hk : 1 ≤ k)
    (ih : regPartitionProgEven k β =
      ∑ i ∈ Finset.Icc 1 (7 ^ (2 * k + β - 1)),
        (coeffYEven k (β + 1) i : ℤ⟦X⟧) * PowerSeries.X ^ (i - 1) *
          (((etaUnit 7 * (etaUnit 1)⁻¹) ^ (4 * i) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)) :
    regPartitionProgEven k (β + 1) =
      ∑ i ∈ Finset.Icc 1 (7 ^ (2 * k + (β + 1) - 1)),
        (coeffYEven k (β + 1 + 1) i : ℤ⟦X⟧) * PowerSeries.X ^ (i - 1) *
          (((etaUnit 7 * (etaUnit 1)⁻¹) ^ (4 * i) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
  refine dissect_regPartition_step (dissect_seven_six_regPartitionProgEven hk β) ih
    (by conv_rhs =>
      rw [show 2 * k + (β + 1) - 1 = (2 * k + β - 1) + 1 by omega, pow_succ'])
    (fun hi1 ↦ dissect_seven_six_X_pow_mul_eta_four_mul hi1)
    (fun _ _ hlt _ ↦ garvanM_eq_zero_of_gt (by omega))
    (fun hj1 _ ↦ coeffYEven_succ_eq_sum (by omega) hj1)
    (fun i hlt ↦ by
      have hle : 7 ^ (2 * k + (β + 1) - 2) ≤ i := by
        rw [show 2 * k + (β + 1) - 2 = 2 * k + β - 1 by omega]; omega
      exact coeffYEven_eq_zero_of_pow_le hk (by omega) hle)
    (fun _ _ hlt ↦ garvanM_eq_zero_of_lt (by omega))

/-- Generating function for $b_{7^{2k}}$ along the progression
$7^{2k+\beta-1} (n + 1) - (7^{2k} - 1) / 24$ (`Finset.Icc` form), for all `k ≥ 1` and `β ≥ 0`. -/
theorem regPartition_genfun_even {k : ℕ} (hk : 1 ≤ k) (β : ℕ) :
    regPartitionProgEven k β =
      ∑ i ∈ Finset.Icc 1 (7 ^ (2 * k + β - 1)),
        (coeffYEven k (β + 1) i : ℤ⟦X⟧) * PowerSeries.X ^ (i - 1) *
          (((etaUnit 7 * (etaUnit 1)⁻¹) ^ (4 * i) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
  induction β with
  | zero => exact regPartition_genfun_even_base hk
  | succ β ih => exact regPartition_genfun_even_step hk ih

/-- Generating function for $b_{7^{2k}}$ (`finsum` form). -/
theorem regPartition_genfun_even_finsum {k : ℕ} (hk : 1 ≤ k) (β : ℕ) :
    regPartitionProgEven k β =
      ∑ᶠ i : ℕ, if 1 ≤ i then
        (coeffYEven k (β + 1) i : ℤ⟦X⟧) * PowerSeries.X ^ (i - 1) *
          (((etaUnit 7 * (etaUnit 1)⁻¹) ^ (4 * i) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)
      else 0 := by
  rw [regPartition_genfun_even hk β, finsum_Icc_eq_sum_of_vanish _ _ fun i hi ↦ ?_]
  have hle : 7 ^ (2 * k + (β + 1) - 2) ≤ i := by
    rw [show 2 * k + (β + 1) - 2 = 2 * k + β - 1 by omega]; omega
  rw [coeffYEven_eq_zero_of_pow_le hk (by omega) hle]; simp

private lemma pow_dvd_coeff_of_eq_sum_mul_pow_dvd {c : ℕ → ℤ} {g h : ℕ → ℤ⟦X⟧}
    {s : Finset ℕ} {e : ℕ} {f : ℤ⟦X⟧}
    (hf : f = ∑ j ∈ s, (c j : ℤ⟦X⟧) * g j * h j) (hc : ∀ j ∈ s, (7 : ℤ) ^ e ∣ c j)
    (n : ℕ) : (7 : ℤ) ^ e ∣ f.coeff n := by
  have hf' : f = ∑ j ∈ s, (c j : ℤ⟦X⟧) * (g j * h j) := by
    rw [hf]
    exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
  exact pow_dvd_coeff_of_eq_sum_pow_dvd hf' hc n

/-! ### 2. Watson's Congruences and Chowla's Counterexample $p(243)$ -/

/-- Watson's odd-power divisibility: `7 ^ k` divides
`p(7 ^ (2 * k - 1) * n + lambdaRecip (2 * k - 1))` for all `1 ≤ k` and `n : ℕ`. -/
theorem seven_pow_dvd_card_partition_odd {k n : ℕ} (hk : 1 ≤ k) :
    7 ^ k ∣ Fintype.card (Nat.Partition (7 ^ (2 * k - 1) * n + lambdaRecip (2 * k - 1))) := by
  have hdvd := pow_dvd_coeff_of_eq_sum_mul_pow_dvd (garvan_partition_genfun_odd hk)
    (fun j hj ↦ pow_dvd_garvanX_two_mul_sub_one hk (Finset.mem_Icc.mp hj).1) n
  rw [coeff_partitionProgOdd] at hdvd
  exact pow_dvd_nat_of_intCast_dvd hdvd

/-- Watson's odd-power congruence:
$p(7^{2k-1} n + \lambda_{2k-1}) \equiv 0 \pmod{7^k}$ for all `1 ≤ k` and `n : ℕ`. -/
theorem watson_congruence_odd {k n : ℕ} (hk : 1 ≤ k) :
    Fintype.card (Nat.Partition (7 ^ (2 * k - 1) * n + lambdaRecip (2 * k - 1))) ≡
      0 [MOD 7 ^ k] :=
  Nat.modEq_zero_iff_dvd.mpr (seven_pow_dvd_card_partition_odd hk)

/-- Watson's even-power divisibility: `7 ^ (k + 1)` divides
`p(7 ^ (2 * k) * n + lambdaRecip (2 * k))` for all `1 ≤ k` and `n : ℕ`. -/
theorem seven_pow_dvd_card_partition_even {k n : ℕ} (hk : 1 ≤ k) :
    7 ^ (k + 1) ∣ Fintype.card (Nat.Partition (7 ^ (2 * k) * n + lambdaRecip (2 * k))) := by
  have hdvd := pow_dvd_coeff_of_eq_sum_mul_pow_dvd (garvan_partition_genfun_even hk)
    (fun j hj ↦ pow_dvd_garvanX_even hk (Finset.mem_Icc.mp hj).1) n
  rw [coeff_partitionProgEven] at hdvd
  exact pow_dvd_nat_of_intCast_dvd hdvd

/-- Watson's even-power congruence:
$p(7^{2k} n + \lambda_{2k}) \equiv 0 \pmod{7^{k+1}}$ for all `1 ≤ k` and `n : ℕ`. -/
theorem watson_congruence_even {k n : ℕ} (hk : 1 ≤ k) :
    Fintype.card (Nat.Partition (7 ^ (2 * k) * n + lambdaRecip (2 * k))) ≡ 0 [MOD 7 ^ (k + 1)] :=
  Nat.modEq_zero_iff_dvd.mpr (seven_pow_dvd_card_partition_even hk)

/-- Exact identification `(Fintype.card (Nat.Partition 243) : ℤ) = garvanX 3 1`. -/
theorem card_partition_243_eq_garvanX_three_one :
    (Fintype.card (Nat.Partition 243) : ℤ) = garvanX 3 1 := by
  have h := congrArg PowerSeries.constantCoeff (garvan_partition_genfun_odd (k := 2) (by decide))
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_partitionProgOdd, mul_zero,
    zero_add, show 2 * 2 - 1 = 3 by rfl, lambdaRecip_three] at h
  rw [h, map_sum, Finset.sum_eq_single 1]
  · simp
  · intro j hj hne
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj_sub : j - 1 ≠ 0 := by omega
    simp [map_mul, map_pow, PowerSeries.constantCoeff_X, hj_sub]
  · intro h1; exact absurd (by decide : 1 ∈ Finset.Icc 1 (7 ^ 3)) h1

/-- Exact residue `Fintype.card (Nat.Partition 243) % 343 = 245`. -/
theorem card_partition_243_mod : Fintype.card (Nat.Partition 243) % 343 = 245 := by
  have h : ((Fintype.card (Nat.Partition 243) % 343 : ℕ) : ℤ) = 245 := by
    rw [Int.natCast_emod, card_partition_243_eq_garvanX_three_one]
    simpa using garvanX_three_one_mod
  exact_mod_cast h

/-- Chowla's counterexample to the original Ramanujan conjecture for $\ell = 7, \beta = 3$:
$7^3 \nmid p(243)$. -/
theorem chowla_counterexample_243 : ¬ 7 ^ 3 ∣ Fintype.card (Nat.Partition 243) := by
  intro hdvd
  apply not_pow_dvd_garvanX_three_one
  rw [← card_partition_243_eq_garvanX_three_one]
  exact_mod_cast hdvd

/-! ### 3. Main Congruences for $7^k$-Regular Partitions and $k = 1$ Specializations -/

/-- Odd-index $7^k$-regular partition divisibility: `7 ^ (k + β)` divides
`b_{7^(2k-1)}(7^(2k+2β-1) n + (18 * 7^(2k+2β-1) - 7^(2k-1) + 1) / 24)`. -/
theorem seven_pow_dvd_regPartition_odd {k β n : ℕ} (hk : 1 ≤ k) :
    7 ^ (k + β) ∣ regPartitionCount (7 ^ (2 * k - 1))
      (7 ^ (2 * k + 2 * β - 1) * n +
        (18 * 7 ^ (2 * k + 2 * β - 1) - 7 ^ (2 * k - 1) + 1) / 24) := by
  have hdvd := pow_dvd_coeff_of_eq_sum_mul_pow_dvd (regPartition_genfun_odd_evenStep hk β)
    (fun j hj ↦ pow_dvd_coeffYOdd_odd hk (Finset.mem_Icc.mp hj).1) n
  rw [coeff_regPartitionProgOddA] at hdvd
  exact pow_dvd_nat_of_intCast_dvd hdvd

/-- Odd-index $7^k$-regular partition congruence:
$b_{7^{2k-1}}\bigl(7^{2k+2\beta-1} n + (18 \cdot 7^{2k+2\beta-1} - 7^{2k-1} + 1)/24\bigr)
\equiv 0 \pmod{7^{k+\beta}}$ for all `1 ≤ k`, `β : ℕ`, and `n : ℕ`. -/
theorem regPartition_seven_pow_odd_congruence {k β n : ℕ} (hk : 1 ≤ k) :
    regPartitionCount (7 ^ (2 * k - 1))
      (7 ^ (2 * k + 2 * β - 1) * n +
        (18 * 7 ^ (2 * k + 2 * β - 1) - 7 ^ (2 * k - 1) + 1) / 24) ≡
      0 [MOD 7 ^ (k + β)] :=
  Nat.modEq_zero_iff_dvd.mpr (seven_pow_dvd_regPartition_odd hk)

/-- Intermediate odd-index $7^k$-regular partition divisibility: `7 ^ (k + β)` divides
`b_{7^(2k-1)}(7^(2k+2β) n + (6 * 7^(2k+2β) - 7^(2k-1) + 1) / 24)`. -/
theorem seven_pow_dvd_regPartition_odd_mid {k β n : ℕ} (hk : 1 ≤ k) :
    7 ^ (k + β) ∣ regPartitionCount (7 ^ (2 * k - 1))
      (7 ^ (2 * k + 2 * β) * n +
        (6 * 7 ^ (2 * k + 2 * β) - 7 ^ (2 * k - 1) + 1) / 24) := by
  have hdvd := pow_dvd_coeff_of_eq_sum_mul_pow_dvd (regPartition_genfun_odd_oddStep hk β)
    (fun j hj ↦ pow_dvd_coeffYOdd_even hk (Finset.mem_Icc.mp hj).1) n
  rw [coeff_regPartitionProgOddB] at hdvd
  exact pow_dvd_nat_of_intCast_dvd hdvd

/-- Intermediate odd-index $7^k$-regular partition congruence:
$b_{7^{2k-1}}\bigl(7^{2k+2\beta} n + (6 \cdot 7^{2k+2\beta} - 7^{2k-1} + 1)/24\bigr)
\equiv 0 \pmod{7^{k+\beta}}$ for all `1 ≤ k`, `β : ℕ`, and `n : ℕ`. -/
theorem regPartition_seven_pow_odd_mid_congruence {k β n : ℕ} (hk : 1 ≤ k) :
    regPartitionCount (7 ^ (2 * k - 1))
      (7 ^ (2 * k + 2 * β) * n +
        (6 * 7 ^ (2 * k + 2 * β) - 7 ^ (2 * k - 1) + 1) / 24) ≡
      0 [MOD 7 ^ (k + β)] :=
  Nat.modEq_zero_iff_dvd.mpr (seven_pow_dvd_regPartition_odd_mid hk)

/-- Even-index $7^k$-regular partition divisibility: `7 ^ (k + β)` divides
`b_{7^(2k)}(7^(2k+β-1)(n+1) - (7^(2k) - 1) / 24)`. -/
theorem seven_pow_dvd_regPartition_even {k β n : ℕ} (hk : 1 ≤ k) :
    7 ^ (k + β) ∣ regPartitionCount (7 ^ (2 * k))
      (7 ^ (2 * k + β - 1) * (n + 1) - (7 ^ (2 * k) - 1) / 24) := by
  have hdvd := pow_dvd_coeff_of_eq_sum_mul_pow_dvd (regPartition_genfun_even hk β)
    (fun i hi ↦ pow_dvd_coeffYEven hk (Finset.mem_Icc.mp hi).1) n
  rw [coeff_regPartitionProgEven] at hdvd
  exact pow_dvd_nat_of_intCast_dvd hdvd

/-- Even-index $7^k$-regular partition congruence:
$b_{7^{2k}}\bigl(7^{2k+\beta-1}(n + 1) - (7^{2k} - 1)/24\bigr) \equiv 0 \pmod{7^{k+\beta}}$
for all `1 ≤ k`, `β : ℕ`, and `n : ℕ`. -/
theorem regPartition_seven_pow_even_congruence {k β n : ℕ} (hk : 1 ≤ k) :
    regPartitionCount (7 ^ (2 * k))
      (7 ^ (2 * k + β - 1) * (n + 1) - (7 ^ (2 * k) - 1) / 24) ≡
      0 [MOD 7 ^ (k + β)] :=
  Nat.modEq_zero_iff_dvd.mpr (seven_pow_dvd_regPartition_even hk)

/-- Wang's $7$-regular partition divisibility ($k = 1$ specialization of the odd-index theorem):
`7 ^ (β + 1) ∣ b_7(7^(2β+1) n + (3 * 7^(2β+1) - 1) / 4)`. -/
theorem seven_pow_dvd_regPartition_seven_wang (β n : ℕ) :
    7 ^ (β + 1) ∣ regPartitionCount 7 (7 ^ (2 * β + 1) * n + (3 * 7 ^ (2 * β + 1) - 1) / 4) := by
  have h := seven_pow_dvd_regPartition_odd (k := 1) (β := β) (n := n) le_rfl
  rw [show 2 * 1 + 2 * β - 1 = 2 + 2 * β - 1 by rfl, shiftOdd_one,
    show 7 ^ (2 * 1 - 1) = 7 by norm_num, Nat.add_comm 1 β] at h
  exact h

/-- Wang's congruence for $7$-regular partitions:
$b_7\bigl(7^{2\beta+1} n + (3 \cdot 7^{2\beta+1} - 1) / 4\bigr) \equiv 0 \pmod{7^{\beta+1}}$
for all `β, n : ℕ`. -/
theorem wang_seven_regular_congruence (β n : ℕ) :
    regPartitionCount 7 (7 ^ (2 * β + 1) * n + (3 * 7 ^ (2 * β + 1) - 1) / 4) ≡
      0 [MOD 7 ^ (β + 1)] :=
  Nat.modEq_zero_iff_dvd.mpr (seven_pow_dvd_regPartition_seven_wang β n)

/-- Adiga–Dasappa $49$-regular partition divisibility ($k = 1$ specialization of the even-index
theorem): `7 ^ (β + 1) ∣ b_49(7^(β+1) * (n + 1) - 2)`. -/
theorem seven_pow_dvd_regPartition_fortyNine_adiga (β n : ℕ) :
    7 ^ (β + 1) ∣ regPartitionCount 49 (7 ^ (β + 1) * (n + 1) - 2) := by
  have h := seven_pow_dvd_regPartition_even (k := 1) (β := β) (n := n) le_rfl
  rw [show 7 ^ (2 * 1) = 49 by norm_num, show 2 * 1 + β - 1 = β + 1 by omega,
    show (49 - 1) / 24 = 2 by norm_num, Nat.add_comm 1 β] at h
  exact h

/-- Adiga–Dasappa congruence for $49$-regular partitions:
$b_{49}\bigl(7^{\beta+1}(n + 1) - 2\bigr) \equiv 0 \pmod{7^{\beta+1}}$ for all `β, n : ℕ`. -/
theorem adiga_dasappa_fortyNine_regular_congruence (β n : ℕ) :
    regPartitionCount 49 (7 ^ (β + 1) * (n + 1) - 2) ≡ 0 [MOD 7 ^ (β + 1)] :=
  Nat.modEq_zero_iff_dvd.mpr (seven_pow_dvd_regPartition_fortyNine_adiga β n)

/-! ### 4. Benchmark Partition Checks -/

/-- Exact unrestricted partition count `p(5) = 7`. -/
theorem card_partition_five : Fintype.card (Nat.Partition 5) = 7 := by
  have h := coeff_zero_partitionProgOdd_one
  rw [coeff_partitionProgOdd, mul_zero, zero_add, show 2 * 1 - 1 = 1 by rfl, lambdaRecip_one] at h
  exact_mod_cast h

/-- Benchmark check: `b_7(5) = p(5) = 7`. -/
theorem regPartitionCount_seven_five : regPartitionCount 7 5 = 7 := by
  rw [regPartitionCount_eq_card_partition_of_lt (by decide), card_partition_five]

/-- Non-vacuity witness at `k = 1, β = 0, n = 0` of the odd-index congruence:
`7 ^ 1 ∣ regPartitionCount 7 5`. -/
theorem seven_pow_dvd_regPartitionCount_seven_five : 7 ^ 1 ∣ regPartitionCount 7 5 := by
  simpa using seven_pow_dvd_regPartition_seven_wang 0 0

/-- Benchmark check: `b_49(5) = p(5) = 7`. -/
theorem regPartitionCount_fortyNine_five : regPartitionCount 49 5 = 7 := by
  rw [regPartitionCount_eq_card_partition_of_lt (by decide), card_partition_five]

/-- Non-vacuity witness at `k = 1, β = 0, n = 0` of the even-index congruence:
`7 ^ 1 ∣ regPartitionCount 49 5`. -/
theorem seven_pow_dvd_regPartitionCount_fortyNine_five : 7 ^ 1 ∣ regPartitionCount 49 5 := by
  simpa using seven_pow_dvd_regPartition_fortyNine_adiga 0 0

end Papers.arxiv_2503_02366
