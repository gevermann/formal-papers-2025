module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed L. Nadji, Moussa Ahmia, "On the
   arithmetic properties of partitions into parts simultaneously $4$-regular and $9$-distinct",
   arXiv:2506.07704, https://arxiv.org/abs/2506.07704. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse

import PaperLib.NumberTheory.QSeries.TwoDissection
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Simultaneously $\ell$-Regular and $t$-Distinct Partitions and Generating Functions

Formalizes the partition definitions and generating function identities from Section 1 of
Nadji and Ahmia, *On the arithmetic properties of partitions into parts simultaneously $4$-regular
and $9$-distinct* (`arXiv:2506.07704`), stated on canonical `Mathlib` (`Nat.Partition`,
`PowerSeries`) and `PaperLib` (`PowerSeries.pentagonalSeries`) carriers.

## Main declarations

* `Papers.arxiv_2506_07704.eulerProd`: the formal Euler product $f_k = (q^k; q^k)_\infty$.
* `Papers.arxiv_2506_07704.regPartitions`, `Papers.arxiv_2506_07704.numRegPartitions`:
  $\ell$-regular partitions and their count $b_\ell(n)$.
* `Papers.arxiv_2506_07704.distinctPartitions`,
  `Papers.arxiv_2506_07704.numDistinctPartitions`:
  $t$-distinct partitions and their count $p_t(n)$.
* `Papers.arxiv_2506_07704.regDistinctPartitions`, `Papers.arxiv_2506_07704.rd`:
  partitions into parts simultaneously $\ell$-regular and $t$-distinct and their count
  $\mathrm{RD}^{(\ell, t)}(n)$.
* `Papers.arxiv_2506_07704.powerSeriesMk_numRegPartitions_mul_eulerProd`,
  `Papers.arxiv_2506_07704.powerSeriesMk_numDistinctPartitions_mul_eulerProd`,
  `Papers.arxiv_2506_07704.powerSeriesMk_rd_mul_eulerProd`,
  `Papers.arxiv_2506_07704.powerSeriesMk_rd_eq`: generating functions for $b_\ell(n)$,
  $p_t(n)$, and $\mathrm{RD}^{(\ell, t)}(n)$ (Equation (1)).
* `Papers.arxiv_2506_07704.rd_four_nine_six`: verification that $\mathrm{RD}^{(4, 9)}(6) = 9$.

## Source correspondence

Corresponds to Section 1 (`Introduction`) of `ONTHEA_1.TEX`:
* Definitions of $f_k$, $b_\ell(n)$, $p_t(n)$, and $\mathrm{RD}^{(\ell, t)}(n)$ (lines 97–113).
* Equation (1) (`\label{mainequation}`, line 112): `powerSeriesMk_rd_mul_eulerProd` and
  `powerSeriesMk_rd_eq`.
* Example $\mathrm{RD}^{(4, 9)}(6) = 9$ (lines 114–117): `rd_four_nine_six`.

## Formalization Notes

None in the formalized statements of Section 1 (see `README.md#formalization-notes` for the
misprint in the denominator base of Lemma 2.2 on line 162).
-/

@[expose] public section

namespace Papers.arxiv_2506_07704

open Finset PowerSeries PowerSeries.WithPiTopology

/-! ### Euler Products $f_k = (q^k; q^k)_\infty$ -/

section EulerProd

/-- The formal Euler product $f_k = (q^k; q^k)_\infty = \prod_{n \ge 1} (1 - q^{nk})$ in `R⟦X⟧`,
represented as `PowerSeries.expand k hk (PowerSeries.pentagonalSeries R)`. -/
noncomputable def eulerProd (R : Type*) [CommRing R] (k : ℕ) (hk : k ≠ 0) : R⟦X⟧ :=
  expand k hk (pentagonalSeries R)

lemma eulerProd_def (R : Type*) [CommRing R] (k : ℕ) (hk : k ≠ 0) :
    eulerProd R k hk = expand k hk (pentagonalSeries R) := rfl

@[simp]
lemma eulerProd_one (R : Type*) [CommRing R] :
    eulerProd R 1 (NeZero.ne 1) = pentagonalSeries R :=
  expand_one_apply _

@[simp]
lemma constantCoeff_eulerProd (R : Type*) [CommRing R] (k : ℕ) (hk : k ≠ 0) :
    constantCoeff (eulerProd R k hk) = 1 := by
  rw [eulerProd_def, ← coeff_zero_eq_constantCoeff_apply, show (0 : ℕ) = k * 0 by simp,
    coeff_expand_mul, coeff_zero_eq_constantCoeff_apply, constantCoeff_pentagonalSeries]

/-- Every Euler product `eulerProd R k hk` is a unit in `R⟦X⟧`. -/
theorem isUnit_eulerProd (R : Type*) [CommRing R] (k : ℕ) (hk : k ≠ 0) :
    IsUnit (eulerProd R k hk) :=
  isUnit_expand_pentagonalSeries R hk

@[simp]
lemma expand_eulerProd {R : Type*} [CommRing R] {m k : ℕ} (hm : m ≠ 0) (hk : k ≠ 0) :
    expand m hm (eulerProd R k hk) = eulerProd R (m * k) (mul_ne_zero hm hk) :=
  (expand_mul m hm k hk (pentagonalSeries R)).symm

@[simp]
lemma map_eulerProd {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (k : ℕ) (hk : k ≠ 0) :
    map φ (eulerProd R k hk) = eulerProd S k hk := by
  rw [eulerProd_def, eulerProd_def, map_expand, map_pentagonalSeries]

/-- Infinite product expansion `eulerProd R k hk = ∏' n : ℕ, (1 - X ^ (k * (n + 1)))`. -/
theorem eulerProd_eq_tprod {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (k : ℕ) (hk : k ≠ 0) :
    eulerProd R k hk = ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (k * (n + 1))) :=
  expand_pentagonalSeries_eq_tprod hk

end EulerProd

/-! ### $\ell$-Regular, $t$-Distinct, and Simultaneously $(\ell, t)$-Regular-Distinct Partitions -/

section PartitionCounts

/-- The finset of $\ell$-regular partitions of `n`, i.e., partitions of `n` in which no part is
divisible by `ℓ`. -/
def regPartitions (ℓ n : ℕ) : Finset n.Partition :=
  Nat.Partition.restricted n (fun i ↦ ¬ (ℓ ∣ i))

/-- The number $b_\ell(n)$ of $\ell$-regular partitions of `n`. -/
def numRegPartitions (ℓ n : ℕ) : ℕ :=
  (regPartitions ℓ n).card

/-- The finset of $t$-distinct partitions of `n`, i.e., partitions of `n` in which every part
appears fewer than `t` times. -/
def distinctPartitions (t n : ℕ) : Finset n.Partition :=
  Nat.Partition.countRestricted n t

/-- The number $p_t(n)$ of $t$-distinct partitions of `n`. -/
def numDistinctPartitions (t n : ℕ) : ℕ :=
  (distinctPartitions t n).card

/-- The finset of partitions of `n` into parts simultaneously $\ell$-regular and $t$-distinct
(no part divisible by `ℓ` and every part occurring fewer than `t` times). -/
def regDistinctPartitions (ℓ t n : ℕ) : Finset n.Partition :=
  regPartitions ℓ n ∩ distinctPartitions t n

/-- The number $\mathrm{RD}^{(\ell, t)}(n)$ of partitions of `n` into parts simultaneously
$\ell$-regular and $t$-distinct. -/
def rd (ℓ t n : ℕ) : ℕ :=
  (regDistinctPartitions ℓ t n).card

lemma mem_regDistinctPartitions_iff {ℓ t n : ℕ} {p : n.Partition} :
    p ∈ regDistinctPartitions ℓ t n ↔
      (∀ i ∈ p.parts, ¬ (ℓ ∣ i)) ∧ (∀ i ∈ p.parts, p.parts.count i < t) := by
  simp [regDistinctPartitions, regPartitions, distinctPartitions,
    Nat.Partition.restricted, Nat.Partition.countRestricted]

lemma rd_def (ℓ t n : ℕ) : rd ℓ t n = (regDistinctPartitions ℓ t n).card := rfl

end PartitionCounts

/-! ### Generating Functions (Equation (1)) -/

section GeneratingFunctions

private lemma powerSeriesMk_numRegPartitions_eq_tprod {R : Type*} [CommRing R]
    [TopologicalSpace R] [DiscreteTopology R] (ℓ : ℕ) :
    (PowerSeries.mk fun n ↦ (numRegPartitions ℓ n : R)) =
      ∏' i : ℕ, if ¬ (ℓ ∣ i + 1) then ∑' j : ℕ, (X : R⟦X⟧) ^ ((i + 1) * j) else 1 := by
  simpa [numRegPartitions, regPartitions] using
    Nat.Partition.powerSeriesMk_card_restricted_eq_tprod R (fun i ↦ ¬ (ℓ ∣ i))

private lemma hasProd_rd {R : Type*} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
    {ℓ t : ℕ} (ht : 0 < t) :
    HasProd
      (fun i : ℕ ↦ if ¬ (ℓ ∣ i + 1) then ∑ j ∈ range t, (X : R⟦X⟧) ^ ((i + 1) * j) else 1)
      (PowerSeries.mk fun n ↦ (rd ℓ t n : R)) := by
  nontriviality R using Subsingleton.eq_one (α := R⟦X⟧)
  convert Nat.Partition.hasProd_genFun (fun i c ↦ if ¬ (ℓ ∣ i) ∧ c < t then (1 : R) else 0) using 1
  · ext1 i
    by_cases hreg : ¬ (ℓ ∣ i + 1)
    · simp only [hreg]
      rw [sum_range_eq_add_Ico _ ht, sum_Ico_eq_sum_range]
      congrm $(by simp) + ?_
      trans ∑ k ∈ range (t - 1),
          (if k + 1 < t then (1 : R) else 0) • (X : R⟦X⟧) ^ ((i + 1) * (k + 1))
      · refine sum_congr rfl fun b _ ↦ ?_
        rw [add_comm 1 b]
        have : b + 1 < t := by grind
        simp [this]
      · rw [tsum_eq_sum]
        · refine sum_congr rfl fun b _ ↦ ?_
          have : b + 1 < t := by grind
          simp [this]
        · intro b hb
          simp only [mem_range, not_lt] at hb
          have : ¬ (b + 1 < t) := by omega
          exact smul_eq_zero_of_left (by simp [this]) ((X : R⟦X⟧) ^ ((i + 1) * (b + 1)))
    · simp [hreg]
  · ext n
    rw [coeff_mk, Nat.Partition.coeff_genFun]
    simp only [rd, regDistinctPartitions, regPartitions, distinctPartitions,
      Nat.Partition.restricted, Nat.Partition.countRestricted,
      Finsupp.prod, Multiset.toFinsupp_support]
    rw [← Finset.filter_and, Finset.card_filter, Nat.cast_sum]
    refine sum_congr rfl fun p _ ↦ ?_
    have hiff : ((∀ i ∈ p.parts, ¬ (ℓ ∣ i)) ∧ ∀ i ∈ p.parts, p.parts.count i < t) ↔
        ∀ x ∈ p.parts.toFinset, ¬ (ℓ ∣ x) ∧ p.parts.count x < t := by
      simp only [Multiset.mem_toFinset]
      exact ⟨fun ⟨h1, h2⟩ x hx ↦ ⟨h1 x hx, h2 x hx⟩,
        fun h ↦ ⟨fun x hx ↦ (h x hx).1, fun x hx ↦ (h x hx).2⟩⟩
    split_ifs with h1
    · rw [Nat.cast_one]
      refine (Finset.prod_eq_one fun x hx ↦ ?_).symm
      rw [Multiset.toFinsupp_apply]
      exact ite_eq_left (c := ¬ (ℓ ∣ x) ∧ p.parts.count x < t) (hiff.mp h1 x hx)
    · rw [Nat.cast_zero]
      have h2 : ¬ ∀ x ∈ p.parts.toFinset, ¬ (ℓ ∣ x) ∧ p.parts.count x < t := fun h ↦ h1 (hiff.mpr h)
      push Not at h2
      obtain ⟨x, hx, hnx⟩ := h2
      refine (Finset.prod_eq_zero hx ?_).symm
      rw [Multiset.toFinsupp_apply]
      exact ite_eq_right (fun hp ↦ not_lt.mpr (hnx hp.1) hp.2)

private theorem powerSeriesMk_numRegPartitions_mul_eulerProd_int {ℓ : ℕ} (hℓ : 0 < ℓ) :
    (PowerSeries.mk fun n ↦ (numRegPartitions ℓ n : ℤ)) * eulerProd ℤ 1 (NeZero.ne 1) =
      eulerProd ℤ ℓ hℓ.ne' := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  rw [eulerProd_one, powerSeriesMk_numRegPartitions_eq_tprod ℓ,
    ← tprod_one_sub_X_pow ℤ, eulerProd_eq_tprod ℓ hℓ.ne',
    ← (Nat.Partition.multipliable_powerSeriesMk_card_restricted ℤ (fun i ↦ ¬ (ℓ ∣ i))).tprod_mul
      (multipliable_one_sub_X_pow ℤ)]
  simp_rw [ite_not, ite_mul, pow_mul]
  conv in fun b ↦ _ =>
    ext b
    rw [tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)]
  refine tprod_eq_tprod_of_ne_one_bij (fun i ↦ (i.val + 1) * ℓ - 1) ?_ ?_ ?_
  · intro a b h
    rw [tsub_left_inj (by nlinarith) (by nlinarith), mul_left_inj' hℓ.ne', add_left_inj] at h
    exact SetCoe.ext h
  · suffices ∀ i : ℕ, ℓ ∣ i + 1 → ∃ j ≠ 0, j * ℓ - 1 = i by simpa
    intro i hi
    obtain ⟨j, hj⟩ := dvd_def.mp hi
    refine ⟨j, by grind, Nat.sub_eq_of_eq_add ?_⟩
    rw [hj, mul_comm ℓ j]
  · intro i
    have hsub : (i + 1) * ℓ - 1 + 1 = ℓ * (i + 1) := by grind
    simp [hsub, pow_mul]

/-- Generating function identity for $\ell$-regular partitions ($\ell > 0$):
$\left(\sum_{n \ge 0} b_\ell(n) X^n\right) f_1 = f_\ell$. -/
theorem powerSeriesMk_numRegPartitions_mul_eulerProd (R : Type*) [CommRing R] {ℓ : ℕ} (hℓ : 0 < ℓ) :
    (PowerSeries.mk fun n ↦ (numRegPartitions ℓ n : R)) * eulerProd R 1 (NeZero.ne 1) =
      eulerProd R ℓ hℓ.ne' := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R))
    (powerSeriesMk_numRegPartitions_mul_eulerProd_int hℓ)
  have hmk :
      PowerSeries.map (Int.castRingHom R) (PowerSeries.mk fun n ↦ (numRegPartitions ℓ n : ℤ)) =
        PowerSeries.mk fun n ↦ (numRegPartitions ℓ n : R) := by
    ext n; simp
  simpa [map_eulerProd, hmk] using h

/-- Glaisher's equality $p_t(n) = b_t(n)$ for $t > 0$. -/
theorem numDistinctPartitions_eq_numRegPartitions {t : ℕ} (ht : 0 < t) (n : ℕ) :
    numDistinctPartitions t n = numRegPartitions t n :=
  (Nat.Partition.card_restricted_eq_card_countRestricted n ht).symm

/-- Generating function identity for $t$-distinct partitions ($t > 0$):
$\left(\sum_{n \ge 0} p_t(n) X^n\right) f_1 = f_t$. -/
theorem powerSeriesMk_numDistinctPartitions_mul_eulerProd (R : Type*) [CommRing R]
    {t : ℕ} (ht : 0 < t) :
    (PowerSeries.mk fun n ↦ (numDistinctPartitions t n : R)) * eulerProd R 1 (NeZero.ne 1) =
      eulerProd R t ht.ne' := by
  simp_rw [numDistinctPartitions_eq_numRegPartitions ht]
  exact powerSeriesMk_numRegPartitions_mul_eulerProd R ht

private theorem powerSeriesMk_rd_mul_eulerProd_int {ℓ t : ℕ} (hℓ : 0 < ℓ) (ht : 0 < t) :
    (PowerSeries.mk fun n ↦ (rd ℓ t n : ℤ)) * eulerProd ℤ 1 (NeZero.ne 1) *
        eulerProd ℤ (ℓ * t) (Nat.mul_ne_zero hℓ.ne' ht.ne') =
      eulerProd ℤ t ht.ne' * eulerProd ℤ ℓ hℓ.ne' := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have hmul : Multipliable (fun i : ℕ ↦
      if ¬ (ℓ ∣ i + 1) then ∑ j ∈ range t, (X : ℤ⟦X⟧) ^ ((i + 1) * j) else (1 : ℤ⟦X⟧)) :=
    (hasProd_rd (R := ℤ) ht).multipliable
  have hprod1 :
      (PowerSeries.mk fun n ↦ (rd ℓ t n : ℤ)) * eulerProd ℤ 1 (NeZero.ne 1) =
        ∏' i : ℕ, if ¬ (ℓ ∣ i + 1) then
          (1 - (X : ℤ⟦X⟧) ^ (t * (i + 1))) else (1 - (X : ℤ⟦X⟧) ^ (i + 1)) := by
    rw [eulerProd_one, (hasProd_rd (R := ℤ) ht).tprod_eq.symm, ← tprod_one_sub_X_pow ℤ,
      ← hmul.tprod_mul (multipliable_one_sub_X_pow ℤ)]
    refine tprod_congr fun i ↦ ?_
    by_cases hdiv : ℓ ∣ i + 1
    · simp [hdiv]
    · simp only [hdiv, not_false_eq_true, ite_true]
      simp_rw [pow_mul]
      rw [geom_sum_mul_neg, ← pow_mul, ← pow_mul, mul_comm (i + 1) t]
  have hmul_a : Multipliable (fun i : ℕ ↦
      if ¬ (ℓ ∣ i + 1) then (1 - (X : ℤ⟦X⟧) ^ (t * (i + 1))) else (1 : ℤ⟦X⟧)) := by
    refine (hasProd_of_X_pow_dvd_sub_one Finset.range fun d i hi ↦ ?_).multipliable
    have hle : d + 1 ≤ i + 1 := by rw [mem_range] at hi; omega
    by_cases hdiv : ℓ ∣ i + 1
    · simp [hdiv]
    · simp only [hdiv, not_false_eq_true, ↓reduceIte, sub_sub_cancel_left]
      exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by nlinarith))
  have hmul_b : Multipliable (fun i : ℕ ↦
      if ℓ ∣ i + 1 then (1 - (X : ℤ⟦X⟧) ^ (t * (i + 1))) else (1 : ℤ⟦X⟧)) := by
    refine (hasProd_of_X_pow_dvd_sub_one Finset.range fun d i hi ↦ ?_).multipliable
    have hle : d + 1 ≤ i + 1 := by rw [mem_range] at hi; omega
    by_cases hdiv : ℓ ∣ i + 1
    · simp only [hdiv, ↓reduceIte, sub_sub_cancel_left]
      exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by nlinarith))
    · simp [hdiv]
  have hmul_d : Multipliable (fun i : ℕ ↦
      if ℓ ∣ i + 1 then (1 - (X : ℤ⟦X⟧) ^ (i + 1)) else (1 : ℤ⟦X⟧)) := by
    refine (hasProd_of_X_pow_dvd_sub_one Finset.range fun d i hi ↦ ?_).multipliable
    have hle : d + 1 ≤ i + 1 := by rw [mem_range] at hi; omega
    by_cases hdiv : ℓ ∣ i + 1
    · simp only [hdiv, ↓reduceIte, sub_sub_cancel_left]
      exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) hle)
    · simp [hdiv]
  have hprod_comb :
      (∏' i : ℕ, if ¬ (ℓ ∣ i + 1) then
        (1 - (X : ℤ⟦X⟧) ^ (t * (i + 1))) else (1 - (X : ℤ⟦X⟧) ^ (i + 1))) =
      (∏' i : ℕ, if ¬ (ℓ ∣ i + 1) then (1 - (X : ℤ⟦X⟧) ^ (t * (i + 1))) else 1) *
        (∏' i : ℕ, if ℓ ∣ i + 1 then (1 - (X : ℤ⟦X⟧) ^ (i + 1)) else 1) := by
    rw [← hmul_a.tprod_mul hmul_d]
    refine tprod_congr fun i ↦ ?_
    split_ifs <;> simp
  have hft :
      (∏' i : ℕ, if ¬ (ℓ ∣ i + 1) then (1 - (X : ℤ⟦X⟧) ^ (t * (i + 1))) else 1) *
        (∏' i : ℕ, if ℓ ∣ i + 1 then (1 - (X : ℤ⟦X⟧) ^ (t * (i + 1))) else 1) =
      eulerProd ℤ t ht.ne' := by
    rw [← hmul_a.tprod_mul hmul_b, eulerProd_eq_tprod t ht.ne']
    refine tprod_congr fun i ↦ ?_
    split_ifs <;> simp
  have hflt :
      (∏' i : ℕ, if ℓ ∣ i + 1 then (1 - (X : ℤ⟦X⟧) ^ (t * (i + 1))) else 1) =
        eulerProd ℤ (ℓ * t) (Nat.mul_ne_zero hℓ.ne' ht.ne') := by
    rw [eulerProd_eq_tprod (ℓ * t) (Nat.mul_ne_zero hℓ.ne' ht.ne')]
    refine tprod_eq_tprod_of_ne_one_bij (fun i ↦ (i.val + 1) * ℓ - 1) ?_ ?_ ?_
    · intro a b h
      rw [tsub_left_inj (by nlinarith) (by nlinarith), mul_left_inj' hℓ.ne', add_left_inj] at h
      exact SetCoe.ext h
    · suffices ∀ i : ℕ, ℓ ∣ i + 1 → ∃ j ≠ 0, j * ℓ - 1 = i by simpa
      intro i hi
      obtain ⟨j, hj⟩ := dvd_def.mp hi
      refine ⟨j, by grind, Nat.sub_eq_of_eq_add ?_⟩
      rw [hj, mul_comm ℓ j]
    · intro i
      have hsub : (i + 1) * ℓ - 1 + 1 = ℓ * (i + 1) := by grind
      have hmul_eq : t * (ℓ * (i + 1)) = ℓ * t * (i + 1) := by ring
      simp only [hsub, dvd_mul_right, ↓reduceIte, hmul_eq]
  have hfl :
      (∏' i : ℕ, if ℓ ∣ i + 1 then (1 - (X : ℤ⟦X⟧) ^ (i + 1)) else 1) =
        eulerProd ℤ ℓ hℓ.ne' := by
    rw [eulerProd_eq_tprod ℓ hℓ.ne']
    refine tprod_eq_tprod_of_ne_one_bij (fun i ↦ (i.val + 1) * ℓ - 1) ?_ ?_ ?_
    · intro a b h
      rw [tsub_left_inj (by nlinarith) (by nlinarith), mul_left_inj' hℓ.ne', add_left_inj] at h
      exact SetCoe.ext h
    · suffices ∀ i : ℕ, ℓ ∣ i + 1 → ∃ j ≠ 0, j * ℓ - 1 = i by simpa
      intro i hi
      obtain ⟨j, hj⟩ := dvd_def.mp hi
      refine ⟨j, by grind, Nat.sub_eq_of_eq_add ?_⟩
      rw [hj, mul_comm ℓ j]
    · intro i
      have hsub : (i + 1) * ℓ - 1 + 1 = ℓ * (i + 1) := by grind
      simp only [hsub, dvd_mul_right, ↓reduceIte]
  calc
    (PowerSeries.mk fun n ↦ (rd ℓ t n : ℤ)) * eulerProd ℤ 1 (NeZero.ne 1) *
        eulerProd ℤ (ℓ * t) (Nat.mul_ne_zero hℓ.ne' ht.ne')
      = (∏' i : ℕ, if ¬ (ℓ ∣ i + 1) then (1 - (X : ℤ⟦X⟧) ^ (t * (i + 1))) else 1) *
          (∏' i : ℕ, if ℓ ∣ i + 1 then (1 - (X : ℤ⟦X⟧) ^ (i + 1)) else 1) *
          (∏' i : ℕ, if ℓ ∣ i + 1 then (1 - (X : ℤ⟦X⟧) ^ (t * (i + 1))) else 1) := by
          rw [hprod1, hprod_comb, hflt]
    _ = ((∏' i : ℕ, if ¬ (ℓ ∣ i + 1) then (1 - (X : ℤ⟦X⟧) ^ (t * (i + 1))) else 1) *
          (∏' i : ℕ, if ℓ ∣ i + 1 then (1 - (X : ℤ⟦X⟧) ^ (t * (i + 1))) else 1)) *
          (∏' i : ℕ, if ℓ ∣ i + 1 then (1 - (X : ℤ⟦X⟧) ^ (i + 1)) else 1) := by ring
    _ = eulerProd ℤ t ht.ne' * eulerProd ℤ ℓ hℓ.ne' := by rw [hft, hfl]

/-- **Equation (1)**: denominator-free generating function identity for
partitions into parts simultaneously $\ell$-regular and $t$-distinct ($\ell > 0, t > 0$):
$\left(\sum_{n \ge 0} \mathrm{RD}^{(\ell, t)}(n) X^n\right) f_1 f_{\ell t} = f_t f_\ell$. -/
theorem powerSeriesMk_rd_mul_eulerProd (R : Type*) [CommRing R] {ℓ t : ℕ}
    (hℓ : 0 < ℓ) (ht : 0 < t) :
    (PowerSeries.mk fun n ↦ (rd ℓ t n : R)) * eulerProd R 1 (NeZero.ne 1) *
        eulerProd R (ℓ * t) (Nat.mul_ne_zero hℓ.ne' ht.ne') =
      eulerProd R t ht.ne' * eulerProd R ℓ hℓ.ne' := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R))
    (powerSeriesMk_rd_mul_eulerProd_int hℓ ht)
  have hmk :
      PowerSeries.map (Int.castRingHom R) (PowerSeries.mk fun n ↦ (rd ℓ t n : ℤ)) =
        PowerSeries.mk fun n ↦ (rd ℓ t n : R) := by
    ext n; simp
  simpa [map_eulerProd, hmk] using h

/-- **Equation (1)**, unit-inverse form:
$\sum_{n \ge 0} \mathrm{RD}^{(\ell, t)}(n) X^n = f_t f_\ell (f_1 f_{\ell t})^{-1}$. -/
theorem powerSeriesMk_rd_eq (R : Type*) [CommRing R] {ℓ t : ℕ} (hℓ : 0 < ℓ) (ht : 0 < t) :
    (PowerSeries.mk fun n ↦ (rd ℓ t n : R)) =
      eulerProd R t ht.ne' * eulerProd R ℓ hℓ.ne' *
        Ring.inverse (eulerProd R 1 (NeZero.ne 1) *
          eulerProd R (ℓ * t) (Nat.mul_ne_zero hℓ.ne' ht.ne')) := by
  have hu : IsUnit (eulerProd R 1 (NeZero.ne 1) *
      eulerProd R (ℓ * t) (Nat.mul_ne_zero hℓ.ne' ht.ne')) :=
    (isUnit_eulerProd R 1 (NeZero.ne 1)).mul
      (isUnit_eulerProd R (ℓ * t) (Nat.mul_ne_zero hℓ.ne' ht.ne'))
  refine hu.mul_right_cancel ?_
  rw [mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one, ← mul_assoc]
  exact powerSeriesMk_rd_mul_eulerProd R hℓ ht

end GeneratingFunctions

/-! ### Exact Values and Paper Example ($\mathrm{RD}^{(4, 9)}(6) = 9$) -/

section SmallValues

private lemma pentagonal_ne_three_four_six (k : ℤ) :
    pentagonal k ≠ 3 ∧ pentagonal k ≠ 4 ∧ pentagonal k ≠ 6 := by
  have hcases : k ≤ -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k := by omega
  rcases hcases with hk | rfl | rfl | rfl | rfl | hk
  · have hge : (14 : ℤ) ≤ k * (3 * k - 1) := by nlinarith
    have hdiv : (7 : ℤ) ≤ k * (3 * k - 1) / 2 := Int.le_ediv_of_mul_le (by decide) hge
    have h7 : 7 ≤ pentagonal k := by
      rw [pentagonal_def, Int.le_toNat (by omega)]
      exact hdiv
    omega
  · grind [pentagonal_def]
  · grind [pentagonal_def]
  · grind [pentagonal_def]
  · grind [pentagonal_def]
  · have hge : (24 : ℤ) ≤ k * (3 * k - 1) := by nlinarith
    have hdiv : (12 : ℤ) ≤ k * (3 * k - 1) / 2 := Int.le_ediv_of_mul_le (by decide) hge
    have h12 : 12 ≤ pentagonal k := by
      rw [pentagonal_def, Int.le_toNat (by omega)]
      exact hdiv
    omega

private lemma coeff_pentagonalSeries_zero : coeff 0 (pentagonalSeries ℤ) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply]; exact constantCoeff_pentagonalSeries ℤ

private lemma coeff_pentagonalSeries_one : coeff 1 (pentagonalSeries ℤ) = -1 := by
  have hp : pentagonal 1 = 1 := by grind [pentagonal_def]
  rw [← hp, coeff_pentagonalSeries_pentagonal]; norm_num

private lemma coeff_pentagonalSeries_two : coeff 2 (pentagonalSeries ℤ) = -1 := by
  have hp : pentagonal (-1) = 2 := by grind [pentagonal_def]
  rw [← hp, coeff_pentagonalSeries_pentagonal]; norm_num

private lemma coeff_pentagonalSeries_three : coeff 3 (pentagonalSeries ℤ) = 0 :=
  coeff_pentagonalSeries_eq_zero ℤ
    (by rintro ⟨k, hk⟩; exact (pentagonal_ne_three_four_six k).1 hk)

private lemma coeff_pentagonalSeries_four : coeff 4 (pentagonalSeries ℤ) = 0 :=
  coeff_pentagonalSeries_eq_zero ℤ
    (by rintro ⟨k, hk⟩; exact (pentagonal_ne_three_four_six k).2.1 hk)

private lemma coeff_pentagonalSeries_five : coeff 5 (pentagonalSeries ℤ) = 1 := by
  have hp : pentagonal 2 = 5 := by grind [pentagonal_def]
  rw [← hp, coeff_pentagonalSeries_pentagonal]; norm_num

private lemma coeff_pentagonalSeries_six : coeff 6 (pentagonalSeries ℤ) = 0 :=
  coeff_pentagonalSeries_eq_zero ℤ
    (by rintro ⟨k, hk⟩; exact (pentagonal_ne_three_four_six k).2.2 hk)

private lemma coeff_pentagonalSeries_seven : coeff 7 (pentagonalSeries ℤ) = 1 := by
  have hp : pentagonal (-2) = 7 := by grind [pentagonal_def]
  rw [← hp, coeff_pentagonalSeries_pentagonal]; norm_num

private lemma rd_four_nine_rec (n : ℕ) (hn : n < 8) :
    (rd 4 9 n : ℤ) =
      (if n = 0 then 1 else 0) - (if n = 4 then 1 else 0) +
        (if 1 ≤ n then (rd 4 9 (n - 1) : ℤ) else 0) +
        (if 2 ≤ n then (rd 4 9 (n - 2) : ℤ) else 0) -
        (if 5 ≤ n then (rd 4 9 (n - 5) : ℤ) else 0) -
        (if 7 ≤ n then (rd 4 9 (n - 7) : ℤ) else 0) := by
  have hgf := congrArg (coeff n)
    (powerSeriesMk_rd_mul_eulerProd ℤ (by decide : 0 < 4) (by decide : 0 < 9))
  rw [eulerProd_one, coeff_mul, coeff_mul] at hgf
  have h36 : ∀ m ≤ n, coeff m (eulerProd ℤ 36 (by decide)) = if m = 0 then 1 else 0 := by
    intro m hm
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [coeff_zero_eq_constantCoeff_apply]; exact constantCoeff_eulerProd ℤ 36 (by decide)
    · simp only [hm0, ↓reduceIte, eulerProd_def]
      exact coeff_expand_of_not_dvd 36 (by decide) _ (by omega)
  have h9 : ∀ m ≤ n, coeff m (eulerProd ℤ 9 (by decide)) = if m = 0 then 1 else 0 := by
    intro m hm
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [coeff_zero_eq_constantCoeff_apply]; exact constantCoeff_eulerProd ℤ 9 (by decide)
    · simp only [hm0, ↓reduceIte, eulerProd_def]
      exact coeff_expand_of_not_dvd 9 (by decide) _ (by omega)
  have h4 : coeff n (eulerProd ℤ 4 (by decide)) =
      if n = 0 then 1 else if n = 4 then -1 else 0 := by
    interval_cases n
    · rw [coeff_zero_eq_constantCoeff_apply]; exact constantCoeff_eulerProd ℤ 4 (by decide)
    · rw [eulerProd_def]; exact coeff_expand_of_not_dvd 4 (by decide) _ (by decide)
    · rw [eulerProd_def]; exact coeff_expand_of_not_dvd 4 (by decide) _ (by decide)
    · rw [eulerProd_def]; exact coeff_expand_of_not_dvd 4 (by decide) _ (by decide)
    · simp only [eulerProd_def]
      exact (coeff_expand_mul 4 (by decide) (pentagonalSeries ℤ) 1).trans
        coeff_pentagonalSeries_one
    · rw [eulerProd_def]; exact coeff_expand_of_not_dvd 4 (by decide) _ (by decide)
    · rw [eulerProd_def]; exact coeff_expand_of_not_dvd 4 (by decide) _ (by decide)
    · rw [eulerProd_def]; exact coeff_expand_of_not_dvd 4 (by decide) _ (by decide)
  rw [Finset.sum_eq_single (n, 0)] at hgf
  · simp only [h36 0 (Nat.zero_le _), ↓reduceIte, mul_one] at hgf
    rw [Finset.sum_eq_single (0, n)] at hgf
    · simp only [h9 0 (Nat.zero_le _), ↓reduceIte, one_mul, h4] at hgf
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦
          coeff i (PowerSeries.mk fun n ↦ (rd 4 9 n : ℤ)) * coeff j (pentagonalSeries ℤ)) n]
        at hgf
      simp only [coeff_mk] at hgf
      let f : ℕ → ℤ := fun k ↦ (rd 4 9 k : ℤ)
      change (∑ x ∈ range (n + 1), f x * coeff (n - x) (pentagonalSeries ℤ)) =
        if n = 0 then 1 else if n = 4 then -1 else 0 at hgf
      interval_cases n <;>
        simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hgf <;>
        norm_num at hgf <;>
        (try rw [coeff_pentagonalSeries_one] at hgf) <;>
        (try rw [coeff_pentagonalSeries_two] at hgf) <;>
        (try rw [coeff_pentagonalSeries_three] at hgf) <;>
        (try rw [coeff_pentagonalSeries_four] at hgf) <;>
        (try rw [coeff_pentagonalSeries_five] at hgf) <;>
        (try rw [coeff_pentagonalSeries_six] at hgf) <;>
        (try rw [coeff_pentagonalSeries_seven] at hgf) <;>
        norm_num at hgf <;>
        dsimp only [f] at hgf <;>
        simp only [Nat.reduceSub, Nat.reduceLeDiff, ↓reduceIte] <;>
        omega
    · intro p hp hp0
      have hp' := Finset.mem_antidiagonal.mp hp
      have hp1 : p.1 ≠ 0 := fun h ↦ hp0 (Prod.ext h (by omega))
      simp [h9 p.1 (by omega), hp1]
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (zero_add n)) hnot
  · intro p hp hp0
    have hp' := Finset.mem_antidiagonal.mp hp
    have hp2 : p.2 ≠ 0 := fun h ↦ hp0 (Prod.ext (by omega) h)
    simp [h36 p.2 (by omega), hp2]
  · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (add_zero n)) hnot

theorem rd_four_nine_zero : rd 4 9 0 = 1 := by
  have h := rd_four_nine_rec 0 (by decide)
  change (rd 4 9 0 : ℤ) = 1 - 0 + 0 + 0 - 0 - 0 at h; omega

theorem rd_four_nine_one : rd 4 9 1 = 1 := by
  have h0 := rd_four_nine_zero
  have h := rd_four_nine_rec 1 (by decide)
  change (rd 4 9 1 : ℤ) = 0 - 0 + (rd 4 9 0 : ℤ) + 0 - 0 - 0 at h
  rw [h0] at h; omega

theorem rd_four_nine_two : rd 4 9 2 = 2 := by
  have h0 := rd_four_nine_zero; have h1 := rd_four_nine_one
  have h := rd_four_nine_rec 2 (by decide)
  change (rd 4 9 2 : ℤ) = 0 - 0 + (rd 4 9 1 : ℤ) + (rd 4 9 0 : ℤ) - 0 - 0 at h
  rw [h0, h1] at h; omega

theorem rd_four_nine_three : rd 4 9 3 = 3 := by
  have h1 := rd_four_nine_one; have h2 := rd_four_nine_two
  have h := rd_four_nine_rec 3 (by decide)
  change (rd 4 9 3 : ℤ) = 0 - 0 + (rd 4 9 2 : ℤ) + (rd 4 9 1 : ℤ) - 0 - 0 at h
  rw [h1, h2] at h; omega

theorem rd_four_nine_four : rd 4 9 4 = 4 := by
  have h2 := rd_four_nine_two; have h3 := rd_four_nine_three
  have h := rd_four_nine_rec 4 (by decide)
  change (rd 4 9 4 : ℤ) = 0 - 1 + (rd 4 9 3 : ℤ) + (rd 4 9 2 : ℤ) - 0 - 0 at h
  rw [h2, h3] at h; omega

theorem rd_four_nine_five : rd 4 9 5 = 6 := by
  have h0 := rd_four_nine_zero; have h3 := rd_four_nine_three; have h4 := rd_four_nine_four
  have h := rd_four_nine_rec 5 (by decide)
  change (rd 4 9 5 : ℤ) = 0 - 0 + (rd 4 9 4 : ℤ) + (rd 4 9 3 : ℤ) - (rd 4 9 0 : ℤ) - 0 at h
  rw [h0, h3, h4] at h; omega

/-- Paper example (Section 1, lines 114–117): there are `9` partitions of `6` into parts
simultaneously `4`-regular and `9`-distinct. -/
theorem rd_four_nine_six : rd 4 9 6 = 9 := by
  have h1 := rd_four_nine_one; have h4 := rd_four_nine_four; have h5 := rd_four_nine_five
  have h := rd_four_nine_rec 6 (by decide)
  change (rd 4 9 6 : ℤ) = 0 - 0 + (rd 4 9 5 : ℤ) + (rd 4 9 4 : ℤ) - (rd 4 9 1 : ℤ) - 0 at h
  rw [h1, h4, h5] at h; omega

theorem rd_four_nine_seven : rd 4 9 7 = 12 := by
  have h0 := rd_four_nine_zero; have h2 := rd_four_nine_two
  have h5 := rd_four_nine_five; have h6 := rd_four_nine_six
  have h := rd_four_nine_rec 7 (by decide)
  change (rd 4 9 7 : ℤ) =
    0 - 0 + (rd 4 9 6 : ℤ) + (rd 4 9 5 : ℤ) - (rd 4 9 2 : ℤ) - (rd 4 9 0 : ℤ) at h
  rw [h0, h2, h5, h6] at h; omega

end SmallValues

end Papers.arxiv_2506_07704
