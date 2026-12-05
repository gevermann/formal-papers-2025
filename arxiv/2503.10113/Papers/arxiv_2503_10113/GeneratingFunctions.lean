module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivashankar C., HemanthKumar B., D. S.
   Gireesh, "On 2-color partitions where one of the color is multiples of $5^k$",
   arXiv:2503.10113, https://arxiv.org/abs/2503.10113. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10113.HirschhornHunt

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generating Functions for $p(5^k n + \delta_k)$ and $p_{1, 5^\ell}(5^m n + r)$

Formalization of the Hirschhorn--Hunt generating functions for $p(5^k n + \delta_k)$ (`\eqref{H1}`,
`\eqref{H2}`) and Theorems 3.1 and 3.2 (`\eqref{G1}`, `\eqref{G3}`, `\eqref{G4}`) giving the
generating functions of $p_{1, 5^{2k-1}}$ and $p_{1, 5^{2k}}$ across arithmetic progressions modulo
powers of $5$.

## Main declarations

* `hh_gf_odd`, `hh_gf_even`: the Hirschhorn--Hunt generating functions (`\eqref{H1}`, `\eqref{H2}`)
  for $p(5^{2k-1} n + \delta_{2k-1})$ and $p(5^{2k} n + \delta_{2k})$.
* `offsetOdd`, `offsetEvenOddBeta`, `offsetEvenEvenBeta`: the exact arithmetic progression shifts
  $(18 \cdot 5^{2k+\beta-1} + 5^{2k-1} + 1)/24$, $(14 \cdot 5^{2k+2\beta-1} + 5^{2k} + 1)/24$, and
  $(22 \cdot 5^{2k+2\beta} + 5^{2k} + 1)/24$.
* `twoColorMult_gf_odd`: Theorem 3.1 (`\eqref{G1}`).
* `twoColorMult_gf_even_oddBeta`, `twoColorMult_gf_even_evenBeta`: Theorem 3.2 (`\eqref{G3}`,
  `\eqref{G4}`).

## Source correspondence

Corresponds to Section 1 (`\eqref{H1}`, `\eqref{H2}`) and Section 3 (`\label{T1}`,
`\eqref{G1}`, `\eqref{G3}`, `\eqref{G4}`) of `main.tex`
(`arXiv:2503.10113`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_10113

open PowerSeries

/-! ### Common Extraction and Cancellation Helpers -/

private lemma huffingFive_X_pow_sub_mul_mk {R : Type*} [CommRing R] (a : ℕ → R)
    {s : ℕ} (hs1 : 1 ≤ s) (hs4 : s ≤ 4) :
    huffingFive ((X : R⟦X⟧) ^ (5 - s) * mk a) =
      (X : R⟦X⟧) ^ 5 * expand 5 (NeZero.ne 5) (mk fun n ↦ a (5 * n + s)) := by
  ext d
  by_cases hd : 5 ∣ d
  · obtain ⟨m, rfl⟩ := hd
    rw [coeff_huffingFive_five_mul, coeff_X_pow_mul']
    cases m with
    | zero =>
      simp only [mul_zero, coeff_X_pow_mul', coeff_mk]
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
    | succ n =>
      have hge1 : 5 - s ≤ 5 * (n + 1) := by omega
      simp only [hge1, ↓reduceIte]
      rw [show 5 * (n + 1) = 5 * n + 5 by omega, coeff_X_pow_mul, coeff_expand_mul,
        coeff_mk, coeff_mk]
      congr 1; omega
  · rw [coeff_huffingFive_of_not_dvd _ hd]
    symm
    have hX5 : (X : R⟦X⟧) ^ 5 * expand 5 (NeZero.ne 5) (mk fun n ↦ a (5 * n + s)) =
        expand 5 (NeZero.ne 5) (X * mk fun n ↦ a (5 * n + s)) := by
      rw [map_mul, expand_X]
    rw [hX5, coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ hd]

private lemma cancel_X_pow_five_expand_five {R : Type*} [CommRing R] {f g : R⟦X⟧}
    (h : (X : R⟦X⟧) ^ 5 * expand 5 (NeZero.ne 5) f = (X : R⟦X⟧) ^ 5 * expand 5 (NeZero.ne 5) g) :
    f = g := by
  ext n
  have hn := congr_arg (coeff (5 * (n + 1))) h
  rw [coeff_X_pow_mul', coeff_X_pow_mul',
    ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
    show 5 * (n + 1) - 5 = 5 * n by omega, coeff_expand_mul, coeff_expand_mul] at hn
  exact hn

private lemma expand_five_pentagonal_inv_eq {R : Type*} [CommRing R] :
    expand 5 (NeZero.ne 5) (Ring.inverse (pentagonalSeries R)) =
      Ring.inverse (expand 5 (NeZero.ne 5) (pentagonalSeries R)) := by
  apply (isUnit_expand_pentagonalSeries R (NeZero.ne 5)).mul_right_cancel
  rw [Ring.inverse_mul_cancel _ (isUnit_expand_pentagonalSeries R (NeZero.ne 5)),
    ← map_mul, Ring.inverse_mul_cancel _ (isUnit_pentagonalSeries R), map_one]

private lemma expand_five_expand_five_gf {R : Type*} [CommRing R] (f : R⟦X⟧) :
    expand 5 (NeZero.ne 5) (expand 5 (NeZero.ne 5) f) = expand 25 (NeZero.ne 25) f := by
  ext d
  by_cases h25 : 25 ∣ d
  · obtain ⟨k, rfl⟩ := h25
    rw [coeff_expand_mul, show 25 * k = 5 * (5 * k) by omega, coeff_expand_mul, coeff_expand_mul]
  · rw [coeff_expand_of_not_dvd 25 (NeZero.ne 25) _ h25]
    by_cases h5 : 5 ∣ d
    · obtain ⟨m, rfl⟩ := h5
      rw [coeff_expand_mul, coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ (by omega)]
    · rw [coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ h5]

private lemma expand_five_term_shift (R : Type*) [CommRing R] {j : ℕ} (hj : 1 ≤ j) (p q : ℕ) :
    (X : R⟦X⟧) ^ 5 *
      expand 5 (NeZero.ne 5)
        ((X : R⟦X⟧) ^ (j - 1) * expand 5 (NeZero.ne 5) (pentagonalSeries R) ^ p *
          Ring.inverse (pentagonalSeries R) ^ q) =
      (X : R⟦X⟧) ^ (5 * j) * expand 25 (NeZero.ne 25) (pentagonalSeries R) ^ p *
        Ring.inverse (expand 5 (NeZero.ne 5) (pentagonalSeries R)) ^ q := by
  rw [map_mul, map_mul, map_pow, map_pow, map_pow, expand_X, ← pow_mul,
    expand_five_expand_five_gf, expand_five_pentagonal_inv_eq]
  calc (X : R⟦X⟧) ^ 5 *
        ((X : R⟦X⟧) ^ (5 * (j - 1)) * expand 25 (NeZero.ne 25) (pentagonalSeries R) ^ p *
          Ring.inverse (expand 5 (NeZero.ne 5) (pentagonalSeries R)) ^ q)
      = ((X : R⟦X⟧) ^ 5 * (X : R⟦X⟧) ^ (5 * (j - 1))) *
          expand 25 (NeZero.ne 25) (pentagonalSeries R) ^ p *
          Ring.inverse (expand 5 (NeZero.ne 5) (pentagonalSeries R)) ^ q := by ring
    _ = _ := by rw [← pow_add]; congr 3; omega

private lemma huffingFive_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (f : ι → R⟦X⟧) :
    huffingFive (∑ i ∈ s, f i) = ∑ i ∈ s, huffingFive (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma sum_expand_five_huffing {R : Type*} [CommRing R] {B : ℕ}
    (c : ℕ → R) (g : ℕ → R⟦X⟧) (h : ℕ → R⟦X⟧)
    (hg : ∀ i ∈ Finset.Icc 1 B, huffingFive (g i) = (X : R⟦X⟧) ^ 5 * expand 5 (NeZero.ne 5) (h i)) :
    huffingFive (∑ i ∈ Finset.Icc 1 B, c i • g i) =
      (X : R⟦X⟧) ^ 5 * expand 5 (NeZero.ne 5) (∑ i ∈ Finset.Icc 1 B, c i • h i) := by
  rw [huffingFive_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [huffingFive_smul, hg i hi, map_smul, mul_smul_comm]

/-! ### Hirschhorn--Hunt Generating Functions (`\eqref{H1}`, `\eqref{H2}`) -/

private lemma deltaFivePow_odd_step {k : ℕ} (hk : 1 ≤ k) :
    deltaFivePow (2 * k) = 4 * 5 ^ (2 * k - 1) + deltaFivePow (2 * k - 1) := by
  have h1 := twentyFour_mul_deltaFivePow (2 * k - 1)
  have h2 := twentyFour_mul_deltaFivePow (2 * k)
  have hodd : ¬ Even (2 * k - 1) := by
    rw [Nat.not_even_iff_odd]; exact ⟨k - 1, by omega⟩
  have hev : Even (2 * k) := ⟨k, by omega⟩
  rw [ite_eq_right hodd] at h1
  rw [ite_eq_left hev] at h2
  have hpow : 5 ^ (2 * k) = 5 * 5 ^ (2 * k - 1) := by
    rw [← pow_succ', show 2 * k - 1 + 1 = 2 * k by omega]
  omega

private lemma deltaFivePow_even_step (k : ℕ) :
    deltaFivePow (2 * k + 1) = 3 * 5 ^ (2 * k) + deltaFivePow (2 * k) := by
  have h1 := twentyFour_mul_deltaFivePow (2 * k)
  have h2 := twentyFour_mul_deltaFivePow (2 * k + 1)
  have hev : Even (2 * k) := ⟨k, by omega⟩
  have hodd : ¬ Even (2 * k + 1) := by
    rw [Nat.not_even_iff_odd]; exact ⟨k, rfl⟩
  rw [ite_eq_left hev] at h1
  rw [ite_eq_right hodd] at h2
  have hpow : 5 ^ (2 * k + 1) = 5 * 5 ^ (2 * k) := by rw [pow_succ']
  omega

private lemma mk_card_partition_eq_inv (R : Type*) [CommRing R] :
    mk (fun n : ℕ ↦ (Fintype.card (Nat.Partition n) : R)) =
      Ring.inverse (pentagonalSeries R) := by
  have hpart_ser : mk (fun n : ℕ ↦ (Fintype.card (Nat.Partition n) : R)) =
      Nat.Partition.partitionSeries R := by
    ext n
    rw [coeff_mk, Nat.Partition.coeff_partitionSeries]
  rw [hpart_ser]
  apply (isUnit_pentagonalSeries R).mul_right_cancel
  rw [Ring.inverse_mul_cancel _ (isUnit_pentagonalSeries R),
    Nat.Partition.partitionSeries_mul_pentagonalSeries]

private lemma expand_five_inv_expand_five (R : Type*) [CommRing R] :
    expand 5 (NeZero.ne 5) (Ring.inverse (expand 5 (NeZero.ne 5) (pentagonalSeries R))) =
      Ring.inverse (expand 25 (NeZero.ne 25) (pentagonalSeries R)) := by
  apply (isUnit_expand_pentagonalSeries R (NeZero.ne 25)).mul_right_cancel
  rw [Ring.inverse_mul_cancel _ (isUnit_expand_pentagonalSeries R (NeZero.ne 25)),
    ← expand_five_expand_five_gf, ← map_mul,
    Ring.inverse_mul_cancel _ (isUnit_expand_pentagonalSeries R (NeZero.ne 5)), map_one]

private lemma huffingFive_X_mul_inv_pentagonal (R : Type*) [CommRing R] :
    huffingFive ((X : R⟦X⟧) * Ring.inverse (pentagonalSeries R)) =
      expand 5 (NeZero.ne 5) (Ring.inverse (expand 5 (NeZero.ne 5) (pentagonalSeries R))) *
        huffingFive ((X : R⟦X⟧) * expand 25 (NeZero.ne 25) (pentagonalSeries R) *
          Ring.inverse (pentagonalSeries R)) := by
  rw [← huffingFive_expand_five_mul]
  congr 1
  rw [expand_five_inv_expand_five,
    ← mul_assoc (Ring.inverse (expand 25 (NeZero.ne 25) (pentagonalSeries R))),
    ← mul_assoc (Ring.inverse (expand 25 (NeZero.ne 25) (pentagonalSeries R))),
    mul_right_comm (Ring.inverse (expand 25 (NeZero.ne 25) (pentagonalSeries R))) (X : R⟦X⟧),
    Ring.inverse_mul_cancel _ (isUnit_expand_pentagonalSeries R (NeZero.ne 25)), one_mul]

private lemma hh_gf_one (R : Type*) [CommRing R] :
    mk (fun n ↦ (Fintype.card (Nat.Partition (5 * n + deltaFivePow 1)) : R)) =
      (5 : R) •
        (expand 5 (NeZero.ne 5) (pentagonalSeries R) ^ 5 *
          Ring.inverse (pentagonalSeries R) ^ 6) := by
  have hd1 : deltaFivePow 1 = 4 := by decide
  rw [hd1]
  have h1 := huffingFive_X_pow_sub_mul_mk
    (fun n : ℕ ↦ (Fintype.card (Nat.Partition n) : R)) (s := 4) (by decide) (by decide)
  rw [show 5 - 4 = 1 by decide, pow_one, mk_card_partition_eq_inv,
    huffingFive_X_mul_inv_pentagonal] at h1
  have hhi := hh_huffing_pow R (i := 1) (le_refl 1)
  rw [pow_one, Finset.Icc_self, Finset.sum_singleton, hhMatrix_one_one, Nat.cast_ofNat,
    pow_one] at hhi
  rw [hhi, expand_five_inv_expand_five] at h1
  have hsh := expand_five_term_shift R (le_refl 1) 5 6
  rw [Nat.sub_self, pow_zero, one_mul, mul_one] at hsh
  apply cancel_X_pow_five_expand_five
  rw [← h1, mul_smul_comm, map_smul, mul_smul_comm, hsh]
  congr 1
  have hF25_c : Ring.inverse (expand 25 (NeZero.ne 25) (pentagonalSeries R)) *
      expand 25 (NeZero.ne 25) (pentagonalSeries R) ^ 6 =
      expand 25 (NeZero.ne 25) (pentagonalSeries R) ^ 5 := by
    rw [show (6 : ℕ) = 1 + 5 by decide, pow_add, pow_one, ← mul_assoc,
      Ring.inverse_mul_cancel _ (isUnit_expand_pentagonalSeries R (NeZero.ne 25)), one_mul]
  rw [← mul_assoc (Ring.inverse (expand 25 (NeZero.ne 25) (pentagonalSeries R))),
    mul_left_comm (Ring.inverse (expand 25 (NeZero.ne 25) (pentagonalSeries R))) ((X : R⟦X⟧) ^ 5),
    hF25_c]

private lemma hh_gf_odd_to_even (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    (ih : mk (fun n ↦ (Fintype.card (Nat.Partition (5 ^ (2 * k - 1) * n +
        deltaFivePow (2 * k - 1))) : R)) =
      ∑ j ∈ Finset.Icc 1 (5 ^ (2 * k - 1)),
        (hhCoeff (2 * k - 1) j : R) •
          ((X : R⟦X⟧) ^ (j - 1) *
            expand 5 (NeZero.ne 5) (pentagonalSeries R) ^ (6 * j - 1) *
            Ring.inverse (pentagonalSeries R) ^ (6 * j))) :
    mk (fun n ↦ (Fintype.card (Nat.Partition (5 ^ (2 * k) * n +
        deltaFivePow (2 * k))) : R)) =
      ∑ j ∈ Finset.Icc 1 (5 ^ (2 * k)),
        (hhCoeff (2 * k) j : R) •
          ((X : R⟦X⟧) ^ (j - 1) *
            expand 5 (NeZero.ne 5) (pentagonalSeries R) ^ (6 * j) *
            Ring.inverse (pentagonalSeries R) ^ (6 * j + 1)) := by
  set F1 := pentagonalSeries R
  set F5 := expand 5 (NeZero.ne 5) F1
  set F25 := expand 25 (NeZero.ne 25) F1
  have h1 := huffingFive_X_pow_sub_mul_mk
    (fun n : ℕ ↦ (Fintype.card (Nat.Partition (5 ^ (2 * k - 1) * n +
      deltaFivePow (2 * k - 1))) : R))
    (s := 4) (by decide) (by decide)
  simp only [Nat.reduceSub, pow_one] at h1
  have hidx : (fun n : ℕ ↦ (Fintype.card (Nat.Partition (5 ^ (2 * k - 1) * (5 * n + 4) +
      deltaFivePow (2 * k - 1))) : R)) =
      fun n : ℕ ↦ (Fintype.card (Nat.Partition (5 ^ (2 * k) * n +
        deltaFivePow (2 * k))) : R) := by
    funext n
    have harg : 5 ^ (2 * k - 1) * (5 * n + 4) + deltaFivePow (2 * k - 1) =
        5 ^ (2 * k) * n + deltaFivePow (2 * k) := by
      rw [deltaFivePow_odd_step hk, show 5 ^ (2 * k) = 5 ^ (2 * k - 1) * 5 by
        rw [← pow_succ, show 2 * k - 1 + 1 = 2 * k by omega]]
      ring
    simp only [harg]
  rw [hidx, ih, Finset.mul_sum] at h1
  have hterm : ∀ j ∈ Finset.Icc 1 (5 ^ (2 * k - 1)),
      huffingFive ((X : R⟦X⟧) * ((hhCoeff (2 * k - 1) j : R) •
        ((X : R⟦X⟧) ^ (j - 1) * F5 ^ (6 * j - 1) * Ring.inverse F1 ^ (6 * j)))) =
      (X : R⟦X⟧) ^ 5 * expand 5 (NeZero.ne 5)
        (∑ r ∈ Finset.Icc 1 (5 * j),
          (hhCoeff (2 * k - 1) j * hhMatrix (6 * j) (j + r) : R) •
            ((X : R⟦X⟧) ^ (r - 1) * F5 ^ (6 * r) * Ring.inverse F1 ^ (6 * r + 1))) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [mul_smul_comm, huffingFive_smul]
    have hX : (X : R⟦X⟧) * ((X : R⟦X⟧) ^ (j - 1) * F5 ^ (6 * j - 1) * Ring.inverse F1 ^ (6 * j)) =
        (X : R⟦X⟧) ^ j * F5 ^ (6 * j - 1) * Ring.inverse F1 ^ (6 * j) := by
      have hj1 : 1 + (j - 1) = j := by omega
      calc (X : R⟦X⟧) * ((X : R⟦X⟧) ^ (j - 1) * F5 ^ (6 * j - 1) * Ring.inverse F1 ^ (6 * j))
          = ((X : R⟦X⟧) ^ 1 * (X : R⟦X⟧) ^ (j - 1)) * F5 ^ (6 * j - 1) *
              Ring.inverse F1 ^ (6 * j) := by ring
        _ = _ := by rw [← pow_add, hj1]
    dsimp only [F1, F5] at hX ⊢
    rw [hX, hh_lemma_H6i R hj.1, Finset.smul_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_Icc] at hr
    rw [smul_smul, ← Nat.cast_mul, map_smul, mul_smul_comm]
    congr 1
    exact (expand_five_term_shift R hr.1 (6 * r) (6 * r + 1)).symm
  rw [huffingFive_sum, Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    ← map_sum (expand 5 (NeZero.ne 5))] at h1
  apply cancel_X_pow_five_expand_five
  rw [← h1]
  refine congr_arg (fun s ↦ (X : R⟦X⟧) ^ 5 * expand 5 (NeZero.ne 5) s) ?_
  have hpow : 5 ^ (2 * k) = 5 * 5 ^ (2 * k - 1) := by
    rw [← pow_succ', show 2 * k - 1 + 1 = 2 * k by omega]
  have hsub_ext : ∀ j ∈ Finset.Icc 1 (5 ^ (2 * k - 1)),
      (∑ r ∈ Finset.Icc 1 (5 * j),
        (hhCoeff (2 * k - 1) j * hhMatrix (6 * j) (j + r) : R) •
          ((X : R⟦X⟧) ^ (r - 1) * F5 ^ (6 * r) * Ring.inverse F1 ^ (6 * r + 1))) =
      ∑ r ∈ Finset.Icc 1 (5 ^ (2 * k)),
        (hhCoeff (2 * k - 1) j * hhMatrix (6 * j) (j + r) : R) •
          ((X : R⟦X⟧) ^ (r - 1) * F5 ^ (6 * r) * Ring.inverse F1 ^ (6 * r + 1)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hj1 := hj.1; have hj2 := hj.2
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : 5 * j ≤ 5 ^ (2 * k)))
      fun r hr hnot ↦ ?_
    rw [Finset.mem_Icc] at hr hnot; push Not at hnot
    have hgt := hnot hr.1
    rw [hhMatrix_eq_zero_of_lt (by omega : 6 * j < j + r),
      Nat.cast_zero, mul_zero, zero_smul]
  rw [Finset.sum_congr rfl hsub_ext, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_Icc] at hr
  rw [← Finset.sum_smul]
  congr 1
  have hodd : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
  rw [show 2 * k = (2 * k - 1) + 1 by omega, hhCoeff_succ_odd hodd hr.1, Nat.cast_sum]
  simp only [Nat.add_sub_cancel, Nat.cast_mul]

private lemma hh_gf_even_to_odd (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    (ih : mk (fun n ↦ (Fintype.card (Nat.Partition (5 ^ (2 * k) * n +
        deltaFivePow (2 * k))) : R)) =
      ∑ j ∈ Finset.Icc 1 (5 ^ (2 * k)),
        (hhCoeff (2 * k) j : R) •
          ((X : R⟦X⟧) ^ (j - 1) *
            expand 5 (NeZero.ne 5) (pentagonalSeries R) ^ (6 * j) *
            Ring.inverse (pentagonalSeries R) ^ (6 * j + 1))) :
    mk (fun n ↦ (Fintype.card (Nat.Partition (5 ^ (2 * (k + 1) - 1) * n +
        deltaFivePow (2 * (k + 1) - 1))) : R)) =
      ∑ j ∈ Finset.Icc 1 (5 ^ (2 * (k + 1) - 1)),
        (hhCoeff (2 * (k + 1) - 1) j : R) •
          ((X : R⟦X⟧) ^ (j - 1) *
            expand 5 (NeZero.ne 5) (pentagonalSeries R) ^ (6 * j - 1) *
            Ring.inverse (pentagonalSeries R) ^ (6 * j)) := by
  have hk_eq : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [hk_eq]
  set F1 := pentagonalSeries R
  set F5 := expand 5 (NeZero.ne 5) F1
  set F25 := expand 25 (NeZero.ne 25) F1
  have h1 := huffingFive_X_pow_sub_mul_mk
    (fun n : ℕ ↦ (Fintype.card (Nat.Partition (5 ^ (2 * k) * n +
      deltaFivePow (2 * k))) : R))
    (s := 3) (by decide) (by decide)
  simp only [Nat.reduceSub] at h1
  have hidx : (fun n : ℕ ↦ (Fintype.card (Nat.Partition (5 ^ (2 * k) * (5 * n + 3) +
      deltaFivePow (2 * k))) : R)) =
      fun n : ℕ ↦ (Fintype.card (Nat.Partition (5 ^ (2 * k + 1) * n +
        deltaFivePow (2 * k + 1))) : R) := by
    funext n
    have harg : 5 ^ (2 * k) * (5 * n + 3) + deltaFivePow (2 * k) =
        5 ^ (2 * k + 1) * n + deltaFivePow (2 * k + 1) := by
      rw [deltaFivePow_even_step k, pow_succ]
      ring
    simp only [harg]
  rw [hidx, ih, Finset.mul_sum] at h1
  have hterm : ∀ j ∈ Finset.Icc 1 (5 ^ (2 * k)),
      huffingFive ((X : R⟦X⟧) ^ 2 * ((hhCoeff (2 * k) j : R) •
        ((X : R⟦X⟧) ^ (j - 1) * F5 ^ (6 * j) * Ring.inverse F1 ^ (6 * j + 1)))) =
      (X : R⟦X⟧) ^ 5 * expand 5 (NeZero.ne 5)
        (∑ r ∈ Finset.Icc 1 (5 * j + 1),
          (hhCoeff (2 * k) j * hhMatrix (6 * j + 1) (j + r) : R) •
            ((X : R⟦X⟧) ^ (r - 1) * F5 ^ (6 * r - 1) * Ring.inverse F1 ^ (6 * r))) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [mul_smul_comm, huffingFive_smul]
    have hX : (X : R⟦X⟧) ^ 2 *
        ((X : R⟦X⟧) ^ (j - 1) * F5 ^ (6 * j) * Ring.inverse F1 ^ (6 * j + 1)) =
        (X : R⟦X⟧) ^ (j + 1) * F5 ^ (6 * j) * Ring.inverse F1 ^ (6 * j + 1) := by
      have hj1 : 2 + (j - 1) = j + 1 := by omega
      calc (X : R⟦X⟧) ^ 2 * ((X : R⟦X⟧) ^ (j - 1) * F5 ^ (6 * j) * Ring.inverse F1 ^ (6 * j + 1))
          = ((X : R⟦X⟧) ^ 2 * (X : R⟦X⟧) ^ (j - 1)) * F5 ^ (6 * j) *
              Ring.inverse F1 ^ (6 * j + 1) := by ring
        _ = _ := by rw [← pow_add, hj1]
    dsimp only [F1, F5] at hX ⊢
    rw [hX, hh_lemma_H6i_add_one R hj.1, Finset.smul_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_Icc] at hr
    rw [smul_smul, ← Nat.cast_mul, map_smul, mul_smul_comm]
    congr 1
    exact (expand_five_term_shift R hr.1 (6 * r - 1) (6 * r)).symm
  rw [huffingFive_sum, Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    ← map_sum (expand 5 (NeZero.ne 5))] at h1
  apply cancel_X_pow_five_expand_five
  rw [← h1]
  refine congr_arg (fun s ↦ (X : R⟦X⟧) ^ 5 * expand 5 (NeZero.ne 5) s) ?_
  have hA : 1 ≤ 5 ^ (2 * k) := Nat.one_le_pow _ _ (by decide)
  have hpow : 5 ^ (2 * k + 1) = 5 * 5 ^ (2 * k) := by rw [pow_succ']
  have hsub_ext : ∀ j ∈ Finset.Icc 1 (5 ^ (2 * k)),
      (∑ r ∈ Finset.Icc 1 (5 * j + 1),
        (hhCoeff (2 * k) j * hhMatrix (6 * j + 1) (j + r) : R) •
          ((X : R⟦X⟧) ^ (r - 1) * F5 ^ (6 * r - 1) * Ring.inverse F1 ^ (6 * r))) =
      ∑ r ∈ Finset.Icc 1 (5 ^ (2 * k + 1)),
        (hhCoeff (2 * k) j * hhMatrix (6 * j + 1) (j + r) : R) •
          ((X : R⟦X⟧) ^ (r - 1) * F5 ^ (6 * r - 1) * Ring.inverse F1 ^ (6 * r)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hj1 := hj.1; have hj2 := hj.2
    have h1 : (∑ r ∈ Finset.Icc 1 (5 * j + 1),
          (hhCoeff (2 * k) j * hhMatrix (6 * j + 1) (j + r) : R) •
            ((X : R⟦X⟧) ^ (r - 1) * F5 ^ (6 * r - 1) * Ring.inverse F1 ^ (6 * r))) =
        ∑ r ∈ Finset.Icc 1 (max (5 * j + 1) (5 ^ (2 * k + 1))),
          (hhCoeff (2 * k) j * hhMatrix (6 * j + 1) (j + r) : R) •
            ((X : R⟦X⟧) ^ (r - 1) * F5 ^ (6 * r - 1) * Ring.inverse F1 ^ (6 * r)) := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_left _ _)) fun r hr hnot ↦ ?_
      rw [Finset.mem_Icc] at hr hnot; push Not at hnot
      have hgt := hnot hr.1
      rw [hhMatrix_eq_zero_of_lt (by omega : 6 * j + 1 < j + r),
        Nat.cast_zero, mul_zero, zero_smul]
    have h2 : (∑ r ∈ Finset.Icc 1 (5 ^ (2 * k + 1)),
          (hhCoeff (2 * k) j * hhMatrix (6 * j + 1) (j + r) : R) •
            ((X : R⟦X⟧) ^ (r - 1) * F5 ^ (6 * r - 1) * Ring.inverse F1 ^ (6 * r))) =
        ∑ r ∈ Finset.Icc 1 (max (5 * j + 1) (5 ^ (2 * k + 1))),
          (hhCoeff (2 * k) j * hhMatrix (6 * j + 1) (j + r) : R) •
            ((X : R⟦X⟧) ^ (r - 1) * F5 ^ (6 * r - 1) * Ring.inverse F1 ^ (6 * r)) := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_right _ _)) fun r hr hnot ↦ ?_
      rw [Finset.mem_Icc] at hr hnot; push Not at hnot
      have hgt := hnot hr.1
      rw [hhCoeff_eq_zero_of_ge (by omega : 1 ≤ 2 * k) j (by omega),
        Nat.cast_zero, zero_mul, zero_smul]
    rw [h1, h2]
  rw [Finset.sum_congr rfl hsub_ext, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_Icc] at hr
  rw [← Finset.sum_smul]
  congr 1
  have hpos : 1 ≤ 2 * k := by omega
  have hev : Even (2 * k) := ⟨k, two_mul k⟩
  rw [hhCoeff_succ_even hpos hev hr.1, Nat.cast_sum]
  simp only [Nat.cast_mul]

/-- Hirschhorn--Hunt generating function (`\eqref{H1}`) for odd powers $5^{2k-1}$ ($k \ge 1$):
$$\sum_{n \ge 0} p(5^{2k-1} n + \delta_{2k-1}) q^n =
  \sum_{j \ge 1} x_{2k-1, j} \, q^{j-1} \frac{f_5^{6j-1}}{f_1^{6j}}.$$ -/
theorem hh_gf_odd (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    mk (fun n ↦ (Fintype.card (Nat.Partition (5 ^ (2 * k - 1) * n +
        deltaFivePow (2 * k - 1))) : R)) =
      ∑ j ∈ Finset.Icc 1 (5 ^ (2 * k - 1)),
        (hhCoeff (2 * k - 1) j : R) •
          ((X : R⟦X⟧) ^ (j - 1) *
            expand 5 (NeZero.ne 5) (pentagonalSeries R) ^ (6 * j - 1) *
            Ring.inverse (pentagonalSeries R) ^ (6 * j)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [mul_one, Nat.reduceSub, pow_one]
    rw [hh_gf_one R, Finset.sum_eq_single 1]
    · simp [hhCoeff_one_one]
    · intro x _ hx1
      rw [hhCoeff_one_of_ne_one hx1, Nat.cast_zero, zero_smul]
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨le_refl 1, by decide⟩) hnot
  | succ k hk ih =>
    exact hh_gf_even_to_odd R hk (hh_gf_odd_to_even R hk ih)

/-- Hirschhorn--Hunt generating function (`\eqref{H2}`) for even powers $5^{2k}$ ($k \ge 1$):
$$\sum_{n \ge 0} p(5^{2k} n + \delta_{2k}) q^n =
  \sum_{j \ge 1} x_{2k, j} \, q^{j-1} \frac{f_5^{6j}}{f_1^{6j+1}}.$$ -/
theorem hh_gf_even (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    mk (fun n ↦ (Fintype.card (Nat.Partition (5 ^ (2 * k) * n +
        deltaFivePow (2 * k))) : R)) =
      ∑ j ∈ Finset.Icc 1 (5 ^ (2 * k)),
        (hhCoeff (2 * k) j : R) •
          ((X : R⟦X⟧) ^ (j - 1) *
            expand 5 (NeZero.ne 5) (pentagonalSeries R) ^ (6 * j) *
            Ring.inverse (pentagonalSeries R) ^ (6 * j + 1)) :=
  hh_gf_odd_to_even R hk (hh_gf_odd R hk)

/-! ### Arithmetic Progression Offsets and Theorems 3.1--3.2 (`\eqref{G1}`, `\eqref{G3}`) -/

/-- The arithmetic progression residue $\frac{18 \cdot 5^{2k+\beta-1} + 5^{2k-1} + 1}{24}$ appearing
in `\eqref{c1}` and `\eqref{G1}`. -/
def offsetOdd (k β : ℕ) : ℕ :=
  (18 * 5 ^ (2 * k + β - 1) + 5 ^ (2 * k - 1) + 1) / 24

theorem offsetOdd_def (k β : ℕ) :
    offsetOdd k β = (18 * 5 ^ (2 * k + β - 1) + 5 ^ (2 * k - 1) + 1) / 24 := rfl

/-- The arithmetic progression residue $\frac{14 \cdot 5^{2k+2\beta-1} + 5^{2k} + 1}{24}$ appearing
in `\eqref{c2}` and `\eqref{G3}`. -/
def offsetEvenOddBeta (k β : ℕ) : ℕ :=
  (14 * 5 ^ (2 * k + 2 * β - 1) + 5 ^ (2 * k) + 1) / 24

theorem offsetEvenOddBeta_def (k β : ℕ) :
    offsetEvenOddBeta k β = (14 * 5 ^ (2 * k + 2 * β - 1) + 5 ^ (2 * k) + 1) / 24 := rfl

/-- The arithmetic progression residue $\frac{22 \cdot 5^{2k+2\beta} + 5^{2k} + 1}{24}$ appearing
in `\eqref{c3}` and `\eqref{G4}`. -/
def offsetEvenEvenBeta (k β : ℕ) : ℕ :=
  (22 * 5 ^ (2 * k + 2 * β) + 5 ^ (2 * k) + 1) / 24

theorem offsetEvenEvenBeta_def (k β : ℕ) :
    offsetEvenEvenBeta k β = (22 * 5 ^ (2 * k + 2 * β) + 5 ^ (2 * k) + 1) / 24 := rfl

private lemma twentyFour_dvd_fivePow_odd_sub_five {a : ℕ} (ha : Odd a) :
    (24 : ℤ) ∣ (5 : ℤ) ^ a - 5 := by
  obtain ⟨t, rfl⟩ := ha
  induction t with
  | zero => norm_num
  | succ t ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨25 * q + 5, ?_⟩
    have hp : (5 : ℤ) ^ (2 * (t + 1) + 1) = 25 * (5 : ℤ) ^ (2 * t + 1) := by
      rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 2 by omega, pow_add]; ring
    linarith

private lemma twentyFour_dvd_fivePow_even_sub_one {a : ℕ} (ha : Even a) :
    (24 : ℤ) ∣ (5 : ℤ) ^ a - 1 := by
  obtain ⟨t, rfl⟩ := ha
  induction t with
  | zero => norm_num
  | succ t ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨25 * q + 1, ?_⟩
    have hp : (5 : ℤ) ^ (t + 1 + (t + 1)) = 25 * (5 : ℤ) ^ (t + t) := by
      rw [show t + 1 + (t + 1) = (t + t) + 2 by omega, pow_add]; ring
    linarith

theorem twentyFour_mul_offsetOdd {k : ℕ} (hk : 1 ≤ k) (β : ℕ) :
    24 * offsetOdd k β = 18 * 5 ^ (2 * k + β - 1) + 5 ^ (2 * k - 1) + 1 := by
  refine Nat.mul_div_cancel' ?_
  rw [← Int.ofNat_dvd]
  push_cast
  obtain ⟨q1, hq1⟩ := twentyFour_dvd_fivePow_odd_sub_five (⟨k - 1, by omega⟩ : Odd (2 * k - 1))
  rcases Nat.even_or_odd (2 * k + β - 1) with hev | hodd
  · obtain ⟨q2, hq2⟩ := twentyFour_dvd_fivePow_even_sub_one hev
    refine ⟨18 * q2 + q1 + 1, ?_⟩
    linarith
  · obtain ⟨q2, hq2⟩ := twentyFour_dvd_fivePow_odd_sub_five hodd
    refine ⟨18 * q2 + q1 + 4, ?_⟩
    linarith

theorem offsetOdd_zero {k : ℕ} (hk : 1 ≤ k) :
    offsetOdd k 0 = deltaFivePow (2 * k - 1) := by
  have h1 := twentyFour_mul_offsetOdd hk 0
  have h2 := twentyFour_mul_deltaFivePow (2 * k - 1)
  have hodd : ¬ Even (2 * k - 1) := by
    rw [Nat.not_even_iff_odd]; exact ⟨k - 1, by omega⟩
  rw [ite_eq_right hodd] at h2
  simp only [add_zero] at h1
  omega

theorem offsetOdd_succ {k : ℕ} (hk : 1 ≤ k) (β : ℕ) :
    offsetOdd k (β + 1) = 3 * 5 ^ (2 * k + β - 1) + offsetOdd k β := by
  have h1 := twentyFour_mul_offsetOdd hk β
  have h2 := twentyFour_mul_offsetOdd hk (β + 1)
  have hp : 5 ^ (2 * k + (β + 1) - 1) = 5 * 5 ^ (2 * k + β - 1) := by
    rw [show 2 * k + (β + 1) - 1 = (2 * k + β - 1) + 1 by omega, pow_succ']
  rw [hp] at h2
  omega

theorem twentyFour_mul_offsetEvenOddBeta {k : ℕ} (hk : 1 ≤ k) (β : ℕ) :
    24 * offsetEvenOddBeta k β = 14 * 5 ^ (2 * k + 2 * β - 1) + 5 ^ (2 * k) + 1 := by
  refine Nat.mul_div_cancel' ?_
  rw [← Int.ofNat_dvd]
  push_cast
  obtain ⟨q1, hq1⟩ := twentyFour_dvd_fivePow_odd_sub_five
    (⟨k + β - 1, by omega⟩ : Odd (2 * k + 2 * β - 1))
  obtain ⟨q2, hq2⟩ := twentyFour_dvd_fivePow_even_sub_one (⟨k, by omega⟩ : Even (2 * k))
  refine ⟨14 * q1 + q2 + 3, ?_⟩
  linarith

theorem twentyFour_mul_offsetEvenEvenBeta (k β : ℕ) :
    24 * offsetEvenEvenBeta k β = 22 * 5 ^ (2 * k + 2 * β) + 5 ^ (2 * k) + 1 := by
  refine Nat.mul_div_cancel' ?_
  rw [← Int.ofNat_dvd]
  push_cast
  obtain ⟨q1, hq1⟩ := twentyFour_dvd_fivePow_even_sub_one
    (⟨k + β, by omega⟩ : Even (2 * k + 2 * β))
  obtain ⟨q2, hq2⟩ := twentyFour_dvd_fivePow_even_sub_one (⟨k, by omega⟩ : Even (2 * k))
  refine ⟨22 * q1 + q2 + 1, ?_⟩
  linarith

theorem offsetEvenOddBeta_zero {k : ℕ} (hk : 1 ≤ k) :
    offsetEvenOddBeta k 0 = deltaFivePow (2 * k - 1) := by
  have h1 := twentyFour_mul_offsetEvenOddBeta hk 0
  have h2 := twentyFour_mul_deltaFivePow (2 * k - 1)
  have hodd : ¬ Even (2 * k - 1) := by
    rw [Nat.not_even_iff_odd]; exact ⟨k - 1, by omega⟩
  rw [ite_eq_right hodd] at h2
  have hp : 5 ^ (2 * k) = 5 * 5 ^ (2 * k - 1) := by
    rw [← pow_succ', show 2 * k - 1 + 1 = 2 * k by omega]
  simp only [mul_zero, add_zero] at h1
  rw [hp] at h1
  omega

theorem offsetEvenEvenBeta_eq_add_offsetEvenOddBeta {k : ℕ} (hk : 1 ≤ k) (β : ℕ) :
    offsetEvenEvenBeta k β = 4 * 5 ^ (2 * k + 2 * β - 1) + offsetEvenOddBeta k β := by
  have h1 := twentyFour_mul_offsetEvenOddBeta hk β
  have h2 := twentyFour_mul_offsetEvenEvenBeta k β
  have hp : 5 ^ (2 * k + 2 * β) = 5 * 5 ^ (2 * k + 2 * β - 1) := by
    rw [← pow_succ', show 2 * k + 2 * β - 1 + 1 = 2 * k + 2 * β by omega]
  rw [hp] at h2
  omega

theorem offsetEvenOddBeta_succ {k : ℕ} (hk : 1 ≤ k) (β : ℕ) :
    offsetEvenOddBeta k (β + 1) = 2 * 5 ^ (2 * k + 2 * β) + offsetEvenEvenBeta k β := by
  have h1 := twentyFour_mul_offsetEvenEvenBeta k β
  have h2 := twentyFour_mul_offsetEvenOddBeta hk (β + 1)
  have hp : 5 ^ (2 * k + 2 * (β + 1) - 1) = 5 * 5 ^ (2 * k + 2 * β) := by
    rw [show 2 * k + 2 * (β + 1) - 1 = (2 * k + 2 * β) + 1 by omega, pow_succ']
  rw [hp] at h2
  omega

private lemma mk_progression_expand_mul {R : Type*} [CommRing R] {M r : ℕ} (hM : M ≠ 0)
    (hr : r < M) (A B : R⟦X⟧) :
    mk (fun n ↦ coeff (M * n + r) (expand M hM A * B)) =
      A * mk (fun n ↦ coeff (M * n + r) B) := by
  ext n
  rw [coeff_mk, coeff_mul, coeff_mul,
    ← Finset.sum_filter_of_ne (p := fun p : ℕ × ℕ ↦ M ∣ p.1) (fun p _ hne ↦ by
      by_contra hnot
      exact hne (by rw [coeff_expand_of_not_dvd M hM A hnot, zero_mul]))]
  symm
  refine Finset.sum_nbij' (fun i : ℕ × ℕ ↦ (M * i.1, M * i.2 + r))
    (fun p : ℕ × ℕ ↦ (p.1 / M, n - p.1 / M)) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hi
    rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
    refine ⟨?_, dvd_mul_right M i.1⟩
    calc M * i.1 + (M * i.2 + r) = M * (i.1 + i.2) + r := by ring
      _ = M * n + r := by rw [hi]
  · intro p hp
    rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    obtain ⟨q, hq⟩ := hp.2
    have hq' : (M * q) / M = q := Nat.mul_div_right q (Nat.pos_of_ne_zero hM)
    rw [hq, hq']
    have hqle : q ≤ n := by
      by_contra hlt
      push Not at hlt
      have hge : M * (n + 1) ≤ M * q := Nat.mul_le_mul_left M hlt
      have hM1 : M * (n + 1) = M * n + M := by ring
      omega
    omega
  · intro i hi
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hi
    have hi1 : (M * i.1) / M = i.1 := Nat.mul_div_right i.1 (Nat.pos_of_ne_zero hM)
    ext <;> dsimp only <;> omega
  · intro p hp
    rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
    obtain ⟨q, hq⟩ := hp.2
    have hq' : (M * q) / M = q := Nat.mul_div_right q (Nat.pos_of_ne_zero hM)
    have hqle : q ≤ n := by
      by_contra hlt
      push Not at hlt
      have hge : M * (n + 1) ≤ M * q := Nat.mul_le_mul_left M hlt
      have hM1 : M * (n + 1) = M * n + M := by ring
      omega
    have hadd : M * (n - q) + M * q = M * n := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hqle]
    have hp1 : M * q + p.2 = M * n + r := by simpa [hq] using hp.1
    ext
    · dsimp only; rw [hq, hq']
    · dsimp only; rw [hq, hq']; omega
  · intro i _
    dsimp only
    rw [coeff_expand_mul, coeff_mk]

private lemma twoColorMultSeries_fivePow_eq (R : Type*) [CommRing R] (m : ℕ) :
    twoColorMultPartitionSeries R (5 ^ m) =
      expand (5 ^ m) (NeZero.ne (5 ^ m)) (Ring.inverse (pentagonalSeries R)) *
        mk (fun n ↦ (Fintype.card (Nat.Partition n) : R)) := by
  have hpart_ser : mk (fun n : ℕ ↦ (Fintype.card (Nat.Partition n) : R)) =
      Nat.Partition.partitionSeries R := by
    ext n; simp [Nat.Partition.coeff_partitionSeries]
  have hp_eq : mk (fun n : ℕ ↦ (Fintype.card (Nat.Partition n) : R)) =
      Ring.inverse (pentagonalSeries R) := by
    rw [hpart_ser]
    apply (isUnit_pentagonalSeries R).mul_right_cancel
    rw [Ring.inverse_mul_cancel _ (isUnit_pentagonalSeries R),
      Nat.Partition.partitionSeries_mul_pentagonalSeries]
  have hinv : expand (5 ^ m) (NeZero.ne (5 ^ m)) (Ring.inverse (pentagonalSeries R)) =
      Ring.inverse (expand (5 ^ m) (NeZero.ne (5 ^ m)) (pentagonalSeries R)) := by
    apply (isUnit_expand_pentagonalSeries R (NeZero.ne (5 ^ m))).mul_right_cancel
    rw [Ring.inverse_mul_cancel _ (isUnit_expand_pentagonalSeries R (NeZero.ne (5 ^ m))),
      ← map_mul, Ring.inverse_mul_cancel _ (isUnit_pentagonalSeries R), map_one]
  rw [twoColorMultPartitionSeries_eq_ringInverse R (NeZero.ne (5 ^ m)), hp_eq, hinv, mul_comm]

private lemma twoColorMult_gf_odd_zero (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    mk (fun n ↦
      (twoColorMultPartitionCount (5 ^ (2 * k - 1))
        (5 ^ (2 * k - 1) * n + offsetOdd k 0) : R)) =
      ∑ i ∈ Finset.Icc 1 (5 ^ (2 * k - 1)),
        (seqYOdd k 1 i : R) •
          ((X : R⟦X⟧) ^ (i - 1) *
            expand 5 (NeZero.ne 5) (pentagonalSeries R) ^ (6 * i - 1) *
            Ring.inverse (pentagonalSeries R) ^ (6 * i + 1)) := by
  rw [offsetOdd_zero hk]
  have hmk : mk (fun n ↦
      (twoColorMultPartitionCount (5 ^ (2 * k - 1))
        (5 ^ (2 * k - 1) * n + deltaFivePow (2 * k - 1)) : R)) =
      mk (fun n ↦ coeff (5 ^ (2 * k - 1) * n + deltaFivePow (2 * k - 1))
        (twoColorMultPartitionSeries R (5 ^ (2 * k - 1)))) := by
    ext n; simp
  rw [hmk, twoColorMultSeries_fivePow_eq R (2 * k - 1),
    mk_progression_expand_mul (NeZero.ne (5 ^ (2 * k - 1)))
      (deltaFivePow_lt (by omega : 1 ≤ 2 * k - 1))]
  have hpart : mk (fun n ↦ coeff (5 ^ (2 * k - 1) * n + deltaFivePow (2 * k - 1))
      (mk fun m ↦ (Fintype.card (Nat.Partition m) : R))) =
      mk (fun n ↦ (Fintype.card (Nat.Partition (5 ^ (2 * k - 1) * n +
        deltaFivePow (2 * k - 1))) : R)) := by
    ext n; simp
  rw [hpart, hh_gf_odd R hk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_smul_comm]
  congr 1
  ring

private lemma seqYOdd_eq_zero_of_ge_tight {k : ℕ} (hk : 1 ≤ k) :
    ∀ (m j : ℕ), 1 ≤ m → 5 ^ (2 * k + m - 2) ≤ j → seqYOdd k m j = 0
  | 0, _, hm, _ => by omega
  | 1, j, _, hj => hhCoeff_eq_zero_of_ge (by omega) j hj
  | _ + 2, 0, _, _ => rfl
  | m + 2, j + 1, _, hj => by
      rw [seqYOdd_succ (by omega : 1 ≤ m + 1) (by omega : 1 ≤ j + 1)]
      have hpow : 5 ^ (2 * k + (m + 2) - 2) = 5 * 5 ^ (2 * k + (m + 1) - 2) := by
        rw [show 2 * k + (m + 2) - 2 = (2 * k + (m + 1) - 2) + 1 by omega, pow_succ']
      rw [hpow] at hj
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      by_cases hib : 5 ^ (2 * k + (m + 1) - 2) ≤ i
      · rw [seqYOdd_eq_zero_of_ge_tight hk (m + 1) i (by omega) hib, zero_mul]
      · have hlt : i < 5 ^ (2 * k + (m + 1) - 2) := by omega
        have h5i : 5 * (i + 1) ≤ 5 * 5 ^ (2 * k + (m + 1) - 2) := Nat.mul_le_mul_left 5 (by omega)
        rw [hhMatrix_eq_zero_of_lt (by omega : 6 * i + 1 < j + 1 + i), mul_zero]

private lemma seqYEven_eq_zero_of_ge_tight {k : ℕ} (hk : 1 ≤ k) :
    ∀ (m j : ℕ), 1 ≤ m → 5 ^ (2 * k + m - 2) ≤ j → seqYEven k m j = 0
  | 0, _, hm, _ => by omega
  | 1, j, _, hj => hhCoeff_eq_zero_of_ge (by omega) j hj
  | _ + 2, 0, _, _ => rfl
  | m + 2, j + 1, _, hj => by
      have hpow : 5 ^ (2 * k + (m + 2) - 2) = 5 * 5 ^ (2 * k + (m + 1) - 2) := by
        rw [show 2 * k + (m + 2) - 2 = (2 * k + (m + 1) - 2) + 1 by omega, pow_succ']
      rw [hpow] at hj
      by_cases hev : Even (m + 1)
      · rw [seqYEven_succ_even (by omega : 1 ≤ m + 1) hev (by omega : 1 ≤ j + 1)]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Finset.mem_Icc] at hi
        by_cases hib : 5 ^ (2 * k + (m + 1) - 2) ≤ i
        · rw [seqYEven_eq_zero_of_ge_tight hk (m + 1) i (by omega) hib, zero_mul]
        · have hlt : i < 5 ^ (2 * k + (m + 1) - 2) := by omega
          have h5i : 5 * (i + 1) ≤ 5 * 5 ^ (2 * k + (m + 1) - 2) := Nat.mul_le_mul_left 5 (by omega)
          rw [hhMatrix_eq_zero_of_lt (by omega : 6 * i + 2 < j + 1 + i), mul_zero]
      · rw [seqYEven_succ_odd (Nat.not_even_iff_odd.mp hev) (by omega : 1 ≤ j + 1)]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Finset.mem_Icc] at hi
        by_cases hib : 5 ^ (2 * k + (m + 1) - 2) ≤ i
        · rw [seqYEven_eq_zero_of_ge_tight hk (m + 1) i (by omega) hib, zero_mul]
        · have hlt : i < 5 ^ (2 * k + (m + 1) - 2) := by omega
          have h5i : 5 * (i + 1) ≤ 5 * 5 ^ (2 * k + (m + 1) - 2) := Nat.mul_le_mul_left 5 (by omega)
          rw [hhMatrix_eq_zero_of_lt (by omega : 6 * i < j + 1 + i), mul_zero]

private lemma sum_Icc_extend_comm {M : Type*} [AddCommMonoid M]
    (A B : ℕ) (U : ℕ → ℕ) (f : ℕ → ℕ → M)
    (hzero_hi : ∀ i ∈ Finset.Icc 1 A, ∀ j, B < j → j ≤ U i → f i j = 0)
    (hzero_lo : ∀ i ∈ Finset.Icc 1 A, ∀ j ∈ Finset.Icc 1 B, U i < j → f i j = 0) :
    (∑ i ∈ Finset.Icc 1 A, ∑ j ∈ Finset.Icc 1 (U i), f i j) =
      ∑ j ∈ Finset.Icc 1 B, ∑ i ∈ Finset.Icc 1 A, f i j := by
  have hsub : ∀ i ∈ Finset.Icc 1 A,
      (∑ j ∈ Finset.Icc 1 (U i), f i j) = ∑ j ∈ Finset.Icc 1 B, f i j := by
    intro i hi
    have h1 : (∑ j ∈ Finset.Icc 1 (U i), f i j) =
        ∑ j ∈ Finset.Icc 1 (max (U i) B), f i j := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_left _ _)) fun j hj hnot ↦ ?_
      rw [Finset.mem_Icc] at hj hnot; push Not at hnot
      have hgt := hnot hj.1
      have hleB : j ≤ B := by omega
      exact hzero_lo i hi j (Finset.mem_Icc.mpr ⟨hj.1, hleB⟩) hgt
    have h2 : (∑ j ∈ Finset.Icc 1 B, f i j) =
        ∑ j ∈ Finset.Icc 1 (max (U i) B), f i j := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_right _ _)) fun j hj hnot ↦ ?_
      rw [Finset.mem_Icc] at hj hnot; push Not at hnot
      have hgt := hnot hj.1
      have hleU : j ≤ U i := by omega
      exact hzero_hi i hi j hgt hleU
    rw [h1, h2]
  rw [Finset.sum_congr rfl hsub, Finset.sum_comm]

private lemma twoColorMult_gf_odd_step (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) (β : ℕ)
    (ih : mk (fun n ↦
      (twoColorMultPartitionCount (5 ^ (2 * k - 1))
        (5 ^ (2 * k + β - 1) * n + offsetOdd k β) : R)) =
      ∑ i ∈ Finset.Icc 1 (5 ^ (2 * k + β - 1)),
        (seqYOdd k (β + 1) i : R) •
          ((X : R⟦X⟧) ^ (i - 1) *
            expand 5 (NeZero.ne 5) (pentagonalSeries R) ^ (6 * i - 1) *
            Ring.inverse (pentagonalSeries R) ^ (6 * i + 1))) :
    mk (fun n ↦
      (twoColorMultPartitionCount (5 ^ (2 * k - 1))
        (5 ^ (2 * k + (β + 1) - 1) * n + offsetOdd k (β + 1)) : R)) =
      ∑ i ∈ Finset.Icc 1 (5 ^ (2 * k + (β + 1) - 1)),
        (seqYOdd k (β + 2) i : R) •
          ((X : R⟦X⟧) ^ (i - 1) *
            expand 5 (NeZero.ne 5) (pentagonalSeries R) ^ (6 * i - 1) *
            Ring.inverse (pentagonalSeries R) ^ (6 * i + 1)) := by
  set F1 := pentagonalSeries R
  set F5 := expand 5 (NeZero.ne 5) F1
  set F25 := expand 25 (NeZero.ne 25) F1
  have h1 := huffingFive_X_pow_sub_mul_mk
    (fun n : ℕ ↦ (twoColorMultPartitionCount (5 ^ (2 * k - 1))
      (5 ^ (2 * k + β - 1) * n + offsetOdd k β) : R))
    (s := 3) (by decide) (by decide)
  simp only [Nat.reduceSub] at h1
  have hidx : (fun n : ℕ ↦ (twoColorMultPartitionCount (5 ^ (2 * k - 1))
      (5 ^ (2 * k + β - 1) * (5 * n + 3) + offsetOdd k β) : R)) =
      fun n : ℕ ↦ (twoColorMultPartitionCount (5 ^ (2 * k - 1))
        (5 ^ (2 * k + (β + 1) - 1) * n + offsetOdd k (β + 1)) : R) := by
    funext n; congr 2
    rw [offsetOdd_succ hk β, show 5 ^ (2 * k + (β + 1) - 1) = 5 ^ (2 * k + β - 1) * 5 by
      rw [← pow_succ, show 2 * k + β - 1 + 1 = 2 * k + (β + 1) - 1 by omega]]
    ring
  rw [hidx, ih, Finset.mul_sum] at h1
  have hterm : ∀ i ∈ Finset.Icc 1 (5 ^ (2 * k + β - 1)),
      huffingFive ((X : R⟦X⟧) ^ 2 * ((seqYOdd k (β + 1) i : R) •
        ((X : R⟦X⟧) ^ (i - 1) * F5 ^ (6 * i - 1) * Ring.inverse F1 ^ (6 * i + 1)))) =
      (X : R⟦X⟧) ^ 5 * expand 5 (NeZero.ne 5)
        (∑ j ∈ Finset.Icc 1 (5 * i + 1),
          (seqYOdd k (β + 1) i * hhMatrix (6 * i + 1) (i + j) : R) •
            ((X : R⟦X⟧) ^ (j - 1) * F5 ^ (6 * j - 1) * Ring.inverse F1 ^ (6 * j + 1))) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [mul_smul_comm, huffingFive_smul]
    have hX : (X : R⟦X⟧) ^ 2 * ((X : R⟦X⟧) ^ (i - 1) * F5 ^ (6 * i - 1) *
        Ring.inverse F1 ^ (6 * i + 1)) =
        expand 5 (NeZero.ne 5) (Ring.inverse F1) *
          ((X : R⟦X⟧) ^ (i + 1) * F5 ^ (6 * i) * Ring.inverse F1 ^ (6 * i + 1)) := by
      have hi1 : 2 + (i - 1) = i + 1 := by omega
      have hF5_c : Ring.inverse F5 * F5 = 1 :=
        Ring.inverse_mul_cancel _ (isUnit_expand_pentagonalSeries R (NeZero.ne 5))
      calc (X : R⟦X⟧) ^ 2 * ((X : R⟦X⟧) ^ (i - 1) * F5 ^ (6 * i - 1) *
            Ring.inverse F1 ^ (6 * i + 1))
          = ((X : R⟦X⟧) ^ 2 * (X : R⟦X⟧) ^ (i - 1)) *
              ((Ring.inverse F5 * F5) * F5 ^ (6 * i - 1)) *
              Ring.inverse F1 ^ (6 * i + 1) := by rw [hF5_c, one_mul]; ring
        _ = _ := by
            rw [← pow_add, hi1, expand_five_pentagonal_inv_eq,
              show F5 ^ (6 * i) = F5 ^ (1 + (6 * i - 1)) by congr 1; omega, pow_add F5 1]; ring
    dsimp only [F1, F5] at hX ⊢
    rw [hX, huffingFive_expand_five_mul, hh_lemma_H6i_add_one R hi.1,
      Finset.mul_sum, Finset.smul_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [mul_smul_comm, smul_smul, ← Nat.cast_mul, map_smul, mul_smul_comm]
    congr 1
    rw [expand_five_term_shift R hj.1 (6 * j - 1) (6 * j + 1),
      expand_five_pentagonal_inv_eq,
      mul_comm (Ring.inverse (expand 5 (NeZero.ne 5) (pentagonalSeries R))),
      mul_assoc, ← pow_succ]
  rw [huffingFive_sum, Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    ← map_sum (expand 5 (NeZero.ne 5))] at h1
  apply cancel_X_pow_five_expand_five
  rw [← h1]
  refine congr_arg (fun s ↦ (X : R⟦X⟧) ^ 5 * expand 5 (NeZero.ne 5) s) ?_
  have hA : 1 ≤ 5 ^ (2 * k + β - 1) := Nat.one_le_pow _ _ (by decide)
  have hpow : 5 ^ (2 * k + (β + 1) - 1) = 5 * 5 ^ (2 * k + β - 1) := by
    rw [← pow_succ', show 2 * k + β - 1 + 1 = 2 * k + (β + 1) - 1 by omega]
  rw [sum_Icc_extend_comm (5 ^ (2 * k + β - 1)) (5 ^ (2 * k + (β + 1) - 1))
    (fun i ↦ 5 * i + 1) _
    (fun i hi j hgt _ ↦ by
      rw [Finset.mem_Icc] at hi
      have hi1 := hi.1; have hi2 := hi.2
      rw [seqYOdd_eq_zero_of_ge_tight hk (β + 1) i (by omega)
        (by rw [show 2 * k + (β + 1) - 2 = 2 * k + β - 1 by omega]; omega),
        Nat.cast_zero, zero_mul, zero_smul])
    (fun i hi j _ hgt ↦ by
      rw [Finset.mem_Icc] at hi
      have hi1 := hi.1
      rw [hhMatrix_eq_zero_of_lt (by omega : 6 * i + 1 < i + j),
        Nat.cast_zero, mul_zero, zero_smul])]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  rw [← Finset.sum_smul]
  congr 1
  rw [seqYOdd_succ (by omega : 1 ≤ β + 1) hj.1, Nat.cast_sum]
  simp only [Nat.cast_mul, add_comm _ j]
  have hsub_le : 5 ^ (2 * k + β - 1) ≤ 5 ^ (2 * k + (β + 1)) :=
    Nat.pow_le_pow_right (by decide : 0 < 5) (by omega)
  refine Finset.sum_subset (s₁ := Finset.Icc 1 (5 ^ (2 * k + β - 1)))
    (Finset.Icc_subset_Icc_right hsub_le) fun x hx hnot ↦ ?_
  rw [Finset.mem_Icc] at hx hnot; push Not at hnot
  have hgt := hnot hx.1
  rw [seqYOdd_eq_zero_of_ge_tight hk (β + 1) x (by omega)
    (by rw [show 2 * k + (β + 1) - 2 = 2 * k + β - 1 by omega]; omega)]
  simp

/-- Theorem 3.1 (`\eqref{G1}`): generating function for $p_{1, 5^{2k-1}}$ in the arithmetic
progression $5^{2k+\beta-1} n + \frac{18 \cdot 5^{2k+\beta-1} + 5^{2k-1} + 1}{24}$ for all $k \ge 1$
and $\beta \ge 0$. -/
theorem twoColorMult_gf_odd (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) (β : ℕ) :
    mk (fun n ↦
      (twoColorMultPartitionCount (5 ^ (2 * k - 1))
        (5 ^ (2 * k + β - 1) * n + offsetOdd k β) : R)) =
      ∑ i ∈ Finset.Icc 1 (5 ^ (2 * k + β - 1)),
        (seqYOdd k (β + 1) i : R) •
          ((X : R⟦X⟧) ^ (i - 1) *
            expand 5 (NeZero.ne 5) (pentagonalSeries R) ^ (6 * i - 1) *
            Ring.inverse (pentagonalSeries R) ^ (6 * i + 1)) := by
  induction β with
  | zero => exact twoColorMult_gf_odd_zero R hk
  | succ β ih => exact twoColorMult_gf_odd_step R hk β ih

private lemma twoColorMult_gf_even_oddBeta_zero (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    mk (fun n ↦
      (twoColorMultPartitionCount (5 ^ (2 * k))
        (5 ^ (2 * k + 2 * 0 - 1) * n + offsetEvenOddBeta k 0) : R)) =
      ∑ i ∈ Finset.Icc 1 (5 ^ (2 * k + 2 * 0 - 1)),
        (seqYEven k (2 * 0 + 1) i : R) •
          ((X : R⟦X⟧) ^ (i - 1) *
            expand 5 (NeZero.ne 5) (pentagonalSeries R) ^ (6 * i - 2) *
            Ring.inverse (pentagonalSeries R) ^ (6 * i)) := by
  rw [offsetEvenOddBeta_zero hk]
  simp only [mul_zero, add_zero]
  have hmk : mk (fun n ↦
      (twoColorMultPartitionCount (5 ^ (2 * k))
        (5 ^ (2 * k - 1) * n + deltaFivePow (2 * k - 1)) : R)) =
      mk (fun n ↦ coeff (5 ^ (2 * k - 1) * n + deltaFivePow (2 * k - 1))
        (twoColorMultPartitionSeries R (5 ^ (2 * k)))) := by
    ext n; simp
  have hexp : expand (5 ^ (2 * k)) (NeZero.ne (5 ^ (2 * k))) (Ring.inverse (pentagonalSeries R)) =
      expand (5 ^ (2 * k - 1)) (NeZero.ne (5 ^ (2 * k - 1)))
        (expand 5 (NeZero.ne 5) (Ring.inverse (pentagonalSeries R))) := by
    ext d
    have hpow : 5 ^ (2 * k) = 5 ^ (2 * k - 1) * 5 := by
      rw [← pow_succ, show 2 * k - 1 + 1 = 2 * k by omega]
    by_cases hd : 5 ^ (2 * k) ∣ d
    · obtain ⟨m, rfl⟩ := hd
      rw [coeff_expand_mul, show 5 ^ (2 * k) * m = 5 ^ (2 * k - 1) * (5 * m) by rw [hpow]; ring,
        coeff_expand_mul, coeff_expand_mul]
    · rw [coeff_expand_of_not_dvd (5 ^ (2 * k)) (NeZero.ne _) _ hd]
      by_cases hd1 : 5 ^ (2 * k - 1) ∣ d
      · obtain ⟨m, rfl⟩ := hd1
        rw [coeff_expand_mul, coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ (fun h5 ↦ by
          obtain ⟨q, rfl⟩ := h5
          apply hd
          rw [hpow, ← mul_assoc]
          exact dvd_mul_right _ _)]
      · rw [coeff_expand_of_not_dvd (5 ^ (2 * k - 1)) (NeZero.ne _) _ hd1]
  rw [hmk, twoColorMultSeries_fivePow_eq R (2 * k), hexp,
    mk_progression_expand_mul (NeZero.ne (5 ^ (2 * k - 1)))
      (deltaFivePow_lt (by omega : 1 ≤ 2 * k - 1))]
  have hpart : mk (fun n ↦ coeff (5 ^ (2 * k - 1) * n + deltaFivePow (2 * k - 1))
      (mk fun m ↦ (Fintype.card (Nat.Partition m) : R))) =
      mk (fun n ↦ (Fintype.card (Nat.Partition (5 ^ (2 * k - 1) * n +
        deltaFivePow (2 * k - 1))) : R)) := by
    ext n; simp
  rw [hpart, hh_gf_odd R hk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  rw [mul_smul_comm]
  congr 1
  set F1 := pentagonalSeries R
  set F5 := expand 5 (NeZero.ne 5) F1
  have hF5_c : Ring.inverse F5 * F5 = 1 :=
    Ring.inverse_mul_cancel _ (isUnit_expand_pentagonalSeries R (NeZero.ne 5))
  have h6i : 6 * i - 1 = 1 + (6 * i - 2) := by omega
  calc expand 5 (NeZero.ne 5) (Ring.inverse F1) *
        ((X : R⟦X⟧) ^ (i - 1) * F5 ^ (6 * i - 1) * Ring.inverse F1 ^ (6 * i))
      = (X : R⟦X⟧) ^ (i - 1) * ((Ring.inverse F5 * F5) * F5 ^ (6 * i - 2)) *
          Ring.inverse F1 ^ (6 * i) := by
        rw [expand_five_pentagonal_inv_eq, h6i, pow_add F5 1]; ring
    _ = (X : R⟦X⟧) ^ (i - 1) * F5 ^ (6 * i - 2) * Ring.inverse F1 ^ (6 * i) := by
        rw [hF5_c, one_mul]

private lemma twoColorMult_gf_even_step_to_evenBeta (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    (β : ℕ)
    (ih : mk (fun n ↦
      (twoColorMultPartitionCount (5 ^ (2 * k))
        (5 ^ (2 * k + 2 * β - 1) * n + offsetEvenOddBeta k β) : R)) =
      ∑ i ∈ Finset.Icc 1 (5 ^ (2 * k + 2 * β - 1)),
        (seqYEven k (2 * β + 1) i : R) •
          ((X : R⟦X⟧) ^ (i - 1) *
            expand 5 (NeZero.ne 5) (pentagonalSeries R) ^ (6 * i - 2) *
            Ring.inverse (pentagonalSeries R) ^ (6 * i))) :
    mk (fun n ↦
      (twoColorMultPartitionCount (5 ^ (2 * k))
        (5 ^ (2 * k + 2 * β) * n + offsetEvenEvenBeta k β) : R)) =
      ∑ j ∈ Finset.Icc 1 (5 ^ (2 * k + 2 * β)),
        (seqYEven k (2 * β + 2) j : R) •
          ((X : R⟦X⟧) ^ (j - 1) *
            expand 5 (NeZero.ne 5) (pentagonalSeries R) ^ (6 * j) *
            Ring.inverse (pentagonalSeries R) ^ (6 * j + 2)) := by
  set F1 := pentagonalSeries R
  set F5 := expand 5 (NeZero.ne 5) F1
  set F25 := expand 25 (NeZero.ne 25) F1
  have h1 := huffingFive_X_pow_sub_mul_mk
    (fun n : ℕ ↦ (twoColorMultPartitionCount (5 ^ (2 * k))
      (5 ^ (2 * k + 2 * β - 1) * n + offsetEvenOddBeta k β) : R))
    (s := 4) (by decide) (by decide)
  simp only [Nat.reduceSub, pow_one] at h1
  have hidx : (fun n : ℕ ↦ (twoColorMultPartitionCount (5 ^ (2 * k))
      (5 ^ (2 * k + 2 * β - 1) * (5 * n + 4) + offsetEvenOddBeta k β) : R)) =
      fun n : ℕ ↦ (twoColorMultPartitionCount (5 ^ (2 * k))
        (5 ^ (2 * k + 2 * β) * n + offsetEvenEvenBeta k β) : R) := by
    funext n; congr 2
    rw [offsetEvenEvenBeta_eq_add_offsetEvenOddBeta hk β,
      show 5 ^ (2 * k + 2 * β) = 5 ^ (2 * k + 2 * β - 1) * 5 by
        rw [← pow_succ, show 2 * k + 2 * β - 1 + 1 = 2 * k + 2 * β by omega]]
    ring
  rw [hidx, ih, Finset.mul_sum] at h1
  have hterm : ∀ i ∈ Finset.Icc 1 (5 ^ (2 * k + 2 * β - 1)),
      huffingFive ((X : R⟦X⟧) * ((seqYEven k (2 * β + 1) i : R) •
        ((X : R⟦X⟧) ^ (i - 1) * F5 ^ (6 * i - 2) * Ring.inverse F1 ^ (6 * i)))) =
      (X : R⟦X⟧) ^ 5 * expand 5 (NeZero.ne 5)
        (∑ j ∈ Finset.Icc 1 (5 * i),
          (seqYEven k (2 * β + 1) i * hhMatrix (6 * i) (i + j) : R) •
            ((X : R⟦X⟧) ^ (j - 1) * F5 ^ (6 * j) * Ring.inverse F1 ^ (6 * j + 2))) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [mul_smul_comm, huffingFive_smul]
    have hX : (X : R⟦X⟧) * ((X : R⟦X⟧) ^ (i - 1) * F5 ^ (6 * i - 2) * Ring.inverse F1 ^ (6 * i)) =
        expand 5 (NeZero.ne 5) (Ring.inverse F1) *
          ((X : R⟦X⟧) ^ i * F5 ^ (6 * i - 1) * Ring.inverse F1 ^ (6 * i)) := by
      have hi1 : 1 + (i - 1) = i := by omega
      have h6i : 6 * i - 1 = 1 + (6 * i - 2) := by omega
      have hF5_c : Ring.inverse F5 * F5 = 1 :=
        Ring.inverse_mul_cancel _ (isUnit_expand_pentagonalSeries R (NeZero.ne 5))
      calc (X : R⟦X⟧) * ((X : R⟦X⟧) ^ (i - 1) * F5 ^ (6 * i - 2) * Ring.inverse F1 ^ (6 * i))
          = ((X : R⟦X⟧) ^ 1 * (X : R⟦X⟧) ^ (i - 1)) *
              ((Ring.inverse F5 * F5) * F5 ^ (6 * i - 2)) *
              Ring.inverse F1 ^ (6 * i) := by rw [hF5_c, one_mul]; ring
        _ = _ := by
            rw [← pow_add, hi1, expand_five_pentagonal_inv_eq, h6i, pow_add F5 1]; ring
    dsimp only [F1, F5] at hX ⊢
    rw [hX, huffingFive_expand_five_mul, hh_lemma_H6i R hi.1,
      Finset.mul_sum, Finset.smul_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [mul_smul_comm, smul_smul, ← Nat.cast_mul, map_smul, mul_smul_comm]
    congr 1
    rw [expand_five_term_shift R hj.1 (6 * j) (6 * j + 2),
      expand_five_pentagonal_inv_eq,
      mul_comm (Ring.inverse (expand 5 (NeZero.ne 5) (pentagonalSeries R))),
      mul_assoc, ← pow_succ]
  rw [huffingFive_sum, Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    ← map_sum (expand 5 (NeZero.ne 5))] at h1
  apply cancel_X_pow_five_expand_five
  rw [← h1]
  refine congr_arg (fun s ↦ (X : R⟦X⟧) ^ 5 * expand 5 (NeZero.ne 5) s) ?_
  have hA : 1 ≤ 5 ^ (2 * k + 2 * β - 1) := Nat.one_le_pow _ _ (by decide)
  have hpow : 5 ^ (2 * k + 2 * β) = 5 * 5 ^ (2 * k + 2 * β - 1) := by
    rw [← pow_succ', show 2 * k + 2 * β - 1 + 1 = 2 * k + 2 * β by omega]
  rw [sum_Icc_extend_comm (5 ^ (2 * k + 2 * β - 1)) (5 ^ (2 * k + 2 * β))
    (fun i ↦ 5 * i) _
    (fun i hi j hgt _ ↦ by
      rw [Finset.mem_Icc] at hi
      have hi1 := hi.1; have hi2 := hi.2
      omega)
    (fun i hi j _ hgt ↦ by
      rw [Finset.mem_Icc] at hi
      have hi1 := hi.1
      rw [hhMatrix_eq_zero_of_lt (by omega : 6 * i < i + j),
        Nat.cast_zero, mul_zero, zero_smul])]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  rw [← Finset.sum_smul]
  congr 1
  have hodd : Odd (2 * β + 1) := ⟨β, rfl⟩
  rw [show 2 * β + 2 = (2 * β + 1) + 1 by omega, seqYEven_succ_odd hodd hj.1, Nat.cast_sum]
  simp only [Nat.cast_mul, add_comm _ j]
  have hsub_le : 5 ^ (2 * k + 2 * β - 1) ≤ 5 ^ (2 * k + (2 * β + 1)) :=
    Nat.pow_le_pow_right (by decide : 0 < 5) (by omega)
  refine Finset.sum_subset (s₁ := Finset.Icc 1 (5 ^ (2 * k + 2 * β - 1)))
    (Finset.Icc_subset_Icc_right hsub_le) fun x hx hnot ↦ ?_
  rw [Finset.mem_Icc] at hx hnot; push Not at hnot
  have hgt := hnot hx.1
  rw [seqYEven_eq_zero_of_ge_tight hk (2 * β + 1) x (by omega)
    (by rw [show 2 * k + (2 * β + 1) - 2 = 2 * k + 2 * β - 1 by omega]; omega)]
  simp

private lemma twoColorMult_gf_even_step_to_oddBeta (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    (β : ℕ)
    (ih : mk (fun n ↦
      (twoColorMultPartitionCount (5 ^ (2 * k))
        (5 ^ (2 * k + 2 * β) * n + offsetEvenEvenBeta k β) : R)) =
      ∑ i ∈ Finset.Icc 1 (5 ^ (2 * k + 2 * β)),
        (seqYEven k (2 * β + 2) i : R) •
          ((X : R⟦X⟧) ^ (i - 1) *
            expand 5 (NeZero.ne 5) (pentagonalSeries R) ^ (6 * i) *
            Ring.inverse (pentagonalSeries R) ^ (6 * i + 2))) :
    mk (fun n ↦
      (twoColorMultPartitionCount (5 ^ (2 * k))
        (5 ^ (2 * k + 2 * (β + 1) - 1) * n + offsetEvenOddBeta k (β + 1)) : R)) =
      ∑ j ∈ Finset.Icc 1 (5 ^ (2 * k + 2 * (β + 1) - 1)),
        (seqYEven k (2 * (β + 1) + 1) j : R) •
          ((X : R⟦X⟧) ^ (j - 1) *
            expand 5 (NeZero.ne 5) (pentagonalSeries R) ^ (6 * j - 2) *
            Ring.inverse (pentagonalSeries R) ^ (6 * j)) := by
  set F1 := pentagonalSeries R
  set F5 := expand 5 (NeZero.ne 5) F1
  set F25 := expand 25 (NeZero.ne 25) F1
  have h1 := huffingFive_X_pow_sub_mul_mk
    (fun n : ℕ ↦ (twoColorMultPartitionCount (5 ^ (2 * k))
      (5 ^ (2 * k + 2 * β) * n + offsetEvenEvenBeta k β) : R))
    (s := 2) (by decide) (by decide)
  simp only [Nat.reduceSub] at h1
  have hidx : (fun n : ℕ ↦ (twoColorMultPartitionCount (5 ^ (2 * k))
      (5 ^ (2 * k + 2 * β) * (5 * n + 2) + offsetEvenEvenBeta k β) : R)) =
      fun n : ℕ ↦ (twoColorMultPartitionCount (5 ^ (2 * k))
        (5 ^ (2 * k + 2 * (β + 1) - 1) * n + offsetEvenOddBeta k (β + 1)) : R) := by
    funext n; congr 2
    rw [offsetEvenOddBeta_succ hk β,
      show 5 ^ (2 * k + 2 * (β + 1) - 1) = 5 ^ (2 * k + 2 * β) * 5 by
        rw [← pow_succ, show 2 * k + 2 * β + 1 = 2 * k + 2 * (β + 1) - 1 by omega]]
    ring
  rw [hidx, ih, Finset.mul_sum] at h1
  have hterm : ∀ i ∈ Finset.Icc 1 (5 ^ (2 * k + 2 * β)),
      huffingFive ((X : R⟦X⟧) ^ 3 * ((seqYEven k (2 * β + 2) i : R) •
        ((X : R⟦X⟧) ^ (i - 1) * F5 ^ (6 * i) * Ring.inverse F1 ^ (6 * i + 2)))) =
      (X : R⟦X⟧) ^ 5 * expand 5 (NeZero.ne 5)
        (∑ j ∈ Finset.Icc 1 (5 * i + 2),
          (seqYEven k (2 * β + 2) i * hhMatrix (6 * i + 2) (i + j) : R) •
            ((X : R⟦X⟧) ^ (j - 1) * F5 ^ (6 * j - 2) * Ring.inverse F1 ^ (6 * j))) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    rw [mul_smul_comm, huffingFive_smul]
    have hX : (X : R⟦X⟧) ^ 3 *
        ((X : R⟦X⟧) ^ (i - 1) * F5 ^ (6 * i) * Ring.inverse F1 ^ (6 * i + 2)) =
        (X : R⟦X⟧) ^ (i + 2) * F5 ^ (6 * i) * Ring.inverse F1 ^ (6 * i + 2) := by
      have hi1 : 3 + (i - 1) = i + 2 := by omega
      calc (X : R⟦X⟧) ^ 3 * ((X : R⟦X⟧) ^ (i - 1) * F5 ^ (6 * i) * Ring.inverse F1 ^ (6 * i + 2))
          = ((X : R⟦X⟧) ^ 3 * (X : R⟦X⟧) ^ (i - 1)) * F5 ^ (6 * i) *
              Ring.inverse F1 ^ (6 * i + 2) := by ring
        _ = _ := by rw [← pow_add, hi1]
    dsimp only [F1, F5] at hX ⊢
    rw [hX, hh_lemma_H6i_add_two R hi.1, Finset.smul_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [smul_smul, ← Nat.cast_mul, map_smul, mul_smul_comm]
    congr 1
    exact (expand_five_term_shift R hj.1 (6 * j - 2) (6 * j)).symm
  rw [huffingFive_sum, Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    ← map_sum (expand 5 (NeZero.ne 5))] at h1
  apply cancel_X_pow_five_expand_five
  rw [← h1]
  refine congr_arg (fun s ↦ (X : R⟦X⟧) ^ 5 * expand 5 (NeZero.ne 5) s) ?_
  have hA : 1 ≤ 5 ^ (2 * k + 2 * β) := Nat.one_le_pow _ _ (by decide)
  have hpow : 5 ^ (2 * k + 2 * (β + 1) - 1) = 5 * 5 ^ (2 * k + 2 * β) := by
    rw [← pow_succ', show 2 * k + 2 * β + 1 = 2 * k + 2 * (β + 1) - 1 by omega]
  rw [sum_Icc_extend_comm (5 ^ (2 * k + 2 * β)) (5 ^ (2 * k + 2 * (β + 1) - 1))
    (fun i ↦ 5 * i + 2) _
    (fun i hi j hgt _ ↦ by
      rw [Finset.mem_Icc] at hi
      have hi1 := hi.1; have hi2 := hi.2
      rw [seqYEven_eq_zero_of_ge_tight hk (2 * β + 2) i (by omega)
        (by rw [show 2 * k + (2 * β + 2) - 2 = 2 * k + 2 * β by omega]; omega),
        Nat.cast_zero, zero_mul, zero_smul])
    (fun i hi j _ hgt ↦ by
      rw [Finset.mem_Icc] at hi
      have hi1 := hi.1
      rw [hhMatrix_eq_zero_of_lt (by omega : 6 * i + 2 < i + j),
        Nat.cast_zero, mul_zero, zero_smul])]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  rw [← Finset.sum_smul]
  congr 1
  have hev : Even (2 * β + 2) := ⟨β + 1, by omega⟩
  rw [show 2 * (β + 1) + 1 = (2 * β + 2) + 1 by omega,
    seqYEven_succ_even (by omega : 1 ≤ 2 * β + 2) hev hj.1, Nat.cast_sum]
  simp only [Nat.cast_mul, add_comm _ j]
  have hsub_le : 5 ^ (2 * k + 2 * β) ≤ 5 ^ (2 * k + (2 * β + 2)) :=
    Nat.pow_le_pow_right (by decide : 0 < 5) (by omega)
  refine Finset.sum_subset (s₁ := Finset.Icc 1 (5 ^ (2 * k + 2 * β)))
    (Finset.Icc_subset_Icc_right hsub_le) fun x hx hnot ↦ ?_
  rw [Finset.mem_Icc] at hx hnot; push Not at hnot
  have hgt := hnot hx.1
  rw [seqYEven_eq_zero_of_ge_tight hk (2 * β + 2) x (by omega)
    (by rw [show 2 * k + (2 * β + 2) - 2 = 2 * k + 2 * β by omega]; omega)]
  simp

/-- Theorem 3.2 (`\eqref{G3}`): generating function for $p_{1, 5^{2k}}$ in the arithmetic
progression $5^{2k+2\beta-1} n + \frac{14 \cdot 5^{2k+2\beta-1} + 5^{2k} + 1}{24}$ for all $k \ge 1$
and $\beta \ge 0$. -/
theorem twoColorMult_gf_even_oddBeta (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) (β : ℕ) :
    mk (fun n ↦
      (twoColorMultPartitionCount (5 ^ (2 * k))
        (5 ^ (2 * k + 2 * β - 1) * n + offsetEvenOddBeta k β) : R)) =
      ∑ i ∈ Finset.Icc 1 (5 ^ (2 * k + 2 * β - 1)),
        (seqYEven k (2 * β + 1) i : R) •
          ((X : R⟦X⟧) ^ (i - 1) *
            expand 5 (NeZero.ne 5) (pentagonalSeries R) ^ (6 * i - 2) *
            Ring.inverse (pentagonalSeries R) ^ (6 * i)) := by
  induction β with
  | zero => exact twoColorMult_gf_even_oddBeta_zero R hk
  | succ β ih =>
    exact twoColorMult_gf_even_step_to_oddBeta R hk β
      (twoColorMult_gf_even_step_to_evenBeta R hk β ih)

/-- Theorem 3.2 (`\eqref{G4}`): generating function for $p_{1, 5^{2k}}$ in the arithmetic
progression $5^{2k+2\beta} n + \frac{22 \cdot 5^{2k+2\beta} + 5^{2k} + 1}{24}$ for all $k \ge 1$
and $\beta \ge 0$. -/
theorem twoColorMult_gf_even_evenBeta (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) (β : ℕ) :
    mk (fun n ↦
      (twoColorMultPartitionCount (5 ^ (2 * k))
        (5 ^ (2 * k + 2 * β) * n + offsetEvenEvenBeta k β) : R)) =
      ∑ j ∈ Finset.Icc 1 (5 ^ (2 * k + 2 * β)),
        (seqYEven k (2 * β + 2) j : R) •
          ((X : R⟦X⟧) ^ (j - 1) *
            expand 5 (NeZero.ne 5) (pentagonalSeries R) ^ (6 * j) *
            Ring.inverse (pentagonalSeries R) ^ (6 * j + 2)) :=
  twoColorMult_gf_even_step_to_evenBeta R hk β (twoColorMult_gf_even_oddBeta R hk β)

end Papers.arxiv_2503_10113
