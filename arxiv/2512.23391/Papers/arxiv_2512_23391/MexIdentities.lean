module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Mohamed El Bachraoui,
   "Two-color partitions with evens in one color", arXiv:2512.23391,
   https://arxiv.org/abs/2512.23391, DOI: https://doi.org/10.1142/S1793042126500995. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_23391.OverpartitionIdentities
public import PaperLib.NumberTheory.QSeries.RamanujanTheta

import Mathlib.Combinatorics.Enumerative.Partition.GenFun

/-!
# Section 4 Generating-Series Identities, Blue Minimal Excludant, and Theorems 3 and 4

Formal $q$-series derivations in Section 4, combinatorial generating series for blue-restricted
minimal excludants `p_{4,2}(n, \mathrm{blue})` and `\overline{p}_{4,2}(n, \mathrm{blue})`, and
proofs of Theorem 3 (`F_2(n) = p_{4,2}(n, \mathrm{blue})`) and Theorem 4
(`F_3(n) = \overline{p}_{4,2}(n, \mathrm{blue})`) under standard Lean axioms, for
`arXiv:2512.23391` by George E. Andrews and Mohamed El Bachraoui.

## Main declarations

- Section 4 generating-series chain (`\eqref{F2-F3}`, `\eqref{F2pF3}`, `\eqref{Euler-hlp1}`,
  `\eqref{Jacobi-hlp1}`): `f2Series_sub_f3Series_mul_tprod_eq_one`,
  `f2Series_add_f3Series_mul_tprod_eq_one`,
  `tprod_one_add_even_mul_tprod_one_sub_four_add_two_eq_one`,
  `tprod_one_sub_even_mul_ringInverse_tprod_one_add_even`,
  `expand_two_rescale_neg_one_ramanujanPhi_eq_tsum`.
- Characteristic-free Section 4 formulas for `f2Series` and `f3Series`, and sign-typo disproof:
  `f2Series_mul_tprod_eq_tsum_negOnePow`, `f2Series_mul_tprod_eq_tsum_paired`,
  `f3Series_mul_tprod_eq_tsum_negOnePow`, `f3Series_mul_tprod_eq_tsum_paired`,
  `f2Series_mul_tprod_four_eq_tsum`, `f3Series_mul_tprod_four_eq_tsum`,
  `literal_sec4_f3_sign_typo_false`.
- Blue minimal excludant generating series and Theorems 3 and 4: `pBlueSeries`,
  `pBarBlueSeries`, `avoidCount`, `avoidSeries`,
  `mexBlue_four_two_eq_four_mul_add_two_iff`, `two_mul_sq_le_of_mexBlue_four_two_eq`,
  `pBlueSeries_mul_tprod_four_eq_tsum`, `pBarBlueSeries_mul_tprod_four_eq_tsum`,
  `pBlueSeries_eq_f2Series`, `pBarBlueSeries_eq_f3Series`, `F2_eq_pBlue`, `F3_eq_pBarBlue`.

## Source correspondence (`GEA-MEL_2-color_even1colr.tex`)

- §1: `F2_eq_pBlue`, `F3_eq_pBarBlue`.
- §4 (`\label{sec proof F23}`, `\eqref{F2-F3}`, `\eqref{F2pF3}`, `\eqref{Euler-hlp1}`,
  `\eqref{Jacobi-hlp1}`, lines 406–408, 420–423): `f2Series_sub_f3Series_mul_tprod_eq_one`,
  `f2Series_add_f3Series_mul_tprod_eq_one`,
  `tprod_one_sub_even_mul_ringInverse_tprod_one_add_even`,
  `f2Series_mul_tprod_eq_tsum_negOnePow`, `f2Series_mul_tprod_eq_tsum_paired`,
  `f3Series_mul_tprod_eq_tsum_negOnePow`, `f3Series_mul_tprod_eq_tsum_paired`,
  `f2Series_mul_tprod_four_eq_tsum`, `f3Series_mul_tprod_four_eq_tsum`.

## Formalization Notes

In the proof of Theorem 4 (`GEA-MEL_2-color_even1colr.tex:418-419`), subtracting `\eqref{F2-F3}`
from `\eqref{F2pF3}` produces `1 - (1 + 2 \sum_{n \ge 1} (-1)^n q^{2n^2}) = -2 \sum_{n \ge 1}
(-1)^n q^{2n^2}`, so dividing by `2` gives `\sum_{n \ge 0} (-1)^n q^{2(n+1)^2}` rather than
`\sum_{n \ge 1} (-1)^n q^{2n^2} = \sum_{n \ge 0} (-1)^{n+1} q^{2(n+1)^2}` (the subsequent display
`\sum_{n \ge 0} q^{8n^2+8n+2}(1 - q^{8n+6})` has the correct `+q^2` leading sign). Refuted by
`literal_sec4_f3_sign_typo_false`.
-/

public section

namespace Papers.arxiv_2512_23391

open PowerSeries (X expand rescale pentagonalSeries ramanujanPhi)
open scoped Finset PowerSeries PowerSeries.WithPiTopology

attribute [local grind →] TwoColorPartition.parts_pos
/-! ### Private Algebraic and Infinite-Product Helpers -/

section Helpers

private theorem eq_ringInverse_of_mul_eq_one {R : Type*} [CommRing R] {a b : R⟦X⟧}
    (h : a * b = 1) : a = Ring.inverse b := by
  have hb : IsUnit b := .of_mul_eq_one_right a h
  rw [← mul_one a, ← Ring.mul_inverse_cancel b hb, ← mul_assoc, h, one_mul]

private theorem ringInverse_eq_of_mul_eq_one {R : Type*} [CommRing R] {a b : R⟦X⟧}
    (h : a * b = 1) : Ring.inverse a = b :=
  (eq_ringInverse_of_mul_eq_one (by rwa [mul_comm])).symm

private theorem eq_inv_of_mul_eq_one {K : Type*} [Field K] {a b : K⟦X⟧}
    (h : a * b = 1) : a = b⁻¹ := by
  refine (PowerSeries.eq_inv_iff_mul_eq_one fun hc ↦ ?_).mpr h
  have h0 := congrArg PowerSeries.constantCoeff h; simp [hc] at h0

private theorem inv_eq_of_mul_eq_one {K : Type*} [Field K] {a b : K⟦X⟧}
    (h : a * b = 1) : a⁻¹ = b :=
  (eq_inv_of_mul_eq_one (by rwa [mul_comm])).symm

private theorem dvd_one_sub_X_pow {R : Type*} [CommRing R] {c : ℕ} (hc : c ≠ 0) (b : ℕ) :
    ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ (1 - (X : R⟦X⟧) ^ (c * i + b)) - 1 := fun d ↦
  ⟨d + 1, fun i hi ↦ by
    have := Nat.le_mul_of_pos_left i (Nat.pos_of_ne_zero hc)
    rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by omega))⟩

private theorem X_pow_dvd_ringInverse_one_sub_X_pow_sub_one {R : Type*} [CommRing R] {m : ℕ}
    (hm : 0 < m) : (X : R⟦X⟧) ^ m ∣ Ring.inverse (1 - (X : R⟦X⟧) ^ m) - 1 := by
  have hinv : (1 - (X : R⟦X⟧) ^ m) * Ring.inverse (1 - (X : R⟦X⟧) ^ m) = 1 :=
    Ring.mul_inverse_cancel _ (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [hm.ne']))
  refine ⟨Ring.inverse (1 - (X : R⟦X⟧) ^ m), ?_⟩
  calc Ring.inverse (1 - (X : R⟦X⟧) ^ m) - 1
      = Ring.inverse (1 - (X : R⟦X⟧) ^ m) -
          (1 - (X : R⟦X⟧) ^ m) * Ring.inverse (1 - (X : R⟦X⟧) ^ m) := by rw [hinv]
    _ = (X : R⟦X⟧) ^ m * Ring.inverse (1 - (X : R⟦X⟧) ^ m) := by ring

private theorem dvd_ringInverse_one_sub_four_add_two {R : Type*} [CommRing R] :
    ∀ d, ∃ B, ∀ j, B ≤ j → X ^ (d + 1) ∣ Ring.inverse (1 - (X : R⟦X⟧) ^ (4 * j + 2)) - 1 :=
  fun d ↦ ⟨d + 1, fun j hj ↦ (pow_dvd_pow (X : R⟦X⟧) (by omega : d + 1 ≤ 4 * j + 2)).trans
    (X_pow_dvd_ringInverse_one_sub_X_pow_sub_one (by omega))⟩

private theorem tprod_one_sub_four_add_two_mul_ite_ringInverse (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] (M : ℕ) :
    (∏' j : ℕ, (1 - (X : R⟦X⟧) ^ (4 * j + 2))) *
        (∏' j : ℕ, (if j = M then 1 else Ring.inverse (1 - (X : R⟦X⟧) ^ (4 * j + 2)))) =
      1 - (X : R⟦X⟧) ^ (4 * M + 2) := by
  have hd : ∀ d, ∃ B, ∀ j, B ≤ j →
      X ^ (d + 1) ∣ (if j = M then 1 else Ring.inverse (1 - (X : R⟦X⟧) ^ (4 * j + 2))) - 1 :=
    fun d ↦ ⟨max (d + 1) (M + 1), fun j hj ↦ by
      rw [ite_eq_right_iff.mpr (by omega)]
      exact (pow_dvd_pow (X : R⟦X⟧) (by omega : d + 1 ≤ 4 * j + 2)).trans
        (X_pow_dvd_ringInverse_one_sub_X_pow_sub_one (by omega))⟩
  rw [PowerSeries.tprod_mul_tprod (dvd_one_sub_X_pow (NeZero.ne 4) 2) hd]
  have hterm : (fun j : ℕ ↦ (1 - (X : R⟦X⟧) ^ (4 * j + 2)) *
        (if j = M then 1 else Ring.inverse (1 - (X : R⟦X⟧) ^ (4 * j + 2)))) =
      fun j : ℕ ↦ if j = M then 1 - (X : R⟦X⟧) ^ (4 * M + 2) else 1 := by
    ext1 j; by_cases hj : j = M
    · subst hj; simp
    · simp only [hj, ↓reduceIte]
      exact Ring.mul_inverse_cancel _ (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp))
  rw [hterm]; exact (hasProd_ite_eq M (1 - (X : R⟦X⟧) ^ (4 * M + 2))).tprod_eq

private theorem tprod_one_sub_four_add_two_mul_tprod_ringInverse (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    (∏' j : ℕ, (1 - (X : R⟦X⟧) ^ (4 * j + 2))) *
        (∏' j : ℕ, Ring.inverse (1 - (X : R⟦X⟧) ^ (4 * j + 2))) = 1 := by
  rw [PowerSeries.tprod_mul_tprod (dvd_one_sub_X_pow (NeZero.ne 4) 2)
    dvd_ringInverse_one_sub_four_add_two]
  have hterm : (fun j : ℕ ↦ (1 - (X : R⟦X⟧) ^ (4 * j + 2)) *
        Ring.inverse (1 - (X : R⟦X⟧) ^ (4 * j + 2))) = fun _ ↦ (1 : R⟦X⟧) := by
    ext1 j; exact Ring.mul_inverse_cancel _ (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp))
  rw [hterm, tprod_one]

private theorem tprod_ite_ringInverse_eq_mul_tprod_ringInverse (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] (M : ℕ) :
    (∏' j : ℕ, (if j = M then 1 else Ring.inverse (1 - (X : R⟦X⟧) ^ (4 * j + 2)))) =
      (1 - (X : R⟦X⟧) ^ (4 * M + 2)) *
        (∏' j : ℕ, Ring.inverse (1 - (X : R⟦X⟧) ^ (4 * j + 2))) := by
  set P := ∏' j : ℕ, (1 - (X : R⟦X⟧) ^ (4 * j + 2))
  set Uinv := ∏' j : ℕ, Ring.inverse (1 - (X : R⟦X⟧) ^ (4 * j + 2))
  have hPU : P * Uinv = 1 := tprod_one_sub_four_add_two_mul_tprod_ringInverse R
  refine (IsUnit.of_mul_eq_one Uinv hPU).mul_left_cancel ?_
  calc P * (∏' j : ℕ, (if j = M then 1 else Ring.inverse (1 - (X : R⟦X⟧) ^ (4 * j + 2))))
      = 1 - (X : R⟦X⟧) ^ (4 * M + 2) := tprod_one_sub_four_add_two_mul_ite_ringInverse R M
    _ = (P * Uinv) * (1 - (X : R⟦X⟧) ^ (4 * M + 2)) := by rw [hPU, one_mul]
    _ = P * ((1 - (X : R⟦X⟧) ^ (4 * M + 2)) * Uinv) := by ring

private theorem sum_range_coeff_eq_of_hasSum {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {a : ℕ → R⟦X⟧} {A : R⟦X⟧} (hB : ∀ d k, d < k → X ^ (d + 1) ∣ a k)
    (hA : HasSum a A) {N i : ℕ} (hi : i < N) :
    (∑ k ∈ Finset.range N, (a k).coeff i) = A.coeff i := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff] at hA
  have hconst : ∀ s : Finset ℕ, Finset.range N ⊆ s →
      (∑ k ∈ s, (a k).coeff i) = ∑ k ∈ Finset.range N, (a k).coeff i := fun s hs ↦ by
    symm; refine Finset.sum_subset hs fun k _ hk ↦ ?_
    have hk_gt : i < k := by rw [Finset.mem_range] at hk; omega
    exact PowerSeries.X_pow_dvd_iff.mp (hB i k hk_gt) i (Nat.lt_succ_self i)
  exact tendsto_nhds_unique (tendsto_nhds_of_eventually_eq
    (Filter.eventually_atTop.mpr ⟨Finset.range N, hconst⟩)) (hA i)

private theorem hasSum_of_X_pow_dvd {R : Type*} [CommRing R] [TopologicalSpace R]
    {a : ℕ → R⟦X⟧} {A : R⟦X⟧} (hB : ∀ d k, d < k → X ^ (d + 1) ∣ a k)
    (hcoeff : ∀ d, (∑ k ∈ Finset.range (d + 1), (a k).coeff d) = A.coeff d) :
    HasSum a A := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d; rw [← hcoeff d]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  have hk_gt : d < k := by rw [Finset.mem_range] at hk; omega
  exact PowerSeries.X_pow_dvd_iff.mp (hB d k hk_gt) d (Nat.lt_succ_self d)

private theorem hasSum_mul_right_of_X_pow_dvd {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {a : ℕ → R⟦X⟧} {A : R⟦X⟧} (hB : ∀ d k, d < k → X ^ (d + 1) ∣ a k)
    (hA : HasSum a A) (u : R⟦X⟧) : HasSum (fun k : ℕ ↦ a k * u) (A * u) := by
  refine hasSum_of_X_pow_dvd (fun d k hk ↦ dvd_mul_of_dvd_left (hB d k hk) u) fun d ↦ ?_
  rw [← map_sum, ← Finset.sum_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun xy hxy ↦ ?_
  have hxlt : xy.1 < d + 1 := by rw [Finset.mem_antidiagonal] at hxy; omega
  rw [map_sum, sum_range_coeff_eq_of_hasSum hB hA hxlt]

private theorem sum_range_pair_eq {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    (∑ k ∈ Finset.range N, (f (2 * k) + f (2 * k + 1))) = ∑ j ∈ Finset.range (2 * N), f j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (N + 1) = 2 * N + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]

private theorem hasSum_even_add_odd_of_X_pow_dvd {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {a : ℕ → R⟦X⟧} {A : R⟦X⟧} (hB : ∀ d k, d < k → X ^ (d + 1) ∣ a k)
    (hA : HasSum a A) : HasSum (fun k : ℕ ↦ a (2 * k) + a (2 * k + 1)) A := by
  refine hasSum_of_X_pow_dvd (fun d k hk ↦
    dvd_add (hB d (2 * k) (by omega)) (hB d (2 * k + 1) (by omega))) fun d ↦ ?_
  simp_rw [map_add]
  rw [sum_range_pair_eq (fun j ↦ (a j).coeff d),
    sum_range_coeff_eq_of_hasSum hB hA (by omega : d < 2 * (d + 1))]

end Helpers

/-! ### Section 4 Identities: `\eqref{F2-F3}`, `\eqref{F2pF3}`, `\eqref{Euler-hlp1}`,
`\eqref{Jacobi-hlp1}` -/

section SectionFourProducts

private theorem prod_evenAltWeight_eq {R : Type*} [CommRing R] {m : ℕ} (p : Nat.Partition m) :
    p.parts.toFinsupp.prod (fun i c ↦ if Even i then (-1 : R) ^ c else 1) =
      (-1 : R) ^ (p.parts.filter Even).card := by
  rw [Finsupp.prod, Multiset.toFinsupp_support]; simp only [Multiset.toFinsupp_apply]
  rw [← Finset.prod_filter_mul_prod_filter_not (s := p.parts.toFinset) Even]
  have h1 : (∏ i ∈ p.parts.toFinset.filter Even,
        if Even i then (-1 : R) ^ p.parts.count i else 1) =
      ∏ i ∈ p.parts.toFinset.filter Even, (-1 : R) ^ p.parts.count i :=
    Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
  have h2 : (∏ i ∈ p.parts.toFinset.filter (fun i ↦ ¬ Even i),
        if Even i then (-1 : R) ^ p.parts.count i else 1) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
  have hsum : (∑ i ∈ p.parts.toFinset.filter Even, p.parts.count i) =
      (p.parts.filter Even).card := by
    rw [← Multiset.toFinset_filter, ← Multiset.toFinset_sum_count_eq (p.parts.filter Even)]
    exact Finset.sum_congr rfl fun i hi ↦
      (Multiset.count_filter_of_pos (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hi)).2).symm
  rw [h1, h2, mul_one, Finset.prod_pow_eq_pow_sum, hsum]

private theorem card_filter_even_sub_odd_eq_sum {α : Type*} (R : Type*) [Ring R]
    (s : Finset α) (f : α → ℕ) :
    ((s.filter fun x ↦ Even (f x)).card : R) - ((s.filter fun x ↦ Odd (f x)).card : R) =
      ∑ x ∈ s, (-1 : R) ^ f x := by
  have hodd : s.filter (fun x ↦ Odd (f x)) = s.filter (fun x ↦ ¬ Even (f x)) :=
    Finset.filter_congr fun x _ ↦ Nat.not_even_iff_odd.symm
  rw [hodd, Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rcases Nat.even_or_odd (f x) with hx | hx
  · simp [hx]
  · simp [Nat.not_even_iff_odd.mpr hx, hx.neg_one_pow]

private theorem genFun_evenAltWeight_mul_eq_one (R : Type*) [CommRing R] :
    Nat.Partition.genFun (fun i c ↦ if Even i then (-1 : R) ^ c else 1) *
      (expand 2 (NeZero.ne 2) (Nat.Partition.distinctsSeries R) *
        rescale (-1) (Nat.Partition.oddDistinctsSeries R)) = 1 := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have heven : HasProd (fun n : ℕ ↦ (1 + (X : R⟦X⟧) ^ (2 * (n + 1))))
      (expand 2 (NeZero.ne 2) (Nat.Partition.distinctsSeries R)) :=
    (PowerSeries.hasProd_expand_comp (Nat.Partition.hasProd_distinctsSeries R) 2
      (NeZero.ne 2)).congr_fun fun n ↦ by
        rw [map_add, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]
  have hg : HasProd (fun i : ℕ ↦ if Even (i + 1) then (1 + (X : R⟦X⟧) ^ (i + 1))
      else (1 - (X : R⟦X⟧) ^ (i + 1)))
      (rescale (-1) (Nat.Partition.oddDistinctsSeries R) *
        expand 2 (NeZero.ne 2) (Nat.Partition.distinctsSeries R)) := by
    refine HasProd.even_mul_odd ?_ (heven.congr_fun fun n ↦ by
      simp [show 2 * n + 1 + 1 = 2 * (n + 1) by omega])
    exact (Nat.Partition.hasProd_one_sub_X_pow_odd R).congr_fun fun n ↦ by
      have hne : ¬ Even (2 * n + 1) := by simp
      simp [hne]
  have hmul :=
    (Nat.Partition.hasProd_genFun (fun i c ↦ if Even i then (-1 : R) ^ c else 1)).mul hg
  have hterm : (fun i : ℕ ↦
      (1 + ∑' j : ℕ,
        (if Even (i + 1) then (-1 : R) ^ (j + 1) else 1) • (X : R⟦X⟧) ^ ((i + 1) * (j + 1))) *
        (if Even (i + 1) then (1 + (X : R⟦X⟧) ^ (i + 1)) else (1 - (X : R⟦X⟧) ^ (i + 1)))) =
      fun _ ↦ (1 : R⟦X⟧) := by
    ext1 i; by_cases hev : Even (i + 1)
    · simp only [hev, ↓reduceIte]
      have hs : Summable fun j : ℕ ↦ (-((X : R⟦X⟧) ^ (i + 1))) ^ j :=
        PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero (by simp)
      rw [show (1 + ∑' j : ℕ, (-1 : R) ^ (j + 1) • (X : R⟦X⟧) ^ ((i + 1) * (j + 1))) =
          ∑' j : ℕ, (-((X : R⟦X⟧) ^ (i + 1))) ^ j by
        rw [hs.tsum_eq_zero_add, pow_zero]; congr 1; refine tsum_congr fun j ↦ ?_
        rw [PowerSeries.smul_eq_C_mul, map_pow, map_neg, map_one, pow_mul, ← mul_pow,
          neg_one_mul], ← sub_neg_eq_add]
      exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
    · simp only [hev, ↓reduceIte]
      have hs : Summable fun j : ℕ ↦ ((X : R⟦X⟧) ^ (i + 1)) ^ j :=
        PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero (by simp)
      rw [show (1 + ∑' j : ℕ, (1 : R) • (X : R⟦X⟧) ^ ((i + 1) * (j + 1))) =
          ∑' j : ℕ, ((X : R⟦X⟧) ^ (i + 1)) ^ j by
        rw [hs.tsum_eq_zero_add, pow_zero]; congr 1; refine tsum_congr fun j ↦ ?_
        rw [one_smul, pow_mul]]
      exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
  rw [hterm] at hmul; rw [mul_comm (expand 2 (NeZero.ne 2) (Nat.Partition.distinctsSeries R))]
  exact hmul.unique hasProd_one

/-- Topology-free factorization of `f2Series R - f3Series R` via `Nat.Partition.genFun` and
`Nat.Partition.oddsSeries`. -/
theorem f2Series_sub_f3Series_eq_genFun_mul_odds (R : Type*) [CommRing R] :
    f2Series R - f3Series R =
      Nat.Partition.genFun (fun i c ↦ if Even i then (-1 : R) ^ c else 1) *
        Nat.Partition.oddsSeries R := by
  ext n
  rw [map_sub, coeff_f2Series, coeff_f3Series, F2_def, F2Set_def, F3_def, F3Set_def,
    card_filter_even_sub_odd_eq_sum, ← Finset.sum_coe_sort (FSet n)]
  rw [← Fintype.sum_equiv (fSetEquiv n).symm
    (fun y ↦ (-1 : R) ^ (y.2.1.parts.filter Even).card)
    (fun x ↦ (-1 : R) ^ evenPartCount x.1) fun ⟨k, p, q⟩ ↦ by
      simp only [evenPartCount_fSetEquiv_symm]]
  rw [Fintype.sum_sigma]; simp_rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  simp_rw [← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦
      ((Nat.Partition.odds (n - k)).card : R) *
        ∑ p : Nat.Partition k, (-1 : R) ^ (p.parts.filter Even).card) (n + 1),
    ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
      ((Nat.Partition.odds b).card : R) *
        ∑ p : Nat.Partition a, (-1 : R) ^ (p.parts.filter Even).card),
    PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Nat.Partition.coeff_genFun, Nat.Partition.coeff_oddsSeries, mul_comm]
  congr 1; exact Finset.sum_congr rfl fun p _ ↦ (prod_evenAltWeight_eq p).symm

/-- Topology-free cleared-denominator form of `\eqref{F2-F3}` over any commutative ring `R`. -/
theorem f2Series_sub_f3Series_mul_eq_one (R : Type*) [CommRing R] :
    (f2Series R - f3Series R) *
      (expand 2 (NeZero.ne 2) (Nat.Partition.distinctsSeries R) *
        rescale (-1) (Nat.Partition.oddDistinctsSeries R) ^ 2) = 1 := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  set G := Nat.Partition.genFun (fun i c ↦ if Even i then (-1 : R) ^ c else 1)
  set O := Nat.Partition.oddsSeries R
  set E := expand 2 (NeZero.ne 2) (Nat.Partition.distinctsSeries R)
  set S := rescale (-1) (Nat.Partition.oddDistinctsSeries R)
  have hodds : O * S = 1 := by
    dsimp [O, S]; rw [← (Nat.Partition.hasProd_one_sub_X_pow_odd R).tprod_eq]
    exact Nat.Partition.oddsSeries_mul_tprod_one_sub_odd R
  have h1 : G * (E * S) = 1 := genFun_evenAltWeight_mul_eq_one R
  rw [f2Series_sub_f3Series_eq_genFun_mul_odds]
  calc (G * O) * (E * S ^ 2) = (G * (E * S)) * (O * S) := by ring
    _ = 1 := by rw [h1, hodds, mul_one]

section CommRingTProd
variable (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]

/-- Cleared-denominator form of `\eqref{F2-F3}`:
`(f2Series R - f3Series R) * ((-X^2; X^2)_\infty (X; X^2)_\infty^2) = 1`. -/
theorem f2Series_sub_f3Series_mul_tprod_eq_one :
    (f2Series R - f3Series R) *
      ((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * (n + 1)))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2) = 1 := by
  have he : expand 2 (NeZero.ne 2) (Nat.Partition.distinctsSeries R) =
      ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * (n + 1))) := by
    rw [Nat.Partition.distinctsSeries_eq_tprod, PowerSeries.expand_tprod
      (Nat.Partition.hasProd_distinctsSeries R).multipliable 2 (NeZero.ne 2)]
    congr 1; funext n; rw [map_add, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]
  rw [← he, (Nat.Partition.hasProd_one_sub_X_pow_odd R).tprod_eq]
  exact f2Series_sub_f3Series_mul_eq_one R

/-- `Ring.inverse` form of `\eqref{F2-F3}`. -/
theorem f2Series_sub_f3Series_eq_tprod_ringInverse :
    f2Series R - f3Series R =
      Ring.inverse ((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * (n + 1)))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2) :=
  eq_ringInverse_of_mul_eq_one (f2Series_sub_f3Series_mul_tprod_eq_one R)

/-- Cleared-denominator form of `\eqref{F2pF3}`:
`(f2Series R + f3Series R) * ((X^2; X^2)_\infty (X; X^2)_\infty^2) = 1`. -/
theorem f2Series_add_f3Series_mul_tprod_eq_one :
    (f2Series R + f3Series R) *
      ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (n + 1)))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2) = 1 := by
  rw [f2Series_add_f3Series, mul_comm (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (n + 1))))]
  exact fSeries_mul_tprod_eq_one R

/-- `Ring.inverse` form of `\eqref{F2pF3}`. -/
theorem f2Series_add_f3Series_eq_tprod_ringInverse :
    f2Series R + f3Series R =
      Ring.inverse ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (n + 1)))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2) :=
  eq_ringInverse_of_mul_eq_one (f2Series_add_f3Series_mul_tprod_eq_one R)

/-- Dilated Euler reciprocity (`\eqref{Euler}` at `q ↦ q^2`):
`(-X^2; X^2)_\infty (X^2; X^4)_\infty = 1`. -/
theorem tprod_one_add_even_mul_tprod_one_sub_four_add_two_eq_one :
    (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * (n + 1)))) *
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * n + 2))) = 1 := by
  have h := congrArg (expand 2 (NeZero.ne 2)) (euler_tprod_mul_eq_one R)
  rw [map_mul, map_one,
    PowerSeries.expand_tprod (Nat.Partition.hasProd_distinctsSeries R).multipliable 2
      (NeZero.ne 2),
    PowerSeries.expand_tprod (Nat.Partition.hasProd_one_sub_X_pow_odd R).multipliable 2
      (NeZero.ne 2)] at h
  have he1 : (∏' n : ℕ, expand 2 (NeZero.ne 2) (1 + (X : R⟦X⟧) ^ (n + 1))) =
      ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * (n + 1))) := by
    congr 1; funext n; rw [map_add, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]
  have he2 : (∏' n : ℕ, expand 2 (NeZero.ne 2) (1 - (X : R⟦X⟧) ^ (2 * n + 1))) =
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * n + 2)) := by
    congr 1; funext n; rw [map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]
    congr 2; omega
  rwa [he1, he2] at h

/-- `Ring.inverse` form of dilated Euler reciprocity:
`Ring.inverse (-X^2; X^2)_\infty = (X^2; X^4)_\infty`. -/
theorem ringInverse_tprod_one_add_even :
    Ring.inverse (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * (n + 1)))) =
      ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * n + 2)) :=
  ringInverse_eq_of_mul_eq_one (tprod_one_add_even_mul_tprod_one_sub_four_add_two_eq_one R)

/-- `\eqref{Jacobi-hlp1}` product form:
`(X^2; X^2)_\infty (X^2; X^4)_\infty = expand 2 (rescale (-1) (ramanujanPhi R))`. -/
theorem tprod_one_sub_even_mul_tprod_one_sub_four_add_two :
    (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (n + 1)))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * n + 2))) =
      expand 2 (NeZero.ne 2) (rescale (-1) (ramanujanPhi R)) := by
  rw [← PowerSeries.expand_pentagonalSeries_eq_tprod (R := R) (NeZero.ne 2),
    ← PowerSeries.tprod_one_sub_four_add_two_mul_expand_four,
    PowerSeries.expand_two_rescale_neg_one_ramanujanPhi_eq_tprod]
  ring

/-- Combined `\eqref{Euler-hlp1}` and `\eqref{Jacobi-hlp1}`:
`(X^2; X^2)_\infty * Ring.inverse (-X^2; X^2)_\infty = expand 2 (rescale (-1) (ramanujanPhi R))`.
-/
theorem tprod_one_sub_even_mul_ringInverse_tprod_one_add_even :
    (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (n + 1)))) *
        Ring.inverse (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * (n + 1)))) =
      expand 2 (NeZero.ne 2) (rescale (-1) (ramanujanPhi R)) := by
  rw [ringInverse_tprod_one_add_even, tprod_one_sub_even_mul_tprod_one_sub_four_add_two]

/-- Bilateral `tsum` expansion `\eqref{Jacobi-hlp1}`:
`expand 2 (rescale (-1) (ramanujanPhi R)) = ∑' k : ℤ, (-1)^k • X^{2 k^2}`. -/
theorem expand_two_rescale_neg_one_ramanujanPhi_eq_tsum :
    expand 2 (NeZero.ne 2) (rescale (-1) (ramanujanPhi R)) =
      ∑' k : ℤ, k.negOnePow • (X : R⟦X⟧) ^ (2 * k.natAbs ^ 2) := by
  have hs := PowerSeries.hasSum_expand (PowerSeries.hasSum_rescale_neg_one_ramanujanPhi (R := R))
    2 (NeZero.ne 2)
  rw [← hs.tsum_eq]; refine tsum_congr fun k ↦ ?_
  rw [Units.smul_def, Units.smul_def, map_zsmul, map_pow, PowerSeries.expand_X, ← pow_mul]

end CommRingTProd

section FieldTProd
variable (K : Type*) [Field K] [TopologicalSpace K] [T2Space K]

/-- Quotient form of `\eqref{F2-F3}` over a field `K`. -/
theorem f2Series_sub_f3Series_eq_tprod_inv :
    f2Series K - f3Series K =
      ((∏' n : ℕ, (1 + (X : K⟦X⟧) ^ (2 * (n + 1)))) *
        (∏' n : ℕ, (1 - (X : K⟦X⟧) ^ (2 * n + 1))) ^ 2)⁻¹ :=
  eq_inv_of_mul_eq_one (f2Series_sub_f3Series_mul_tprod_eq_one K)

/-- Quotient form of `\eqref{F2pF3}` over a field `K`. -/
theorem f2Series_add_f3Series_eq_tprod_inv :
    f2Series K + f3Series K =
      ((∏' n : ℕ, (1 - (X : K⟦X⟧) ^ (2 * (n + 1)))) *
        (∏' n : ℕ, (1 - (X : K⟦X⟧) ^ (2 * n + 1))) ^ 2)⁻¹ :=
  eq_inv_of_mul_eq_one (f2Series_add_f3Series_mul_tprod_eq_one K)

/-- Field quotient form of `\eqref{Euler-hlp1}` and `\eqref{Jacobi-hlp1}`. -/
theorem tprod_one_sub_even_mul_inv_tprod_one_add_even :
    (∏' n : ℕ, (1 - (X : K⟦X⟧) ^ (2 * (n + 1)))) *
        (∏' n : ℕ, (1 + (X : K⟦X⟧) ^ (2 * (n + 1))))⁻¹ =
      expand 2 (NeZero.ne 2) (rescale (-1) (ramanujanPhi K)) := by
  rw [inv_eq_of_mul_eq_one (tprod_one_add_even_mul_tprod_one_sub_four_add_two_eq_one K),
    tprod_one_sub_even_mul_tprod_one_sub_four_add_two]

end FieldTProd

end SectionFourProducts

/-! ### Characteristic-Free Section 4 Formulas for `f2Series` and `f3Series`, and Sign Typo -/

section SectionFourF2F3Formulas

private noncomputable def altEvenSqSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun m ↦
    if m = 0 then 1 else if 2 * Nat.sqrt (m / 2) ^ 2 = m then (-1 : R) ^ Nat.sqrt (m / 2) else 0

@[simp] private theorem map_altEvenSqSeries {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) : PowerSeries.map φ (altEvenSqSeries R) = altEvenSqSeries S := by
  ext m; simp only [altEvenSqSeries, PowerSeries.coeff_map, PowerSeries.coeff_mk]
  split_ifs <;> simp

private theorem coeff_two_mul {R : Type*} [CommRing R] (f : R⟦X⟧) (m : ℕ) :
    (2 * f).coeff m = 2 * f.coeff m := by
  rw [two_mul, map_add, two_mul]

private theorem neg_one_pow_sq_int (k : ℕ) : (-1 : ℤ) ^ (k ^ 2) = (-1 : ℤ) ^ k := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [Even.neg_one_pow ⟨2 * m ^ 2, by ring⟩, Even.neg_one_pow ⟨m, by ring⟩]
  · rw [Odd.neg_one_pow ⟨2 * m ^ 2 + 2 * m, by ring⟩, Odd.neg_one_pow ⟨m, rfl⟩]

private theorem two_mul_altEvenSqSeries_int :
    (1 : ℤ⟦X⟧) + expand 2 (NeZero.ne 2) (rescale (-1) (ramanujanPhi ℤ)) =
      2 * altEvenSqSeries ℤ := by
  ext m
  rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_expand 2 (NeZero.ne 2),
    PowerSeries.coeff_rescale, PowerSeries.coeff_ramanujanPhi, coeff_two_mul, altEvenSqSeries,
    PowerSeries.coeff_mk]
  by_cases hm0 : m = 0
  · subst hm0; simp
  · simp only [hm0, ↓reduceIte, zero_add]
    by_cases h2 : 2 ∣ m
    · obtain ⟨r, rfl⟩ := h2
      have hr0 : r ≠ 0 := fun h ↦ hm0 (by simp [h])
      have hdiv : 2 * r / 2 = r := by omega
      simp only [dvd_mul_right, ↓reduceIte, hdiv, hr0]
      by_cases hsq : Nat.sqrt r ^ 2 = r
      · have hp : (-1 : ℤ) ^ r = (-1 : ℤ) ^ Nat.sqrt r := by
          nth_rw 1 [← hsq]; exact neg_one_pow_sq_int _
        simp only [hsq, ↓reduceIte]; rw [hp]; ring
      · have hnsq2 : 2 * Nat.sqrt r ^ 2 ≠ 2 * r := by omega
        simp [hsq, hnsq2]
    · have hnsq2 : 2 * Nat.sqrt (m / 2) ^ 2 ≠ m := by omega
      simp [h2, hnsq2]

private theorem f2Series_sub_f3Series_mul_denom_alg (R : Type*) [CommRing R] :
    (f2Series R - f3Series R) *
      (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        rescale (-1) (Nat.Partition.oddDistinctsSeries R) ^ 2) =
      expand 2 (NeZero.ne 2) (rescale (-1) (ramanujanPhi R)) := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  rw [PowerSeries.expand_pentagonalSeries_eq_tprod (R := R) (NeZero.ne 2),
    ← (Nat.Partition.hasProd_one_sub_X_pow_odd R).tprod_eq,
    ← tprod_one_sub_even_mul_ringInverse_tprod_one_add_even R, ringInverse_tprod_one_add_even]
  set E := ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (n + 1)))
  set P := ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * (n + 1)))
  set Osq := (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2
  set U := ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * n + 2))
  have h1 : P * U = 1 := tprod_one_add_even_mul_tprod_one_sub_four_add_two_eq_one R
  have h2 : (f2Series R - f3Series R) * (P * Osq) = 1 := f2Series_sub_f3Series_mul_tprod_eq_one R
  calc (f2Series R - f3Series R) * (E * Osq)
      = ((f2Series R - f3Series R) * (E * Osq)) * (P * U) := by rw [h1, mul_one]
    _ = ((f2Series R - f3Series R) * (P * Osq)) * (E * U) := by ring
    _ = E * U := by rw [h2, one_mul]

private theorem f2Series_add_f3Series_mul_denom_alg (R : Type*) [CommRing R] :
    (f2Series R + f3Series R) *
      (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        rescale (-1) (Nat.Partition.oddDistinctsSeries R) ^ 2) = 1 := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  rw [PowerSeries.expand_pentagonalSeries_eq_tprod (R := R) (NeZero.ne 2),
    ← (Nat.Partition.hasProd_one_sub_X_pow_odd R).tprod_eq]
  exact f2Series_add_f3Series_mul_tprod_eq_one R

private theorem f2Series_mul_denom_alg_int :
    f2Series ℤ *
      (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) *
        rescale (-1) (Nat.Partition.oddDistinctsSeries ℤ) ^ 2) = altEvenSqSeries ℤ := by
  set D := expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) *
    rescale (-1) (Nat.Partition.oddDistinctsSeries ℤ) ^ 2
  have htwo : 2 * (f2Series ℤ * D) = 2 * altEvenSqSeries ℤ := calc
    2 * (f2Series ℤ * D) = (f2Series ℤ + f3Series ℤ) * D + (f2Series ℤ - f3Series ℤ) * D := by
      ring
    _ = 1 + expand 2 (NeZero.ne 2) (rescale (-1) (ramanujanPhi ℤ)) := by
      rw [f2Series_add_f3Series_mul_denom_alg, f2Series_sub_f3Series_mul_denom_alg]
    _ = 2 * altEvenSqSeries ℤ := two_mul_altEvenSqSeries_int
  ext m; have hm := congrArg (PowerSeries.coeff m) htwo
  rw [coeff_two_mul, coeff_two_mul] at hm; omega

private theorem map_pentagonalSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (pentagonalSeries R) = pentagonalSeries S := by
  ext m; rw [PowerSeries.coeff_map]
  by_cases h : m ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := h
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal,
      PowerSeries.coeff_pentagonalSeries_pentagonal, map_intCast]
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero R h,
      PowerSeries.coeff_pentagonalSeries_eq_zero S h, map_zero]

private theorem map_expand_two_pentagonalSeries {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) :
    PowerSeries.map φ (expand 2 (NeZero.ne 2) (pentagonalSeries R)) =
      expand 2 (NeZero.ne 2) (pentagonalSeries S) := by
  ext m; rw [PowerSeries.coeff_map, PowerSeries.coeff_expand 2 (NeZero.ne 2),
    PowerSeries.coeff_expand 2 (NeZero.ne 2)]
  split_ifs
  · rw [← PowerSeries.coeff_map, map_pentagonalSeries]
  · simp

private theorem map_rescale_neg_one_oddDistinctsSeries {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) :
    PowerSeries.map φ (rescale (-1) (Nat.Partition.oddDistinctsSeries R)) =
      rescale (-1) (Nat.Partition.oddDistinctsSeries S) := by
  ext m; rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
    Nat.Partition.coeff_oddDistinctsSeries, Nat.Partition.coeff_oddDistinctsSeries,
    map_mul, map_pow, map_neg, map_one, map_natCast]

private theorem f2Series_mul_denom_alg (R : Type*) [CommRing R] :
    f2Series R *
      (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        rescale (-1) (Nat.Partition.oddDistinctsSeries R) ^ 2) = altEvenSqSeries R := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) f2Series_mul_denom_alg_int
  simpa only [map_mul, map_pow, map_f2Series, map_expand_two_pentagonalSeries,
    map_rescale_neg_one_oddDistinctsSeries, map_altEvenSqSeries] using h

private theorem f3Series_mul_denom_alg (R : Type*) [CommRing R] :
    f3Series R *
      (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        rescale (-1) (Nat.Partition.oddDistinctsSeries R) ^ 2) = 1 - altEvenSqSeries R := by
  set D := expand 2 (NeZero.ne 2) (pentagonalSeries R) *
    rescale (-1) (Nat.Partition.oddDistinctsSeries R) ^ 2
  have hsum : f2Series R * D + f3Series R * D = 1 := by
    rw [← add_mul]; exact f2Series_add_f3Series_mul_denom_alg R
  rw [f2Series_mul_denom_alg] at hsum
  exact eq_sub_of_add_eq' hsum

private theorem sum_range_altEvenSq_coeff (R : Type*) [CommRing R] (d : ℕ) :
    (∑ n ∈ Finset.range (d + 1), ((-1 : R) ^ n • (X : R⟦X⟧) ^ (2 * n ^ 2)).coeff d) =
      (altEvenSqSeries R).coeff d := by
  rw [altEvenSqSeries, PowerSeries.coeff_mk]
  by_cases hd0 : d = 0
  · subst hd0; simp
  · simp only [hd0, ↓reduceIte]
    by_cases hsq : 2 * Nat.sqrt (d / 2) ^ 2 = d
    · simp only [hsq, ↓reduceIte]
      set k₀ := Nat.sqrt (d / 2)
      have hk_le : k₀ < d + 1 := by
        rcases Nat.eq_zero_or_pos k₀ with hk0 | hkpos <;> [simp [hk0]; nlinarith]
      rw [Finset.sum_eq_single k₀]
      · rw [map_smul, PowerSeries.coeff_X_pow]
        simp only [hsq.symm, ↓reduceIte, smul_eq_mul, mul_one]
      · intro k _ hk; rw [map_smul, PowerSeries.coeff_X_pow]; split_ifs with heq
        · exfalso; apply hk; exact Nat.pow_left_injective two_ne_zero (by omega : k ^ 2 = k₀ ^ 2)
        · simp
      · intro hmem; exact absurd (Finset.mem_range.mpr hk_le) hmem
    · simp only [hsq, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [map_smul, PowerSeries.coeff_X_pow]; split_ifs with heq
      · exfalso; apply hsq; have hdiv : d / 2 = k ^ 2 := by omega
        rw [hdiv, sq k, Nat.sqrt_eq]; exact heq.symm
      · simp

private theorem sum_range_one_sub_altEvenSq_coeff (R : Type*) [CommRing R] (d : ℕ) :
    (∑ n ∈ Finset.range (d + 1), ((-1 : R) ^ n • (X : R⟦X⟧) ^ (2 * (n + 1) ^ 2)).coeff d) =
      (1 - altEvenSqSeries R).coeff d := by
  have hterm : ∀ n : ℕ, ((-1 : R) ^ n • (X : R⟦X⟧) ^ (2 * (n + 1) ^ 2)).coeff d =
      -((-1 : R) ^ (n + 1) • (X : R⟦X⟧) ^ (2 * (n + 1) ^ 2)).coeff d := fun n ↦ by
    simp only [map_smul, smul_eq_mul, PowerSeries.coeff_X_pow, pow_succ]
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_neg_distrib]
  by_cases hd0 : d = 0
  · subst hd0; simp [altEvenSqSeries, PowerSeries.coeff_X_pow]
  · have ha0 : ((-1 : R) ^ 0 • (X : R⟦X⟧) ^ (2 * 0 ^ 2)).coeff d = 0 := by
      simp [hd0]
    have had : ((-1 : R) ^ (d + 1) • (X : R⟦X⟧) ^ (2 * (d + 1) ^ 2)).coeff d = 0 := by
      rw [map_smul, PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ by nlinarith),
        smul_eq_mul, mul_zero]
    rw [← add_zero (∑ n ∈ Finset.range (d + 1), _), ← ha0,
      ← Finset.sum_range_succ' (fun j ↦ ((-1 : R) ^ j • (X : R⟦X⟧) ^ (2 * j ^ 2)).coeff d)
        (d + 1),
      Finset.sum_range_succ, had, add_zero, sum_range_altEvenSq_coeff, map_sub,
      PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h hd0), zero_sub]

private theorem X_pow_dvd_smul_X_pow {R : Type*} [CommRing R] {c : R} {d m : ℕ} (hm : d + 1 ≤ m) :
    (X : R⟦X⟧) ^ (d + 1) ∣ c • (X : R⟦X⟧) ^ m := by
  rw [PowerSeries.smul_eq_C_mul]; exact dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧) hm) _

private theorem hasSum_altEvenSqSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun n : ℕ ↦ (-1 : R) ^ n • (X : R⟦X⟧) ^ (2 * n ^ 2)) (altEvenSqSeries R) :=
  hasSum_of_X_pow_dvd (fun _ _ hk ↦ X_pow_dvd_smul_X_pow (by nlinarith))
    (sum_range_altEvenSq_coeff R)

private theorem hasSum_altEvenPosSqSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun n : ℕ ↦ (-1 : R) ^ n • (X : R⟦X⟧) ^ (2 * (n + 1) ^ 2)) (1 - altEvenSqSeries R) :=
  hasSum_of_X_pow_dvd (fun _ _ hk ↦ X_pow_dvd_smul_X_pow (by nlinarith))
    (sum_range_one_sub_altEvenSq_coeff R)

section CommRingFormulas
variable (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]

private theorem hasSum_altEvenSqSeries_paired :
    HasSum (fun k : ℕ ↦ (X : R⟦X⟧) ^ (8 * k ^ 2) * (1 - (X : R⟦X⟧) ^ (8 * k + 2)))
      (altEvenSqSeries R) := by
  refine (hasSum_even_add_odd_of_X_pow_dvd
    (fun _ _ hk ↦ X_pow_dvd_smul_X_pow (by nlinarith))
    (hasSum_altEvenSqSeries R)).congr_fun fun k ↦ ?_
  rw [(even_two_mul k).neg_one_pow, one_smul, (Odd.neg_one_pow ⟨k, rfl⟩), neg_smul, one_smul,
    mul_sub, mul_one, ← pow_add, sub_eq_add_neg]; congr 2 <;> ring

private theorem hasSum_altEvenPosSqSeries_paired :
    HasSum (fun k : ℕ ↦ (X : R⟦X⟧) ^ (8 * k ^ 2 + 8 * k + 2) * (1 - (X : R⟦X⟧) ^ (8 * k + 6)))
      (1 - altEvenSqSeries R) := by
  refine (hasSum_even_add_odd_of_X_pow_dvd
    (fun _ _ hk ↦ X_pow_dvd_smul_X_pow (by nlinarith))
    (hasSum_altEvenPosSqSeries R)).congr_fun fun k ↦ ?_
  rw [(even_two_mul k).neg_one_pow, one_smul, (Odd.neg_one_pow ⟨k, rfl⟩), neg_smul, one_smul,
    mul_sub, mul_one, ← pow_add, sub_eq_add_neg]; congr 2 <;> ring

private theorem denom_alg_eq_tprod :
    expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        rescale (-1) (Nat.Partition.oddDistinctsSeries R) ^ 2 =
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (n + 1)))) *
        (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2 := by
  rw [PowerSeries.expand_pentagonalSeries_eq_tprod (R := R) (NeZero.ne 2),
    (Nat.Partition.hasProd_one_sub_X_pow_odd R).tprod_eq]

private theorem mul_tprod_four_eq_mul_uinv (F : R⟦X⟧) :
    F * ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * (n + 1)))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2) =
      (F * ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (n + 1)))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2)) *
        (∏' j : ℕ, Ring.inverse (1 - (X : R⟦X⟧) ^ (4 * j + 2))) := by
  set E4 := ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * (n + 1)))
  set E2 := ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (n + 1)))
  set Osq := (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2
  set U := ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * n + 2))
  set Uinv := ∏' j : ℕ, Ring.inverse (1 - (X : R⟦X⟧) ^ (4 * j + 2))
  have hU : U * Uinv = 1 := tprod_one_sub_four_add_two_mul_tprod_ringInverse R
  have hsplit : E4 * U = E2 := by
    dsimp [E4, U, E2]
    rw [← PowerSeries.expand_pentagonalSeries_eq_tprod (R := R) (NeZero.ne 4),
      ← PowerSeries.expand_pentagonalSeries_eq_tprod (R := R) (NeZero.ne 2), mul_comm]
    exact PowerSeries.tprod_one_sub_four_add_two_mul_expand_four
  calc F * (E4 * Osq) = (F * (E4 * Osq)) * (U * Uinv) := by rw [hU, mul_one]
    _ = (F * ((E4 * U) * Osq)) * Uinv := by ring
    _ = (F * (E2 * Osq)) * Uinv := by rw [hsplit]

/-- Characteristic-free `f2Series` formula (alternating powers):
`f2Series R * ((X^2; X^2)_\infty (X; X^2)_\infty^2) = ∑' n, (-1)^n • X^{2 n^2}`. -/
theorem f2Series_mul_tprod_eq_tsum_negOnePow :
    f2Series R *
        ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (n + 1)))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2) =
      ∑' n : ℕ, (-1 : R) ^ n • (X : R⟦X⟧) ^ (2 * n ^ 2) := by
  rw [← denom_alg_eq_tprod, f2Series_mul_denom_alg, (hasSum_altEvenSqSeries R).tsum_eq]

/-- Characteristic-free `f2Series` formula (paired form, `GEA-MEL_2-color_even1colr.tex:405`):
`f2Series R * ((X^2; X^2)_\infty (X; X^2)_\infty^2) = ∑' n, X^{8 n^2} (1 - X^{8 n + 2})`. -/
theorem f2Series_mul_tprod_eq_tsum_paired :
    f2Series R *
        ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (n + 1)))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2) =
      ∑' n : ℕ, (X : R⟦X⟧) ^ (8 * n ^ 2) * (1 - (X : R⟦X⟧) ^ (8 * n + 2)) := by
  rw [← denom_alg_eq_tprod, f2Series_mul_denom_alg, (hasSum_altEvenSqSeries_paired R).tsum_eq]

/-- Characteristic-free `f3Series` formula (alternating powers, repairing lines 418–419):
`f3Series R * ((X^2; X^2)_\infty (X; X^2)_\infty^2) = ∑' n, (-1)^n • X^{2 (n + 1)^2}`. -/
theorem f3Series_mul_tprod_eq_tsum_negOnePow :
    f3Series R *
        ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (n + 1)))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2) =
      ∑' n : ℕ, (-1 : R) ^ n • (X : R⟦X⟧) ^ (2 * (n + 1) ^ 2) := by
  rw [← denom_alg_eq_tprod, f3Series_mul_denom_alg, (hasSum_altEvenPosSqSeries R).tsum_eq]

/-- Characteristic-free `f3Series` formula (paired form, `GEA-MEL_2-color_even1colr.tex:420`):
`f3Series R * ((X^2; X^2)_\infty (X; X^2)_\infty^2) =
  ∑' n, X^{8 n^2 + 8 n + 2} (1 - X^{8 n + 6})`. -/
theorem f3Series_mul_tprod_eq_tsum_paired :
    f3Series R *
        ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * (n + 1)))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2) =
      ∑' n : ℕ, (X : R⟦X⟧) ^ (8 * n ^ 2 + 8 * n + 2) * (1 - (X : R⟦X⟧) ^ (8 * n + 6)) := by
  rw [← denom_alg_eq_tprod, f3Series_mul_denom_alg, (hasSum_altEvenPosSqSeries_paired R).tsum_eq]

/-- Last display of Section 4 for `F_2` (`GEA-MEL_2-color_even1colr.tex:406-408`):
`f2Series R * ((X^4; X^4)_\infty (X; X^2)_\infty^2) =
  ∑' k, X^{8k^2} ∏'_{j ≠ 2k} (1 - X^{4j+2})^{-1}`. -/
theorem f2Series_mul_tprod_four_eq_tsum :
    f2Series R *
        ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * (n + 1)))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2) =
      ∑' k : ℕ, (X : R⟦X⟧) ^ (8 * k ^ 2) *
        ∏' j : ℕ, (if j = 2 * k then 1 else Ring.inverse (1 - (X : R⟦X⟧) ^ (4 * j + 2))) := by
  rw [mul_tprod_four_eq_mul_uinv, ← denom_alg_eq_tprod, f2Series_mul_denom_alg]
  have hs := hasSum_mul_right_of_X_pow_dvd
    (fun _ _ hk ↦ dvd_mul_of_dvd_left (pow_dvd_pow (X : R⟦X⟧) (by nlinarith)) _)
    (hasSum_altEvenSqSeries_paired R) (∏' j : ℕ, Ring.inverse (1 - (X : R⟦X⟧) ^ (4 * j + 2)))
  rw [← hs.tsum_eq]; refine tsum_congr fun k ↦ ?_
  rw [mul_assoc, show 8 * k + 2 = 4 * (2 * k) + 2 by ring,
    ← tprod_ite_ringInverse_eq_mul_tprod_ringInverse R (2 * k)]

/-- Last display of Section 4 for `F_3` (`GEA-MEL_2-color_even1colr.tex:422-423`):
`f3Series R * ((X^4; X^4)_\infty (X; X^2)_\infty^2) =
  ∑' k, X^{8k^2+8k+2} ∏'_{j ≠ 2k+1} (1 - X^{4j+2})^{-1}`. -/
theorem f3Series_mul_tprod_four_eq_tsum :
    f3Series R *
        ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * (n + 1)))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2) =
      ∑' k : ℕ, (X : R⟦X⟧) ^ (8 * k ^ 2 + 8 * k + 2) *
        ∏' j : ℕ, (if j = 2 * k + 1 then 1 else Ring.inverse (1 - (X : R⟦X⟧) ^ (4 * j + 2))) := by
  rw [mul_tprod_four_eq_mul_uinv, ← denom_alg_eq_tprod, f3Series_mul_denom_alg]
  have hs := hasSum_mul_right_of_X_pow_dvd
    (fun _ _ hk ↦ dvd_mul_of_dvd_left (pow_dvd_pow (X : R⟦X⟧) (by nlinarith)) _)
    (hasSum_altEvenPosSqSeries_paired R)
    (∏' j : ℕ, Ring.inverse (1 - (X : R⟦X⟧) ^ (4 * j + 2)))
  rw [← hs.tsum_eq]; refine tsum_congr fun k ↦ ?_
  rw [mul_assoc, show 8 * k + 6 = 4 * (2 * k + 1) + 2 by ring,
    ← tprod_ite_ringInverse_eq_mul_tprod_ringInverse R (2 * k + 1)]

end CommRingFormulas

/-- Disproof of the intermediate sign typo in `GEA-MEL_2-color_even1colr.tex:418-419`:
comparing coefficients of `X^2` gives `+1 ≠ -1`. -/
theorem literal_sec4_f3_sign_typo_false :
    f3Series ℤ *
        ((∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * (n + 1)))) *
          (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * n + 1))) ^ 2) ≠
      ∑' n : ℕ, (-1 : ℤ) ^ (n + 1) • (X : ℤ⟦X⟧) ^ (2 * (n + 1) ^ 2) := by
  rw [f3Series_mul_tprod_eq_tsum_paired, (hasSum_altEvenPosSqSeries_paired ℤ).tsum_eq]
  have hneg : HasSum (fun n : ℕ ↦ (-1 : ℤ) ^ (n + 1) • (X : ℤ⟦X⟧) ^ (2 * (n + 1) ^ 2))
      (-(1 - altEvenSqSeries ℤ)) := by
    refine hasSum_of_X_pow_dvd (fun _ _ hk ↦ by
      rw [zsmul_eq_mul]; exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by nlinarith)) _) fun d ↦ ?_
    have hneg1 : ∀ n : ℕ, ((-1 : ℤ) ^ (n + 1) • (X : ℤ⟦X⟧) ^ (2 * (n + 1) ^ 2)).coeff d =
        -((-1 : ℤ) ^ n * ((X : ℤ⟦X⟧) ^ (2 * (n + 1) ^ 2)).coeff d) := fun n ↦ by
      simp only [zsmul_eq_mul, PowerSeries.coeff_intCast_mul, PowerSeries.coeff_X_pow,
        Int.cast_id]
      rw [pow_succ]; split_ifs <;> ring
    have hs := sum_range_one_sub_altEvenSq_coeff ℤ d
    simp only [map_smul, smul_eq_mul] at hs
    simp_rw [hneg1, Finset.sum_neg_distrib, hs, map_neg]
  intro h; rw [hneg.tsum_eq] at h
  have hc := congrArg (PowerSeries.coeff 2) h
  simp [altEvenSqSeries] at hc

end SectionFourF2F3Formulas

/-! ### Blue-Restricted Minimal Excludant Generating Series and Theorems 3 and 4 -/

section BlueMexGeneratingSeries

private theorem mexBlue_four_two_default : mexBlue 4 2 (default : TwoColorPartition 0) = 2 := by
  rw [mexBlue_four_two_eq_iff]; refine ⟨rfl, ?_, fun k hk1 hk2 ↦ by omega⟩
  rw [isPartSize_iff]; rintro ⟨x, hx, _⟩
  rw [TwoColorPartition.twoColorPartition_zero_parts] at hx; exact Multiset.notMem_zero _ hx

private theorem pBlue_four_two_zero : pBlue 4 2 0 = 1 := by
  rw [pBlue_def]
  have hflt : (FSet 0).filter (fun π ↦ mexBlue 4 2 π % (2 * 4) = 2 % (2 * 4)) = {default} := by
    ext π; rw [Finset.mem_filter, Finset.mem_singleton, mem_FSet, isEvenBlueOnly_iff,
      Subsingleton.elim π default]
    simp [mexBlue_four_two_default]
  rw [hflt, Finset.card_singleton]

private theorem pBarBlue_four_two_zero : pBarBlue 4 2 0 = 0 := by
  rw [pBarBlue_def]
  have hflt : (FSet 0).filter (fun π ↦ mexBlue 4 2 π % (2 * 4) = (4 + 2) % (2 * 4)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro π _
    rw [Subsingleton.elim π default, mexBlue_four_two_default]; decide
  rw [hflt, Finset.card_empty]

section
variable (R : Type*) [Semiring R]

/-- Ordinary generating series `∑_{n ≥ 0} p_{4,2}(n, \mathrm{blue}) X^n ∈ R⟦X⟧`. -/
noncomputable def pBlueSeries : R⟦X⟧ := PowerSeries.mk fun n ↦ (pBlue 4 2 n : R)

theorem pBlueSeries_def : pBlueSeries R = PowerSeries.mk fun n ↦ (pBlue 4 2 n : R) := by
  dsimp [pBlueSeries]

@[simp, grind =] theorem coeff_pBlueSeries (n : ℕ) :
    (pBlueSeries R).coeff n = (pBlue 4 2 n : R) := by
  rw [pBlueSeries_def, PowerSeries.coeff_mk]

@[simp] theorem constantCoeff_pBlueSeries :
    (pBlueSeries R).constantCoeff = 1 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff, pBlue_four_two_zero]

/-- Ordinary generating series `∑_{n ≥ 0} \overline{p}_{4,2}(n, \mathrm{blue}) X^n ∈ R⟦X⟧`. -/
noncomputable def pBarBlueSeries : R⟦X⟧ := PowerSeries.mk fun n ↦ (pBarBlue 4 2 n : R)

theorem pBarBlueSeries_def : pBarBlueSeries R = PowerSeries.mk fun n ↦ (pBarBlue 4 2 n : R) := by
  dsimp [pBarBlueSeries]

@[simp, grind =] theorem coeff_pBarBlueSeries (n : ℕ) :
    (pBarBlueSeries R).coeff n = (pBarBlue 4 2 n : R) := by
  rw [pBarBlueSeries_def, PowerSeries.coeff_mk]

@[simp] theorem constantCoeff_pBarBlueSeries :
    (pBarBlueSeries R).constantCoeff = 0 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff, pBarBlue_four_two_zero]

end

@[simp] theorem map_pBlueSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    PowerSeries.map φ (pBlueSeries R) = pBlueSeries S := by ext; simp

@[simp] theorem map_pBarBlueSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    PowerSeries.map φ (pBarBlueSeries R) = pBarBlueSeries S := by ext; simp

/-- Characterization of `mexBlue 4 2 π = 4 * M + 2`: every `4 * j + 2` (`j < M`) occurs as a
part size of `π`, and `4 * M + 2` does not. -/
theorem mexBlue_four_two_eq_four_mul_add_two_iff {n M : ℕ} {π : TwoColorPartition n} :
    mexBlue 4 2 π = 4 * M + 2 ↔
      (∀ j < M, IsPartSize (4 * j + 2) π) ∧ ¬ IsPartSize (4 * M + 2) π := by
  rw [mexBlue_four_two_eq_iff]
  constructor
  · rintro ⟨_, hnot, hmin⟩
    exact ⟨fun j hj ↦ hmin (4 * j + 2) (by omega) (by omega), hnot⟩
  · rintro ⟨hall, hnot⟩
    refine ⟨by omega, hnot, fun k hkmod hklt ↦ ?_⟩
    have hj : k / 4 < M ∧ k = 4 * (k / 4) + 2 := by omega
    rw [hj.2]; exact hall (k / 4) hj.1

/-- Arithmetic identity `∑_{j = 0}^{M - 1} (4 * j + 2) = 2 * M^2`. -/
theorem sum_range_four_mul_add_two (M : ℕ) :
    ∑ j ∈ Finset.range M, (4 * j + 2) = 2 * M ^ 2 := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, ih]; ring

private def blueCoreParts (M : ℕ) : Multiset ColoredPart :=
  (Finset.range M).val.map fun j ↦ ⟨4 * j + 2, .blue⟩

private theorem blueCoreParts_nodup (M : ℕ) : (blueCoreParts M).Nodup := by
  refine (Finset.range M).nodup.map_on fun a _ b _ h ↦ ?_
  have hsz := congrArg ColoredPart.size h; dsimp at hsz; omega

private theorem mem_blueCoreParts {M : ℕ} {x : ColoredPart} :
    x ∈ blueCoreParts M ↔ ∃ j < M, x = ⟨4 * j + 2, .blue⟩ := by
  simp only [blueCoreParts, Multiset.mem_map, Finset.mem_val, Finset.mem_range]
  exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨j, hj, h.symm⟩, fun ⟨j, hj, h⟩ ↦ ⟨j, hj, h.symm⟩⟩

private theorem blueCoreParts_sum (M : ℕ) :
    ((blueCoreParts M).map ColoredPart.size).sum = 2 * M ^ 2 := by
  rw [blueCoreParts, Multiset.map_map]
  change ((Finset.range M).val.map fun j ↦ 4 * j + 2).sum = 2 * M ^ 2
  rw [← Finset.sum_eq_multiset_sum, sum_range_four_mul_add_two]

private theorem blueCoreParts_le_of_mexBlue_eq {n M : ℕ} {π : TwoColorPartition n}
    (hπ : π ∈ FSet n) (hm : mexBlue 4 2 π = 4 * M + 2) :
    blueCoreParts M ≤ π.parts := by
  refine (Multiset.le_iff_subset (blueCoreParts_nodup M)).mpr fun x hx ↦ ?_
  obtain ⟨j, hj, rfl⟩ := mem_blueCoreParts.mp hx
  have hpart := (mexBlue_four_two_eq_four_mul_add_two_iff.mp hm).1 j hj
  exact (isPartSize_iff_mem_blue_of_mem_FSet hπ ⟨2 * j + 1, by ring⟩).mp hpart

/-- If `π ∈ \mathcal{F}(n)` satisfies `mexBlue 4 2 π = 4 * M + 2`, then `2 * M ^ 2 ≤ n`. -/
theorem two_mul_sq_le_of_mexBlue_four_two_eq {n M : ℕ} {π : TwoColorPartition n}
    (hπ : π ∈ FSet n) (hm : mexBlue 4 2 π = 4 * M + 2) :
    2 * M ^ 2 ≤ n := by
  have hle := blueCoreParts_le_of_mexBlue_eq hπ hm
  rw [← π.parts_sum, ← blueCoreParts_sum M, ← Multiset.sub_add_cancel hle, Multiset.map_add,
    Multiset.sum_add]
  omega

private def mexSliceEquiv (M n : ℕ) (hn : 2 * M ^ 2 ≤ n) :
    {π : TwoColorPartition n // π ∈ (FSet n).filter fun π ↦ mexBlue 4 2 π = 4 * M + 2} ≃
      {σ : TwoColorPartition (n - 2 * M ^ 2) //
        σ ∈ (FSet (n - 2 * M ^ 2)).filter fun σ ↦ ¬ IsPartSize (4 * M + 2) σ} where
  toFun x :=
    have hx := Finset.mem_filter.mp x.2
    have hle := blueCoreParts_le_of_mexBlue_eq hx.1 hx.2
    let σ : TwoColorPartition (n - 2 * M ^ 2) :=
      ⟨x.1.parts - blueCoreParts M,
        fun {z} hz ↦ x.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hz),
        by have hadd := x.1.parts_sum
           rw [← Multiset.sub_add_cancel hle, Multiset.map_add, Multiset.sum_add,
             blueCoreParts_sum M] at hadd; omega⟩
    have hσ_ev : IsEvenBlueOnly σ := isEvenBlueOnly_iff.mpr fun z hz hev ↦
      (isEvenBlueOnly_iff.mp (mem_FSet.mp hx.1)) z
        (Multiset.mem_of_le (Multiset.sub_le_self _ _) hz) hev
    have hσ_not : ¬ IsPartSize (4 * M + 2) σ := fun hpart ↦ by
      obtain ⟨z, hz, hsz⟩ := (isPartSize_iff _).mp hpart
      exact (mexBlue_four_two_eq_four_mul_add_two_iff.mp hx.2).2
        ((isPartSize_iff _).mpr ⟨z, Multiset.mem_of_le (Multiset.sub_le_self _ _) hz, hsz⟩)
    ⟨σ, Finset.mem_filter.mpr ⟨mem_FSet.mpr hσ_ev, hσ_not⟩⟩
  invFun y :=
    have hy := Finset.mem_filter.mp y.2
    let π : TwoColorPartition n :=
      ⟨y.1.parts + blueCoreParts M,
        fun {z} hz ↦ by
          rcases Multiset.mem_add.mp hz with hz | hz
          · exact y.1.parts_pos hz
          · obtain ⟨j, _, rfl⟩ := mem_blueCoreParts.mp hz; dsimp; omega,
        by rw [Multiset.map_add, Multiset.sum_add, y.1.parts_sum, blueCoreParts_sum M]; omega⟩
    have hπ_ev : IsEvenBlueOnly π := isEvenBlueOnly_iff.mpr fun z hz hev ↦ by
      rcases Multiset.mem_add.mp hz with hz | hz
      · exact (isEvenBlueOnly_iff.mp (mem_FSet.mp hy.1)) z hz hev
      · obtain ⟨j, _, rfl⟩ := mem_blueCoreParts.mp hz; rfl
    have hπ_mex : mexBlue 4 2 π = 4 * M + 2 := by
      rw [mexBlue_four_two_eq_four_mul_add_two_iff]
      refine ⟨fun j hj ↦ (isPartSize_iff _).mpr ⟨⟨4 * j + 2, .blue⟩,
        Multiset.mem_add.mpr (Or.inr (mem_blueCoreParts.mpr ⟨j, hj, rfl⟩)), rfl⟩, fun hpart ↦ ?_⟩
      obtain ⟨z, hz, hsz⟩ := (isPartSize_iff _).mp hpart
      rcases Multiset.mem_add.mp hz with hz | hz
      · exact hy.2 ((isPartSize_iff _).mpr ⟨z, hz, hsz⟩)
      · obtain ⟨j, hj, rfl⟩ := mem_blueCoreParts.mp hz; dsimp at hsz; omega
    ⟨π, Finset.mem_filter.mpr ⟨mem_FSet.mpr hπ_ev, hπ_mex⟩⟩
  left_inv x := by
    have hx := Finset.mem_filter.mp x.2
    exact Subtype.ext (TwoColorPartition.ext (Multiset.sub_add_cancel
      (blueCoreParts_le_of_mexBlue_eq hx.1 hx.2)))
  right_inv _ := Subtype.ext (TwoColorPartition.ext Multiset.add_sub_cancel_right)

/-- Number of partitions in `\mathcal{F}(m)` having no part of size `4 * M + 2`. -/
def avoidCount (M m : ℕ) : ℕ :=
  ((FSet m).filter fun σ ↦ ¬ IsPartSize (4 * M + 2) σ).card

theorem avoidCount_def (M m : ℕ) :
    avoidCount M m = ((FSet m).filter fun σ ↦ ¬ IsPartSize (4 * M + 2) σ).card := by
  dsimp [avoidCount]

/-- Ordinary generating series `∑_{m ≥ 0} avoidCount M m X^m ∈ R⟦X⟧`. -/
noncomputable def avoidSeries (R : Type*) [Semiring R] (M : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun m ↦ (avoidCount M m : R)

theorem avoidSeries_def (R : Type*) [Semiring R] (M : ℕ) :
    avoidSeries R M = PowerSeries.mk fun m ↦ (avoidCount M m : R) := by
  dsimp [avoidSeries]

@[simp, grind =] theorem coeff_avoidSeries (R : Type*) [Semiring R] (M m : ℕ) :
    (avoidSeries R M).coeff m = (avoidCount M m : R) := by
  rw [avoidSeries_def, PowerSeries.coeff_mk]

@[simp] theorem map_avoidSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (M : ℕ) :
    PowerSeries.map φ (avoidSeries R M) = avoidSeries S M := by ext; simp

private theorem card_filter_FSet_mexBlue_eq (M n : ℕ) (hn : 2 * M ^ 2 ≤ n) :
    ((FSet n).filter fun π ↦ mexBlue 4 2 π = 4 * M + 2).card = avoidCount M (n - 2 * M ^ 2) := by
  rw [avoidCount_def, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (mexSliceEquiv M n hn)

private theorem isPartSize_even_fSetEquiv_symm {m : ℕ} (hm : Even m) (n : ℕ) (k : Fin (n + 1))
    (p : Nat.Partition k.1)
    (q : {q : Nat.Partition (n - k.1) // q ∈ Nat.Partition.odds (n - k.1)}) :
    IsPartSize m ((fSetEquiv n).symm ⟨k, p, q⟩).1 ↔ m ∈ p.parts := by
  rw [isPartSize_iff, fSetEquiv_symm_apply_parts]
  constructor
  · rintro ⟨x, hx, hsz⟩
    rcases Multiset.mem_add.mp hx with hx | hx
    · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx; exact hsz ▸ ha
    · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
      have hodd : ∀ i ∈ q.1.parts, Odd i := by
        simpa [Nat.Partition.odds, Nat.Partition.restricted] using q.2
      dsimp at hsz; subst hsz; exact absurd hm (Nat.not_even_iff_odd.mpr (hodd a ha))
  · intro hp
    exact ⟨⟨m, .blue⟩, Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ hp)), rfl⟩

private theorem avoidCount_eq_sum (M m : ℕ) :
    avoidCount M m = ∑ k ∈ Finset.range (m + 1),
      (Nat.Partition.restricted k (· ≠ 4 * M + 2)).card * (Nat.Partition.odds (m - k)).card := by
  rw [avoidCount_def, Finset.card_filter, ← Finset.sum_coe_sort (FSet m)]
  have hev : Even (4 * M + 2) := ⟨2 * M + 1, by ring⟩
  rw [← Fintype.sum_equiv (fSetEquiv m).symm
    (fun y ↦ if (4 * M + 2) ∉ y.2.1.parts then 1 else 0)
    (fun x ↦ if ¬ IsPartSize (4 * M + 2) x.1 then 1 else 0) fun ⟨k, p, q⟩ ↦ by
      simp only [isPartSize_even_fSetEquiv_symm hev]]
  rw [Fintype.sum_sigma]; simp_rw [Fintype.sum_prod_type]
  change (∑ k : Fin (m + 1), ∑ p : Nat.Partition k.1,
    ∑ _q : {q : Nat.Partition (m - k.1) // q ∈ Nat.Partition.odds (m - k.1)},
      if (4 * M + 2) ∉ p.parts then 1 else 0) = _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
    Nat.cast_id, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦
    (Nat.Partition.odds (m - k)).card *
      ∑ p : Nat.Partition k, if (4 * M + 2) ∉ p.parts then 1 else 0) (m + 1)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm]; congr 1; rw [Nat.Partition.restricted, Finset.card_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hiff : (4 * M + 2 ∉ p.parts) ↔ (∀ i ∈ p.parts, i ≠ 4 * M + 2) :=
    ⟨fun h i hi heq ↦ h (heq ▸ hi), fun h hm ↦ h _ hm rfl⟩
  simp only [hiff]

private theorem restricted_avoid_series_mul_pentagonal (R : Type*) [CommRing R] (M : ℕ) :
    (PowerSeries.mk fun k ↦ ((Nat.Partition.restricted k (· ≠ 4 * M + 2)).card : R)) *
        pentagonalSeries R = 1 - (X : R⟦X⟧) ^ (4 * M + 2) := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  let w : ℕ → ℕ → R := fun i _ ↦ if i ≠ 4 * M + 2 then 1 else 0
  have hgf : PowerSeries.mk (fun k ↦ ((Nat.Partition.restricted k (· ≠ 4 * M + 2)).card : R)) =
      Nat.Partition.genFun w := by
    ext k; rw [PowerSeries.coeff_mk, Nat.Partition.coeff_genFun, Nat.Partition.restricted,
      Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finsupp.prod, Multiset.toFinsupp_support]
    split_ifs with hp
    · rw [Nat.cast_one]
      exact (Finset.prod_eq_one fun i hi ↦ by
        simp [w, hp i (Multiset.mem_toFinset.mp hi)]).symm
    · rw [Nat.cast_zero]
      push Not at hp
      obtain ⟨i, hi, heq⟩ := hp
      exact (Finset.prod_eq_zero (Multiset.mem_toFinset.mpr hi) (by simp [w, heq])).symm
  have hmul :=
    (Nat.Partition.hasProd_genFun w).mul (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R)
  have hterm : (fun i : ℕ ↦
      (1 + ∑' j : ℕ, w (i + 1) (j + 1) • (X : R⟦X⟧) ^ ((i + 1) * (j + 1))) *
        (1 - (X : R⟦X⟧) ^ (i + 1))) =
      fun i : ℕ ↦ if i = 4 * M + 1 then 1 - (X : R⟦X⟧) ^ (4 * M + 2) else 1 := by
    ext1 i; by_cases hi : i = 4 * M + 1
    · subst hi; simp [w]
    · have hne : i + 1 ≠ 4 * M + 2 := by omega
      simp only [hi, ↓reduceIte, w, hne, ne_eq, not_false_eq_true]
      have hs : Summable fun j : ℕ ↦ ((X : R⟦X⟧) ^ (i + 1)) ^ j :=
        PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero (by simp)
      rw [show (1 + ∑' j : ℕ, (1 : R) • (X : R⟦X⟧) ^ ((i + 1) * (j + 1))) =
          ∑' j : ℕ, ((X : R⟦X⟧) ^ (i + 1)) ^ j by
        rw [hs.tsum_eq_zero_add, pow_zero]; congr 1; refine tsum_congr fun j ↦ ?_
        rw [one_smul, pow_mul]]
      exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
  rw [hterm] at hmul; rw [hgf]
  exact hmul.unique (hasProd_ite_eq (4 * M + 1) (1 - (X : R⟦X⟧) ^ (4 * M + 2)))

private theorem avoidSeries_mul_tprod_four (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] (M : ℕ) :
    avoidSeries R M *
        ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * (n + 1)))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2) =
      ∏' j : ℕ, (if j = M then 1 else Ring.inverse (1 - (X : R⟦X⟧) ^ (4 * j + 2))) := by
  let A : R⟦X⟧ := PowerSeries.mk fun k ↦ ((Nat.Partition.restricted k (· ≠ 4 * M + 2)).card : R)
  have hconv : avoidSeries R M = A * Nat.Partition.oddsSeries R := by
    ext m; rw [coeff_avoidSeries, avoidCount_eq_sum, Nat.cast_sum, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ A.coeff a * (Nat.Partition.oddsSeries R).coeff b)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.cast_mul, PowerSeries.coeff_mk, Nat.Partition.coeff_oddsSeries]
  set E4 := ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * (n + 1)))
  set O := ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))
  set U := ∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * n + 2))
  set Uinv := ∏' j : ℕ, Ring.inverse (1 - (X : R⟦X⟧) ^ (4 * j + 2))
  have hU : U * Uinv = 1 := tprod_one_sub_four_add_two_mul_tprod_ringInverse R
  have hpent : U * E4 * O = pentagonalSeries R := by
    dsimp [U, E4]
    rw [← PowerSeries.expand_pentagonalSeries_eq_tprod (R := R) (NeZero.ne 4),
      PowerSeries.tprod_one_sub_four_add_two_mul_expand_four, mul_comm,
      PowerSeries.tprod_one_sub_odd_mul_expand_two]
  have hodds : Nat.Partition.oddsSeries R * O = 1 :=
    Nat.Partition.oddsSeries_mul_tprod_one_sub_odd R
  rw [tprod_ite_ringInverse_eq_mul_tprod_ringInverse R M]
  calc avoidSeries R M * (E4 * O ^ 2)
      = ((A * Nat.Partition.oddsSeries R) * (E4 * O ^ 2)) * (U * Uinv) := by
          rw [hconv, hU, mul_one]
    _ = ((A * (U * E4 * O)) * (Nat.Partition.oddsSeries R * O)) * Uinv := by ring
    _ = (1 - (X : R⟦X⟧) ^ (4 * M + 2)) * Uinv := by
          rw [hpent, hodds, mul_one, restricted_avoid_series_mul_pentagonal]

private theorem card_filter_mexBlue_mod_eight (n b : ℕ) (hb : b < 2) :
    ((FSet n).filter fun π ↦ mexBlue 4 2 π % 8 = 4 * b + 2).card =
      ∑ k ∈ Finset.range (n + 1),
        if 2 * (2 * k + b) ^ 2 ≤ n then
          avoidCount (2 * k + b) (n - 2 * (2 * k + b) ^ 2)
        else 0 := by
  let idx : TwoColorPartition n → ℕ := fun π ↦ ((mexBlue 4 2 π - 2) / 4) / 2
  have hmaps : ∀ π ∈ (FSet n).filter (fun π ↦ mexBlue 4 2 π % 8 = 4 * b + 2),
      idx π ∈ Finset.range (n + 1) := by
    intro π hπ
    have hmem := (Finset.mem_filter.mp hπ).1
    have hpos := @mexBlue_pos 4 2 (by decide) n π
    have hmod := @mexBlue_mod 4 2 (by decide) n π
    set M := (mexBlue 4 2 π - 2) / 4
    have hle := two_mul_sq_le_of_mexBlue_four_two_eq hmem (by omega : mexBlue 4 2 π = 4 * M + 2)
    have hleM : M ≤ 2 * M ^ 2 := by
      rcases Nat.eq_zero_or_pos M with hM | hM <;> [simp [hM]; nlinarith]
    rw [Finset.mem_range]; dsimp [idx]; omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfib : ((FSet n).filter fun π ↦ mexBlue 4 2 π % 8 = 4 * b + 2).filter
      (fun π ↦ idx π = k) =
      (FSet n).filter fun π ↦ mexBlue 4 2 π = 4 * (2 * k + b) + 2 := by
    ext π; simp only [Finset.mem_filter, idx]
    constructor
    · rintro ⟨⟨hπ, h8⟩, hk'⟩
      have hpos := @mexBlue_pos 4 2 (by decide) n π
      have hmod := @mexBlue_mod 4 2 (by decide) n π
      exact ⟨hπ, by omega⟩
    · rintro ⟨hπ, hm⟩; exact ⟨⟨hπ, by omega⟩, by omega⟩
  rw [hfib]
  by_cases hle : 2 * (2 * k + b) ^ 2 ≤ n
  · simp only [hle, ↓reduceIte, card_filter_FSet_mexBlue_eq (2 * k + b) n hle]
  · simp only [hle, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro π hπ hm; exact hle (two_mul_sq_le_of_mexBlue_four_two_eq hπ hm)

private theorem pBlue_eq_sum_range (n : ℕ) :
    pBlue 4 2 n = ∑ k ∈ Finset.range (n + 1),
      if 8 * k ^ 2 ≤ n then avoidCount (2 * k) (n - 8 * k ^ 2) else 0 := by
  rw [pBlue_def, show (2 * 4 : ℕ) = 8 by norm_num, show (2 % 8 : ℕ) = 4 * 0 + 2 by norm_num,
    card_filter_mexBlue_mod_eight n 0 (by decide)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show 2 * (2 * k + 0) ^ 2 = 8 * k ^ 2 by ring, show 2 * k + 0 = 2 * k by ring]

private theorem pBarBlue_eq_sum_range (n : ℕ) :
    pBarBlue 4 2 n = ∑ k ∈ Finset.range (n + 1),
      if 8 * k ^ 2 + 8 * k + 2 ≤ n then
        avoidCount (2 * k + 1) (n - (8 * k ^ 2 + 8 * k + 2))
      else 0 := by
  rw [pBarBlue_def, show (2 * 4 : ℕ) = 8 by norm_num,
    show (4 + 2) % 8 = 4 * 1 + 2 by norm_num, card_filter_mexBlue_mod_eight n 1 (by decide)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show 2 * (2 * k + 1) ^ 2 = 8 * k ^ 2 + 8 * k + 2 by ring]

/-- Combinatorial generating-series decomposition of `pBlueSeries R` over `M = 2 * k`. -/
theorem hasSum_pBlueSeries_avoid (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun k : ℕ ↦ (X : R⟦X⟧) ^ (8 * k ^ 2) * avoidSeries R (2 * k)) (pBlueSeries R) := by
  refine hasSum_of_X_pow_dvd
    (fun _ _ hk ↦ dvd_mul_of_dvd_left (pow_dvd_pow (X : R⟦X⟧) (by nlinarith)) _) fun d ↦ ?_
  rw [coeff_pBlueSeries, pBlue_eq_sum_range, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs <;> simp

/-- Combinatorial generating-series decomposition of `pBarBlueSeries R` over `M = 2 * k + 1`. -/
theorem hasSum_pBarBlueSeries_avoid (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun k : ℕ ↦ (X : R⟦X⟧) ^ (8 * k ^ 2 + 8 * k + 2) * avoidSeries R (2 * k + 1))
      (pBarBlueSeries R) := by
  refine hasSum_of_X_pow_dvd
    (fun _ _ hk ↦ dvd_mul_of_dvd_left (pow_dvd_pow (X : R⟦X⟧) (by nlinarith)) _) fun d ↦ ?_
  rw [coeff_pBarBlueSeries, pBarBlue_eq_sum_range, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs <;> simp

section MexTProd
variable (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]

/-- Combinatorial generating-series identity matching `pBlueSeries R` to the last display of
Section 4 for `F_2`. -/
theorem pBlueSeries_mul_tprod_four_eq_tsum :
    pBlueSeries R *
        ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * (n + 1)))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2) =
      ∑' k : ℕ, (X : R⟦X⟧) ^ (8 * k ^ 2) *
        ∏' j : ℕ, (if j = 2 * k then 1 else Ring.inverse (1 - (X : R⟦X⟧) ^ (4 * j + 2))) := by
  have hs := hasSum_mul_right_of_X_pow_dvd
    (fun _ _ hk ↦ dvd_mul_of_dvd_left (pow_dvd_pow (X : R⟦X⟧) (by nlinarith)) _)
    (hasSum_pBlueSeries_avoid R)
    ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * (n + 1)))) *
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2)
  rw [← hs.tsum_eq]; refine tsum_congr fun k ↦ ?_; rw [mul_assoc, avoidSeries_mul_tprod_four]

/-- Combinatorial generating-series identity matching `pBarBlueSeries R` to the last display of
Section 4 for `F_3`. -/
theorem pBarBlueSeries_mul_tprod_four_eq_tsum :
    pBarBlueSeries R *
        ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * (n + 1)))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2) =
      ∑' k : ℕ, (X : R⟦X⟧) ^ (8 * k ^ 2 + 8 * k + 2) *
        ∏' j : ℕ, (if j = 2 * k + 1 then 1 else Ring.inverse (1 - (X : R⟦X⟧) ^ (4 * j + 2))) := by
  have hs := hasSum_mul_right_of_X_pow_dvd
    (fun _ _ hk ↦ dvd_mul_of_dvd_left (pow_dvd_pow (X : R⟦X⟧) (by nlinarith)) _)
    (hasSum_pBarBlueSeries_avoid R)
    ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * (n + 1)))) *
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2)
  rw [← hs.tsum_eq]; refine tsum_congr fun k ↦ ?_; rw [mul_assoc, avoidSeries_mul_tprod_four]

private theorem isUnit_tprod_four_mul_odd_sq :
    IsUnit ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * (n + 1)))) *
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2) := by
  rw [← PowerSeries.expand_pentagonalSeries_eq_tprod (R := R) (NeZero.ne 4)]
  refine (PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne 4)).mul ?_
  exact (.pow 2 (.of_mul_eq_one_right _ (Nat.Partition.oddsSeries_mul_tprod_one_sub_odd R)))

/-- Generating-series equality `pBlueSeries R = f2Series R` in Hausdorff rings. -/
theorem pBlueSeries_eq_f2Series_of_t2 : pBlueSeries R = f2Series R := by
  refine (isUnit_tprod_four_mul_odd_sq R).mul_right_cancel ?_
  rw [pBlueSeries_mul_tprod_four_eq_tsum, f2Series_mul_tprod_four_eq_tsum]

/-- Generating-series equality `pBarBlueSeries R = f3Series R` in Hausdorff rings. -/
theorem pBarBlueSeries_eq_f3Series_of_t2 : pBarBlueSeries R = f3Series R := by
  refine (isUnit_tprod_four_mul_odd_sq R).mul_right_cancel ?_
  rw [pBarBlueSeries_mul_tprod_four_eq_tsum, f3Series_mul_tprod_four_eq_tsum]

end MexTProd

/-- **Theorem 3**: for every `n : ℕ`, `F_2(n) = p_{4,2}(n, \mathrm{blue})`.
-/
theorem F2_eq_pBlue (n : ℕ) : F2 n = pBlue 4 2 n := by
  have h := congrArg (PowerSeries.coeff n) (pBlueSeries_eq_f2Series_of_t2 ℤ)
  rw [coeff_pBlueSeries, coeff_f2Series] at h; exact_mod_cast h.symm

/-- **Theorem 4**: for every `n : ℕ`,
`F_3(n) = \overline{p}_{4,2}(n, \mathrm{blue})`. -/
theorem F3_eq_pBarBlue (n : ℕ) : F3 n = pBarBlue 4 2 n := by
  have h := congrArg (PowerSeries.coeff n) (pBarBlueSeries_eq_f3Series_of_t2 ℤ)
  rw [coeff_pBarBlueSeries, coeff_f3Series] at h; exact_mod_cast h.symm

/-- Generating-series equality `pBlueSeries R = f2Series R` over any semiring `R`. -/
theorem pBlueSeries_eq_f2Series (R : Type*) [Semiring R] :
    pBlueSeries R = f2Series R := by
  ext n; simp [F2_eq_pBlue]

/-- Generating-series equality `pBarBlueSeries R = f3Series R` over any semiring `R`. -/
theorem pBarBlueSeries_eq_f3Series (R : Type*) [Semiring R] :
    pBarBlueSeries R = f3Series R := by
  ext n; simp [F3_eq_pBarBlue]

end BlueMexGeneratingSeries

end Papers.arxiv_2512_23391
