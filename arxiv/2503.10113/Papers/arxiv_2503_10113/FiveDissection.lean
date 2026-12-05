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

public import Papers.arxiv_2503_10113.QuintupleProduct

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ramanujan's 5-Dissection of $f_1$ and Ramanathan's Congruence

Formalizes the $5$-dissection of Euler's product $f_1$ in terms of the Rogers--Ramanujan continued
fraction $R(q)$ (`\eqref{c19}`) and Ramanathan's congruence $p_{-2}(5n + s) \equiv 0 \pmod{5}$
for $s \in \{2, 3, 4\}$ (`\eqref{d1}`).

## Main declarations

* `rrNum`, `rrDen`, `rogersRamanujan`, `rogersRamanujanInv`: the Rogers--Ramanujan $q$-Pochhammer
  numerator $(q^2, q^3; q^5)_\infty$, denominator $(q, q^4; q^5)_\infty$, and continued-fraction
  series $R(q)$ and $R^{-1}(q)$, with `rrNum_mul_rrDen_mul_expand_five` ($R_{\mathrm{num}}
  R_{\mathrm{den}} f_5 = f_1$).
* `pentagonalSeries_five_dissection`: Ramanujan's identity
  $f_1 = f_{25}(R(q^5) - q - q^2 R^{-1}(q^5))$ (`\eqref{c19}`).
* `ramanathan_pNegTwo_congruence`: Ramanathan's congruence $5 \mid p_{-2}(5n + s)$ for
  $s \in \{2, 3, 4\}$ (`\eqref{d1}`).

## Source correspondence

Corresponds to Section 4 (`\eqref{d1}`, `\eqref{c19}`) of
`main.tex` (`arXiv:2503.10113`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_10113

open PowerSeries
open scoped PowerSeries.WithPiTopology

/-! ### Rogers--Ramanujan $q$-Pochhammer Products and Continued Fraction Series $R(q)$ -/

/-- Numerator $q$-Pochhammer product $(q^2; q^5)_\infty (q^3; q^5)_\infty$ of the
Rogers--Ramanujan continued fraction $R(q)$. -/
noncomputable def rrNum (R : Type*) [CommRing R] : R⟦X⟧ :=
  mk fun d ↦ coeff d (∏ n ∈ Finset.range (d + 1),
    (1 - (X : R⟦X⟧) ^ (5 * n + 2)) * (1 - (X : R⟦X⟧) ^ (5 * n + 3)))

/-- Denominator $q$-Pochhammer product $(q; q^5)_\infty (q^4; q^5)_\infty$ of the
Rogers--Ramanujan continued fraction $R(q)$. -/
noncomputable def rrDen (R : Type*) [CommRing R] : R⟦X⟧ :=
  mk fun d ↦ coeff d (∏ n ∈ Finset.range (d + 1),
    (1 - (X : R⟦X⟧) ^ (5 * n + 1)) * (1 - (X : R⟦X⟧) ^ (5 * n + 4)))

private lemma coeff_prod_range_stabilize {R : Type*} [CommRing R] {f : ℕ → R⟦X⟧}
    (hf : ∀ n, X ^ (n + 1) ∣ f n - 1) {d N : ℕ} (hN : d + 1 ≤ N) :
    coeff d (∏ n ∈ Finset.range N, f n) = coeff d (∏ n ∈ Finset.range (d + 1), f n) := by
  have hdvd : X ^ (d + 1) ∣
      (∏ n ∈ Finset.range N, f n) - ∏ n ∈ Finset.range (d + 1), f n := by
    rw [← Finset.prod_range_mul_prod_Ico f hN,
      show (∏ n ∈ Finset.range (d + 1), f n) * (∏ n ∈ Finset.Ico (d + 1) N, f n) -
        ∏ n ∈ Finset.range (d + 1), f n =
        (∏ n ∈ Finset.range (d + 1), f n) * ((∏ n ∈ Finset.Ico (d + 1) N, f n) - 1) by ring]
    refine dvd_mul_of_dvd_right ?_ _
    have hprod_sub : ∀ (s : Finset ℕ), (∀ n ∈ s, X ^ (d + 1) ∣ f n - 1) →
        X ^ (d + 1) ∣ (∏ n ∈ s, f n) - 1 := by
      intro s hs
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a t ha ih =>
        rw [Finset.prod_cons,
          show f a * (∏ n ∈ t, f n) - 1 =
            (f a - 1) * (∏ n ∈ t, f n) + ((∏ n ∈ t, f n) - 1) by ring]
        exact dvd_add (dvd_mul_of_dvd_left (hs a (Finset.mem_cons_self a t)) _)
          (ih fun n hn ↦ hs n (Finset.mem_cons_of_mem hn))
    refine hprod_sub _ fun n hn ↦ ?_
    rw [Finset.mem_Ico] at hn
    exact (pow_dvd_pow (X : R⟦X⟧) (by omega : d + 1 ≤ n + 1)).trans (hf n)
  have h0 := X_pow_dvd_iff.mp hdvd d (Nat.lt_succ_self d)
  rwa [map_sub, sub_eq_zero] at h0

theorem coeff_rrNum_eq_coeff_prod (R : Type*) [CommRing R] {d N : ℕ} (hN : d + 1 ≤ N) :
    coeff d (rrNum R) = coeff d (∏ n ∈ Finset.range N,
      (1 - (X : R⟦X⟧) ^ (5 * n + 2)) * (1 - (X : R⟦X⟧) ^ (5 * n + 3))) := by
  rw [rrNum, coeff_mk]
  symm
  refine coeff_prod_range_stabilize (fun n ↦ ?_) hN
  rw [show (1 - (X : R⟦X⟧) ^ (5 * n + 2)) * (1 - (X : R⟦X⟧) ^ (5 * n + 3)) - 1 =
    -(X : R⟦X⟧) ^ (5 * n + 2) * (1 - (X : R⟦X⟧) ^ (5 * n + 3)) - (X : R⟦X⟧) ^ (5 * n + 3) by ring]
  exact dvd_sub
    (dvd_mul_of_dvd_left (dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by omega : n + 1 ≤ 5 * n + 2))) _)
    (pow_dvd_pow (X : R⟦X⟧) (by omega : n + 1 ≤ 5 * n + 3))

theorem coeff_rrDen_eq_coeff_prod (R : Type*) [CommRing R] {d N : ℕ} (hN : d + 1 ≤ N) :
    coeff d (rrDen R) = coeff d (∏ n ∈ Finset.range N,
      (1 - (X : R⟦X⟧) ^ (5 * n + 1)) * (1 - (X : R⟦X⟧) ^ (5 * n + 4))) := by
  rw [rrDen, coeff_mk]
  symm
  refine coeff_prod_range_stabilize (fun n ↦ ?_) hN
  rw [show (1 - (X : R⟦X⟧) ^ (5 * n + 1)) * (1 - (X : R⟦X⟧) ^ (5 * n + 4)) - 1 =
    -(X : R⟦X⟧) ^ (5 * n + 1) * (1 - (X : R⟦X⟧) ^ (5 * n + 4)) - (X : R⟦X⟧) ^ (5 * n + 4) by ring]
  exact dvd_sub
    (dvd_mul_of_dvd_left (dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by omega : n + 1 ≤ 5 * n + 1))) _)
    (pow_dvd_pow (X : R⟦X⟧) (by omega : n + 1 ≤ 5 * n + 4))

@[simp] theorem constantCoeff_rrNum (R : Type*) [CommRing R] :
    constantCoeff (rrNum R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, rrNum, coeff_mk]
  simp

@[simp] theorem constantCoeff_rrDen (R : Type*) [CommRing R] :
    constantCoeff (rrDen R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, rrDen, coeff_mk]
  simp

theorem isUnit_rrNum (R : Type*) [CommRing R] : IsUnit (rrNum R) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_rrNum]; exact isUnit_one

theorem isUnit_rrDen (R : Type*) [CommRing R] : IsUnit (rrDen R) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_rrDen]; exact isUnit_one

@[simp] theorem map_rrNum {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (rrNum R) = rrNum S := by
  ext d; rw [coeff_map, rrNum, rrNum, coeff_mk, coeff_mk, ← coeff_map, map_prod]
  congr 1; refine Finset.prod_congr rfl fun n _ ↦ by simp

@[simp] theorem map_rrDen {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (rrDen R) = rrDen S := by
  ext d; rw [coeff_map, rrDen, rrDen, coeff_mk, coeff_mk, ← coeff_map, map_prod]
  congr 1; refine Finset.prod_congr rfl fun n _ ↦ by simp

private lemma X_pow_dvd_pentagonal_sub_prod (R : Type*) [CommRing R] (M : ℕ) :
    (X : R⟦X⟧) ^ M ∣ pentagonalSeries R - ∏ n ∈ Finset.range M, (1 - (X : R⟦X⟧) ^ (n + 1)) := by
  have hpart : (X : R⟦X⟧) ^ M ∣ Nat.Partition.partitionSeries R -
      ∏ n ∈ Finset.range M, (((oneSubXPowUnit R (n + 1) n.succ_ne_zero)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
    rw [X_pow_dvd_iff]; intro k hk; rw [map_sub, sub_eq_zero]
    rw [← weightedPartitionSeries_const_one R,
      coeff_weightedPartitionSeries_eq_coeff_prod (fun _ ↦ 1) (R := R) (by omega : k ≤ M)]
    congr 1; refine Finset.prod_congr rfl fun n _ ↦ by simp
  have hmul := dvd_mul_of_dvd_left hpart
    (pentagonalSeries R * ∏ n ∈ Finset.range M, (1 - (X : R⟦X⟧) ^ (n + 1)))
  have hcancel : (Nat.Partition.partitionSeries R -
      ∏ n ∈ Finset.range M, (((oneSubXPowUnit R (n + 1) n.succ_ne_zero)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) *
      (pentagonalSeries R * ∏ n ∈ Finset.range M, (1 - (X : R⟦X⟧) ^ (n + 1))) =
      ∏ n ∈ Finset.range M, (1 - (X : R⟦X⟧) ^ (n + 1)) - pentagonalSeries R := by
    have hinv_prod : (∏ n ∈ Finset.range M,
        (((oneSubXPowUnit R (n + 1) n.succ_ne_zero)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) *
        (∏ n ∈ Finset.range M, (1 - (X : R⟦X⟧) ^ (n + 1))) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun n _ ↦ ?_
      have h1s : (1 - (X : R⟦X⟧) ^ (n + 1)) =
          ((oneSubXPowUnit R (n + 1) n.succ_ne_zero : R⟦X⟧ˣ) : R⟦X⟧) := rfl
      rw [h1s, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    calc (Nat.Partition.partitionSeries R -
          ∏ n ∈ Finset.range M, (((oneSubXPowUnit R (n + 1) n.succ_ne_zero)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) *
          (pentagonalSeries R * ∏ n ∈ Finset.range M, (1 - (X : R⟦X⟧) ^ (n + 1)))
        = (Nat.Partition.partitionSeries R * pentagonalSeries R) *
            ∏ n ∈ Finset.range M, (1 - (X : R⟦X⟧) ^ (n + 1)) -
          pentagonalSeries R * ((∏ n ∈ Finset.range M,
            (((oneSubXPowUnit R (n + 1) n.succ_ne_zero)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) *
            ∏ n ∈ Finset.range M, (1 - (X : R⟦X⟧) ^ (n + 1))) := by ring
      _ = ∏ n ∈ Finset.range M, (1 - (X : R⟦X⟧) ^ (n + 1)) - pentagonalSeries R := by
          rw [Nat.Partition.partitionSeries_mul_pentagonalSeries, hinv_prod, one_mul, mul_one]
  rw [hcancel] at hmul
  simpa using dvd_neg.mpr hmul

/-- Product factorization $(q^2, q^3; q^5)_\infty (q, q^4; q^5)_\infty f_5 = f_1$. -/
theorem rrNum_mul_rrDen_mul_expand_five (R : Type*) [CommRing R] :
    rrNum R * rrDen R * expand 5 (NeZero.ne 5) (pentagonalSeries R) = pentagonalSeries R := by
  ext d
  set N := d + 1
  have h1 : X ^ N ∣ rrNum R - ∏ n ∈ Finset.range N,
      (1 - (X : R⟦X⟧) ^ (5 * n + 2)) * (1 - (X : R⟦X⟧) ^ (5 * n + 3)) := by
    rw [X_pow_dvd_iff]; intro k hk; rw [map_sub, sub_eq_zero]
    exact coeff_rrNum_eq_coeff_prod R (by omega)
  have h2 : X ^ N ∣ rrDen R - ∏ n ∈ Finset.range N,
      (1 - (X : R⟦X⟧) ^ (5 * n + 1)) * (1 - (X : R⟦X⟧) ^ (5 * n + 4)) := by
    rw [X_pow_dvd_iff]; intro k hk; rw [map_sub, sub_eq_zero]
    exact coeff_rrDen_eq_coeff_prod R (by omega)
  have h3 : X ^ N ∣ expand 5 (NeZero.ne 5) (pentagonalSeries R) -
      ∏ n ∈ Finset.range N, (1 - (X : R⟦X⟧) ^ (5 * (n + 1))) := by
    obtain ⟨q, hq⟩ := X_pow_dvd_pentagonal_sub_prod R N
    have hexp : expand 5 (NeZero.ne 5) (pentagonalSeries R -
        ∏ n ∈ Finset.range N, (1 - (X : R⟦X⟧) ^ (n + 1))) =
        expand 5 (NeZero.ne 5) (pentagonalSeries R) -
          ∏ n ∈ Finset.range N, (1 - (X : R⟦X⟧) ^ (5 * (n + 1))) := by
      rw [map_sub, map_prod]
      congr 1; refine Finset.prod_congr rfl fun n _ ↦ ?_
      simp [map_pow, expand_X, ← pow_mul]
    rw [← hexp, hq, map_mul, map_pow, expand_X, ← pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (X : R⟦X⟧) (by omega)) _
  have h4 : X ^ N ∣ pentagonalSeries R -
      ∏ m ∈ Finset.range (5 * N), (1 - (X : R⟦X⟧) ^ (m + 1)) :=
    (pow_dvd_pow (X : R⟦X⟧) (by omega : N ≤ 5 * N)).trans
      (X_pow_dvd_pentagonal_sub_prod R (5 * N))
  have hfin : (∏ n ∈ Finset.range N,
      (1 - (X : R⟦X⟧) ^ (5 * n + 2)) * (1 - (X : R⟦X⟧) ^ (5 * n + 3))) *
      (∏ n ∈ Finset.range N,
        (1 - (X : R⟦X⟧) ^ (5 * n + 1)) * (1 - (X : R⟦X⟧) ^ (5 * n + 4))) *
      (∏ n ∈ Finset.range N, (1 - (X : R⟦X⟧) ^ (5 * (n + 1)))) =
      ∏ m ∈ Finset.range (5 * N), (1 - (X : R⟦X⟧) ^ (m + 1)) := by
    induction N with
    | zero => simp
    | succ M ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
        show 5 * (M + 1) = 5 * M + 5 by omega, Finset.prod_range_succ, Finset.prod_range_succ,
        Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, ← ih]
      ring
  set A1 := rrNum R
  set B1 := ∏ n ∈ Finset.range N,
    (1 - (X : R⟦X⟧) ^ (5 * n + 2)) * (1 - (X : R⟦X⟧) ^ (5 * n + 3))
  set A2 := rrDen R
  set B2 := ∏ n ∈ Finset.range N,
    (1 - (X : R⟦X⟧) ^ (5 * n + 1)) * (1 - (X : R⟦X⟧) ^ (5 * n + 4))
  set A3 := expand 5 (NeZero.ne 5) (pentagonalSeries R)
  set B3 := ∏ n ∈ Finset.range N, (1 - (X : R⟦X⟧) ^ (5 * (n + 1)))
  have hdvd : X ^ N ∣ A1 * A2 * A3 - pentagonalSeries R := by
    have hdiff : A1 * A2 * A3 - pentagonalSeries R =
        (A1 - B1) * (A2 * A3) + B1 * ((A2 - B2) * A3 + B2 * (A3 - B3)) -
          (pentagonalSeries R - B1 * B2 * B3) := by ring
    rw [hdiff, hfin]
    exact dvd_sub (dvd_add (dvd_mul_of_dvd_left h1 _)
      (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left h2 _) (dvd_mul_of_dvd_right h3 _)) _)) h4
  have h0 := X_pow_dvd_iff.mp hdvd d (Nat.lt_succ_self d)
  rwa [map_sub, sub_eq_zero] at h0

/-- The Rogers--Ramanujan continued fraction series
$R(q) = \frac{f(-q^2, -q^3)}{f(-q, -q^4)} = \frac{(q^2, q^3; q^5)_\infty}{(q, q^4; q^5)_\infty}$. -/
noncomputable def rogersRamanujan (R : Type*) [CommRing R] : R⟦X⟧ :=
  rrNum R * Ring.inverse (rrDen R)

/-- Multiplicative inverse $R^{-1}(q) = \frac{(q, q^4; q^5)_\infty}{(q^2, q^3; q^5)_\infty}$. -/
noncomputable def rogersRamanujanInv (R : Type*) [CommRing R] : R⟦X⟧ :=
  rrDen R * Ring.inverse (rrNum R)

@[simp] theorem rogersRamanujan_mul_rogersRamanujanInv (R : Type*) [CommRing R] :
    rogersRamanujan R * rogersRamanujanInv R = 1 := by
  calc (rrNum R * Ring.inverse (rrDen R)) * (rrDen R * Ring.inverse (rrNum R))
      = rrNum R * ((Ring.inverse (rrDen R) * rrDen R) * Ring.inverse (rrNum R)) := by ring
    _ = 1 := by
        rw [Ring.inverse_mul_cancel _ (isUnit_rrDen R), one_mul,
          Ring.mul_inverse_cancel _ (isUnit_rrNum R)]

@[simp] theorem rogersRamanujanInv_mul_rogersRamanujan (R : Type*) [CommRing R] :
    rogersRamanujanInv R * rogersRamanujan R = 1 := by
  rw [mul_comm, rogersRamanujan_mul_rogersRamanujanInv]

@[simp] theorem rogersRamanujan_mul_rrDen (R : Type*) [CommRing R] :
    rogersRamanujan R * rrDen R = rrNum R := by
  rw [rogersRamanujan, mul_assoc, Ring.inverse_mul_cancel _ (isUnit_rrDen R), mul_one]

@[simp] theorem rogersRamanujanInv_mul_rrNum (R : Type*) [CommRing R] :
    rogersRamanujanInv R * rrNum R = rrDen R := by
  rw [rogersRamanujanInv, mul_assoc, Ring.inverse_mul_cancel _ (isUnit_rrNum R), mul_one]

theorem isUnit_rogersRamanujan (R : Type*) [CommRing R] :
    IsUnit (rogersRamanujan R) :=
  IsUnit.of_mul_eq_one _ (rogersRamanujan_mul_rogersRamanujanInv R)

theorem isUnit_rogersRamanujanInv (R : Type*) [CommRing R] :
    IsUnit (rogersRamanujanInv R) :=
  IsUnit.of_mul_eq_one _ (rogersRamanujanInv_mul_rogersRamanujan R)

@[simp] theorem map_rogersRamanujan {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (rogersRamanujan R) = rogersRamanujan S := by
  apply (isUnit_rrDen S).mul_right_cancel
  calc map φ (rogersRamanujan R) * rrDen S
      = map φ (rogersRamanujan R * rrDen R) := by rw [map_mul, map_rrDen]
    _ = map φ (rrNum R) := by rw [rogersRamanujan_mul_rrDen]
    _ = rogersRamanujan S * rrDen S := by rw [map_rrNum, rogersRamanujan_mul_rrDen]

@[simp] theorem map_rogersRamanujanInv {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (rogersRamanujanInv R) = rogersRamanujanInv S := by
  apply (isUnit_rrNum S).mul_right_cancel
  calc map φ (rogersRamanujanInv R) * rrNum S
      = map φ (rogersRamanujanInv R * rrNum R) := by rw [map_mul, map_rrNum]
    _ = map φ (rrDen R) := by rw [rogersRamanujanInv_mul_rrNum]
    _ = rogersRamanujanInv S * rrNum S := by rw [map_rrDen, rogersRamanujanInv_mul_rrNum]

/-! ### Pentagonal Number Arithmetic and 5-Dissection Components of $f_1$ -/

private lemma pentagonal_mod_five_cases (k : ℤ) :
    (k * (3 * k - 1)) % 10 = 0 ∨ (k * (3 * k - 1)) % 10 = 2 ∨ (k * (3 * k - 1)) % 10 = 4 := by
  have hm := Int.emod_nonneg k (by decide : (10 : ℤ) ≠ 0)
  have hlt := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 10)
  have hmod : (k * (3 * k - 1)) % 10 = ((k % 10) * (3 * (k % 10) - 1)) % 10 := by
    simp [Int.mul_emod, Int.sub_emod]
  rw [hmod]
  set r := k % 10
  interval_cases r <;> decide

private lemma dissect_five_three_pentagonal (R : Type*) [CommRing R] :
    dissect 5 3 (pentagonalSeries R) = 0 := by
  ext n
  rw [coeff_dissect, map_zero]
  by_cases hex : 5 * n + 3 ∈ Set.range pentagonal
  · obtain ⟨k, hk⟩ := hex
    have h2 := two_mul_natCast_pentagonal k
    rw [hk] at h2; push_cast at h2
    have hmod := pentagonal_mod_five_cases k
    omega
  · exact coeff_pentagonalSeries_eq_zero R hex

private lemma dissect_five_four_pentagonal (R : Type*) [CommRing R] :
    dissect 5 4 (pentagonalSeries R) = 0 := by
  ext n
  rw [coeff_dissect, map_zero]
  by_cases hex : 5 * n + 4 ∈ Set.range pentagonal
  · obtain ⟨k, hk⟩ := hex
    have h2 := two_mul_natCast_pentagonal k
    rw [hk] at h2; push_cast at h2
    have hmod := pentagonal_mod_five_cases k
    omega
  · exact coeff_pentagonalSeries_eq_zero R hex

private lemma dissect_five_one_pentagonal (R : Type*) [CommRing R] :
    dissect 5 1 (pentagonalSeries R) = -expand 5 (NeZero.ne 5) (pentagonalSeries R) := by
  ext n
  rw [coeff_dissect, map_neg]
  by_cases hn : 5 ∣ n
  · obtain ⟨m, rfl⟩ := hn
    rw [coeff_expand_mul]
    by_cases h1 : 5 * (5 * m) + 1 ∈ Set.range pentagonal
    · obtain ⟨k, hk⟩ := h1
      have h2k := two_mul_natCast_pentagonal k
      rw [hk] at h2k; push_cast at h2k
      have hkr : k % 5 = 1 := by
        have hm := Int.emod_nonneg k (by decide : (5 : ℤ) ≠ 0)
        have hlt := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 5)
        have h0 : (k * (3 * k - 1)) % 5 = 2 := by omega
        set r := k % 5
        obtain ⟨q, hq⟩ : ∃ q, k = 5 * q + r := ⟨k / 5, by omega⟩
        rw [hq] at h0
        interval_cases r <;> ring_nf at h0 <;> omega
      obtain ⟨u, rfl⟩ : ∃ u : ℤ, k = 5 * u + 1 := ⟨(k - 1) / 5, by omega⟩
      have hm_eq : pentagonal (-u) = m := by
        have h2u := two_mul_natCast_pentagonal (-u)
        have hquad : (5 * u + 1) * (3 * (5 * u + 1) - 1) =
            25 * ((-u) * (3 * (-u) - 1)) + 2 := by ring
        have h50 : 25 * (2 * (pentagonal (-u) : ℤ)) = 50 * (pentagonal (-u) : ℤ) := by ring
        rw [← h2k] at hquad; rw [h2u] at h50; rw [h50] at hquad
        have hcast : (pentagonal (-u) : ℤ) = (m : ℤ) := by linarith [hquad]
        exact Int.ofNat.inj (by simpa only [Int.ofNat_eq_natCast] using hcast)
      rw [← hk, coeff_pentagonalSeries_pentagonal R (5 * u + 1),
        ← hm_eq, coeff_pentagonalSeries_pentagonal R (-u)]
      have hneg : (5 * u + 1).negOnePow = -((-u).negOnePow) := by
        have h1 : (5 * u + 1).negOnePow = (-u + 1).negOnePow := by
          rw [Int.negOnePow_eq_iff]; exact ⟨3 * u, by omega⟩
        rw [h1, Int.negOnePow_add, show (1 : ℤ).negOnePow = -1 by decide, mul_neg_one]
      rw [hneg, Units.val_neg, Int.cast_neg]
    · have h2 : m ∉ Set.range pentagonal := by
        rintro ⟨u, hu⟩
        apply h1
        refine ⟨1 - 5 * u, ?_⟩
        have h2u := two_mul_natCast_pentagonal u
        rw [hu] at h2u
        have h2k := two_mul_natCast_pentagonal (1 - 5 * u)
        have hquad : (1 - 5 * u) * (3 * (1 - 5 * u) - 1) =
            25 * (u * (3 * u - 1)) + 2 := by ring
        have h50 : 25 * (2 * (m : ℤ)) = 50 * (m : ℤ) := by ring
        rw [← h2k] at hquad; rw [h2u] at h50; rw [h50] at hquad
        have hcast : (pentagonal (1 - 5 * u) : ℤ) = (5 * (5 * (m : ℤ)) + 1) := by linarith [hquad]
        exact Int.ofNat.inj (by
          simpa only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
            Nat.cast_one] using hcast)
      rw [coeff_pentagonalSeries_eq_zero R h1, coeff_pentagonalSeries_eq_zero R h2, neg_zero]
  · rw [coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ hn, neg_zero]
    by_cases hex : 5 * n + 1 ∈ Set.range pentagonal
    · obtain ⟨k, hk⟩ := hex
      exfalso; apply hn
      have h2k := two_mul_natCast_pentagonal k
      rw [hk] at h2k; push_cast at h2k
      have hm := Int.emod_nonneg k (by decide : (5 : ℤ) ≠ 0)
      have hlt := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 5)
      have h0 : (k * (3 * k - 1)) % 5 = 2 := by omega
      have hr1 : k % 5 = 1 := by
        set r := k % 5
        obtain ⟨q, hq⟩ : ∃ q, k = 5 * q + r := ⟨k / 5, by omega⟩
        rw [hq] at h0
        interval_cases r <;> ring_nf at h0 <;> omega
      obtain ⟨u, rfl⟩ : ∃ u : ℤ, k = 5 * u + 1 := ⟨(k - 1) / 5, by omega⟩
      have h2u := two_mul_natCast_pentagonal (-u)
      have hquad : (5 * u + 1) * (3 * (5 * u + 1) - 1) =
          25 * ((-u) * (3 * (-u) - 1)) + 2 := by ring
      exact ⟨pentagonal (-u), by omega⟩
    · exact coeff_pentagonalSeries_eq_zero R hex

/-! ### 5-Dissection of $f_1$ (`\eqref{c19}`) via Watson's Quintuple Product -/

private lemma X_pow_dvd_tprod_one_add (a b N : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    let _ : TopologicalSpace ℤ := ⊥
    (X : ℤ⟦X⟧) ^ N ∣ (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (a * n + b))) -
      ∏ n ∈ Finset.range N, (1 + (X : ℤ⟦X⟧) ^ (a * n + b)) := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  rw [X_pow_dvd_iff]; intro k hk; rw [map_sub, sub_eq_zero]
  have hp := hasProd_one_add_mul_pow (c := (X : ℤ⟦X⟧) ^ b) (q := (X : ℤ⟦X⟧) ^ a)
    (by simp [zero_pow (by omega : a ≠ 0)])
  have heq : (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (a * n + b))) =
      ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ b * ((X : ℤ⟦X⟧) ^ a) ^ n) := by
    congr 1; funext n; rw [← pow_mul, ← pow_add, add_comm b (a * n)]
  rw [heq, hp.tprod_eq, coeff_mk]
  refine ((coeff_prod_range_stabilize (R := ℤ)
      (f := fun n ↦ 1 + (X : ℤ⟦X⟧) ^ b * ((X : ℤ⟦X⟧) ^ a) ^ n) (fun n ↦ ?_)
      (by omega : k + 1 ≤ N)).symm).trans ?_
  · rw [add_sub_cancel_left, ← pow_mul, ← pow_add]
    exact pow_dvd_pow (X : ℤ⟦X⟧) (by nlinarith)
  · congr 1
    refine Finset.prod_congr rfl fun n _ ↦ by rw [← pow_mul, ← pow_add, add_comm b (a * n)]

private lemma X_pow_dvd_tprod_one_sub (a b N : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    let _ : TopologicalSpace ℤ := ⊥
    (X : ℤ⟦X⟧) ^ N ∣ (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (a * n + b))) -
      ∏ n ∈ Finset.range N, (1 - (X : ℤ⟦X⟧) ^ (a * n + b)) := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  rw [X_pow_dvd_iff]; intro k hk; rw [map_sub, sub_eq_zero]
  have hp := hasProd_one_sub_mul_pow (c := (X : ℤ⟦X⟧) ^ b) (q := (X : ℤ⟦X⟧) ^ a)
    (by simp [zero_pow (by omega : a ≠ 0)])
  have heq : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (a * n + b))) =
      ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ b * ((X : ℤ⟦X⟧) ^ a) ^ n) := by
    congr 1; funext n; rw [← pow_mul, ← pow_add, add_comm b (a * n)]
  rw [heq, hp.tprod_eq, coeff_mk]
  refine ((coeff_prod_range_stabilize (R := ℤ)
      (f := fun n ↦ 1 - (X : ℤ⟦X⟧) ^ b * ((X : ℤ⟦X⟧) ^ a) ^ n) (fun n ↦ ?_)
      (by omega : k + 1 ≤ N)).symm).trans ?_
  · rw [sub_sub_cancel_left, ← pow_mul, ← pow_add]
    exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by nlinarith))
  · congr 1
    refine Finset.prod_congr rfl fun n _ ↦ by
      rw [← pow_mul, ← pow_add, add_comm b (a * n)]

private lemma quintuple_prod_mul_rrDen :
    let _ : TopologicalSpace ℤ := ⊥
    ((∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 1))) *
     (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 4))) *
     (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 7))) *
     (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 3)))) * rrDen ℤ = rrNum ℤ := by
  let _ : TopologicalSpace ℤ := ⊥
  ext d
  set N := d + 1
  have hd1 := X_pow_dvd_tprod_one_add 5 1 N (by decide) (by decide)
  have hd2 := X_pow_dvd_tprod_one_add 5 4 N (by decide) (by decide)
  have hd3 := X_pow_dvd_tprod_one_sub 10 7 N (by decide) (by decide)
  have hd4 := X_pow_dvd_tprod_one_sub 10 3 N (by decide) (by decide)
  have hd5 : X ^ N ∣ rrDen ℤ - ∏ n ∈ Finset.range N,
      (1 - (X : ℤ⟦X⟧) ^ (5 * n + 1)) * (1 - (X : ℤ⟦X⟧) ^ (5 * n + 4)) := by
    rw [X_pow_dvd_iff]; intro k hk; rw [map_sub, sub_eq_zero]
    exact coeff_rrDen_eq_coeff_prod ℤ (by omega)
  have hd6 : X ^ N ∣ rrNum ℤ - ∏ n ∈ Finset.range (2 * N),
      (1 - (X : ℤ⟦X⟧) ^ (5 * n + 2)) * (1 - (X : ℤ⟦X⟧) ^ (5 * n + 3)) := by
    rw [X_pow_dvd_iff]; intro k hk; rw [map_sub, sub_eq_zero]
    exact coeff_rrNum_eq_coeff_prod ℤ (by omega)
  have hfin :
      ((∏ n ∈ Finset.range N, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 1))) *
       (∏ n ∈ Finset.range N, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 4))) *
       (∏ n ∈ Finset.range N, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 7))) *
       (∏ n ∈ Finset.range N, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 3)))) *
      (∏ n ∈ Finset.range N, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 1)) * (1 - (X : ℤ⟦X⟧) ^ (5 * n + 4))) =
      ∏ n ∈ Finset.range (2 * N),
        (1 - (X : ℤ⟦X⟧) ^ (5 * n + 2)) * (1 - (X : ℤ⟦X⟧) ^ (5 * n + 3)) := by
    induction N with
    | zero => simp
    | succ M ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
        Finset.prod_range_succ, Finset.prod_range_succ,
        show 2 * (M + 1) = 2 * M + 2 by omega, Finset.prod_range_succ, Finset.prod_range_succ]
      calc _ = (((∏ n ∈ Finset.range M, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 1))) *
            (∏ n ∈ Finset.range M, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 4))) *
            (∏ n ∈ Finset.range M, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 7))) *
            (∏ n ∈ Finset.range M, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 3)))) *
            (∏ n ∈ Finset.range M,
              (1 - (X : ℤ⟦X⟧) ^ (5 * n + 1)) * (1 - (X : ℤ⟦X⟧) ^ (5 * n + 4)))) *
            ((1 + (X : ℤ⟦X⟧) ^ (5 * M + 1)) * (1 - (X : ℤ⟦X⟧) ^ (5 * M + 1)) *
             (1 + (X : ℤ⟦X⟧) ^ (5 * M + 4)) * (1 - (X : ℤ⟦X⟧) ^ (5 * M + 4)) *
             (1 - (X : ℤ⟦X⟧) ^ (10 * M + 7)) * (1 - (X : ℤ⟦X⟧) ^ (10 * M + 3))) := by ring
        _ = (∏ n ∈ Finset.range (2 * M),
              (1 - (X : ℤ⟦X⟧) ^ (5 * n + 2)) * (1 - (X : ℤ⟦X⟧) ^ (5 * n + 3))) *
            ((1 - (X : ℤ⟦X⟧) ^ (5 * (2 * M) + 2)) * (1 - (X : ℤ⟦X⟧) ^ (5 * (2 * M) + 3)) *
             ((1 - (X : ℤ⟦X⟧) ^ (5 * (2 * M + 1) + 2)) *
              (1 - (X : ℤ⟦X⟧) ^ (5 * (2 * M + 1) + 3)))) := by
            rw [ih]; congr 1
            have p1 : ((X : ℤ⟦X⟧) ^ (5 * M + 1)) ^ 2 = (X : ℤ⟦X⟧) ^ (5 * (2 * M) + 2) := by
              rw [← pow_mul]; congr 1; omega
            have p2 : ((X : ℤ⟦X⟧) ^ (5 * M + 4)) ^ 2 = (X : ℤ⟦X⟧) ^ (5 * (2 * M + 1) + 3) := by
              rw [← pow_mul]; congr 1; omega
            have p3 : (X : ℤ⟦X⟧) ^ (10 * M + 7) = (X : ℤ⟦X⟧) ^ (5 * (2 * M + 1) + 2) := by
              congr 1; omega
            have p4 : (X : ℤ⟦X⟧) ^ (10 * M + 3) = (X : ℤ⟦X⟧) ^ (5 * (2 * M) + 3) := by
              congr 1; omega
            rw [p3, p4]
            calc (1 + (X : ℤ⟦X⟧) ^ (5 * M + 1)) * (1 - (X : ℤ⟦X⟧) ^ (5 * M + 1)) *
                  (1 + (X : ℤ⟦X⟧) ^ (5 * M + 4)) * (1 - (X : ℤ⟦X⟧) ^ (5 * M + 4)) *
                  (1 - (X : ℤ⟦X⟧) ^ (5 * (2 * M + 1) + 2)) *
                  (1 - (X : ℤ⟦X⟧) ^ (5 * (2 * M) + 3))
                = (1 - ((X : ℤ⟦X⟧) ^ (5 * M + 1)) ^ 2) * (1 - ((X : ℤ⟦X⟧) ^ (5 * M + 4)) ^ 2) *
                  (1 - (X : ℤ⟦X⟧) ^ (5 * (2 * M + 1) + 2)) *
                  (1 - (X : ℤ⟦X⟧) ^ (5 * (2 * M) + 3)) := by ring
              _ = _ := by rw [p1, p2]; ring
        _ = _ := by ring
  set A1 := ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 1))
  set B1 := ∏ n ∈ Finset.range N, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 1))
  set A2 := ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 4))
  set B2 := ∏ n ∈ Finset.range N, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 4))
  set A3 := ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 7))
  set B3 := ∏ n ∈ Finset.range N, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 7))
  set A4 := ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 3))
  set B4 := ∏ n ∈ Finset.range N, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 3))
  set A5 := rrDen ℤ
  set B5 := ∏ n ∈ Finset.range N, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 1)) * (1 - (X : ℤ⟦X⟧) ^ (5 * n + 4))
  set B6 := ∏ n ∈ Finset.range (2 * N),
    (1 - (X : ℤ⟦X⟧) ^ (5 * n + 2)) * (1 - (X : ℤ⟦X⟧) ^ (5 * n + 3))
  have hfin' : B1 * B2 * B3 * B4 * B5 = B6 := hfin
  have hdvd : X ^ N ∣ A1 * A2 * A3 * A4 * A5 - rrNum ℤ := by
    have hdiff : A1 * A2 * A3 * A4 * A5 - rrNum ℤ =
        (A1 - B1) * (A2 * A3 * A4 * A5) +
        B1 * ((A2 - B2) * (A3 * A4 * A5) +
          B2 * ((A3 - B3) * (A4 * A5) +
            B3 * ((A4 - B4) * A5 + B4 * (A5 - B5)))) -
        (rrNum ℤ - B1 * B2 * B3 * B4 * B5) := by ring
    rw [hdiff, hfin']
    exact dvd_sub
      (dvd_add (dvd_mul_of_dvd_left hd1 _)
        (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left hd2 _)
          (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left hd3 _)
            (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left hd4 _)
              (dvd_mul_of_dvd_right hd5 _)) _)) _)) _)) hd6
  have h0 := X_pow_dvd_iff.mp hdvd d (Nat.lt_succ_self d)
  rwa [map_sub, sub_eq_zero] at h0

private lemma quintuple_prod_mul_rrNum :
    let _ : TopologicalSpace ℤ := ⊥
    ((∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 2))) *
     (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 3))) *
     (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 9))) *
     (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 1)))) * rrNum ℤ = rrDen ℤ := by
  let _ : TopologicalSpace ℤ := ⊥
  ext d
  set N := d + 1
  have hd1 := X_pow_dvd_tprod_one_add 5 2 N (by decide) (by decide)
  have hd2 := X_pow_dvd_tprod_one_add 5 3 N (by decide) (by decide)
  have hd3 := X_pow_dvd_tprod_one_sub 10 9 N (by decide) (by decide)
  have hd4 := X_pow_dvd_tprod_one_sub 10 1 N (by decide) (by decide)
  have hd5 : X ^ N ∣ rrNum ℤ - ∏ n ∈ Finset.range N,
      (1 - (X : ℤ⟦X⟧) ^ (5 * n + 2)) * (1 - (X : ℤ⟦X⟧) ^ (5 * n + 3)) := by
    rw [X_pow_dvd_iff]; intro k hk; rw [map_sub, sub_eq_zero]
    exact coeff_rrNum_eq_coeff_prod ℤ (by omega)
  have hd6 : X ^ N ∣ rrDen ℤ - ∏ n ∈ Finset.range (2 * N),
      (1 - (X : ℤ⟦X⟧) ^ (5 * n + 1)) * (1 - (X : ℤ⟦X⟧) ^ (5 * n + 4)) := by
    rw [X_pow_dvd_iff]; intro k hk; rw [map_sub, sub_eq_zero]
    exact coeff_rrDen_eq_coeff_prod ℤ (by omega)
  have hfin :
      ((∏ n ∈ Finset.range N, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 2))) *
       (∏ n ∈ Finset.range N, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 3))) *
       (∏ n ∈ Finset.range N, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 9))) *
       (∏ n ∈ Finset.range N, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 1)))) *
      (∏ n ∈ Finset.range N, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 2)) * (1 - (X : ℤ⟦X⟧) ^ (5 * n + 3))) =
      ∏ n ∈ Finset.range (2 * N),
        (1 - (X : ℤ⟦X⟧) ^ (5 * n + 1)) * (1 - (X : ℤ⟦X⟧) ^ (5 * n + 4)) := by
    induction N with
    | zero => simp
    | succ M ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
        Finset.prod_range_succ, Finset.prod_range_succ,
        show 2 * (M + 1) = 2 * M + 2 by omega, Finset.prod_range_succ, Finset.prod_range_succ]
      calc _ = (((∏ n ∈ Finset.range M, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 2))) *
            (∏ n ∈ Finset.range M, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 3))) *
            (∏ n ∈ Finset.range M, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 9))) *
            (∏ n ∈ Finset.range M, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 1)))) *
            (∏ n ∈ Finset.range M,
              (1 - (X : ℤ⟦X⟧) ^ (5 * n + 2)) * (1 - (X : ℤ⟦X⟧) ^ (5 * n + 3)))) *
            ((1 + (X : ℤ⟦X⟧) ^ (5 * M + 2)) * (1 - (X : ℤ⟦X⟧) ^ (5 * M + 2)) *
             (1 + (X : ℤ⟦X⟧) ^ (5 * M + 3)) * (1 - (X : ℤ⟦X⟧) ^ (5 * M + 3)) *
             (1 - (X : ℤ⟦X⟧) ^ (10 * M + 9)) * (1 - (X : ℤ⟦X⟧) ^ (10 * M + 1))) := by ring
        _ = (∏ n ∈ Finset.range (2 * M),
              (1 - (X : ℤ⟦X⟧) ^ (5 * n + 1)) * (1 - (X : ℤ⟦X⟧) ^ (5 * n + 4))) *
            ((1 - (X : ℤ⟦X⟧) ^ (5 * (2 * M) + 1)) * (1 - (X : ℤ⟦X⟧) ^ (5 * (2 * M) + 4)) *
             ((1 - (X : ℤ⟦X⟧) ^ (5 * (2 * M + 1) + 1)) *
              (1 - (X : ℤ⟦X⟧) ^ (5 * (2 * M + 1) + 4)))) := by
            rw [ih]; congr 1
            have p1 : ((X : ℤ⟦X⟧) ^ (5 * M + 2)) ^ 2 = (X : ℤ⟦X⟧) ^ (5 * (2 * M) + 4) := by
              rw [← pow_mul]; congr 1; omega
            have p2 : ((X : ℤ⟦X⟧) ^ (5 * M + 3)) ^ 2 = (X : ℤ⟦X⟧) ^ (5 * (2 * M + 1) + 1) := by
              rw [← pow_mul]; congr 1; omega
            have p3 : (X : ℤ⟦X⟧) ^ (10 * M + 9) = (X : ℤ⟦X⟧) ^ (5 * (2 * M + 1) + 4) := by
              congr 1; omega
            have p4 : (X : ℤ⟦X⟧) ^ (10 * M + 1) = (X : ℤ⟦X⟧) ^ (5 * (2 * M) + 1) := by
              congr 1; omega
            rw [p3, p4]
            calc (1 + (X : ℤ⟦X⟧) ^ (5 * M + 2)) * (1 - (X : ℤ⟦X⟧) ^ (5 * M + 2)) *
                  (1 + (X : ℤ⟦X⟧) ^ (5 * M + 3)) * (1 - (X : ℤ⟦X⟧) ^ (5 * M + 3)) *
                  (1 - (X : ℤ⟦X⟧) ^ (5 * (2 * M + 1) + 4)) *
                  (1 - (X : ℤ⟦X⟧) ^ (5 * (2 * M) + 1))
                = (1 - ((X : ℤ⟦X⟧) ^ (5 * M + 2)) ^ 2) * (1 - ((X : ℤ⟦X⟧) ^ (5 * M + 3)) ^ 2) *
                  (1 - (X : ℤ⟦X⟧) ^ (5 * (2 * M + 1) + 4)) *
                  (1 - (X : ℤ⟦X⟧) ^ (5 * (2 * M) + 1)) := by ring
              _ = _ := by rw [p1, p2]; ring
        _ = _ := by ring
  set A1 := ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 2))
  set B1 := ∏ n ∈ Finset.range N, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 2))
  set A2 := ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 3))
  set B2 := ∏ n ∈ Finset.range N, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 3))
  set A3 := ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 9))
  set B3 := ∏ n ∈ Finset.range N, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 9))
  set A4 := ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 1))
  set B4 := ∏ n ∈ Finset.range N, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 1))
  set A5 := rrNum ℤ
  set B5 := ∏ n ∈ Finset.range N, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 2)) * (1 - (X : ℤ⟦X⟧) ^ (5 * n + 3))
  set B6 := ∏ n ∈ Finset.range (2 * N),
    (1 - (X : ℤ⟦X⟧) ^ (5 * n + 1)) * (1 - (X : ℤ⟦X⟧) ^ (5 * n + 4))
  have hfin' : B1 * B2 * B3 * B4 * B5 = B6 := hfin
  have hdvd : X ^ N ∣ A1 * A2 * A3 * A4 * A5 - rrDen ℤ := by
    have hdiff : A1 * A2 * A3 * A4 * A5 - rrDen ℤ =
        (A1 - B1) * (A2 * A3 * A4 * A5) +
        B1 * ((A2 - B2) * (A3 * A4 * A5) +
          B2 * ((A3 - B3) * (A4 * A5) +
            B3 * ((A4 - B4) * A5 + B4 * (A5 - B5)))) -
        (rrDen ℤ - B1 * B2 * B3 * B4 * B5) := by ring
    rw [hdiff, hfin']
    exact dvd_sub
      (dvd_add (dvd_mul_of_dvd_left hd1 _)
        (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left hd2 _)
          (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left hd3 _)
            (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left hd4 _)
              (dvd_mul_of_dvd_right hd5 _)) _)) _)) _)) hd6
  have h0 := X_pow_dvd_iff.mp hdvd d (Nat.lt_succ_self d)
  rwa [map_sub, sub_eq_zero] at h0

private lemma dissect_five_zero_pentagonal_int :
    dissect 5 0 (pentagonalSeries ℤ) =
      expand 5 (NeZero.ne 5) (pentagonalSeries ℤ) * rogersRamanujan ℤ := by
  have hqp := quintuple_product_five_one_int
  have hprod : expand 5 (NeZero.ne 5) (pentagonalSeries ℤ) * rogersRamanujan ℤ =
      (∑' m : ℤ, QAnalogue.jacobiTerm (-(X : ℤ⟦X⟧) ^ 8) (-(X : ℤ⟦X⟧) ^ 7) m) +
      (X : ℤ⟦X⟧) *
        (∑' m : ℤ, QAnalogue.jacobiTerm (-(X : ℤ⟦X⟧) ^ 13) (-(X : ℤ⟦X⟧) ^ 2) m) := by
    rw [← hqp, rogersRamanujan]
    apply (isUnit_rrDen ℤ).mul_right_cancel
    calc expand 5 (NeZero.ne 5) (pentagonalSeries ℤ) * (rrNum ℤ * Ring.inverse (rrDen ℤ)) * rrDen ℤ
        = expand 5 (NeZero.ne 5) (pentagonalSeries ℤ) * rrNum ℤ := by
          rw [mul_assoc, mul_assoc, Ring.inverse_mul_cancel _ (isUnit_rrDen ℤ), mul_one]
      _ = _ := by rw [← quintuple_prod_mul_rrDen]; ring
  rw [hprod]
  ext n
  rw [coeff_dissect, map_add, pentagonalSeries_eq_tsum_jacobiTerm_int]
  have hrewrite0 : (∑' k : ℤ, QAnalogue.jacobiTerm (-(X : ℤ⟦X⟧)) (-(X : ℤ⟦X⟧) ^ 2) k) =
      ∑' k : ℤ,
        QAnalogue.jacobiTerm (C (-1 : ℤ) * (X : ℤ⟦X⟧) ^ 1) (C (-1 : ℤ) * (X : ℤ⟦X⟧) ^ 2) k := by
    congr 1; funext k; simp
  have hrewrite1 : (∑' m : ℤ, QAnalogue.jacobiTerm (-(X : ℤ⟦X⟧) ^ 8) (-(X : ℤ⟦X⟧) ^ 7) m) =
      ∑' m : ℤ,
        QAnalogue.jacobiTerm (C (-1 : ℤ) * (X : ℤ⟦X⟧) ^ 8) (C (-1 : ℤ) * (X : ℤ⟦X⟧) ^ 7) m := by
    congr 1; funext m; simp
  have hrewrite2 : (∑' m : ℤ, QAnalogue.jacobiTerm (-(X : ℤ⟦X⟧) ^ 13) (-(X : ℤ⟦X⟧) ^ 2) m) =
      ∑' m : ℤ,
        QAnalogue.jacobiTerm (C (-1 : ℤ) * (X : ℤ⟦X⟧) ^ 13) (C (-1 : ℤ) * (X : ℤ⟦X⟧) ^ 2) m := by
    congr 1; funext m; simp
  simp only [add_zero]
  rw [hrewrite0, hrewrite1,
    coeff_tsum_jacobiTerm_X_pow_eq_sum_Icc ℤ (-1) (-1) (by omega) (by omega) (le_refl (5 * n)),
    coeff_tsum_jacobiTerm_X_pow_eq_sum_Icc ℤ (-1) (-1) (by omega) (by omega) (by omega : n ≤ 5 * n)]
  simp_rw [neg_one_pow_jacobi_exp]
  have hsplit :
      (∑ k ∈ Finset.Icc (-((5 * n : ℕ) : ℤ)) (5 * n),
        if ((5 * n : ℕ) : ℤ) = 1 * (k * (k + 1) / 2) + 2 * (k * (k - 1) / 2) then
          (Int.negOnePow k : ℤ) else 0) =
      (∑ k ∈ Finset.Icc (-((5 * n : ℕ) : ℤ)) (5 * n),
        if k % 5 = 0 ∧ ((5 * n : ℕ) : ℤ) = 1 * (k * (k + 1) / 2) + 2 * (k * (k - 1) / 2) then
          (Int.negOnePow k : ℤ) else 0) +
      (∑ k ∈ Finset.Icc (-((5 * n : ℕ) : ℤ)) (5 * n),
        if k % 5 = 2 ∧ ((5 * n : ℕ) : ℤ) = 1 * (k * (k + 1) / 2) + 2 * (k * (k - 1) / 2) then
          (Int.negOnePow k : ℤ) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hm := Int.emod_nonneg k (by decide : (5 : ℤ) ≠ 0)
    have hl := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 5)
    have hk1 : 2 * (k * (k + 1) / 2) = k * (k + 1) := by
      rcases Int.even_or_odd k with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> ring_nf <;> omega
    have hk2 : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
      rcases Int.even_or_odd k with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> ring_nf <;> omega
    have h2 : 2 * (1 * (k * (k + 1) / 2) + 2 * (k * (k - 1) / 2)) = k * (3 * k - 1) := by
      linarith [hk1, hk2]
    set r := k % 5
    obtain ⟨q, hq⟩ : ∃ q, k = 5 * q + r := ⟨k / 5, by omega⟩
    have hq2 : k * (3 * k - 1) = (5 * q + r) * (3 * (5 * q + r) - 1) := by rw [hq]
    interval_cases r <;> ring_nf at hq2
    · simp
    · have hne : ((5 * n : ℕ) : ℤ) ≠ 1 * (k * (k + 1) / 2) + 2 * (k * (k - 1) / 2) := by
        intro heq; push_cast at heq
        have h2' : -k + k ^ 2 * 3 = 2 * (5 * (n : ℤ)) := by linarith [h2, heq]
        rw [hq2] at h2'; omega
      push_cast at hne; simp only [one_mul] at hne; simp [hne]
    · simp
    · have hne : ((5 * n : ℕ) : ℤ) ≠ 1 * (k * (k + 1) / 2) + 2 * (k * (k - 1) / 2) := by
        intro heq; push_cast at heq
        have h2' : -k + k ^ 2 * 3 = 2 * (5 * (n : ℤ)) := by linarith [h2, heq]
        rw [hq2] at h2'; omega
      push_cast at hne; simp only [one_mul] at hne; simp [hne]
    · have hne : ((5 * n : ℕ) : ℤ) ≠ 1 * (k * (k + 1) / 2) + 2 * (k * (k - 1) / 2) := by
        intro heq; push_cast at heq
        have h2' : -k + k ^ 2 * 3 = 2 * (5 * (n : ℤ)) := by linarith [h2, heq]
        rw [hq2] at h2'; omega
      push_cast at hne; simp only [one_mul] at hne; simp [hne]
  push_cast at hsplit ⊢
  rw [hsplit]
  congr 1
  · refine sum_ite_bij (α := ℤ) (β := ℤ) (M := ℤ)
      (toFun := fun k _ _ ↦ -(k / 5))
      (invFun := fun u _ _ ↦ -5 * u)
      (to_mem := fun k hk _ ↦ ?_)
      (to_Q := fun k _ hp ↦ ?_)
      (inv_mem := fun u _ hq ↦ ?_)
      (inv_P := fun u _ hq ↦ ?_)
      (left_inv := fun k _ hp ↦ by omega)
      (right_inv := fun u _ _ ↦ by omega)
      (val_eq := fun k _ hp ↦ ?_)
    · rw [Finset.mem_Icc] at hk ⊢; omega
    · rcases hp with ⟨hmod, heq⟩
      set u := -(k / 5)
      have hku : k = -5 * u := by omega
      have hk1 : 2 * (k * (k + 1) / 2) = k * (k + 1) := by
        rcases Int.even_or_odd k with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> ring_nf <;> omega
      have hk2 : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
        rcases Int.even_or_odd k with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> ring_nf <;> omega
      have hu1 : 2 * (u * (u + 1) / 2) = u * (u + 1) := by
        rcases Int.even_or_odd u with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rw [hc] <;> ring_nf <;> omega
      have hu2 : 2 * (u * (u - 1) / 2) = u * (u - 1) := by
        rcases Int.even_or_odd u with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rw [hc] <;> ring_nf <;> omega
      have h2eq : 2 * (1 * (k * (k + 1) / 2) + 2 * (k * (k - 1) / 2)) =
          2 * (5 * (8 * (u * (u + 1) / 2) + 7 * (u * (u - 1) / 2))) := by
        calc 2 * (1 * (k * (k + 1) / 2) + 2 * (k * (k - 1) / 2))
            = k * (k + 1) + 2 * (k * (k - 1)) := by linarith [hk1, hk2]
          _ = 5 * (8 * (u * (u + 1)) + 7 * (u * (u - 1))) := by rw [hku]; ring
          _ = 2 * (5 * (8 * (u * (u + 1) / 2) + 7 * (u * (u - 1) / 2))) := by
              linarith [hu1, hu2]
      omega
    · have hu1 : 2 * (u * (u + 1) / 2) = u * (u + 1) := by
        rcases Int.even_or_odd u with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> ring_nf <;> omega
      have hu2 : 2 * (u * (u - 1) / 2) = u * (u - 1) := by
        rcases Int.even_or_odd u with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> ring_nf <;> omega
      rw [Finset.mem_Icc]; constructor <;>
        nlinarith [sq_nonneg u, sq_nonneg (u - 1), sq_nonneg (u + 1)]
    · constructor
      · omega
      · obtain ⟨k, hk_def⟩ : ∃ k, k = -5 * u := ⟨_, rfl⟩
        rw [← hk_def]
        have hk1 : 2 * (k * (k + 1) / 2) = k * (k + 1) := by
          rcases Int.even_or_odd k with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> ring_nf <;> omega
        have hk2 : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
          rcases Int.even_or_odd k with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> ring_nf <;> omega
        have hu1 : 2 * (u * (u + 1) / 2) = u * (u + 1) := by
          rcases Int.even_or_odd u with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> ring_nf <;> omega
        have hu2 : 2 * (u * (u - 1) / 2) = u * (u - 1) := by
          rcases Int.even_or_odd u with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> ring_nf <;> omega
        have h2eq : 2 * (1 * (k * (k + 1) / 2) + 2 * (k * (k - 1) / 2)) =
            2 * (5 * (8 * (u * (u + 1) / 2) + 7 * (u * (u - 1) / 2))) := by
          calc 2 * (1 * (k * (k + 1) / 2) + 2 * (k * (k - 1) / 2))
              = k * (k + 1) + 2 * (k * (k - 1)) := by linarith [hk1, hk2]
            _ = 5 * (8 * (u * (u + 1)) + 7 * (u * (u - 1))) := by rw [hk_def]; ring
            _ = 2 * (5 * (8 * (u * (u + 1) / 2) + 7 * (u * (u - 1) / 2))) := by
                linarith [hu1, hu2]
        omega
    · rcases hp with ⟨hmod, _⟩
      have hku : k = -5 * (-(k / 5)) := by omega
      have hneg : k.negOnePow = (-(k / 5)).negOnePow := by
        rw [Int.negOnePow_eq_iff]; exact ⟨-3 * (-(k / 5)), by omega⟩
      rw [hneg]
  · by_cases hn0 : n = 0
    · subst hn0; simp
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      rw [← pow_one (X : ℤ⟦X⟧), coeff_X_pow_mul',
        ite_eq_left_iff.mpr (fun hnot ↦ absurd hn1 hnot)]
      simp only [pow_one]
      rw [hrewrite2,
        coeff_tsum_jacobiTerm_X_pow_eq_sum_Icc ℤ (-1) (-1) (by omega) (by omega)
          (by omega : n - 1 ≤ 5 * n)]
      simp_rw [neg_one_pow_jacobi_exp]
      refine sum_ite_bij (α := ℤ) (β := ℤ) (M := ℤ)
        (toFun := fun k _ _ ↦ (k - 2) / 5)
        (invFun := fun u _ _ ↦ 5 * u + 2)
        (to_mem := fun k hk _ ↦ ?_)
        (to_Q := fun k _ hp ↦ ?_)
        (inv_mem := fun u _ hq ↦ ?_)
        (inv_P := fun u _ hq ↦ ?_)
        (left_inv := fun k _ hp ↦ by omega)
        (right_inv := fun u _ _ ↦ by omega)
        (val_eq := fun k _ hp ↦ ?_)
      · rw [Finset.mem_Icc] at hk ⊢; omega
      · rcases hp with ⟨hmod, heq⟩
        set u := (k - 2) / 5
        have hku : k = 5 * u + 2 := by omega
        have hk1 : 2 * (k * (k + 1) / 2) = k * (k + 1) := by
          rcases Int.even_or_odd k with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> ring_nf <;> omega
        have hk2 : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
          rcases Int.even_or_odd k with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> ring_nf <;> omega
        have hu1 : 2 * (u * (u + 1) / 2) = u * (u + 1) := by
          rcases Int.even_or_odd u with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rw [hc] <;> ring_nf <;> omega
        have hu2 : 2 * (u * (u - 1) / 2) = u * (u - 1) := by
          rcases Int.even_or_odd u with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rw [hc] <;> ring_nf <;> omega
        have h2eq : 2 * (1 * (k * (k + 1) / 2) + 2 * (k * (k - 1) / 2)) =
            2 * (5 * (1 + (13 * (u * (u + 1) / 2) + 2 * (u * (u - 1) / 2)))) := by
          calc 2 * (1 * (k * (k + 1) / 2) + 2 * (k * (k - 1) / 2))
              = k * (k + 1) + 2 * (k * (k - 1)) := by linarith [hk1, hk2]
            _ = 5 * (2 + 13 * (u * (u + 1)) + 2 * (u * (u - 1))) := by rw [hku]; ring
            _ = 2 * (5 * (1 + (13 * (u * (u + 1) / 2) + 2 * (u * (u - 1) / 2)))) := by
                linarith [hu1, hu2]
        have hn_sub : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := Nat.cast_sub hn1
        omega
      · have hu1 : 2 * (u * (u + 1) / 2) = u * (u + 1) := by
          rcases Int.even_or_odd u with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> ring_nf <;> omega
        have hu2 : 2 * (u * (u - 1) / 2) = u * (u - 1) := by
          rcases Int.even_or_odd u with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> ring_nf <;> omega
        have hn_sub : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := Nat.cast_sub hn1
        push_cast at hq
        rw [Finset.mem_Icc]; constructor <;>
          nlinarith [sq_nonneg u, sq_nonneg (u - 1), sq_nonneg (u + 1)]
      · constructor
        · omega
        · obtain ⟨k, hk_def⟩ : ∃ k, k = 5 * u + 2 := ⟨_, rfl⟩
          rw [← hk_def]
          have hk1 : 2 * (k * (k + 1) / 2) = k * (k + 1) := by
            rcases Int.even_or_odd k with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> ring_nf <;> omega
          have hk2 : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
            rcases Int.even_or_odd k with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> ring_nf <;> omega
          have hu1 : 2 * (u * (u + 1) / 2) = u * (u + 1) := by
            rcases Int.even_or_odd u with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> ring_nf <;> omega
          have hu2 : 2 * (u * (u - 1) / 2) = u * (u - 1) := by
            rcases Int.even_or_odd u with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> ring_nf <;> omega
          have h2eq : 2 * (1 * (k * (k + 1) / 2) + 2 * (k * (k - 1) / 2)) =
              2 * (5 * (1 + (13 * (u * (u + 1) / 2) + 2 * (u * (u - 1) / 2)))) := by
            calc 2 * (1 * (k * (k + 1) / 2) + 2 * (k * (k - 1) / 2))
                = k * (k + 1) + 2 * (k * (k - 1)) := by linarith [hk1, hk2]
              _ = 5 * (2 + 13 * (u * (u + 1)) + 2 * (u * (u - 1))) := by rw [hk_def]; ring
              _ = 2 * (5 * (1 + (13 * (u * (u + 1) / 2) + 2 * (u * (u - 1) / 2)))) := by
                  linarith [hu1, hu2]
          omega
      · rcases hp with ⟨hmod, _⟩
        have hku : k = 5 * ((k - 2) / 5) + 2 := by omega
        have hneg : k.negOnePow = ((k - 2) / 5).negOnePow := by
          rw [Int.negOnePow_eq_iff]; exact ⟨2 * ((k - 2) / 5) + 1, by omega⟩
        rw [hneg]; rfl

private lemma dissect_five_two_pentagonal_int :
    dissect 5 2 (pentagonalSeries ℤ) =
      -expand 5 (NeZero.ne 5) (pentagonalSeries ℤ) * rogersRamanujanInv ℤ := by
  have hqp := quintuple_product_five_two_int
  have hprod : expand 5 (NeZero.ne 5) (pentagonalSeries ℤ) * rogersRamanujanInv ℤ =
      (∑' m : ℤ, QAnalogue.jacobiTerm (-(X : ℤ⟦X⟧) ^ 11) (-(X : ℤ⟦X⟧) ^ 4) m) -
      (X : ℤ⟦X⟧) *
        (∑' m : ℤ, QAnalogue.jacobiTerm (-(X : ℤ⟦X⟧) ^ 1) (-(X : ℤ⟦X⟧) ^ 14) m) := by
    rw [← hqp, rogersRamanujanInv]
    apply (isUnit_rrNum ℤ).mul_right_cancel
    calc expand 5 (NeZero.ne 5) (pentagonalSeries ℤ) * (rrDen ℤ * Ring.inverse (rrNum ℤ)) * rrNum ℤ
        = expand 5 (NeZero.ne 5) (pentagonalSeries ℤ) * rrDen ℤ := by
          rw [mul_assoc, mul_assoc, Ring.inverse_mul_cancel _ (isUnit_rrNum ℤ), mul_one]
      _ = _ := by rw [← quintuple_prod_mul_rrNum]; ring
  rw [neg_mul, hprod]
  ext n
  rw [coeff_dissect, map_neg, map_sub, pentagonalSeries_eq_tsum_jacobiTerm_int]
  have hrewrite0 : (∑' k : ℤ, QAnalogue.jacobiTerm (-(X : ℤ⟦X⟧)) (-(X : ℤ⟦X⟧) ^ 2) k) =
      ∑' k : ℤ,
        QAnalogue.jacobiTerm (C (-1 : ℤ) * (X : ℤ⟦X⟧) ^ 1) (C (-1 : ℤ) * (X : ℤ⟦X⟧) ^ 2) k := by
    congr 1; funext k; simp
  have hrewrite1 : (∑' m : ℤ, QAnalogue.jacobiTerm (-(X : ℤ⟦X⟧) ^ 11) (-(X : ℤ⟦X⟧) ^ 4) m) =
      ∑' m : ℤ,
        QAnalogue.jacobiTerm (C (-1 : ℤ) * (X : ℤ⟦X⟧) ^ 11) (C (-1 : ℤ) * (X : ℤ⟦X⟧) ^ 4) m := by
    congr 1; funext m; simp
  have hrewrite2 : (∑' m : ℤ, QAnalogue.jacobiTerm (-(X : ℤ⟦X⟧)) (-(X : ℤ⟦X⟧) ^ 14) m) =
      ∑' m : ℤ,
        QAnalogue.jacobiTerm (C (-1 : ℤ) * (X : ℤ⟦X⟧) ^ 1) (C (-1 : ℤ) * (X : ℤ⟦X⟧) ^ 14) m := by
    congr 1; funext m; simp
  rw [hrewrite0, hrewrite1,
    coeff_tsum_jacobiTerm_X_pow_eq_sum_Icc ℤ (-1) (-1) (by omega) (by omega)
      (le_refl (5 * n + 2)),
    coeff_tsum_jacobiTerm_X_pow_eq_sum_Icc ℤ (-1) (-1) (by omega) (by omega)
      (by omega : n ≤ 5 * n + 2)]
  simp_rw [neg_one_pow_jacobi_exp]
  have hsplit :
      (∑ k ∈ Finset.Icc (-((5 * n + 2 : ℕ) : ℤ)) (5 * n + 2),
        if ((5 * n + 2 : ℕ) : ℤ) = 1 * (k * (k + 1) / 2) + 2 * (k * (k - 1) / 2) then
          (Int.negOnePow k : ℤ) else 0) =
      -(∑ k ∈ Finset.Icc (-((5 * n + 2 : ℕ) : ℤ)) (5 * n + 2),
        if k % 5 = 4 ∧ ((5 * n + 2 : ℕ) : ℤ) = 1 * (k * (k + 1) / 2) + 2 * (k * (k - 1) / 2) then
          -(Int.negOnePow k : ℤ) else 0) +
      (∑ k ∈ Finset.Icc (-((5 * n + 2 : ℕ) : ℤ)) (5 * n + 2),
        if k % 5 = 3 ∧ ((5 * n + 2 : ℕ) : ℤ) = 1 * (k * (k + 1) / 2) + 2 * (k * (k - 1) / 2) then
          (Int.negOnePow k : ℤ) else 0) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hm := Int.emod_nonneg k (by decide : (5 : ℤ) ≠ 0)
    have hl := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 5)
    have hk1 : 2 * (k * (k + 1) / 2) = k * (k + 1) := by
      rcases Int.even_or_odd k with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> ring_nf <;> omega
    have hk2 : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
      rcases Int.even_or_odd k with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> ring_nf <;> omega
    have h2 : 2 * (1 * (k * (k + 1) / 2) + 2 * (k * (k - 1) / 2)) = k * (3 * k - 1) := by
      linarith [hk1, hk2]
    set r := k % 5
    obtain ⟨q, hq⟩ : ∃ q, k = 5 * q + r := ⟨k / 5, by omega⟩
    have hq2 : k * (3 * k - 1) = (5 * q + r) * (3 * (5 * q + r) - 1) := by rw [hq]
    interval_cases r <;> ring_nf at hq2
    · have hne : ((5 * n + 2 : ℕ) : ℤ) ≠ 1 * (k * (k + 1) / 2) + 2 * (k * (k - 1) / 2) := by
        intro heq; push_cast at heq
        have h2' : -k + k ^ 2 * 3 = 2 * (5 * (n : ℤ) + 2) := by linarith [h2, heq]
        rw [hq2] at h2'; omega
      push_cast at hne; simp only [one_mul] at hne; simp [hne]
    · have hne : ((5 * n + 2 : ℕ) : ℤ) ≠ 1 * (k * (k + 1) / 2) + 2 * (k * (k - 1) / 2) := by
        intro heq; push_cast at heq
        have h2' : -k + k ^ 2 * 3 = 2 * (5 * (n : ℤ) + 2) := by linarith [h2, heq]
        rw [hq2] at h2'; omega
      push_cast at hne; simp only [one_mul] at hne; simp [hne]
    · have hne : ((5 * n + 2 : ℕ) : ℤ) ≠ 1 * (k * (k + 1) / 2) + 2 * (k * (k - 1) / 2) := by
        intro heq; push_cast at heq
        have h2' : -k + k ^ 2 * 3 = 2 * (5 * (n : ℤ) + 2) := by linarith [h2, heq]
        rw [hq2] at h2'; omega
      push_cast at hne; simp only [one_mul] at hne; simp [hne]
    · simp
    · split_ifs with h1 h2 h3 <;> simp_all
  push_cast at hsplit ⊢
  rw [hsplit, show ∀ a b : ℤ, -a + b = -(-b + a) by intro a b; ring,
    show ∀ a b : ℤ, -(a - b) = -(-b + a) by intro a b; ring]
  congr 1; congr 1
  · congr 1
    by_cases hn0 : n = 0
    · subst hn0
      simp only [CharP.cast_eq_zero, mul_zero, zero_add, Int.reduceNeg, one_mul, pow_one,
        QAnalogue.jacobiTerm_neg_neg, coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X,
        zero_mul]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk1 : 2 * (k * (k + 1) / 2) = k * (k + 1) := by
        rcases Int.even_or_odd k with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> ring_nf <;> omega
      have hk2 : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
        rcases Int.even_or_odd k with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> ring_nf <;> omega
      split_ifs with hp
      · exfalso; rcases hp with ⟨hmod, heq⟩
        have h2 : 2 * (1 * (k * (k + 1) / 2) + 2 * (k * (k - 1) / 2)) = k * (3 * k - 1) := by
          linarith [hk1, hk2]
        have hk_lo : -2 ≤ k := by nlinarith [sq_nonneg (k + 1)]
        have hk_hi : k ≤ 2 := by nlinarith [sq_nonneg (k - 1)]
        interval_cases k <;> norm_num at hmod; omega
      · rfl
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      rw [← pow_one (X : ℤ⟦X⟧), coeff_X_pow_mul',
        ite_eq_left_iff.mpr (fun hnot ↦ absurd hn1 hnot)]
      simp only [pow_one]
      rw [hrewrite2,
        coeff_tsum_jacobiTerm_X_pow_eq_sum_Icc ℤ (-1) (-1) (by omega) (by omega)
          (by omega : n - 1 ≤ 5 * n + 2)]
      simp_rw [neg_one_pow_jacobi_exp]
      refine sum_ite_bij (α := ℤ) (β := ℤ) (M := ℤ)
        (toFun := fun k _ _ ↦ (k + 2) / 5)
        (invFun := fun u _ _ ↦ 5 * u - 2)
        (to_mem := fun k hk _ ↦ ?_)
        (to_Q := fun k _ hp ↦ ?_)
        (inv_mem := fun u _ hq ↦ ?_)
        (inv_P := fun u _ hq ↦ ?_)
        (left_inv := fun k _ hp ↦ by omega)
        (right_inv := fun u _ _ ↦ by omega)
        (val_eq := fun k _ hp ↦ ?_)
      · rw [Finset.mem_Icc] at hk ⊢; omega
      · rcases hp with ⟨hmod, heq⟩
        set u := (k + 2) / 5
        have hku : k = 5 * u - 2 := by omega
        have hk1 : 2 * (k * (k + 1) / 2) = k * (k + 1) := by
          rcases Int.even_or_odd k with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> ring_nf <;> omega
        have hk2 : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
          rcases Int.even_or_odd k with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> ring_nf <;> omega
        have hu1 : 2 * (u * (u + 1) / 2) = u * (u + 1) := by
          rcases Int.even_or_odd u with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rw [hc] <;> ring_nf <;> omega
        have hu2 : 2 * (u * (u - 1) / 2) = u * (u - 1) := by
          rcases Int.even_or_odd u with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rw [hc] <;> ring_nf <;> omega
        have h2eq : 2 * (1 * (k * (k + 1) / 2) + 2 * (k * (k - 1) / 2)) =
            2 * (2 + 5 * (1 + (1 * (u * (u + 1) / 2) + 14 * (u * (u - 1) / 2)))) := by
          calc 2 * (1 * (k * (k + 1) / 2) + 2 * (k * (k - 1) / 2))
              = k * (k + 1) + 2 * (k * (k - 1)) := by linarith [hk1, hk2]
            _ = 4 + 5 * (2 + 1 * (u * (u + 1)) + 14 * (u * (u - 1))) := by rw [hku]; ring
            _ = 2 * (2 + 5 * (1 + (1 * (u * (u + 1) / 2) + 14 * (u * (u - 1) / 2)))) := by
                linarith [hu1, hu2]
        rw [Nat.cast_sub hn1]
        push_cast at heq ⊢
        omega
      · have hu1 : 2 * (u * (u + 1) / 2) = u * (u + 1) := by
          rcases Int.even_or_odd u with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> ring_nf <;> omega
        have hu2 : 2 * (u * (u - 1) / 2) = u * (u - 1) := by
          rcases Int.even_or_odd u with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> ring_nf <;> omega
        have hn_sub : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := Nat.cast_sub hn1
        push_cast at hq
        rw [Finset.mem_Icc]; constructor <;>
          nlinarith [sq_nonneg u, sq_nonneg (u - 1), sq_nonneg (u + 1)]
      · constructor
        · omega
        · obtain ⟨k, hk_def⟩ : ∃ k, k = 5 * u - 2 := ⟨_, rfl⟩
          rw [← hk_def]
          have hk1 : 2 * (k * (k + 1) / 2) = k * (k + 1) := by
            rcases Int.even_or_odd k with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> ring_nf <;> omega
          have hk2 : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
            rcases Int.even_or_odd k with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> ring_nf <;> omega
          have hu1 : 2 * (u * (u + 1) / 2) = u * (u + 1) := by
            rcases Int.even_or_odd u with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> ring_nf <;> omega
          have hu2 : 2 * (u * (u - 1) / 2) = u * (u - 1) := by
            rcases Int.even_or_odd u with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> ring_nf <;> omega
          have h2eq : 2 * (1 * (k * (k + 1) / 2) + 2 * (k * (k - 1) / 2)) =
              2 * (2 + 5 * (1 + (1 * (u * (u + 1) / 2) + 14 * (u * (u - 1) / 2)))) := by
            calc 2 * (1 * (k * (k + 1) / 2) + 2 * (k * (k - 1) / 2))
                = k * (k + 1) + 2 * (k * (k - 1)) := by linarith [hk1, hk2]
              _ = 4 + 5 * (2 + 1 * (u * (u + 1)) + 14 * (u * (u - 1))) := by rw [hk_def]; ring
              _ = 2 * (2 + 5 * (1 + (1 * (u * (u + 1) / 2) + 14 * (u * (u - 1) / 2)))) := by
                  linarith [hu1, hu2]
          rw [Nat.cast_sub hn1] at hq
          push_cast at hq ⊢
          omega
      · rcases hp with ⟨hmod, _⟩
        have hku : k = 5 * ((k + 2) / 5) - 2 := by omega
        have hneg : k.negOnePow = ((k + 2) / 5).negOnePow := by
          rw [Int.negOnePow_eq_iff]; exact ⟨2 * ((k + 2) / 5) - 1, by omega⟩
        rw [hneg]; rfl
  · refine sum_ite_bij (α := ℤ) (β := ℤ) (M := ℤ)
      (toFun := fun k _ _ ↦ (-k - 1) / 5)
      (invFun := fun u _ _ ↦ -5 * u - 1)
      (to_mem := fun k hk _ ↦ ?_)
      (to_Q := fun k _ hp ↦ ?_)
      (inv_mem := fun u _ hq ↦ ?_)
      (inv_P := fun u _ hq ↦ ?_)
      (left_inv := fun k _ hp ↦ by omega)
      (right_inv := fun u _ _ ↦ by omega)
      (val_eq := fun k _ hp ↦ ?_)
    · rw [Finset.mem_Icc] at hk ⊢; omega
    · rcases hp with ⟨hmod, heq⟩
      set u := (-k - 1) / 5
      have hku : k = -5 * u - 1 := by omega
      have hk1 : 2 * (k * (k + 1) / 2) = k * (k + 1) := by
        rcases Int.even_or_odd k with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> ring_nf <;> omega
      have hk2 : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
        rcases Int.even_or_odd k with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> ring_nf <;> omega
      have hu1 : 2 * (u * (u + 1) / 2) = u * (u + 1) := by
        rcases Int.even_or_odd u with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rw [hc] <;> ring_nf <;> omega
      have hu2 : 2 * (u * (u - 1) / 2) = u * (u - 1) := by
        rcases Int.even_or_odd u with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rw [hc] <;> ring_nf <;> omega
      have h2eq : 2 * (1 * (k * (k + 1) / 2) + 2 * (k * (k - 1) / 2)) =
          2 * (2 + 5 * (11 * (u * (u + 1) / 2) + 4 * (u * (u - 1) / 2))) := by
        calc 2 * (1 * (k * (k + 1) / 2) + 2 * (k * (k - 1) / 2))
            = k * (k + 1) + 2 * (k * (k - 1)) := by linarith [hk1, hk2]
          _ = 4 + 5 * (11 * (u * (u + 1)) + 4 * (u * (u - 1))) := by rw [hku]; ring
          _ = 2 * (2 + 5 * (11 * (u * (u + 1) / 2) + 4 * (u * (u - 1) / 2))) := by
              linarith [hu1, hu2]
      omega
    · have hu1 : 2 * (u * (u + 1) / 2) = u * (u + 1) := by
        rcases Int.even_or_odd u with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> ring_nf <;> omega
      have hu2 : 2 * (u * (u - 1) / 2) = u * (u - 1) := by
        rcases Int.even_or_odd u with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> ring_nf <;> omega
      rw [Finset.mem_Icc]; constructor <;>
        nlinarith [sq_nonneg u, sq_nonneg (u - 1), sq_nonneg (u + 1)]
    · constructor
      · omega
      · obtain ⟨k, hk_def⟩ : ∃ k, k = -5 * u - 1 := ⟨_, rfl⟩
        rw [← hk_def]
        have hk1 : 2 * (k * (k + 1) / 2) = k * (k + 1) := by
          rcases Int.even_or_odd k with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> ring_nf <;> omega
        have hk2 : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
          rcases Int.even_or_odd k with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> ring_nf <;> omega
        have hu1 : 2 * (u * (u + 1) / 2) = u * (u + 1) := by
          rcases Int.even_or_odd u with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> ring_nf <;> omega
        have hu2 : 2 * (u * (u - 1) / 2) = u * (u - 1) := by
          rcases Int.even_or_odd u with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> ring_nf <;> omega
        have h2eq : 2 * (1 * (k * (k + 1) / 2) + 2 * (k * (k - 1) / 2)) =
            2 * (2 + 5 * (11 * (u * (u + 1) / 2) + 4 * (u * (u - 1) / 2))) := by
          calc 2 * (1 * (k * (k + 1) / 2) + 2 * (k * (k - 1) / 2))
              = k * (k + 1) + 2 * (k * (k - 1)) := by linarith [hk1, hk2]
            _ = 4 + 5 * (11 * (u * (u + 1)) + 4 * (u * (u - 1))) := by rw [hk_def]; ring
            _ = 2 * (2 + 5 * (11 * (u * (u + 1) / 2) + 4 * (u * (u - 1) / 2))) := by
                linarith [hu1, hu2]
        omega
    · rcases hp with ⟨hmod, _⟩
      have hku : k = -5 * ((-k - 1) / 5) - 1 := by omega
      have h1 : k.negOnePow = (((-k - 1) / 5) + 1).negOnePow := by
        rw [Int.negOnePow_eq_iff]; exact ⟨-3 * ((-k - 1) / 5) - 1, by omega⟩
      rw [h1, Int.negOnePow_add, show (1 : ℤ).negOnePow = -1 by decide, mul_neg_one,
        Units.val_neg, neg_neg]

private lemma expand_five_expand_five {R : Type*} [CommRing R] (f : R⟦X⟧) :
    expand 5 (NeZero.ne 5) (expand 5 (NeZero.ne 5) f) = expand 25 (NeZero.ne 25) f := by
  ext d
  by_cases h25 : 25 ∣ d
  · obtain ⟨k, rfl⟩ := h25
    conv_lhs => rw [show 25 * k = 5 * (5 * k) by omega, coeff_expand_mul, coeff_expand_mul]
    rw [coeff_expand_mul]
  · rw [coeff_expand_of_not_dvd 25 (NeZero.ne 25) _ h25]
    by_cases h5 : 5 ∣ d
    · obtain ⟨m, rfl⟩ := h5
      rw [coeff_expand_mul, coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ (by omega)]
    · rw [coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ h5]

/-- Ramanujan's $5$-dissection of Euler's product (`\eqref{c19}`):
$$f_1 = f_{25}\left(R(q^5) - q - q^2 R^{-1}(q^5)\right).$$ -/
theorem pentagonalSeries_five_dissection (R : Type*) [CommRing R] :
    pentagonalSeries R =
      expand 25 (NeZero.ne 25) (pentagonalSeries R) *
        (expand 5 (NeZero.ne 5) (rogersRamanujan R) - (X : R⟦X⟧) -
          (X : R⟦X⟧) ^ 2 * expand 5 (NeZero.ne 5) (rogersRamanujanInv R)) := by
  have hz : pentagonalSeries ℤ =
      expand 25 (NeZero.ne 25) (pentagonalSeries ℤ) *
        (expand 5 (NeZero.ne 5) (rogersRamanujan ℤ) - (X : ℤ⟦X⟧) -
          (X : ℤ⟦X⟧) ^ 2 * expand 5 (NeZero.ne 5) (rogersRamanujanInv ℤ)) := by
    conv_lhs =>
      rw [eq_sum_expand_dissect (NeZero.ne 5) (pentagonalSeries ℤ),
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
    rw [dissect_five_zero_pentagonal_int, dissect_five_one_pentagonal ℤ,
      dissect_five_two_pentagonal_int, dissect_five_three_pentagonal ℤ,
      dissect_five_four_pentagonal ℤ]
    simp only [pow_zero, one_mul, pow_one, map_zero, mul_zero, add_zero, map_mul, map_neg,
      expand_five_expand_five]
    ring
  have hmap := congr_arg (map (Int.castRingHom R)) hz
  have hexp_map : ∀ (k : ℕ) (hk : k ≠ 0) (f : ℤ⟦X⟧),
      map (Int.castRingHom R) (expand k hk f) = expand k hk (map (Int.castRingHom R) f) := by
    intro k hk f; ext d
    rw [coeff_map]
    by_cases hkd : k ∣ d
    · obtain ⟨m, rfl⟩ := hkd; simp [coeff_expand_mul]
    · simp [coeff_expand_of_not_dvd k hk _ hkd]
  simpa only [map_pentagonalSeries, map_rogersRamanujan, map_rogersRamanujanInv,
    map_sub, map_mul, map_pow, map_X, hexp_map] using hmap

/-! ### Ramanathan's Congruence $p_{-2}(5n + s) \equiv 0 \pmod{5}$ (`\eqref{d1}`) -/

/-- Ramanathan's congruence (`\eqref{d1}`): for all $n \ge 0$ and $s \in \{2, 3, 4\}$,
$p_{-2}(5n + s) \equiv 0 \pmod{5}$. -/
theorem ramanathan_pNegTwo_congruence (n s : ℕ) (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    5 ∣ pNegTwo (5 * n + s) := by
  rw [← ZMod.natCast_eq_zero_iff]
  set F1 := pentagonalSeries (ZMod 5)
  set F5 := expand 5 (NeZero.ne 5) F1
  set F25 := expand 25 (NeZero.ne 25) F1
  set R1 := rogersRamanujan (ZMod 5)
  set R1inv := rogersRamanujanInv (ZMod 5)
  set R5 := expand 5 (NeZero.ne 5) R1
  set R5inv := expand 5 (NeZero.ne 5) R1inv
  set P := mk fun m ↦ (pNegTwo m : ZMod 5)
  have hP_eq : P = Nat.Partition.partitionSeries (ZMod 5) ^ 2 := by
    ext m; rw [coeff_mk, coeff_partitionSeries_sq]
  have hPF1 : P * F1 ^ 2 = 1 := by
    rw [hP_eq]; exact partitionSeries_sq_mul_pentagonalSeries_sq (ZMod 5)
  have hF1_5 : F1 ^ 5 = F5 :=
    pentagonalSeries_pow_prime_zmod Nat.prime_five
  have hPF5 : P * F5 = F1 ^ 3 := by
    calc P * F5 = P * F1 ^ 5 := by rw [hF1_5]
      _ = (P * F1 ^ 2) * F1 ^ 3 := by ring
      _ = F1 ^ 3 := by rw [hPF1, one_mul]
  have hRR : R5 * R5inv = 1 := by
    rw [← map_mul, rogersRamanujan_mul_rogersRamanujanInv, map_one]
  have hcube : (R5 - (X : (ZMod 5)⟦X⟧) - (X : (ZMod 5)⟦X⟧) ^ 2 * R5inv) ^ 3 =
      expand 5 (NeZero.ne 5) (R1 ^ 3 - 3 * (X : (ZMod 5)⟦X⟧) * R1inv ^ 2) +
      (X : (ZMod 5)⟦X⟧) *
        expand 5 (NeZero.ne 5) (2 * R1 ^ 2 - (X : (ZMod 5)⟦X⟧) * R1inv ^ 3) := by
    have hpoly : (R5 - (X : (ZMod 5)⟦X⟧) - (X : (ZMod 5)⟦X⟧) ^ 2 * R5inv) ^ 3 =
        (R5 ^ 3 - 3 * (X : (ZMod 5)⟦X⟧) ^ 5 * R5inv ^ 2) +
        (X : (ZMod 5)⟦X⟧) * (2 * R5 ^ 2 - (X : (ZMod 5)⟦X⟧) ^ 5 * R5inv ^ 3) := by
      have h5 : (5 : (ZMod 5)⟦X⟧) = 0 := by
        change ((5 : ℕ) : (ZMod 5)⟦X⟧) = 0
        rw [← map_natCast C 5, ZMod.natCast_self, map_zero]
      have h3 : (-3 : (ZMod 5)⟦X⟧) = 2 := by
        change -((3 : ℕ) : (ZMod 5)⟦X⟧) = ((2 : ℕ) : (ZMod 5)⟦X⟧)
        rw [← map_natCast C 3, ← map_natCast C 2, ← map_neg]
        congr 1
      calc (R5 - (X : (ZMod 5)⟦X⟧) - (X : (ZMod 5)⟦X⟧) ^ 2 * R5inv) ^ 3
          = R5 ^ 3 - 3 * (X : (ZMod 5)⟦X⟧) ^ 5 * R5inv ^ 2 +
            (X : (ZMod 5)⟦X⟧) * (-3 * R5 ^ 2 - (X : (ZMod 5)⟦X⟧) ^ 5 * R5inv ^ 3) +
            (X : (ZMod 5)⟦X⟧) ^ 2 * (3 * R5 * (1 - R5 * R5inv)) +
            (X : (ZMod 5)⟦X⟧) ^ 3 * (6 * (R5 * R5inv) - 1) +
            (X : (ZMod 5)⟦X⟧) ^ 4 * (-3 * R5inv * (1 - R5 * R5inv)) := by ring
        _ = (R5 ^ 3 - 3 * (X : (ZMod 5)⟦X⟧) ^ 5 * R5inv ^ 2) +
            (X : (ZMod 5)⟦X⟧) * (2 * R5 ^ 2 - (X : (ZMod 5)⟦X⟧) ^ 5 * R5inv ^ 3) := by
            rw [hRR]; norm_num
            have h3R : -(3 * R5 ^ 2) = 2 * R5 ^ 2 := by rw [← neg_mul, h3]
            rw [h5, h3R]; ring
    rw [hpoly]
    simp [R5, R5inv, map_sub, map_pow, map_mul, expand_X, map_ofNat]
  have hF25_eq : F25 = expand 5 (NeZero.ne 5) F5 := (expand_five_expand_five F1).symm
  have hU : F25 ^ 3 * Ring.inverse F5 =
      expand 5 (NeZero.ne 5) (F5 ^ 3 * Ring.inverse F1) := by
    apply (isUnit_expand_pentagonalSeries (ZMod 5) (NeZero.ne 5)).mul_right_cancel
    calc F25 ^ 3 * Ring.inverse F5 * F5
        = F25 ^ 3 := by
          rw [mul_assoc, Ring.inverse_mul_cancel _ (isUnit_expand_pentagonalSeries _ _), mul_one]
      _ = expand 5 (NeZero.ne 5) (F5 ^ 3 * Ring.inverse F1 * F1) := by
          rw [mul_assoc, Ring.inverse_mul_cancel _ (isUnit_pentagonalSeries _), mul_one,
            map_pow, hF25_eq]
      _ = expand 5 (NeZero.ne 5) (F5 ^ 3 * Ring.inverse F1) * F5 := by rw [map_mul]
  have hP_series : P =
      expand 5 (NeZero.ne 5) ((F5 ^ 3 * Ring.inverse F1) *
        (R1 ^ 3 - 3 * (X : (ZMod 5)⟦X⟧) * R1inv ^ 2)) +
      (X : (ZMod 5)⟦X⟧) * expand 5 (NeZero.ne 5) ((F5 ^ 3 * Ring.inverse F1) *
        (2 * R1 ^ 2 - (X : (ZMod 5)⟦X⟧) * R1inv ^ 3)) := by
    apply (isUnit_expand_pentagonalSeries (ZMod 5) (NeZero.ne 5)).mul_right_cancel
    calc P * F5 = F1 ^ 3 := hPF5
      _ = (F25 * (R5 - (X : (ZMod 5)⟦X⟧) - (X : (ZMod 5)⟦X⟧) ^ 2 * R5inv)) ^ 3 := by
          rw [show F1 = pentagonalSeries (ZMod 5) from rfl, pentagonalSeries_five_dissection]
      _ = F25 ^ 3 * (R5 - (X : (ZMod 5)⟦X⟧) - (X : (ZMod 5)⟦X⟧) ^ 2 * R5inv) ^ 3 := by ring
      _ = F25 ^ 3 * (Ring.inverse F5 * F5) *
            (R5 - (X : (ZMod 5)⟦X⟧) - (X : (ZMod 5)⟦X⟧) ^ 2 * R5inv) ^ 3 := by
          rw [Ring.inverse_mul_cancel _ (isUnit_expand_pentagonalSeries _ _), mul_one]
      _ = (F25 ^ 3 * Ring.inverse F5) *
            (R5 - (X : (ZMod 5)⟦X⟧) - (X : (ZMod 5)⟦X⟧) ^ 2 * R5inv) ^ 3 * F5 := by ring
      _ = _ := by
          rw [hU, hcube]
          simp only [map_mul]
          ring
  have hcoeff : coeff (5 * n + s) P = (pNegTwo (5 * n + s) : ZMod 5) := coeff_mk _ _
  rw [← hcoeff, hP_series, map_add, ← pow_one (X : (ZMod 5)⟦X⟧), coeff_X_pow_mul',
    ite_eq_left_iff.mpr (fun hnot ↦ absurd (by omega : 1 ≤ 5 * n + s) hnot),
    coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ (by omega : ¬ 5 ∣ 5 * n + s),
    coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ (by omega : ¬ 5 ∣ 5 * n + s - 1),
    add_zero]

end Papers.arxiv_2503_10113
