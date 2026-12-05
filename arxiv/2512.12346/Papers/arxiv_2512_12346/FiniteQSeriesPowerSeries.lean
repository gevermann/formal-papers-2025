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

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Papers.arxiv_2512_12346.FiniteQSeries
public import Papers.arxiv_2512_12346.Partitions

import TauCeti.RingTheory.PowerSeries.PiTopology

/-!
# Formal Power Series Identities for Glaisher's q-Series

This module formalizes the finite and infinite formal power series forms in `R⟦X⟧` of
Theorem 1.8, Corollary 1.9,
and the combinatorial generating-function interpretations in Remark 2 from
George E. Andrews and Aritram Dhar, *On Glaisher's Partition Theorem* (`arXiv:2512.12346v3`).

## Main declarations

* `one_add_sum_glaisherMod_powerSeries`: finite $q$-series identity in `R⟦X⟧` for any commutative
  ring `R`.
* `summable_glaisherMod_powerSeries`, `hasSum_glaisherMod_powerSeries`,
  `one_add_tsum_glaisherMod_powerSeries`: coefficientwise summability, `HasSum`, and infinite
  $q$-series identity in `R⟦X⟧` over Hausdorff topological commutative rings `R`.
* `powerSeries_glaisherB_eq`, `powerSeries_glaisherBMod_eq`,
  `powerSeries_glaisherB_eq_one_add_tsum`, `powerSeries_glaisherB_bounded_eq`: combinatorial
  generating functions in `ℤ⟦X⟧` for `glaisherB`, `glaisherBMod`, and $m$-regular partitions
  with parts at most $m N$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_12346

open scoped PowerSeries PowerSeries.WithPiTopology

private def succSubtypeEquiv : ℕ ≃ {n : ℕ // 1 ≤ n} where
  toFun k := ⟨k + 1, by omega⟩
  invFun n := (n : ℕ) - 1
  left_inv k := by simp
  right_inv n := Subtype.ext (by
    have hn := n.2
    dsimp
    omega)

private theorem sum_Icc_one_eq_sum_range {A : Type*} [AddCommMonoid A] (f : ℕ → A) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ k ∈ Finset.range N, f (k + 1) := by
  induction N with
  | zero => simp
  | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

private theorem eq_ringInverse_invOfUnit_one {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 1) :
    PowerSeries.invOfUnit f 1 = Ring.inverse f := by
  have hmul : f * PowerSeries.invOfUnit f 1 = 1 :=
    PowerSeries.mul_invOfUnit f 1 (by simpa using hf)
  have hu : IsUnit f := PowerSeries.isUnit_iff_constantCoeff.mpr (hf.symm ▸ isUnit_one)
  calc PowerSeries.invOfUnit f 1
    _ = (Ring.inverse f * f) * PowerSeries.invOfUnit f 1 := by
      rw [Ring.inverse_mul_cancel f hu, one_mul]
    _ = Ring.inverse f * (f * PowerSeries.invOfUnit f 1) := by ring
    _ = Ring.inverse f := by rw [hmul, mul_one]

private theorem constantCoeff_qPochhammer_X {R : Type*} [CommRing R] (L : ℕ) :
    PowerSeries.constantCoeff (TauCeti.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X L) = 1 := by
  rw [TauCeti.map_qPochhammer, PowerSeries.constantCoeff_X, TauCeti.qPochhammer_zero_left]

private theorem constantCoeff_glaisherModDenom_X {R : Type*} [CommRing R] (m n j : ℕ) :
    PowerSeries.constantCoeff (glaisherModDenom (PowerSeries.X : R⟦X⟧) m n j) = 1 := by
  rw [map_glaisherModDenom, PowerSeries.constantCoeff_X, glaisherModDenom_zero_left]

/-- Formal power series identity in `R⟦X⟧` over an arbitrary commutative ring `R`: for integers
$m \ge 2$ and $N \ge 1$, the finite Glaisher $q$-series formed using `PowerSeries.invOfUnit _ 1`
equals $(X^m; X^m)_N \cdot (X; X)_{m N}^{-1}$. -/
theorem one_add_sum_glaisherMod_powerSeries (R : Type*) [CommRing R] {m N : ℕ}
    (hm : 2 ≤ m) (hN : 1 ≤ N) :
    (1 : R⟦X⟧) + ∑ n ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 (m - 1),
        (PowerSeries.X : R⟦X⟧) ^ (m * n - j) *
          PowerSeries.invOfUnit
            ((∏ r ∈ Finset.Icc 1 (m - j),
                TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ r) (PowerSeries.X ^ m) n) *
              (∏ r ∈ Finset.Icc (m - j + 1) (m - 1),
                TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ r)
                  (PowerSeries.X ^ m) (n - 1))) 1 =
      TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ m) (PowerSeries.X ^ m) N *
        PowerSeries.invOfUnit
          (TauCeti.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (m * N)) 1 := by
  have hconst := constantCoeff_qPochhammer_X (R := R) (m * N)
  have hunit : IsUnit (TauCeti.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (m * N)) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (hconst.symm ▸ isUnit_one)
  have hmain := one_add_sum_glaisherMod_mul_ringInverse (R := R⟦X⟧) hm hN hunit
  rw [← eq_ringInverse_invOfUnit_one hconst] at hmain
  refine Eq.trans ?_ hmain
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← glaisherModDenom_def, eq_ringInverse_invOfUnit_one (constantCoeff_glaisherModDenom_X m n j)]

private theorem hasProd_one_sub_X_pow_mul_succ (R : Type*) [CommRing R] [TopologicalSpace R]
    {m : ℕ} (hm : 1 ≤ m) :
    HasProd (fun k : ℕ ↦ (1 : R⟦X⟧) - ((PowerSeries.X : R⟦X⟧) ^ m) ^ (k + 1))
      (PowerSeries.mk fun d ↦
        PowerSeries.coeff d
          (TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ m) (PowerSeries.X ^ m) (d + 1))) := by
  have hF : ∀ d k : ℕ, k ∉ Finset.range (d + 1) →
      (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣
        ((1 : R⟦X⟧) - ((PowerSeries.X : R⟦X⟧) ^ m) ^ (k + 1)) - 1 := by
    intro d k hk
    rw [Finset.mem_range, not_lt] at hk
    rw [sub_sub_cancel_left, ← pow_mul, dvd_neg]
    exact pow_dvd_pow _ (le_trans (by omega : d + 1 ≤ k + 1) (Nat.le_mul_of_pos_left _ hm))
  convert PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (fun d ↦ Finset.range (d + 1)) hF using 1
  congr 1
  ext d
  rw [TauCeti.qPochhammer_def]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [mul_comm, ← pow_succ]

private theorem X_pow_dvd_qPochhammer_sub_mk {R : Type*} [CommRing R] {m d N : ℕ}
    (hm : 1 ≤ m) (hN : d + 1 ≤ N) :
    (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣
      TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ m) (PowerSeries.X ^ m) N -
        PowerSeries.mk fun k ↦
          PowerSeries.coeff k
            (TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ m) (PowerSeries.X ^ m) (k + 1)) := by
  classical
  rw [PowerSeries.X_pow_dvd_iff]
  intro k hk
  rw [map_sub, PowerSeries.coeff_mk, sub_eq_zero, TauCeti.qPochhammer_def, TauCeti.qPochhammer_def]
  have hsub : Finset.range (k + 1) ⊆ Finset.range N :=
    Finset.range_mono (by omega)
  convert PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one hsub ?_ using 2
  intro i hi
  rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range, not_lt] at hi
  rw [sub_sub_cancel_left, mul_comm, ← pow_succ, ← pow_mul, dvd_neg]
  exact pow_dvd_pow _ (le_trans (by omega : k + 1 ≤ i + 1) (Nat.le_mul_of_pos_left _ hm))

private theorem X_pow_dvd_invOfUnit_sub {R : Type*} [CommRing R] {f g : R⟦X⟧} {d : ℕ}
    (hf : PowerSeries.constantCoeff f = 1) (hg : PowerSeries.constantCoeff g = 1)
    (hdvd : (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ f - g) :
    (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣
      PowerSeries.invOfUnit f 1 - PowerSeries.invOfUnit g 1 := by
  have hdiff : PowerSeries.invOfUnit f 1 - PowerSeries.invOfUnit g 1 =
      PowerSeries.invOfUnit f 1 * PowerSeries.invOfUnit g 1 * (g - f) := by
    calc PowerSeries.invOfUnit f 1 - PowerSeries.invOfUnit g 1
      _ = PowerSeries.invOfUnit f 1 * (g * PowerSeries.invOfUnit g 1) -
          (PowerSeries.invOfUnit f 1 * f) * PowerSeries.invOfUnit g 1 := by
        rw [PowerSeries.mul_invOfUnit g 1 (by simpa using hg),
          PowerSeries.invOfUnit_mul f 1 (by simpa using hf), mul_one, one_mul]
      _ = PowerSeries.invOfUnit f 1 * PowerSeries.invOfUnit g 1 * (g - f) := by ring
  rw [hdiff, show g - f = -(f - g) by ring, mul_neg, dvd_neg]
  exact dvd_mul_of_dvd_right hdvd _

/-- Coefficientwise summability of the Glaisher formal power series over `R⟦X⟧` for any commutative
ring `R` equipped with a topology and any $m \ge 2$. -/
theorem summable_glaisherMod_powerSeries (R : Type*) [CommRing R] [TopologicalSpace R]
    {m : ℕ} (hm : 2 ≤ m) :
    Summable fun n : {n : ℕ // 1 ≤ n} ↦ ∑ j ∈ Finset.Icc 1 (m - 1),
      (PowerSeries.X : R⟦X⟧) ^ (m * (n : ℕ) - j) *
        PowerSeries.invOfUnit
          ((∏ r ∈ Finset.Icc 1 (m - j),
              TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ r)
                (PowerSeries.X ^ m) (n : ℕ)) *
            (∏ r ∈ Finset.Icc (m - j + 1) (m - 1),
              TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ r)
                (PowerSeries.X ^ m) ((n : ℕ) - 1))) 1 := by
  rw [← succSubtypeEquiv.summable_iff, PowerSeries.WithPiTopology.summable_iff_summable_coeff]
  intro d
  refine summable_of_ne_finset_zero (s := Finset.range d) fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  simp only [Function.comp_apply, succSubtypeEquiv, Equiv.coe_fn_mk, Nat.add_sub_cancel]
  rw [map_sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  have hdvd : (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣
      (PowerSeries.X : R⟦X⟧) ^ (m * (k + 1) - j) *
        PowerSeries.invOfUnit (glaisherModDenom (PowerSeries.X : R⟦X⟧) m (k + 1) j) 1 := by
    refine dvd_mul_of_dvd_left (pow_dvd_pow _ ?_) _
    have hmk : m * d + m ≤ m * (k + 1) := by
      simpa [Nat.mul_add] using Nat.mul_le_mul_left m (Nat.succ_le_succ hk)
    have hmd : d ≤ m * d := Nat.le_mul_of_pos_left d (by omega)
    omega
  exact (PowerSeries.X_pow_dvd_iff.mp hdvd) d (Nat.lt_succ_self d)

/-- Over any Hausdorff topological commutative ring `R`, the Glaisher formal power series has
unconditional sum equal to $\prod_{k \ge 0} (1 - (X^m)^{k+1}) \cdot
\left(\prod_{k \ge 0} (1 - X^{k+1})\right)^{-1} - 1$ in `R⟦X⟧`. -/
theorem hasSum_glaisherMod_powerSeries (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] {m : ℕ} (hm : 2 ≤ m) :
    HasSum
      (fun n : {n : ℕ // 1 ≤ n} ↦ ∑ j ∈ Finset.Icc 1 (m - 1),
        (PowerSeries.X : R⟦X⟧) ^ (m * (n : ℕ) - j) *
          PowerSeries.invOfUnit
            ((∏ r ∈ Finset.Icc 1 (m - j),
                TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ r)
                  (PowerSeries.X ^ m) (n : ℕ)) *
              (∏ r ∈ Finset.Icc (m - j + 1) (m - 1),
                TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ r)
                  (PowerSeries.X ^ m) ((n : ℕ) - 1))) 1)
      ((∏' k : ℕ, (1 - ((PowerSeries.X : R⟦X⟧) ^ m) ^ (k + 1))) *
        PowerSeries.invOfUnit (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (k + 1))) 1 - 1) := by
  rw [← succSubtypeEquiv.hasSum_iff, HasSum, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d
  let term : ℕ → R⟦X⟧ := fun k ↦ ∑ j ∈ Finset.Icc 1 (m - 1),
    (PowerSeries.X : R⟦X⟧) ^ (m * (k + 1) - j) *
      PowerSeries.invOfUnit
        ((∏ r ∈ Finset.Icc 1 (m - j),
            TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ r) (PowerSeries.X ^ m) (k + 1)) *
          (∏ r ∈ Finset.Icc (m - j + 1) (m - 1),
            TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ r) (PowerSeries.X ^ m) k)) 1
  have hcomp : ((fun n : {n : ℕ // 1 ≤ n} ↦ ∑ j ∈ Finset.Icc 1 (m - 1),
      (PowerSeries.X : R⟦X⟧) ^ (m * (n : ℕ) - j) *
        PowerSeries.invOfUnit
          ((∏ r ∈ Finset.Icc 1 (m - j),
              TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ r) (PowerSeries.X ^ m) (n : ℕ)) *
            (∏ r ∈ Finset.Icc (m - j + 1) (m - 1),
              TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ r)
                (PowerSeries.X ^ m) ((n : ℕ) - 1))) 1) ∘ succSubtypeEquiv) = term := by
    ext k
    simp [term, succSubtypeEquiv]
  rw [hcomp]
  let P_m : R⟦X⟧ := ∏' k : ℕ, (1 - ((PowerSeries.X : R⟦X⟧) ^ m) ^ (k + 1))
  let P_1 : R⟦X⟧ := ∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (k + 1))
  have hPm_eq : P_m = PowerSeries.mk fun k ↦
      PowerSeries.coeff k
        (TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ m) (PowerSeries.X ^ m) (k + 1)) :=
    (hasProd_one_sub_X_pow_mul_succ R (by omega)).tprod_eq
  have hP1_eq : P_1 = PowerSeries.mk fun k ↦
      PowerSeries.coeff k
        (TauCeti.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (k + 1)) := by
    simpa [pow_one] using (hasProd_one_sub_X_pow_mul_succ R (m := 1) le_rfl).tprod_eq
  have hP1_const : PowerSeries.constantCoeff P_1 = 1 := by
    rw [hP1_eq, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_qPochhammer_X]
  refine tendsto_atTop_of_eventually_const (i₀ := Finset.range (d + 1)) fun s hs ↦ ?_
  have hsum_s : PowerSeries.coeff d (∑ k ∈ s, term k) =
      PowerSeries.coeff d (∑ k ∈ Finset.range (d + 1), term k) := by
    classical
    rw [← Finset.sum_sdiff hs, map_add]
    have hzero : PowerSeries.coeff d (∑ k ∈ s \ Finset.range (d + 1), term k) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_range, not_lt] at hk
      rw [map_sum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hdvd : (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣
          (PowerSeries.X : R⟦X⟧) ^ (m * (k + 1) - j) *
            PowerSeries.invOfUnit (glaisherModDenom (PowerSeries.X : R⟦X⟧) m (k + 1) j) 1 := by
        refine dvd_mul_of_dvd_left (pow_dvd_pow _ ?_) _
        have hmk : m * (d + 1) + m ≤ m * (k + 1) := by
          simpa [Nat.mul_add] using Nat.mul_le_mul_left m (Nat.succ_le_succ hk.2)
        have hmd : d + 1 ≤ m * (d + 1) := Nat.le_mul_of_pos_left (d + 1) (by omega)
        omega
      exact (PowerSeries.X_pow_dvd_iff.mp hdvd) d (Nat.lt_succ_self d)
    rw [hzero, zero_add]
  have hrange : ∑ k ∈ Finset.range (d + 1), term k =
      TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ m) (PowerSeries.X ^ m) (d + 1) *
        PowerSeries.invOfUnit
          (TauCeti.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (m * (d + 1))) 1 - 1 := by
    have hfin := one_add_sum_glaisherMod_powerSeries R hm (N := d + 1) (by omega)
    have hsum_eq : ∑ k ∈ Finset.range (d + 1), term k =
        ∑ n ∈ Finset.Icc 1 (d + 1), ∑ j ∈ Finset.Icc 1 (m - 1),
          (PowerSeries.X : R⟦X⟧) ^ (m * n - j) *
            PowerSeries.invOfUnit
              ((∏ r ∈ Finset.Icc 1 (m - j),
                  TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ r) (PowerSeries.X ^ m) n) *
                (∏ r ∈ Finset.Icc (m - j + 1) (m - 1),
                  TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ r)
                    (PowerSeries.X ^ m) (n - 1))) 1 := by
      rw [sum_Icc_one_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [term]
    rw [hsum_eq]
    linear_combination hfin
  rw [hsum_s, hrange]
  have hdvd_num : (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣
      TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ m) (PowerSeries.X ^ m) (d + 1) - P_m := by
    rw [hPm_eq]
    exact X_pow_dvd_qPochhammer_sub_mk (by omega) le_rfl
  have hdvd_den : (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣
      TauCeti.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (m * (d + 1)) - P_1 := by
    rw [hP1_eq]
    simpa [pow_one] using
      X_pow_dvd_qPochhammer_sub_mk (R := R) (m := 1) le_rfl
        (Nat.le_mul_of_pos_left (d + 1) (by omega))
  have hdvd_inv : (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣
      PowerSeries.invOfUnit
        (TauCeti.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (m * (d + 1))) 1 -
        PowerSeries.invOfUnit P_1 1 :=
    X_pow_dvd_invOfUnit_sub (constantCoeff_qPochhammer_X _) hP1_const hdvd_den
  have hdvd_prod : (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣
      (TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ m) (PowerSeries.X ^ m) (d + 1) *
        PowerSeries.invOfUnit
          (TauCeti.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (m * (d + 1))) 1 - 1) -
      (P_m * PowerSeries.invOfUnit P_1 1 - 1) := by
    have hsplit_diff :
        (TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ m) (PowerSeries.X ^ m) (d + 1) *
          PowerSeries.invOfUnit
            (TauCeti.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (m * (d + 1))) 1 - 1) -
        (P_m * PowerSeries.invOfUnit P_1 1 - 1) =
        (TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ m) (PowerSeries.X ^ m) (d + 1) - P_m) *
          PowerSeries.invOfUnit
            (TauCeti.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (m * (d + 1))) 1 +
        P_m * (PowerSeries.invOfUnit
          (TauCeti.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (m * (d + 1))) 1 -
          PowerSeries.invOfUnit P_1 1) := by ring
    rw [hsplit_diff]
    exact dvd_add (dvd_mul_of_dvd_left hdvd_num _) (dvd_mul_of_dvd_right hdvd_inv _)
  have hcoeff := (PowerSeries.X_pow_dvd_iff.mp hdvd_prod) d (Nat.lt_succ_self d)
  rw [map_sub, sub_eq_zero] at hcoeff
  exact hcoeff

/-- Over any Hausdorff topological commutative ring `R` and integer $m \ge 2$, one plus the
infinite Glaisher formal power series in `R⟦X⟧` equals
$\left(\prod_{k \ge 0} (1 - (X^m)^{k+1})\right) \cdot
\left(\prod_{k \ge 0} (1 - X^{k+1})\right)^{-1}$. -/
theorem one_add_tsum_glaisherMod_powerSeries (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] {m : ℕ} (hm : 2 ≤ m) :
    (1 : R⟦X⟧) + (∑' n : {n : ℕ // 1 ≤ n}, ∑ j ∈ Finset.Icc 1 (m - 1),
        (PowerSeries.X : R⟦X⟧) ^ (m * (n : ℕ) - j) *
          PowerSeries.invOfUnit
            ((∏ r ∈ Finset.Icc 1 (m - j),
                TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ r)
                  (PowerSeries.X ^ m) (n : ℕ)) *
              (∏ r ∈ Finset.Icc (m - j + 1) (m - 1),
                TauCeti.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ r)
                  (PowerSeries.X ^ m) ((n : ℕ) - 1))) 1) =
      (∏' k : ℕ, (1 - ((PowerSeries.X : R⟦X⟧) ^ m) ^ (k + 1))) *
        PowerSeries.invOfUnit (∏' k : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (k + 1))) 1 := by
  rw [(hasSum_glaisherMod_powerSeries R hm).tsum_eq]
  ring

/-! ### Combinatorial generating functions in `ℤ⟦X⟧` -/

section

open Finset

private theorem tsum_one_geom_mul_one_sub_X_pow (a : ℕ) :
    ((1 : ℤ⟦X⟧) + ∑' c : ℕ, (1 : ℤ) • (PowerSeries.X : ℤ⟦X⟧) ^ ((a + 1) * (c + 1))) *
      (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (a + 1)) = 1 := by
  have hsm : Summable fun c : ℕ ↦ ((PowerSeries.X : ℤ⟦X⟧) ^ (a + 1)) ^ c :=
    PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero (by simp)
  have hsum : (1 : ℤ⟦X⟧) + ∑' c : ℕ, (1 : ℤ) • (PowerSeries.X : ℤ⟦X⟧) ^ ((a + 1) * (c + 1)) =
      ∑' c : ℕ, ((PowerSeries.X : ℤ⟦X⟧) ^ (a + 1)) ^ c := by
    rw [hsm.tsum_eq_zero_add]
    simp only [pow_zero, one_smul, pow_mul]
  rw [hsum]
  exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)

private theorem prod_Icc_one_eq_prod_range {M : Type*} [CommMonoid M] (f : ℕ → M) (K : ℕ) :
    ∏ r ∈ Finset.Icc 1 K, f r = ∏ k ∈ Finset.range K, f (k + 1) := by
  induction K with
  | zero => simp
  | succ k ih => rw [Finset.prod_Icc_succ_top (by omega), Finset.prod_range_succ, ih]

private theorem prod_range_mul_not_dvd {R : Type*} [CommRing R] (q : R) {m : ℕ} (hm : 1 ≤ m)
    (n : ℕ) :
    (∏ i ∈ Finset.range (m * n),
        if ¬ m ∣ i + 1 then (1 - q ^ (i + 1)) else (1 : R)) =
      ∏ r ∈ Finset.Icc 1 (m - 1), TauCeti.qPochhammer (q ^ r) (q ^ m) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.prod_range_add, ih]
    have hblock :
        (∏ k ∈ Finset.range m,
            if ¬ m ∣ m * n + k + 1 then (1 - q ^ (m * n + k + 1)) else (1 : R)) =
          ∏ r ∈ Finset.Icc 1 (m - 1), (1 - q ^ r * (q ^ m) ^ n) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs =>
        arg 1
        rw [hm_eq]
      rw [Finset.prod_range_succ]
      have hdvd_top : m ∣ m * n + (m - 1) + 1 := by
        rw [show m * n + (m - 1) + 1 = m * (n + 1) by
          rw [Nat.mul_add, Nat.mul_one]
          omega]
        exact dvd_mul_right m (n + 1)
      simp only [hdvd_top, not_true_eq_false, ↓reduceIte, mul_one,
        prod_Icc_one_eq_prod_range]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hndvd : ¬ m ∣ m * n + k + 1 := by
        rw [Nat.dvd_iff_mod_eq_zero, add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        omega
      simp only [hndvd, not_false_eq_true, ↓reduceIte]
      congr 1
      rw [add_assoc, add_comm (m * n) (k + 1), pow_add, pow_mul]
    rw [hblock, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [← TauCeti.qPochhammer_succ]

private theorem glaisherModDenom_eq_prod_range {R : Type*} [CommRing R] (q : R) {m n j : ℕ}
    (hm : 2 ≤ m) (hn : 1 ≤ n) (hj₁ : 1 ≤ j) (hj₂ : j ≤ m - 1) :
    glaisherModDenom q m n j =
      ∏ i ∈ Finset.range (m * n - j),
        if ¬ m ∣ i + 1 then (1 - q ^ (i + 1)) else (1 : R) := by
  suffices h : ∀ k ≤ m - 1,
      glaisherModDenom q m n (m - k) =
        ∏ i ∈ Finset.range (m * n - (m - k)),
          if ¬ m ∣ i + 1 then (1 - q ^ (i + 1)) else (1 : R) by
    have hkm : m - j ≤ m - 1 := by omega
    have hmj : m - (m - j) = j := by omega
    simpa [hmj] using h (m - j) hkm
  intro k hk
  induction k with
  | zero =>
    rw [Nat.sub_zero, glaisherModDenom_self]
    have hmn : m * n - m = m * (n - 1) := by
      have : m * n = m * (n - 1) + m := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
      omega
    rw [hmn, prod_range_mul_not_dvd q (by omega) (n - 1)]
  | succ k ih =>
    have hk' : k ≤ m - 1 := by omega
    have ih' := ih hk'
    set j' := m - (k + 1)
    have hj'₁ : 1 ≤ j' := by omega
    have hj'₂ : j' ≤ m - 1 := by omega
    have hj'_succ : j' + 1 = m - k := by omega
    have hle : j' + 1 ≤ m * n := le_trans (by omega : j' + 1 ≤ m) (Nat.le_mul_of_pos_right m hn)
    have hsub_eq : m * n - j' = (m * n - (m - k)) + 1 := by omega
    rw [glaisherModDenom_step q hn hj'₁ hj'₂, hj'_succ, ih', hsub_eq, Finset.prod_range_succ]
    congr 1
    rw [← hsub_eq]
    have hndvd : ¬ m ∣ m * n - j' := by
      have hdecomp : m * n - j' = m * (n - 1) + (m - j') := by
        have : m * n = m * (n - 1) + m := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
        omega
      rw [hdecomp, Nat.dvd_iff_mod_eq_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      omega
    simp [hndvd]

private theorem powerSeriesMk_restricted_not_dvd_le_eq_invOfUnit {m n j : ℕ}
    (hm : 2 ≤ m) (hn : 1 ≤ n) (hj₁ : 1 ≤ j) (hj₂ : j ≤ m - 1) :
    (PowerSeries.mk fun k ↦
        (#(Nat.Partition.restricted k fun x ↦ ¬ m ∣ x ∧ x ≤ m * n - j) : ℤ)) =
      PowerSeries.invOfUnit (glaisherModDenom (PowerSeries.X : ℤ⟦X⟧) m n j) 1 := by
  let f : ℕ → ℕ → ℤ := fun i _ ↦ if ¬ m ∣ i ∧ i ≤ m * n - j then 1 else 0
  have hgen : (PowerSeries.mk fun k ↦
      (#(Nat.Partition.restricted k fun x ↦ ¬ m ∣ x ∧ x ≤ m * n - j) : ℤ)) =
      Nat.Partition.genFun f := by
    ext k
    simp only [PowerSeries.coeff_mk, Nat.Partition.coeff_genFun, Nat.Partition.restricted,
      Finset.card_filter, Finsupp.prod, Multiset.toFinsupp_support, Multiset.toFinsupp_apply]
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [f, Finset.prod_boole]
  let g : ℕ → ℤ⟦X⟧ := fun i ↦
    1 + ∑' c : ℕ, f (i + 1) (c + 1) • (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * (c + 1))
  have htprod : Nat.Partition.genFun f = ∏ i ∈ Finset.range (m * n - j), g i := by
    rw [Nat.Partition.genFun_eq_tprod]
    refine tprod_eq_prod (s := Finset.range (m * n - j)) fun i hi ↦ ?_
    rw [Finset.mem_range, not_lt] at hi
    have hf0 : ∀ c, f (i + 1) (c + 1) = 0 := fun c ↦ by
      have hnot : ¬ i + 1 ≤ m * n - j := by omega
      simp [f, hnot]
    simp [hf0, PowerSeries.smul_eq_C_mul]
  have hmul : Nat.Partition.genFun f * glaisherModDenom (PowerSeries.X : ℤ⟦X⟧) m n j = 1 := by
    rw [htprod, glaisherModDenom_eq_prod_range _ hm hn hj₁ hj₂, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hle : i + 1 ≤ m * n - j := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    by_cases hdvd : m ∣ i + 1
    · have hf0 : ∀ c, f (i + 1) (c + 1) = 0 := fun c ↦ by simp [f, hdvd]
      simp [g, hf0, hdvd]
    · have hf1 : ∀ c, f (i + 1) (c + 1) = 1 := fun c ↦ by simp [f, hdvd, hle]
      simp only [g, hf1, hdvd, not_false_eq_true, ↓reduceIte]
      exact tsum_one_geom_mul_one_sub_X_pow i
  have hconst := constantCoeff_glaisherModDenom_X (R := ℤ) m n j
  calc (PowerSeries.mk fun k ↦
        (#(Nat.Partition.restricted k fun x ↦ ¬ m ∣ x ∧ x ≤ m * n - j) : ℤ))
    _ = Nat.Partition.genFun f := hgen
    _ = Nat.Partition.genFun f *
        (glaisherModDenom (PowerSeries.X : ℤ⟦X⟧) m n j *
          PowerSeries.invOfUnit (glaisherModDenom (PowerSeries.X : ℤ⟦X⟧) m n j) 1) := by
      rw [PowerSeries.mul_invOfUnit _ 1 (by simpa using hconst), mul_one]
    _ = (Nat.Partition.genFun f * glaisherModDenom (PowerSeries.X : ℤ⟦X⟧) m n j) *
        PowerSeries.invOfUnit (glaisherModDenom (PowerSeries.X : ℤ⟦X⟧) m n j) 1 := by ring
    _ = PowerSeries.invOfUnit (glaisherModDenom (PowerSeries.X : ℤ⟦X⟧) m n j) 1 := by
      rw [hmul, one_mul]

private theorem card_largestPart_peel {d L : ℕ} (hL₁ : 1 ≤ L) (hLd : L ≤ d)
    (S : Finset d.Partition) (T : Finset (d - L).Partition)
    (hfwd : ∀ (p : d.Partition) (h : L ∈ p.parts),
      p ∈ S → p.largestPart = L → Nat.Partition.partitionWithPartEquiv hL₁ hLd ⟨p, h⟩ ∈ T)
    (hbwd : ∀ q ∈ T, (∀ x ∈ q.parts, x ≤ L) ∧
      ((Nat.Partition.partitionWithPartEquiv hL₁ hLd).symm q).1 ∈ S) :
    #(S.filter fun p ↦ p.largestPart = L) = #T := by
  let e := Nat.Partition.partitionWithPartEquiv (n := d) (a := L) hL₁ hLd
  have hmem : ∀ p ∈ S.filter (fun p ↦ p.largestPart = L), L ∈ p.parts := fun p hp ↦ by
    rw [← (Finset.mem_filter.mp hp).2]
    exact Nat.Partition.largestPart_mem_parts (lt_of_lt_of_le hL₁ hLd) p
  refine Finset.card_bij' (fun p hp ↦ e ⟨p, hmem p hp⟩) (fun q _ ↦ (e.symm q).1) ?_ ?_ ?_ ?_
  · intro p hp
    exact hfwd p (hmem p hp) (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
  · intro q hq
    obtain ⟨hq_le, hqS⟩ := hbwd q hq
    refine Finset.mem_filter.mpr ⟨hqS, ?_⟩
    rw [Nat.Partition.largestPart_eq_iff hL₁,
      show (e.symm q).1.parts = L ::ₘ q.parts by simp [e]]
    exact ⟨Multiset.mem_cons_self _ _,
      fun x hx ↦ (Multiset.mem_cons.mp hx).elim (fun h ↦ h.le) (hq_le x)⟩
  · intro p hp
    exact congrArg Subtype.val (e.symm_apply_apply ⟨p, hmem p hp⟩)
  · intro q _
    exact e.apply_symm_apply q

private theorem card_restricted_filter_largestPart_eq_coeff {m n j d : ℕ}
    (hm : 2 ≤ m) (hn : 1 ≤ n) (hj₁ : 1 ≤ j) (hj₂ : j ≤ m - 1) :
    (#((Nat.Partition.restricted d (¬ m ∣ ·)).filter fun p ↦ p.largestPart = m * n - j) : ℤ) =
      PowerSeries.coeff d ((PowerSeries.X : ℤ⟦X⟧) ^ (m * n - j) *
        PowerSeries.invOfUnit (glaisherModDenom (PowerSeries.X : ℤ⟦X⟧) m n j) 1) := by
  rw [← powerSeriesMk_restricted_not_dvd_le_eq_invOfUnit hm hn hj₁ hj₂,
    PowerSeries.coeff_X_pow_mul']
  by_cases hle : m * n - j ≤ d
  · simp only [hle, ↓reduceIte, PowerSeries.coeff_mk]
    have hL₁ : 1 ≤ m * n - j := by
      have h2 : m ≤ m * n := Nat.le_mul_of_pos_right m hn
      omega
    have hndvd : ¬ m ∣ m * n - j := by
      have hdecomp : m * n - j = m * (n - 1) + (m - j) := by
        have : m * n = m * (n - 1) + m := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
        omega
      rw [hdecomp, Nat.dvd_iff_mod_eq_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      omega
    congr 1
    refine card_largestPart_peel hL₁ hle _ _ (fun p h hp hlp ↦ ?_) (fun q hq ↦ ?_)
    · simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      intro x hx
      rw [Nat.Partition.partitionWithPartEquiv_apply_parts] at hx
      have hx' := Multiset.mem_of_mem_erase hx
      exact ⟨hp x hx', (Nat.Partition.le_largestPart_of_mem hx').trans hlp.le⟩
    · simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      refine ⟨fun x hx ↦ (hq x hx).2, fun x hx ↦ ?_⟩
      rw [Nat.Partition.partitionWithPartEquiv_symm_apply_parts] at hx
      exact (Multiset.mem_cons.mp hx).elim (fun h ↦ h ▸ hndvd) fun hx' ↦ (hq x hx').1
  · simp only [hle, ↓reduceIte, Nat.cast_eq_zero, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have hlp_le := Nat.Partition.largestPart_le p
    have hlp_eq := (Finset.mem_filter.mp hp).2
    omega

private theorem hasSum_glaisherBMod_powerSeries {m j : ℕ} (hm : 2 ≤ m) (hj₁ : 1 ≤ j)
    (hj₂ : j ≤ m - 1) :
    HasSum
      (fun n : {n : ℕ // 1 ≤ n} ↦ (PowerSeries.X : ℤ⟦X⟧) ^ (m * (n : ℕ) - j) *
        PowerSeries.invOfUnit (glaisherModDenom (PowerSeries.X : ℤ⟦X⟧) m (n : ℕ) j) 1)
      (PowerSeries.mk fun d ↦ (glaisherBMod m (m - j) d : ℤ)) := by
  rw [← succSubtypeEquiv.hasSum_iff, HasSum, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d
  refine tendsto_atTop_of_eventually_const (i₀ := Finset.range d) fun s hs ↦ ?_
  have hsum_s : PowerSeries.coeff d
      (∑ k ∈ s, (PowerSeries.X : ℤ⟦X⟧) ^ (m * (k + 1) - j) *
        PowerSeries.invOfUnit (glaisherModDenom (PowerSeries.X : ℤ⟦X⟧) m (k + 1) j) 1) =
      ∑ k ∈ Finset.range d, PowerSeries.coeff d
        ((PowerSeries.X : ℤ⟦X⟧) ^ (m * (k + 1) - j) *
          PowerSeries.invOfUnit (glaisherModDenom (PowerSeries.X : ℤ⟦X⟧) m (k + 1) j) 1) := by
    classical
    rw [← Finset.sum_sdiff hs, map_add]
    have hzero : PowerSeries.coeff d
        (∑ k ∈ s \ Finset.range d, (PowerSeries.X : ℤ⟦X⟧) ^ (m * (k + 1) - j) *
          PowerSeries.invOfUnit (glaisherModDenom (PowerSeries.X : ℤ⟦X⟧) m (k + 1) j) 1) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_range, not_lt] at hk
      have hdvd : (PowerSeries.X : ℤ⟦X⟧) ^ (d + 1) ∣
          (PowerSeries.X : ℤ⟦X⟧) ^ (m * (k + 1) - j) *
            PowerSeries.invOfUnit (glaisherModDenom (PowerSeries.X : ℤ⟦X⟧) m (k + 1) j) 1 := by
        refine dvd_mul_of_dvd_left (pow_dvd_pow _ ?_) _
        have hmk : m * d + m ≤ m * (k + 1) := by
          simpa [Nat.mul_add] using Nat.mul_le_mul_left m (Nat.succ_le_succ hk.2)
        have hmd : d ≤ m * d := Nat.le_mul_of_pos_left d (by omega)
        omega
      exact (PowerSeries.X_pow_dvd_iff.mp hdvd) d (Nat.lt_succ_self d)
    rw [hzero, zero_add, map_sum]
  have hcomp : ((fun n : {n : ℕ // 1 ≤ n} ↦ (PowerSeries.X : ℤ⟦X⟧) ^ (m * (n : ℕ) - j) *
      PowerSeries.invOfUnit (glaisherModDenom (PowerSeries.X : ℤ⟦X⟧) m (n : ℕ) j) 1) ∘
        succSubtypeEquiv) =
      fun k : ℕ ↦ (PowerSeries.X : ℤ⟦X⟧) ^ (m * (k + 1) - j) *
        PowerSeries.invOfUnit (glaisherModDenom (PowerSeries.X : ℤ⟦X⟧) m (k + 1) j) 1 := by
    ext k
    simp [succSubtypeEquiv]
  rw [hcomp, hsum_s,
    ← sum_Icc_one_eq_sum_range (fun n ↦ PowerSeries.coeff d ((PowerSeries.X : ℤ⟦X⟧) ^ (m * n - j) *
      PowerSeries.invOfUnit (glaisherModDenom (PowerSeries.X : ℤ⟦X⟧) m n j) 1)) d,
    PowerSeries.coeff_mk]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [glaisherBMod_def]
    have hmaps : ∀ p ∈ glaisherBModFinset m (m - j) d,
        p.largestPart / m + 1 ∈ Finset.Icc 1 d := fun p _ ↦ by
      refine Finset.mem_Icc.mpr ⟨Nat.succ_pos _, ?_⟩
      have hlp := Nat.Partition.largestPart_le p
      have hdiv_le : m * (p.largestPart / m) ≤ d := (Nat.mul_div_le p.largestPart m).trans hlp
      have h2_le : 2 * (p.largestPart / m) ≤ m * (p.largestPart / m) :=
        Nat.mul_le_mul_right _ hm
      omega
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    have hfib : ((glaisherBModFinset m (m - j) d).filter fun p ↦ p.largestPart / m + 1 = n) =
        (Nat.Partition.restricted d (¬ m ∣ ·)).filter fun p ↦ p.largestPart = m * n - j := by
      ext p
      simp only [Finset.mem_filter, mem_glaisherBModFinset, Nat.Partition.restricted,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hnd, _, hmod⟩, hdiv⟩
        have hda := Nat.div_add_mod p.largestPart m
        have hmn : m * n = m * (p.largestPart / m) + m := by
          rw [← hdiv, Nat.mul_add, Nat.mul_one]
        exact ⟨hnd, by omega⟩
      · rintro ⟨hnd, hlp⟩
        have hdecomp : m * n - j = m * (n - 1) + (m - j) := by
          have : m * n = m * (n - 1) + m := by
            conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
          omega
        have hpne : p.parts ≠ 0 := by
          intro h0
          have hsum := p.parts_sum
          rw [h0, Multiset.sum_zero] at hsum
          omega
        refine ⟨⟨hnd, hpne, ?_⟩, ?_⟩
        · rw [hlp, hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        · rw [hlp, hdecomp, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]
          omega
    rw [hfib, card_restricted_filter_largestPart_eq_coeff hm hn.1 hj₁ hj₂]

/-- Formal power series generating function for `glaisherBMod m (m - j)` in `ℤ⟦X⟧`, for integers
$m \ge 2$ and $1 \le j \le m - 1$. -/
theorem powerSeries_glaisherBMod_eq {m j : ℕ} (hm : 2 ≤ m) (hj₁ : 1 ≤ j) (hj₂ : j ≤ m - 1) :
    (PowerSeries.mk fun d ↦ (glaisherBMod m (m - j) d : ℤ)) =
      ∑' n : {n : ℕ // 1 ≤ n}, (PowerSeries.X : ℤ⟦X⟧) ^ (m * (n : ℕ) - j) *
        PowerSeries.invOfUnit (glaisherModDenom (PowerSeries.X : ℤ⟦X⟧) m (n : ℕ) j) 1 :=
  (hasSum_glaisherBMod_powerSeries hm hj₁ hj₂).tsum_eq.symm

/-- Formal power series generating function for `glaisherB m` in `ℤ⟦X⟧` expressed as one plus the
infinite Glaisher $q$-series over $n \ge 1$ and $1 \le j \le m - 1$. -/
theorem powerSeries_glaisherB_eq_one_add_tsum {m : ℕ} (hm : 2 ≤ m) :
    (PowerSeries.mk fun n ↦ (glaisherB m n : ℤ)) =
      (1 : ℤ⟦X⟧) + ∑' n : {n : ℕ // 1 ≤ n}, ∑ j ∈ Finset.Icc 1 (m - 1),
        (PowerSeries.X : ℤ⟦X⟧) ^ (m * (n : ℕ) - j) *
          PowerSeries.invOfUnit (glaisherModDenom (PowerSeries.X : ℤ⟦X⟧) m (n : ℕ) j) 1 := by
  have hsum : HasSum
      (fun n : {n : ℕ // 1 ≤ n} ↦ ∑ j ∈ Finset.Icc 1 (m - 1),
        (PowerSeries.X : ℤ⟦X⟧) ^ (m * (n : ℕ) - j) *
          PowerSeries.invOfUnit (glaisherModDenom (PowerSeries.X : ℤ⟦X⟧) m (n : ℕ) j) 1)
      (∑ j ∈ Finset.Icc 1 (m - 1), PowerSeries.mk fun d ↦ (glaisherBMod m (m - j) d : ℤ)) :=
    hasSum_sum fun j hj ↦
      hasSum_glaisherBMod_powerSeries hm (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
  rw [hsum.tsum_eq]
  ext d
  rw [map_add, map_sum, PowerSeries.coeff_mk]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [PowerSeries.coeff_one]
    split_ifs with h0
    · omega
    · rw [zero_add]
      simp_rw [PowerSeries.coeff_mk]
      have hreindex :
          (∑ j ∈ Finset.Icc 1 (m - 1), (glaisherBMod m (m - j) d : ℤ)) =
            ∑ j ∈ Finset.Icc 1 (m - 1), (glaisherBMod m j d : ℤ) := by
        refine Finset.sum_bij' (fun j _ ↦ m - j) (fun j _ ↦ m - j)
          (fun j hj ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).2; omega,
            by have := (Finset.mem_Icc.mp hj).1; omega⟩)
          (fun j hj ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).2; omega,
            by have := (Finset.mem_Icc.mp hj).1; omega⟩)
          (fun j hj ↦ by have := (Finset.mem_Icc.mp hj).2; omega)
          (fun j hj ↦ by have := (Finset.mem_Icc.mp hj).2; omega)
          fun _ _ ↦ rfl
      rw [hreindex, ← Nat.cast_sum, ← glaisherB_eq_sum_glaisherBMod hm hd]

/-- Formal power series generating function for `glaisherB m` in `ℤ⟦X⟧` as the Euler product
$\left(\prod_{k \ge 0} (1 - (X^m)^{k+1})\right) \cdot
\left(\prod_{k \ge 0} (1 - X^{k+1})\right)^{-1}$. -/
theorem powerSeries_glaisherB_eq {m : ℕ} (hm : 2 ≤ m) :
    (PowerSeries.mk fun n ↦ (glaisherB m n : ℤ)) =
      (∏' k : ℕ, (1 - ((PowerSeries.X : ℤ⟦X⟧) ^ m) ^ (k + 1))) *
        PowerSeries.invOfUnit (∏' k : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (k + 1))) 1 := by
  rw [powerSeries_glaisherB_eq_one_add_tsum hm]
  exact one_add_tsum_glaisherMod_powerSeries ℤ hm

/-- Formal power series generating function in `ℤ⟦X⟧` for $m$-regular partitions with all parts
at most $m N$ ($m \ge 2$, $N \ge 1$). -/
theorem powerSeries_glaisherB_bounded_eq {m N : ℕ} (hm : 2 ≤ m) (hN : 1 ≤ N) :
    (PowerSeries.mk fun d ↦
        (#((Nat.Partition.restricted d (¬ m ∣ ·)).filter
          fun p ↦ ∀ x ∈ p.parts, x ≤ m * N) : ℤ)) =
      (1 : ℤ⟦X⟧) + ∑ n ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 (m - 1),
        (PowerSeries.X : ℤ⟦X⟧) ^ (m * n - j) *
          PowerSeries.invOfUnit (glaisherModDenom (PowerSeries.X : ℤ⟦X⟧) m n j) 1 := by
  classical
  induction N, hN using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    ext d
    rw [map_add, PowerSeries.coeff_mk, map_sum]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have h0 : (Nat.Partition.restricted 0 (¬ m ∣ ·)).filter
          (fun p ↦ ∀ x ∈ p.parts, x ≤ m * 1) = Finset.univ := by
        ext p
        simp [Nat.Partition.restricted]
      have hc0 : ∑ j ∈ Finset.Icc 1 (m - 1), PowerSeries.coeff 0
          ((PowerSeries.X : ℤ⟦X⟧) ^ (m * 1 - j) *
            PowerSeries.invOfUnit (glaisherModDenom (PowerSeries.X : ℤ⟦X⟧) m 1 j) 1) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        have hdvd : (PowerSeries.X : ℤ⟦X⟧) ^ 1 ∣
            (PowerSeries.X : ℤ⟦X⟧) ^ (m * 1 - j) *
              PowerSeries.invOfUnit (glaisherModDenom (PowerSeries.X : ℤ⟦X⟧) m 1 j) 1 :=
          dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
        exact (PowerSeries.X_pow_dvd_iff.mp hdvd) 0 Nat.zero_lt_one
      rw [h0, Finset.card_univ, Fintype.card_unique, Nat.cast_one, PowerSeries.coeff_one,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hc0, add_zero]
    · rw [PowerSeries.coeff_one]
      split_ifs with h0
      · omega
      · rw [zero_add]
        let S := (Nat.Partition.restricted d (¬ m ∣ ·)).filter
          fun p ↦ ∀ x ∈ p.parts, x ≤ m * 1
        have hmaps : ∀ p ∈ S, m - p.largestPart ∈ Finset.Icc 1 (m - 1) := fun p hp ↦ by
          simp only [S, Finset.mem_filter, Nat.Partition.restricted, Finset.mem_univ,
            true_and] at hp
          have hmem := Nat.Partition.largestPart_mem_parts hd p
          have hnd := hp.1 _ hmem
          have hle := hp.2 _ hmem
          have hpos := Nat.Partition.largestPart_pos hd p
          have hne : p.largestPart ≠ m := fun h ↦ hnd (by rw [h])
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rw [show #S = ∑ j ∈ Finset.Icc 1 (m - 1), #(S.filter fun p ↦ m - p.largestPart = j)
          from Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        have hfib : (S.filter fun p ↦ m - p.largestPart = j) =
            (Nat.Partition.restricted d (¬ m ∣ ·)).filter
              fun p ↦ p.largestPart = m * 1 - j := by
          ext p
          simp only [S, Finset.mem_filter, Nat.Partition.restricted, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨hnd, hle⟩, rfl⟩
            have hlp := hle _ (Nat.Partition.largestPart_mem_parts hd p)
            exact ⟨hnd, by omega⟩
          · rintro ⟨hnd, hlp⟩
            have hle : ∀ x ∈ p.parts, x ≤ m * 1 := fun x hx ↦ by
              have := Nat.Partition.le_largestPart_of_mem hx
              omega
            exact ⟨⟨hnd, hle⟩, by omega⟩
        rw [hfib, card_restricted_filter_largestPart_eq_coeff hm le_rfl hj.1 hj.2]
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ← add_assoc, ← ih]
    ext d
    rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, map_sum]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have h0 : ∀ n, ((Nat.Partition.restricted 0 (¬ m ∣ ·)).filter
          fun p ↦ ∀ x ∈ p.parts, x ≤ m * n) = Finset.univ := fun n ↦ by
        ext p
        simp [Nat.Partition.restricted]
      have hc0 : ∑ j ∈ Finset.Icc 1 (m - 1), PowerSeries.coeff 0
          ((PowerSeries.X : ℤ⟦X⟧) ^ (m * (k + 1) - j) *
            PowerSeries.invOfUnit (glaisherModDenom (PowerSeries.X : ℤ⟦X⟧) m (k + 1) j) 1) =
          0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        have hpos : 1 ≤ m * (k + 1) - j := by
          have h2 : m ≤ m * (k + 1) := Nat.le_mul_of_pos_right m (Nat.succ_pos k)
          omega
        have hdvd : (PowerSeries.X : ℤ⟦X⟧) ^ 1 ∣
            (PowerSeries.X : ℤ⟦X⟧) ^ (m * (k + 1) - j) *
              PowerSeries.invOfUnit
                (glaisherModDenom (PowerSeries.X : ℤ⟦X⟧) m (k + 1) j) 1 :=
          dvd_mul_of_dvd_left (pow_dvd_pow _ hpos) _
        exact (PowerSeries.X_pow_dvd_iff.mp hdvd) 0 Nat.zero_lt_one
      rw [h0 (k + 1), h0 k, hc0, add_zero]
    · let S₁ := (Nat.Partition.restricted d (¬ m ∣ ·)).filter
        fun p ↦ ∀ x ∈ p.parts, x ≤ m * (k + 1)
      let S₀ := (Nat.Partition.restricted d (¬ m ∣ ·)).filter
        fun p ↦ ∀ x ∈ p.parts, x ≤ m * k
      have hsplit : #S₁ = #(S₁.filter fun p ↦ p.largestPart ≤ m * k) +
          #(S₁.filter fun p ↦ ¬ p.largestPart ≤ m * k) :=
        (Finset.card_filter_add_card_filter_not (s := S₁)
          (p := fun p ↦ p.largestPart ≤ m * k)).symm
      have hle_eq : (S₁.filter fun p ↦ p.largestPart ≤ m * k) = S₀ := by
        ext p
        simp only [S₁, S₀, Finset.mem_filter, Nat.Partition.restricted, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨hnd, _⟩, hlp⟩
          exact ⟨hnd, fun x hx ↦ (Nat.Partition.le_largestPart_of_mem hx).trans hlp⟩
        · rintro ⟨hnd, hle⟩
          exact ⟨⟨hnd, fun x hx ↦ (hle x hx).trans (Nat.mul_le_mul_left m (Nat.le_succ k))⟩,
            hle _ (Nat.Partition.largestPart_mem_parts hd p)⟩
      let T := S₁.filter fun p ↦ ¬ p.largestPart ≤ m * k
      have hmaps : ∀ p ∈ T, m * (k + 1) - p.largestPart ∈ Finset.Icc 1 (m - 1) := fun p hp ↦ by
        simp only [T, S₁, Finset.mem_filter, Nat.Partition.restricted, Finset.mem_univ,
          true_and] at hp
        have hmem := Nat.Partition.largestPart_mem_parts hd p
        have hnd := hp.1.1 _ hmem
        have hle := hp.1.2 _ hmem
        have hne : p.largestPart ≠ m * (k + 1) := fun h ↦ hnd (h ▸ dvd_mul_right m (k + 1))
        have hmul_add : m * (k + 1) = m * k + m := by rw [Nat.mul_add, Nat.mul_one]
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hT : #T = ∑ j ∈ Finset.Icc 1 (m - 1),
          #(T.filter fun p ↦ m * (k + 1) - p.largestPart = j) :=
        Finset.card_eq_sum_card_fiberwise hmaps
      rw [hsplit, hle_eq, show #(S₁.filter fun p ↦ ¬ p.largestPart ≤ m * k) = #T from rfl, hT,
        Nat.cast_add, Nat.cast_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hfib : (T.filter fun p ↦ m * (k + 1) - p.largestPart = j) =
          (Nat.Partition.restricted d (¬ m ∣ ·)).filter
            fun p ↦ p.largestPart = m * (k + 1) - j := by
        ext p
        simp only [T, S₁, Finset.mem_filter, Nat.Partition.restricted, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨⟨hnd, hle⟩, _⟩, rfl⟩
          have hlp := hle _ (Nat.Partition.largestPart_mem_parts hd p)
          exact ⟨hnd, by omega⟩
        · rintro ⟨hnd, hlp⟩
          have hmul_add : m * (k + 1) = m * k + m := by rw [Nat.mul_add, Nat.mul_one]
          have hle : ∀ x ∈ p.parts, x ≤ m * (k + 1) := fun x hx ↦ by
            have := Nat.Partition.le_largestPart_of_mem hx
            omega
          exact ⟨⟨⟨hnd, hle⟩, by omega⟩, by omega⟩
      rw [hfib, card_restricted_filter_largestPart_eq_coeff hm (by omega) hj.1 hj.2]

end

end Papers.arxiv_2512_12346
