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

public import Papers.arxiv_2503_10113.FiveDissection
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rogers--Ramanujan Modular Equation and Cyclotomic Huffing Base

Formalization of the degree-$5$ modular equation for the Rogers--Ramanujan continued fraction and
the $\mathbb{Z}[\zeta_5]$ root-sum base identities for the Hirschhorn--Hunt transition matrix
$M = (m_{i,j})$.

## Main declarations

* `rogersRamanujan_modular_eq`, `rogersRamanujan_pow_ten_eq`: the degree-$5$ modular relation
  $f_1^6 = f_5^6 (R(q)^5 - 11 q - q^2 R^{-1}(q)^5)$.
* `huffingFive_xiZeta_pow`: the cyclotomic $\mathbb{Z}[\zeta_5]$ specialization of the
  Hirschhorn--Hunt huffing identity for $(q f_{25}/f_1)^i$.
-/

public section

namespace Papers.arxiv_2503_10113

open PowerSeries
open scoped PowerSeries.WithPiTopology

/-! ### Cyclotomic Ring $\mathbb{Z}[\zeta_5]$ and Algebraic 5-Root Products -/

/-- The 5th cyclotomic polynomial $\Phi_5(X) = X^4 + X^3 + X^2 + X + 1 \in \mathbb{Z}[X]$. -/
noncomputable def poly5 : Polynomial ℤ :=
  Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1

/-- The cyclotomic ring $\mathbb{Z}[\zeta_5] = \mathbb{Z}[X]/(X^4 + X^3 + X^2 + X + 1)$. -/
abbrev Zeta5 : Type := AdjoinRoot poly5

private noncomputable def zeta5 : Zeta5 := AdjoinRoot.root poly5

private lemma poly5_monic : poly5.Monic := by
  rw [poly5, add_assoc, add_assoc, add_assoc]
  refine Polynomial.monic_X_pow_add ?_
  compute_degree!

private instance instNontrivialZeta5 : Nontrivial Zeta5 := by
  refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
  change AdjoinRoot.mk poly5 1 = AdjoinRoot.mk poly5 0 at h10
  rw [← sub_eq_zero, ← map_sub (AdjoinRoot.mk poly5), AdjoinRoot.mk_eq_zero, sub_zero] at h10
  have hdeg := Polynomial.natDegree_le_of_dvd h10 one_ne_zero
  have h4 : poly5.natDegree = 4 := by rw [poly5]; compute_degree!
  simp [h4] at hdeg

private instance instModuleFreeZeta5 : Module.Free ℤ Zeta5 :=
  poly5_monic.free_adjoinRoot

instance instCharZeroZeta5 : CharZero Zeta5 where
  cast_injective m n hmn := by
    have hsub : ((m : ℤ) - (n : ℤ)) • (1 : Zeta5) = 0 := by
      rw [sub_smul, natCast_zsmul, natCast_zsmul, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one,
        hmn, sub_self]
    rcases smul_eq_zero.mp hsub with h0 | h1
    · omega
    · exact absurd h1 one_ne_zero

private lemma zeta5_sum : zeta5 ^ 4 + zeta5 ^ 3 + zeta5 ^ 2 + zeta5 + 1 = 0 := by
  have h := (AdjoinRoot.aeval_eq poly5).trans AdjoinRoot.mk_self
  change Polynomial.aeval zeta5
    (Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1) = 0 at h
  simpa only [map_add, map_pow, map_one, Polynomial.aeval_X] using h

private lemma zeta5_pow_five : zeta5 ^ 5 = 1 := by
  have h := zeta5_sum
  linear_combination (zeta5 - 1) * h

private lemma zeta5_pow_four : zeta5 ^ 4 = -zeta5 ^ 3 - zeta5 ^ 2 - zeta5 - 1 := by
  have h := zeta5_sum
  linear_combination h

private lemma zeta5_pow_mod_five (k : ℕ) : zeta5 ^ k = zeta5 ^ (k % 5) := by
  conv_lhs => rw [← Nat.div_add_mod k 5]
  rw [pow_add, pow_mul, zeta5_pow_five, one_pow, one_mul]

private lemma zeta5_sum_pow {n : ℕ} (hn : ¬ 5 ∣ n) :
    ∑ r ∈ Finset.range 5, (zeta5 ^ r) ^ n = 0 := by
  have hmod : n % 5 ≠ 0 := fun h0 ↦ hn (Nat.dvd_of_mod_eq_zero h0)
  have hlt : n % 5 < 5 := Nat.mod_lt n (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hp : ∀ r : ℕ, (zeta5 ^ r) ^ n = zeta5 ^ ((r * (n % 5)) % 5) := by
    intro r
    rw [← pow_mul, zeta5_pow_mod_five]
    congr 1
    simp [Nat.mul_mod]
  simp_rw [hp]
  set m := n % 5
  have h4 := zeta5_pow_four
  interval_cases m
  · exact absurd rfl hmod
  · linear_combination h4
  · linear_combination h4
  · linear_combination h4
  · linear_combination h4

private lemma sum_rescale_zeta5 (f : Zeta5⟦X⟧) :
    ∑ r ∈ Finset.range 5, rescale (zeta5 ^ r) f = (5 : Zeta5) • huffingFive f := by
  ext d
  rw [map_sum]
  simp only [coeff_rescale, coeff_smul, smul_eq_mul]
  by_cases hd : 5 ∣ d
  · obtain ⟨k, rfl⟩ := hd
    rw [coeff_huffingFive_five_mul]
    have h1 : ∀ r ∈ Finset.range 5, (zeta5 ^ r) ^ (5 * k) = 1 := by
      intro r _
      rw [← pow_mul, show r * (5 * k) = 5 * (r * k) by ring, pow_mul, zeta5_pow_five, one_pow]
    rw [← Finset.sum_mul, Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range]
    norm_num
  · rw [coeff_huffingFive_of_not_dvd _ hd, mul_zero, ← Finset.sum_mul, zeta5_sum_pow hd, zero_mul]

private lemma C_zeta5_pow_five : (C zeta5 : Zeta5⟦X⟧) ^ 5 = 1 := by
  rw [← map_pow C, zeta5_pow_five, map_one]

private lemma C_zeta5_pow_four :
    (C zeta5 : Zeta5⟦X⟧) ^ 4 = -C zeta5 ^ 3 - C zeta5 ^ 2 - C zeta5 - 1 := by
  rw [← map_pow C, zeta5_pow_four]; simp [map_sub, map_pow]

private lemma prod_five_quad (A₀ B₀ C₀ W : Zeta5⟦X⟧) :
    ∏ r ∈ Finset.range 5,
      (A₀ - C (zeta5 ^ r) * B₀ * W - C (zeta5 ^ (2 * r)) * C₀ * W ^ 2) =
    A₀ ^ 5 - (B₀ ^ 5 + 5 * A₀ * B₀ ^ 3 * C₀ + 5 * A₀ ^ 2 * B₀ * C₀ ^ 2) * W ^ 5 -
      C₀ ^ 5 * W ^ 10 := by
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul]
  have h0 : C (zeta5 ^ 0) = (1 : Zeta5⟦X⟧) := by simp
  have h1 : C (zeta5 ^ 1) = C zeta5 := by simp
  have h2 : C (zeta5 ^ 2) = C zeta5 ^ 2 := by rw [map_pow]
  have h3 : C (zeta5 ^ 3) = C zeta5 ^ 3 := by rw [map_pow]
  have h4 : C (zeta5 ^ 4) = C zeta5 ^ 4 := by rw [map_pow]
  have h6 : C (zeta5 ^ 6) = C zeta5 := by
    rw [zeta5_pow_mod_five]; norm_num
  have h8 : C (zeta5 ^ 8) = C zeta5 ^ 3 := by
    rw [zeta5_pow_mod_five]; norm_num
  have hz5 : (C zeta5 : Zeta5⟦X⟧) ^ 5 = 1 := C_zeta5_pow_five
  have hz6 : (C zeta5 : Zeta5⟦X⟧) ^ 6 = C zeta5 := by
    calc (C zeta5 : Zeta5⟦X⟧) ^ 6 = C zeta5 ^ 5 * C zeta5 := by ring
      _ = C zeta5 := by rw [hz5, one_mul]
  have hz7 : (C zeta5 : Zeta5⟦X⟧) ^ 7 = C zeta5 ^ 2 := by
    calc (C zeta5 : Zeta5⟦X⟧) ^ 7 = C zeta5 ^ 5 * C zeta5 ^ 2 := by ring
      _ = C zeta5 ^ 2 := by rw [hz5, one_mul]
  have hz8 : (C zeta5 : Zeta5⟦X⟧) ^ 8 = C zeta5 ^ 3 := by
    calc (C zeta5 : Zeta5⟦X⟧) ^ 8 = C zeta5 ^ 5 * C zeta5 ^ 3 := by ring
      _ = C zeta5 ^ 3 := by rw [hz5, one_mul]
  have hz9 : (C zeta5 : Zeta5⟦X⟧) ^ 9 = C zeta5 ^ 4 := by
    calc (C zeta5 : Zeta5⟦X⟧) ^ 9 = C zeta5 ^ 5 * C zeta5 ^ 4 := by ring
      _ = C zeta5 ^ 4 := by rw [hz5, one_mul]
  have hz10 : (C zeta5 : Zeta5⟦X⟧) ^ 10 = 1 := by
    calc (C zeta5 : Zeta5⟦X⟧) ^ 10 = (C zeta5 ^ 5) ^ 2 := by ring
      _ = 1 := by rw [hz5, one_pow]
  have hz11 : (C zeta5 : Zeta5⟦X⟧) ^ 11 = C zeta5 := by
    calc (C zeta5 : Zeta5⟦X⟧) ^ 11 = (C zeta5 ^ 5) ^ 2 * C zeta5 := by ring
      _ = C zeta5 := by rw [hz5, one_pow, one_mul]
  have hz12 : (C zeta5 : Zeta5⟦X⟧) ^ 12 = C zeta5 ^ 2 := by
    calc (C zeta5 : Zeta5⟦X⟧) ^ 12 = (C zeta5 ^ 5) ^ 2 * C zeta5 ^ 2 := by ring
      _ = C zeta5 ^ 2 := by rw [hz5, one_pow, one_mul]
  have hz13 : (C zeta5 : Zeta5⟦X⟧) ^ 13 = C zeta5 ^ 3 := by
    calc (C zeta5 : Zeta5⟦X⟧) ^ 13 = (C zeta5 ^ 5) ^ 2 * C zeta5 ^ 3 := by ring
      _ = C zeta5 ^ 3 := by rw [hz5, one_pow, one_mul]
  have hz4 := C_zeta5_pow_four
  rw [h0, h1, h2, h3, h4, h6, h8]
  ring_nf
  simp only [hz13, hz12, hz11, hz10, hz9, hz8, hz7, hz6, hz5, hz4]
  ring

private lemma prod_one_sub_zeta5_of_not_dvd {k : ℕ} (hk : ¬ 5 ∣ k) (Y : Zeta5⟦X⟧) :
    ∏ r ∈ Finset.range 5, (1 - C ((zeta5 ^ r) ^ k) * Y) = 1 - Y ^ 5 := by
  have hmod : k % 5 ≠ 0 := fun h0 ↦ hk (Nat.dvd_of_mod_eq_zero h0)
  have hlt : k % 5 < 5 := Nat.mod_lt k (by decide)
  have hz5 : (C zeta5 : Zeta5⟦X⟧) ^ 5 = 1 := C_zeta5_pow_five
  have hz6 : (C zeta5 : Zeta5⟦X⟧) ^ 6 = C zeta5 := by
    calc (C zeta5 : Zeta5⟦X⟧) ^ 6 = C zeta5 ^ 5 * C zeta5 := by ring
      _ = C zeta5 := by rw [hz5, one_mul]
  have hz7 : (C zeta5 : Zeta5⟦X⟧) ^ 7 = C zeta5 ^ 2 := by
    calc (C zeta5 : Zeta5⟦X⟧) ^ 7 = C zeta5 ^ 5 * C zeta5 ^ 2 := by ring
      _ = C zeta5 ^ 2 := by rw [hz5, one_mul]
  have hz8 : (C zeta5 : Zeta5⟦X⟧) ^ 8 = C zeta5 ^ 3 := by
    calc (C zeta5 : Zeta5⟦X⟧) ^ 8 = C zeta5 ^ 5 * C zeta5 ^ 3 := by ring
      _ = C zeta5 ^ 3 := by rw [hz5, one_mul]
  have hz9 : (C zeta5 : Zeta5⟦X⟧) ^ 9 = C zeta5 ^ 4 := by
    calc (C zeta5 : Zeta5⟦X⟧) ^ 9 = C zeta5 ^ 5 * C zeta5 ^ 4 := by ring
      _ = C zeta5 ^ 4 := by rw [hz5, one_mul]
  have hz10 : (C zeta5 : Zeta5⟦X⟧) ^ 10 = 1 := by
    calc (C zeta5 : Zeta5⟦X⟧) ^ 10 = (C zeta5 ^ 5) ^ 2 := by ring
      _ = 1 := by rw [hz5, one_pow]
  have hz4 := C_zeta5_pow_four
  have hp : ∀ r : ℕ, C ((zeta5 ^ r) ^ k) = C zeta5 ^ ((r * (k % 5)) % 5) := fun r ↦ by
    rw [← pow_mul, zeta5_pow_mod_five, map_pow]
    congr 1
    simp [Nat.mul_mod]
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul]
  simp_rw [hp]
  set m := k % 5
  interval_cases m
  · exact absurd rfl hmod
  · ring_nf; simp only [hz10, hz9, hz8, hz7, hz6, hz5, hz4]; ring
  · ring_nf; simp only [hz10, hz9, hz8, hz7, hz6, hz5, hz4]; ring
  · ring_nf; simp only [hz10, hz9, hz8, hz7, hz6, hz5, hz4]; ring
  · ring_nf; simp only [hz10, hz9, hz8, hz7, hz6, hz5, hz4]; ring

/-- Iterating `expand 5` twice gives `expand 25`. -/
theorem expand_five_expand_five_hh {R : Type*} [CommRing R] (f : R⟦X⟧) :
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

private lemma prod_zeta5_nonmult_tprod (hTop : TopologicalSpace Zeta5)
    (a : ℕ) (ha : a ∈ ({0, 1, 2, 3} : Finset ℕ)) :
    (∏' m : ℕ,
      (1 - C ((zeta5 ^ 0) ^ (5 * m + a + 1)) * (X : Zeta5⟦X⟧) ^ (5 * m + a + 1)) *
      (1 - C ((zeta5 ^ 1) ^ (5 * m + a + 1)) * (X : Zeta5⟦X⟧) ^ (5 * m + a + 1)) *
      (1 - C ((zeta5 ^ 2) ^ (5 * m + a + 1)) * (X : Zeta5⟦X⟧) ^ (5 * m + a + 1)) *
      (1 - C ((zeta5 ^ 3) ^ (5 * m + a + 1)) * (X : Zeta5⟦X⟧) ^ (5 * m + a + 1)) *
      (1 - C ((zeta5 ^ 4) ^ (5 * m + a + 1)) * (X : Zeta5⟦X⟧) ^ (5 * m + a + 1))) =
    ∏' m : ℕ, (1 - (X : Zeta5⟦X⟧) ^ (5 * (5 * m + a + 1))) := by
  let _ := hTop
  congr 1; funext m
  have hndvd : ¬ 5 ∣ (5 * m + a + 1) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> omega
  have hprod5 := prod_one_sub_zeta5_of_not_dvd hndvd ((X : Zeta5⟦X⟧) ^ (5 * m + a + 1))
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul] at hprod5
  rw [hprod5, ← pow_mul, mul_comm (5 * m + a + 1) 5]

private lemma prod_zeta5_mult_tprod
    (hTop : TopologicalSpace Zeta5) (hDisc : DiscreteTopology Zeta5) :
    (∏' m : ℕ,
      (1 - C ((zeta5 ^ 0) ^ (5 * m + 4 + 1)) * (X : Zeta5⟦X⟧) ^ (5 * m + 4 + 1)) *
      (1 - C ((zeta5 ^ 1) ^ (5 * m + 4 + 1)) * (X : Zeta5⟦X⟧) ^ (5 * m + 4 + 1)) *
      (1 - C ((zeta5 ^ 2) ^ (5 * m + 4 + 1)) * (X : Zeta5⟦X⟧) ^ (5 * m + 4 + 1)) *
      (1 - C ((zeta5 ^ 3) ^ (5 * m + 4 + 1)) * (X : Zeta5⟦X⟧) ^ (5 * m + 4 + 1)) *
      (1 - C ((zeta5 ^ 4) ^ (5 * m + 4 + 1)) * (X : Zeta5⟦X⟧) ^ (5 * m + 4 + 1))) =
    expand 5 (NeZero.ne 5) (pentagonalSeries Zeta5) ^ 5 := by
  let _ := hTop
  have _ := hDisc
  have hterm : ∀ m : ℕ,
      (1 - C ((zeta5 ^ 0) ^ (5 * m + 4 + 1)) * (X : Zeta5⟦X⟧) ^ (5 * m + 4 + 1)) *
      (1 - C ((zeta5 ^ 1) ^ (5 * m + 4 + 1)) * (X : Zeta5⟦X⟧) ^ (5 * m + 4 + 1)) *
      (1 - C ((zeta5 ^ 2) ^ (5 * m + 4 + 1)) * (X : Zeta5⟦X⟧) ^ (5 * m + 4 + 1)) *
      (1 - C ((zeta5 ^ 3) ^ (5 * m + 4 + 1)) * (X : Zeta5⟦X⟧) ^ (5 * m + 4 + 1)) *
      (1 - C ((zeta5 ^ 4) ^ (5 * m + 4 + 1)) * (X : Zeta5⟦X⟧) ^ (5 * m + 4 + 1)) =
      (1 - (X : Zeta5⟦X⟧) ^ (5 * (m + 1))) ^ 5 := by
    intro m
    have h5m : 5 * m + 4 + 1 = 5 * (m + 1) := by ring
    rw [h5m]
    have h1r : ∀ r : ℕ,
        1 - C ((zeta5 ^ r) ^ (5 * (m + 1))) * (X : Zeta5⟦X⟧) ^ (5 * (m + 1)) =
          1 - (X : Zeta5⟦X⟧) ^ (5 * (m + 1)) := by
      intro r
      rw [← pow_mul, show r * (5 * (m + 1)) = 5 * (r * (m + 1)) by ring, pow_mul,
        zeta5_pow_five, one_pow, map_one, one_mul]
    rw [h1r 0, h1r 1, h1r 2, h1r 3, h1r 4]
    ring
  simp_rw [hterm]
  have hpair : ∀ (a b : ℕ → Zeta5⟦X⟧),
      (∀ d, ∃ B, ∀ i, B ≤ i → (X : Zeta5⟦X⟧) ^ (d + 1) ∣ a i - 1) →
      (∀ d, ∃ B, ∀ i, B ≤ i → (X : Zeta5⟦X⟧) ^ (d + 1) ∣ b i - 1) →
      ∀ d, ∃ B, ∀ i, B ≤ i → (X : Zeta5⟦X⟧) ^ (d + 1) ∣ a i * b i - 1 := by
    intro a b ha hb d
    obtain ⟨Ba, hBa⟩ := ha d; obtain ⟨Bb, hBb⟩ := hb d
    refine ⟨max Ba Bb, fun i hi ↦ ?_⟩
    rw [show a i * b i - 1 = (a i - 1) * b i + (b i - 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (hBa i (le_of_max_le_left hi)) _)
      (hBb i (le_of_max_le_right hi))
  have hg5 : ∀ d : ℕ, ∃ B : ℕ, ∀ m : ℕ, B ≤ m →
      (X : Zeta5⟦X⟧) ^ (d + 1) ∣ (1 - (X : Zeta5⟦X⟧) ^ (5 * (m + 1))) - 1 := fun d ↦
    ⟨d + 1, fun m hm ↦ by
      rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow _ (by omega))⟩
  have hg5_2 := hpair _ _ hg5 hg5
  have hg5_3 := hpair _ _ hg5_2 hg5
  have hg5_4 := hpair _ _ hg5_3 hg5
  have hpow5 : ∀ m : ℕ, (1 - (X : Zeta5⟦X⟧) ^ (5 * (m + 1))) ^ 5 =
      ((((1 - (X : Zeta5⟦X⟧) ^ (5 * (m + 1))) * (1 - (X : Zeta5⟦X⟧) ^ (5 * (m + 1)))) *
        (1 - (X : Zeta5⟦X⟧) ^ (5 * (m + 1)))) * (1 - (X : Zeta5⟦X⟧) ^ (5 * (m + 1)))) *
        (1 - (X : Zeta5⟦X⟧) ^ (5 * (m + 1))) := fun _ ↦ by ring
  simp_rw [hpow5]
  rw [← tprod_mul_tprod hg5_4 hg5, ← tprod_mul_tprod hg5_3 hg5, ← tprod_mul_tprod hg5_2 hg5,
    ← tprod_mul_tprod hg5 hg5,
    ← expand_pentagonalSeries_eq_tprod (R := Zeta5) (m := 5) (NeZero.ne 5)]
  ring

private lemma prod_zeta5_nonmult_four_tprod
    (hTop : TopologicalSpace Zeta5) (hDisc : DiscreteTopology Zeta5) :
    (∏' m : ℕ,
      (1 - C ((zeta5 ^ 0) ^ (5 * m + 0 + 1)) * (X : Zeta5⟦X⟧) ^ (5 * m + 0 + 1)) *
      (1 - C ((zeta5 ^ 1) ^ (5 * m + 0 + 1)) * (X : Zeta5⟦X⟧) ^ (5 * m + 0 + 1)) *
      (1 - C ((zeta5 ^ 2) ^ (5 * m + 0 + 1)) * (X : Zeta5⟦X⟧) ^ (5 * m + 0 + 1)) *
      (1 - C ((zeta5 ^ 3) ^ (5 * m + 0 + 1)) * (X : Zeta5⟦X⟧) ^ (5 * m + 0 + 1)) *
      (1 - C ((zeta5 ^ 4) ^ (5 * m + 0 + 1)) * (X : Zeta5⟦X⟧) ^ (5 * m + 0 + 1))) *
    (∏' m : ℕ,
      (1 - C ((zeta5 ^ 0) ^ (5 * m + 1 + 1)) * (X : Zeta5⟦X⟧) ^ (5 * m + 1 + 1)) *
      (1 - C ((zeta5 ^ 1) ^ (5 * m + 1 + 1)) * (X : Zeta5⟦X⟧) ^ (5 * m + 1 + 1)) *
      (1 - C ((zeta5 ^ 2) ^ (5 * m + 1 + 1)) * (X : Zeta5⟦X⟧) ^ (5 * m + 1 + 1)) *
      (1 - C ((zeta5 ^ 3) ^ (5 * m + 1 + 1)) * (X : Zeta5⟦X⟧) ^ (5 * m + 1 + 1)) *
      (1 - C ((zeta5 ^ 4) ^ (5 * m + 1 + 1)) * (X : Zeta5⟦X⟧) ^ (5 * m + 1 + 1))) *
    (∏' m : ℕ,
      (1 - C ((zeta5 ^ 0) ^ (5 * m + 2 + 1)) * (X : Zeta5⟦X⟧) ^ (5 * m + 2 + 1)) *
      (1 - C ((zeta5 ^ 1) ^ (5 * m + 2 + 1)) * (X : Zeta5⟦X⟧) ^ (5 * m + 2 + 1)) *
      (1 - C ((zeta5 ^ 2) ^ (5 * m + 2 + 1)) * (X : Zeta5⟦X⟧) ^ (5 * m + 2 + 1)) *
      (1 - C ((zeta5 ^ 3) ^ (5 * m + 2 + 1)) * (X : Zeta5⟦X⟧) ^ (5 * m + 2 + 1)) *
      (1 - C ((zeta5 ^ 4) ^ (5 * m + 2 + 1)) * (X : Zeta5⟦X⟧) ^ (5 * m + 2 + 1))) *
    (∏' m : ℕ,
      (1 - C ((zeta5 ^ 0) ^ (5 * m + 3 + 1)) * (X : Zeta5⟦X⟧) ^ (5 * m + 3 + 1)) *
      (1 - C ((zeta5 ^ 1) ^ (5 * m + 3 + 1)) * (X : Zeta5⟦X⟧) ^ (5 * m + 3 + 1)) *
      (1 - C ((zeta5 ^ 2) ^ (5 * m + 3 + 1)) * (X : Zeta5⟦X⟧) ^ (5 * m + 3 + 1)) *
      (1 - C ((zeta5 ^ 3) ^ (5 * m + 3 + 1)) * (X : Zeta5⟦X⟧) ^ (5 * m + 3 + 1)) *
      (1 - C ((zeta5 ^ 4) ^ (5 * m + 3 + 1)) * (X : Zeta5⟦X⟧) ^ (5 * m + 3 + 1))) *
    expand 25 (NeZero.ne 25) (pentagonalSeries Zeta5) =
    expand 5 (NeZero.ne 5) (pentagonalSeries Zeta5) := by
  let _ := hTop
  have _ := hDisc
  have h5_split := tprod_eq_prod_range_tprod_mul_add (m := 5) (NeZero.ne 5)
    (g := fun n : ℕ ↦ 1 - (X : Zeta5⟦X⟧) ^ (5 * (n + 1))) fun d ↦ by
    refine ⟨d + 1, fun n hn ↦ ?_⟩
    rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow _ (by omega))
  have hF25_tprod : expand 25 (NeZero.ne 25) (pentagonalSeries Zeta5) =
      ∏' m : ℕ, (1 - (X : Zeta5⟦X⟧) ^ (5 * (5 * m + 4 + 1))) := by
    rw [expand_pentagonalSeries_eq_tprod (R := Zeta5) (m := 25) (NeZero.ne 25)]
    refine tprod_congr fun m ↦ ?_
    rw [show 25 * (m + 1) = 5 * (5 * m + 4 + 1) by ring]
  rw [prod_zeta5_nonmult_tprod hTop 0 (by decide), prod_zeta5_nonmult_tprod hTop 1 (by decide),
    prod_zeta5_nonmult_tprod hTop 2 (by decide), prod_zeta5_nonmult_tprod hTop 3 (by decide),
    hF25_tprod, expand_pentagonalSeries_eq_tprod (R := Zeta5) (m := 5) (NeZero.ne 5), h5_split]
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul]

private lemma prod_rescale_zeta5_pentagonal :
    ∏ r ∈ Finset.range 5, rescale (zeta5 ^ r) (pentagonalSeries Zeta5) =
      expand 5 (NeZero.ne 5) (pentagonalSeries Zeta5) ^ 6 *
        Ring.inverse (expand 25 (NeZero.ne 25) (pentagonalSeries Zeta5)) := by
  let _ : TopologicalSpace Zeta5 := ⊥
  have _ : DiscreteTopology Zeta5 := ⟨rfl⟩
  have h1 : pentagonalSeries Zeta5 = ∏' n : ℕ, (1 - (X : Zeta5⟦X⟧) ^ (n + 1)) := by
    simpa [expand_one] using expand_pentagonalSeries_eq_tprod (R := Zeta5) (m := 1) one_ne_zero
  have hmult : Multipliable fun n : ℕ ↦ (1 - (X : Zeta5⟦X⟧) ^ (n + 1)) :=
    (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) fun _ i hi ↦ by
      rw [sub_sub_cancel_left]; refine dvd_neg.mpr (pow_dvd_pow (X : Zeta5⟦X⟧) ?_)
      have := Nat.le_of_not_lt (Finset.mem_range.not.mp hi); omega).multipliable
  have hres : ∀ r ∈ Finset.range 5,
      rescale (zeta5 ^ r) (pentagonalSeries Zeta5) =
        ∏' n : ℕ, (1 - C ((zeta5 ^ r) ^ (n + 1)) * (X : Zeta5⟦X⟧) ^ (n + 1)) := by
    intro r _
    rw [h1, rescale_tprod hmult]
    congr 1; funext n
    simp only [map_sub, map_one, map_pow, rescale_X, mul_pow]
  rw [Finset.prod_congr rfl hres]
  have hfg : ∀ r : ℕ, ∀ d : ℕ, ∃ B : ℕ, ∀ i : ℕ, B ≤ i →
      (X : Zeta5⟦X⟧) ^ (d + 1) ∣
        (1 - C ((zeta5 ^ r) ^ (i + 1)) * (X : Zeta5⟦X⟧) ^ (i + 1)) - 1 := by
    intro r d; refine ⟨d + 1, fun i hi ↦ ?_⟩
    rw [sub_sub_cancel_left]; exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
  have hpair : ∀ (a b : ℕ → Zeta5⟦X⟧),
      (∀ d, ∃ B, ∀ i, B ≤ i → (X : Zeta5⟦X⟧) ^ (d + 1) ∣ a i - 1) →
      (∀ d, ∃ B, ∀ i, B ≤ i → (X : Zeta5⟦X⟧) ^ (d + 1) ∣ b i - 1) →
      ∀ d, ∃ B, ∀ i, B ≤ i → (X : Zeta5⟦X⟧) ^ (d + 1) ∣ a i * b i - 1 := by
    intro a b ha hb d
    obtain ⟨Ba, hBa⟩ := ha d; obtain ⟨Bb, hBb⟩ := hb d
    refine ⟨max Ba Bb, fun i hi ↦ ?_⟩
    rw [show a i * b i - 1 = (a i - 1) * b i + (b i - 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (hBa i (le_of_max_le_left hi)) _)
      (hBb i (le_of_max_le_right hi))
  have m01 := hpair _ _ (hfg 0) (hfg 1)
  have m012 := hpair _ _ m01 (hfg 2)
  have m0123 := hpair _ _ m012 (hfg 3)
  have hprod_tprod :
      (∏ r ∈ Finset.range 5,
        ∏' n : ℕ, (1 - C ((zeta5 ^ r) ^ (n + 1)) * (X : Zeta5⟦X⟧) ^ (n + 1))) =
      ∏' n : ℕ, ∏ r ∈ Finset.range 5,
        (1 - C ((zeta5 ^ r) ^ (n + 1)) * (X : Zeta5⟦X⟧) ^ (n + 1)) := by
    simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul]
    rw [tprod_mul_tprod (hfg 0) (hfg 1), tprod_mul_tprod m01 (hfg 2),
      tprod_mul_tprod m012 (hfg 3), tprod_mul_tprod m0123 (hfg 4)]
  rw [hprod_tprod]
  have hsplit := tprod_eq_prod_range_tprod_mul_add (m := 5) (NeZero.ne 5)
    (g := fun n : ℕ ↦ ∏ r ∈ Finset.range 5,
      (1 - C ((zeta5 ^ r) ^ (n + 1)) * (X : Zeta5⟦X⟧) ^ (n + 1))) fun d ↦ by
    refine ⟨d + 1, fun n hn ↦ ?_⟩
    have h5 : ∀ s : Finset ℕ, (∀ r ∈ s, (X : Zeta5⟦X⟧) ^ (d + 1) ∣
        (1 - C ((zeta5 ^ r) ^ (n + 1)) * (X : Zeta5⟦X⟧) ^ (n + 1)) - 1) →
        (X : Zeta5⟦X⟧) ^ (d + 1) ∣ (∏ r ∈ s,
          (1 - C ((zeta5 ^ r) ^ (n + 1)) * (X : Zeta5⟦X⟧) ^ (n + 1))) - 1 := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s' ha ih =>
        rw [Finset.prod_insert ha,
          show ∀ u v : Zeta5⟦X⟧, u * v - 1 = (u - 1) * v + (v - 1) by intro u v; ring]
        exact dvd_add (dvd_mul_of_dvd_left (hs a (Finset.mem_insert_self a s')) _)
          (ih fun r hr ↦ hs r (Finset.mem_insert_of_mem hr))
    refine h5 (Finset.range 5) fun r _ ↦ ?_
    rw [sub_sub_cancel_left]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
  rw [hsplit]
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul]
  apply (isUnit_expand_pentagonalSeries Zeta5 (NeZero.ne 25)).mul_right_cancel
  rw [prod_zeta5_mult_tprod ⊥ ⟨rfl⟩,
    mul_assoc (expand 5 (NeZero.ne 5) (pentagonalSeries Zeta5) ^ 6),
    Ring.inverse_mul_cancel _ (isUnit_expand_pentagonalSeries Zeta5 (NeZero.ne 25)), mul_one]
  rw [mul_assoc ((_ * _) * _ * _),
    mul_comm (expand 5 (NeZero.ne 5) (pentagonalSeries Zeta5) ^ 5),
    ← mul_assoc ((_ * _) * _ * _)]
  exact (congr_arg (· * expand 5 (NeZero.ne 5) (pentagonalSeries Zeta5) ^ 5)
    (prod_zeta5_nonmult_four_tprod ⊥ ⟨rfl⟩)).trans (by ring)

private lemma rescale_zeta5_five_dissection (r : ℕ) :
    rescale (zeta5 ^ r) (pentagonalSeries Zeta5) =
      expand 25 (NeZero.ne 25) (pentagonalSeries Zeta5) *
        (expand 5 (NeZero.ne 5) (rogersRamanujan Zeta5) -
          C (zeta5 ^ r) * (X : Zeta5⟦X⟧) -
          C (zeta5 ^ (2 * r)) * (X : Zeta5⟦X⟧) ^ 2 *
            expand 5 (NeZero.ne 5) (rogersRamanujanInv Zeta5)) := by
  have hz5r : (zeta5 ^ r) ^ 5 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, zeta5_pow_five, one_pow]
  have hz25r : (zeta5 ^ r) ^ 25 = 1 := by
    rw [show 25 = 5 * 5 by decide, pow_mul, hz5r, one_pow]
  have h := congr_arg (rescale (zeta5 ^ r)) (pentagonalSeries_five_dissection Zeta5)
  simp only [map_mul, map_sub, map_pow, rescale_expand, hz5r, hz25r, rescale_one,
    RingHom.id_apply, rescale_X] at h
  rw [h]
  simp only [map_pow]
  ring

private lemma prod_five_rr_factor :
    ∏ r ∈ Finset.range 5,
      (expand 5 (NeZero.ne 5) (rogersRamanujan Zeta5) -
        C (zeta5 ^ r) * (X : Zeta5⟦X⟧) -
        C (zeta5 ^ (2 * r)) * (X : Zeta5⟦X⟧) ^ 2 *
          expand 5 (NeZero.ne 5) (rogersRamanujanInv Zeta5)) =
    expand 5 (NeZero.ne 5) (rogersRamanujan Zeta5) ^ 5 -
      11 * (X : Zeta5⟦X⟧) ^ 5 -
      (X : Zeta5⟦X⟧) ^ 10 * expand 5 (NeZero.ne 5) (rogersRamanujanInv Zeta5) ^ 5 := by
  have h1 : ∀ r ∈ Finset.range 5,
      expand 5 (NeZero.ne 5) (rogersRamanujan Zeta5) -
        C (zeta5 ^ r) * (X : Zeta5⟦X⟧) -
        C (zeta5 ^ (2 * r)) * (X : Zeta5⟦X⟧) ^ 2 *
          expand 5 (NeZero.ne 5) (rogersRamanujanInv Zeta5) =
      expand 5 (NeZero.ne 5) (rogersRamanujan Zeta5) -
        C (zeta5 ^ r) * 1 * (X : Zeta5⟦X⟧) -
        C (zeta5 ^ (2 * r)) * expand 5 (NeZero.ne 5) (rogersRamanujanInv Zeta5) *
          (X : Zeta5⟦X⟧) ^ 2 := fun _ _ ↦ by ring
  rw [Finset.prod_congr rfl h1, prod_five_quad]
  have hRR : expand 5 (NeZero.ne 5) (rogersRamanujan Zeta5) *
      expand 5 (NeZero.ne 5) (rogersRamanujanInv Zeta5) = 1 := by
    rw [← map_mul, rogersRamanujan_mul_rogersRamanujanInv, map_one]
  have hRR2 : expand 5 (NeZero.ne 5) (rogersRamanujan Zeta5) ^ 2 *
      expand 5 (NeZero.ne 5) (rogersRamanujanInv Zeta5) ^ 2 = 1 := by
    calc expand 5 (NeZero.ne 5) (rogersRamanujan Zeta5) ^ 2 *
          expand 5 (NeZero.ne 5) (rogersRamanujanInv Zeta5) ^ 2
        = (expand 5 (NeZero.ne 5) (rogersRamanujan Zeta5) *
            expand 5 (NeZero.ne 5) (rogersRamanujanInv Zeta5)) ^ 2 := by ring
      _ = 1 := by rw [hRR, one_pow]
  calc expand 5 (NeZero.ne 5) (rogersRamanujan Zeta5) ^ 5 -
        (1 ^ 5 + 5 * expand 5 (NeZero.ne 5) (rogersRamanujan Zeta5) * 1 ^ 3 *
            expand 5 (NeZero.ne 5) (rogersRamanujanInv Zeta5) +
          5 * expand 5 (NeZero.ne 5) (rogersRamanujan Zeta5) ^ 2 * 1 *
            expand 5 (NeZero.ne 5) (rogersRamanujanInv Zeta5) ^ 2) * (X : Zeta5⟦X⟧) ^ 5 -
        expand 5 (NeZero.ne 5) (rogersRamanujanInv Zeta5) ^ 5 * (X : Zeta5⟦X⟧) ^ 10
      = expand 5 (NeZero.ne 5) (rogersRamanujan Zeta5) ^ 5 -
          (1 + 5 * (expand 5 (NeZero.ne 5) (rogersRamanujan Zeta5) *
              expand 5 (NeZero.ne 5) (rogersRamanujanInv Zeta5)) +
            5 * (expand 5 (NeZero.ne 5) (rogersRamanujan Zeta5) ^ 2 *
              expand 5 (NeZero.ne 5) (rogersRamanujanInv Zeta5) ^ 2)) * (X : Zeta5⟦X⟧) ^ 5 -
          (X : Zeta5⟦X⟧) ^ 10 * expand 5 (NeZero.ne 5) (rogersRamanujanInv Zeta5) ^ 5 := by ring
    _ = _ := by rw [hRR, hRR2]; norm_num

/-! ### Degree-5 Modular Equation for the Rogers--Ramanujan Continued Fraction -/

private lemma map_expand_hh (k : ℕ) (hk : k ≠ 0) {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (f : A⟦X⟧) :
    map φ (expand k hk f) = expand k hk (map φ f) := by
  ext d
  rw [coeff_map]
  by_cases hkd : k ∣ d
  · obtain ⟨m, rfl⟩ := hkd; simp [coeff_expand_mul]
  · simp [coeff_expand_of_not_dvd k hk _ hkd]

private lemma modular_eq_from_prod_zeta5 {R : Type*} [CommRing R] (F1 F5 F25 R1 R2 : R⟦X⟧)
    (he5 : expand 5 (NeZero.ne 5) F1 = F5)
    (he25 : expand 5 (NeZero.ne 5) F5 = F25)
    (hmul25 : F25 ^ 5 * ((expand 5 (NeZero.ne 5) R1 ^ 5 - 11 * (X : R⟦X⟧) ^ 5 -
      (X : R⟦X⟧) ^ 10 * expand 5 (NeZero.ne 5) R2 ^ 5) * F25) = F5 ^ 6) :
    F1 ^ 6 = F5 ^ 6 * (R1 ^ 5 - 11 * (X : R⟦X⟧) - (X : R⟦X⟧) ^ 2 * R2 ^ 5) := by
  ext d
  have hexp : expand 5 (NeZero.ne 5) (F1 ^ 6) =
      expand 5 (NeZero.ne 5) (F5 ^ 6 * (R1 ^ 5 - 11 * (X : R⟦X⟧) - (X : R⟦X⟧) ^ 2 * R2 ^ 5)) := by
    rw [map_pow, map_mul, map_pow, map_sub, map_sub, map_pow, map_mul, map_ofNat, expand_X,
      map_mul, map_pow, expand_X, ← pow_mul (X : R⟦X⟧) 5 2, show 5 * 2 = 10 by decide,
      map_pow, he5, he25]
    generalize (X : R⟦X⟧) = q at hmul25 ⊢
    generalize expand 5 (NeZero.ne 5) R1 = ER1 at hmul25 ⊢
    generalize expand 5 (NeZero.ne 5) R2 = ER2 at hmul25 ⊢
    linear_combination -hmul25
  have hd := congr_arg (coeff (5 * d)) hexp
  rwa [coeff_expand_mul, coeff_expand_mul] at hd

private lemma rogersRamanujan_modular_eq_zeta5 :
    pentagonalSeries Zeta5 ^ 6 =
      expand 5 (NeZero.ne 5) (pentagonalSeries Zeta5) ^ 6 *
        (rogersRamanujan Zeta5 ^ 5 - 11 * (X : Zeta5⟦X⟧) -
          (X : Zeta5⟦X⟧) ^ 2 * rogersRamanujanInv Zeta5 ^ 5) := by
  have hprod := prod_rescale_zeta5_pentagonal
  simp_rw [rescale_zeta5_five_dissection] at hprod
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, prod_five_rr_factor] at hprod
  have hmul25 := congr_arg (· * expand 25 (NeZero.ne 25) (pentagonalSeries Zeta5)) hprod
  simp only [mul_assoc, Ring.inverse_mul_cancel _
    (isUnit_expand_pentagonalSeries Zeta5 (NeZero.ne 25)), mul_one] at hmul25
  set F1 := pentagonalSeries Zeta5
  set F5 := expand 5 (NeZero.ne 5) F1 with hF5
  set F25 := expand 25 (NeZero.ne 25) F1 with hF25
  set R1 := rogersRamanujan Zeta5
  set R2 := rogersRamanujanInv Zeta5
  have he5 : expand 5 (NeZero.ne 5) F1 = F5 := hF5
  have he25 : expand 5 (NeZero.ne 5) F5 = F25 := (expand_five_expand_five_hh F1).trans hF25
  clear_value F1 F5 F25 R1 R2
  exact modular_eq_from_prod_zeta5 F1 F5 F25 R1 R2 he5 he25 hmul25

/-- The degree-$5$ modular equation for the Rogers--Ramanujan continued fraction over any
commutative ring $R$:
$$f_1^6 = f_5^6 \left(R(q)^5 - 11 q - q^2 R^{-1}(q)^5\right).$$ -/
theorem rogersRamanujan_modular_eq (R : Type*) [CommRing R] :
    pentagonalSeries R ^ 6 =
      expand 5 (NeZero.ne 5) (pentagonalSeries R) ^ 6 *
        (rogersRamanujan R ^ 5 - 11 * (X : R⟦X⟧) -
          (X : R⟦X⟧) ^ 2 * rogersRamanujanInv R ^ 5) := by
  have hz : pentagonalSeries ℤ ^ 6 =
      expand 5 (NeZero.ne 5) (pentagonalSeries ℤ) ^ 6 *
        (rogersRamanujan ℤ ^ 5 - 11 * (X : ℤ⟦X⟧) -
          (X : ℤ⟦X⟧) ^ 2 * rogersRamanujanInv ℤ ^ 5) := by
    ext d
    apply Int.cast_injective (α := Zeta5)
    have hd := congr_arg (coeff d) rogersRamanujan_modular_eq_zeta5
    have hmap_lhs : map (Int.castRingHom Zeta5) (pentagonalSeries ℤ ^ 6) =
        pentagonalSeries Zeta5 ^ 6 := by simp [map_pentagonalSeries]
    have h11Z : map (Int.castRingHom Zeta5) (11 : ℤ⟦X⟧) = 11 :=
      map_natCast (map (Int.castRingHom Zeta5)) 11
    have hmap_rhs : map (Int.castRingHom Zeta5)
        (expand 5 (NeZero.ne 5) (pentagonalSeries ℤ) ^ 6 *
          (rogersRamanujan ℤ ^ 5 - 11 * (X : ℤ⟦X⟧) -
            (X : ℤ⟦X⟧) ^ 2 * rogersRamanujanInv ℤ ^ 5)) =
        expand 5 (NeZero.ne 5) (pentagonalSeries Zeta5) ^ 6 *
          (rogersRamanujan Zeta5 ^ 5 - 11 * (X : Zeta5⟦X⟧) -
            (X : Zeta5⟦X⟧) ^ 2 * rogersRamanujanInv Zeta5 ^ 5) := by
      simp [h11Z, map_pentagonalSeries, map_rogersRamanujan, map_rogersRamanujanInv]
    have hc1 : ((coeff d (pentagonalSeries ℤ ^ 6) : ℤ) : Zeta5) =
        coeff d (map (Int.castRingHom Zeta5) (pentagonalSeries ℤ ^ 6)) :=
      (coeff_map (Int.castRingHom Zeta5) d _).symm
    have hc2 : ((coeff d (expand 5 (NeZero.ne 5) (pentagonalSeries ℤ) ^ 6 *
        (rogersRamanujan ℤ ^ 5 - 11 * (X : ℤ⟦X⟧) -
          (X : ℤ⟦X⟧) ^ 2 * rogersRamanujanInv ℤ ^ 5)) : ℤ) : Zeta5) =
        coeff d (map (Int.castRingHom Zeta5) (expand 5 (NeZero.ne 5) (pentagonalSeries ℤ) ^ 6 *
          (rogersRamanujan ℤ ^ 5 - 11 * (X : ℤ⟦X⟧) -
            (X : ℤ⟦X⟧) ^ 2 * rogersRamanujanInv ℤ ^ 5))) :=
      (coeff_map (Int.castRingHom Zeta5) d _).symm
    rw [hc1, hc2, hmap_lhs, hmap_rhs]
    exact hd
  have hR := congr_arg (map (Int.castRingHom R)) hz
  have h11R : map (Int.castRingHom R) (11 : ℤ⟦X⟧) = 11 :=
    map_natCast (map (Int.castRingHom R)) 11
  simpa [h11R, map_expand_hh, map_pentagonalSeries, map_rogersRamanujan,
    map_rogersRamanujanInv] using hR

/-- Cleared-denominator polynomial form of the degree-$5$ Rogers--Ramanujan modular equation:
$$f_1^6 R(q)^5 = f_5^6 \left(R(q)^{10} - 11 q R(q)^5 - q^2\right).$$ -/
theorem rogersRamanujan_pow_ten_eq (R : Type*) [CommRing R] :
    pentagonalSeries R ^ 6 * rogersRamanujan R ^ 5 =
      expand 5 (NeZero.ne 5) (pentagonalSeries R) ^ 6 *
        (rogersRamanujan R ^ 10 - 11 * (X : R⟦X⟧) * rogersRamanujan R ^ 5 -
          (X : R⟦X⟧) ^ 2) := by
  have hm := congr_arg (· * rogersRamanujan R ^ 5) (rogersRamanujan_modular_eq R)
  have hRR : rogersRamanujanInv R ^ 5 * rogersRamanujan R ^ 5 = 1 := by
    rw [← mul_pow, rogersRamanujanInv_mul_rogersRamanujan, one_pow]
  calc pentagonalSeries R ^ 6 * rogersRamanujan R ^ 5
      = expand 5 (NeZero.ne 5) (pentagonalSeries R) ^ 6 *
          (rogersRamanujan R ^ 5 - 11 * (X : R⟦X⟧) -
            (X : R⟦X⟧) ^ 2 * rogersRamanujanInv R ^ 5) * rogersRamanujan R ^ 5 := hm
    _ = expand 5 (NeZero.ne 5) (pentagonalSeries R) ^ 6 *
          (rogersRamanujan R ^ 10 - 11 * (X : R⟦X⟧) * rogersRamanujan R ^ 5 -
            (X : R⟦X⟧) ^ 2 * (rogersRamanujanInv R ^ 5 * rogersRamanujan R ^ 5)) := by ring
    _ = _ := by rw [hRR, mul_one]

/-! ### Cyclotomic Roots and Newton Power-Sum Identities -/

/-- The $r$-th cyclotomic conjugate $\xi_r = \zeta_5^r q f_{25} / f_1(\zeta_5^r q)$ in
$\mathbb{Z}[\zeta_5]\llbracket q \rrbracket$. -/
noncomputable def xiZeta (r : ℕ) : Zeta5⟦X⟧ :=
  C (zeta5 ^ r) * (X : Zeta5⟦X⟧) * expand 25 (NeZero.ne 25) (pentagonalSeries Zeta5) *
    Ring.inverse (rescale (zeta5 ^ r) (pentagonalSeries Zeta5))

/-- Evaluation of $\xi_0$ as $q f_{25} / f_1$. -/
theorem xiZeta_zero :
    xiZeta 0 =
      (X : Zeta5⟦X⟧) * expand 25 (NeZero.ne 25) (pentagonalSeries Zeta5) *
        Ring.inverse (pentagonalSeries Zeta5) := by
  simp [xiZeta, rescale_one]

private lemma xiZeta_eq_rescale (r : ℕ) :
    xiZeta r = rescale (zeta5 ^ r) (xiZeta 0) := by
  have hz25r : (zeta5 ^ r) ^ 25 = 1 := by
    rw [← pow_mul, show r * 25 = 5 * (r * 5) by ring, pow_mul, zeta5_pow_five, one_pow]
  have hinv : rescale (zeta5 ^ r) (Ring.inverse (pentagonalSeries Zeta5)) =
      Ring.inverse (rescale (zeta5 ^ r) (pentagonalSeries Zeta5)) := by
    apply (isUnit_rescale_pentagonalSeries Zeta5 (zeta5 ^ r)).mul_right_cancel
    rw [Ring.inverse_mul_cancel _ (isUnit_rescale_pentagonalSeries Zeta5 (zeta5 ^ r)),
      ← map_mul, Ring.inverse_mul_cancel _ (isUnit_pentagonalSeries Zeta5), map_one]
  rw [xiZeta, xiZeta_zero]
  simp only [map_mul, rescale_X, rescale_expand, hz25r, rescale_one, RingHom.id_apply, hinv]

private lemma xiZeta_mul_factor (r : ℕ) :
    xiZeta r *
      (expand 5 (NeZero.ne 5) (rogersRamanujan Zeta5) -
        C (zeta5 ^ r) * (X : Zeta5⟦X⟧) -
        C (zeta5 ^ (2 * r)) * (X : Zeta5⟦X⟧) ^ 2 *
          expand 5 (NeZero.ne 5) (rogersRamanujanInv Zeta5)) =
    C (zeta5 ^ r) * (X : Zeta5⟦X⟧) := by
  have hres := rescale_zeta5_five_dissection r
  have hunit := isUnit_rescale_pentagonalSeries Zeta5 (zeta5 ^ r)
  calc xiZeta r *
        (expand 5 (NeZero.ne 5) (rogersRamanujan Zeta5) -
          C (zeta5 ^ r) * (X : Zeta5⟦X⟧) -
          C (zeta5 ^ (2 * r)) * (X : Zeta5⟦X⟧) ^ 2 *
            expand 5 (NeZero.ne 5) (rogersRamanujanInv Zeta5))
      = C (zeta5 ^ r) * (X : Zeta5⟦X⟧) *
          Ring.inverse (rescale (zeta5 ^ r) (pentagonalSeries Zeta5)) *
          (expand 25 (NeZero.ne 25) (pentagonalSeries Zeta5) *
            (expand 5 (NeZero.ne 5) (rogersRamanujan Zeta5) -
              C (zeta5 ^ r) * (X : Zeta5⟦X⟧) -
              C (zeta5 ^ (2 * r)) * (X : Zeta5⟦X⟧) ^ 2 *
                expand 5 (NeZero.ne 5) (rogersRamanujanInv Zeta5))) := by
          simp only [xiZeta, Nat.mul_comm 2 r]; ring
    _ = C (zeta5 ^ r) * (X : Zeta5⟦X⟧) *
          (Ring.inverse (rescale (zeta5 ^ r) (pentagonalSeries Zeta5)) *
            rescale (zeta5 ^ r) (pentagonalSeries Zeta5)) := by rw [← hres]; ring
    _ = C (zeta5 ^ r) * (X : Zeta5⟦X⟧) := by
          rw [Ring.inverse_mul_cancel _ hunit, mul_one]

/-- The common product $v = q^5 f_{25}^6 / f_5^6$ in
$\mathbb{Z}[\zeta_5]\llbracket q \rrbracket$. -/
noncomputable def vZeta : Zeta5⟦X⟧ :=
  (X : Zeta5⟦X⟧) ^ 5 * expand 25 (NeZero.ne 25) (pentagonalSeries Zeta5) ^ 6 *
    Ring.inverse (expand 5 (NeZero.ne 5) (pentagonalSeries Zeta5)) ^ 6

theorem vZeta_def :
    vZeta =
      (X : Zeta5⟦X⟧) ^ 5 * expand 25 (NeZero.ne 25) (pentagonalSeries Zeta5) ^ 6 *
        Ring.inverse (expand 5 (NeZero.ne 5) (pentagonalSeries Zeta5)) ^ 6 := by
  unfold vZeta; rfl

private lemma xiZeta_charpoly (T : Zeta5⟦X⟧) :
    ∏ r ∈ Finset.range 5, (T - xiZeta r) =
      T ^ 5 - vZeta * (25 * T ^ 4 + 25 * T ^ 3 + 15 * T ^ 2 + 5 * T + 1) := by
  set F5 := expand 5 (NeZero.ne 5) (pentagonalSeries Zeta5)
  set F25 := expand 25 (NeZero.ne 25) (pentagonalSeries Zeta5)
  set R5 := expand 5 (NeZero.ne 5) (rogersRamanujan Zeta5)
  set R5inv := expand 5 (NeZero.ne 5) (rogersRamanujanInv Zeta5)
  set U := R5 ^ 5 - 11 * (X : Zeta5⟦X⟧) ^ 5 - (X : Zeta5⟦X⟧) ^ 10 * R5inv ^ 5
  have hmod5 : F5 ^ 6 = F25 ^ 6 * U := by
    have h := congr_arg (expand 5 (NeZero.ne 5)) (rogersRamanujan_modular_eq Zeta5)
    simpa only [map_mul, map_sub, map_pow, map_ofNat, expand_X, ← pow_mul,
      expand_five_expand_five_hh] using h
  have hprod_mul :
      (∏ r ∈ Finset.range 5, (T - xiZeta r)) *
        (∏ r ∈ Finset.range 5,
          (R5 - C (zeta5 ^ r) * (X : Zeta5⟦X⟧) -
            C (zeta5 ^ (2 * r)) * (X : Zeta5⟦X⟧) ^ 2 * R5inv)) =
      T ^ 5 * U - (X : Zeta5⟦X⟧) ^ 5 * (25 * T ^ 4 + 25 * T ^ 3 + 15 * T ^ 2 + 5 * T + 1) := by
    rw [← Finset.prod_mul_distrib]
    have hterm : ∀ r ∈ Finset.range 5,
        (T - xiZeta r) *
          (R5 - C (zeta5 ^ r) * (X : Zeta5⟦X⟧) - C (zeta5 ^ (2 * r)) * (X : Zeta5⟦X⟧) ^ 2 * R5inv) =
        (T * R5) - C (zeta5 ^ r) * (T + 1) * (X : Zeta5⟦X⟧) -
          C (zeta5 ^ (2 * r)) * (T * R5inv) * (X : Zeta5⟦X⟧) ^ 2 := by
      intro r _
      have hx := xiZeta_mul_factor r
      calc (T - xiZeta r) *
            (R5 - C (zeta5 ^ r) * (X : Zeta5⟦X⟧) -
              C (zeta5 ^ (2 * r)) * (X : Zeta5⟦X⟧) ^ 2 * R5inv)
          = T * (R5 - C (zeta5 ^ r) * (X : Zeta5⟦X⟧) -
              C (zeta5 ^ (2 * r)) * (X : Zeta5⟦X⟧) ^ 2 * R5inv) -
            xiZeta r * (R5 - C (zeta5 ^ r) * (X : Zeta5⟦X⟧) -
              C (zeta5 ^ (2 * r)) * (X : Zeta5⟦X⟧) ^ 2 * R5inv) := by ring
        _ = (T * R5) - C (zeta5 ^ r) * (T + 1) * (X : Zeta5⟦X⟧) -
              C (zeta5 ^ (2 * r)) * (T * R5inv) * (X : Zeta5⟦X⟧) ^ 2 := by rw [hx]; ring
    rw [Finset.prod_congr rfl hterm, prod_five_quad]
    have hRR : R5 * R5inv = 1 := by
      rw [← map_mul, rogersRamanujan_mul_rogersRamanujanInv, map_one]
    have hRR2 : R5 ^ 2 * R5inv ^ 2 = 1 := by
      calc R5 ^ 2 * R5inv ^ 2 = (R5 * R5inv) ^ 2 := by ring
        _ = 1 := by rw [hRR, one_pow]
    calc (T * R5) ^ 5 -
          ((T + 1) ^ 5 + 5 * (T * R5) * (T + 1) ^ 3 * (T * R5inv) +
            5 * (T * R5) ^ 2 * (T + 1) * (T * R5inv) ^ 2) * (X : Zeta5⟦X⟧) ^ 5 -
          (T * R5inv) ^ 5 * (X : Zeta5⟦X⟧) ^ 10
        = T ^ 5 * (R5 ^ 5 - (X : Zeta5⟦X⟧) ^ 10 * R5inv ^ 5) -
            ((T + 1) ^ 5 + 5 * T ^ 2 * (T + 1) ^ 3 * (R5 * R5inv) +
              5 * T ^ 4 * (T + 1) * (R5 ^ 2 * R5inv ^ 2)) * (X : Zeta5⟦X⟧) ^ 5 := by ring
      _ = T ^ 5 * (R5 ^ 5 - (X : Zeta5⟦X⟧) ^ 10 * R5inv ^ 5) -
            ((T + 1) ^ 5 + 5 * T ^ 2 * (T + 1) ^ 3 + 5 * T ^ 4 * (T + 1)) *
              (X : Zeta5⟦X⟧) ^ 5 := by rw [hRR, hRR2, mul_one, mul_one]
      _ = T ^ 5 * U - (X : Zeta5⟦X⟧) ^ 5 * (25 * T ^ 4 + 25 * T ^ 3 + 15 * T ^ 2 + 5 * T + 1) := by
            dsimp [U]; ring
  rw [prod_five_rr_factor] at hprod_mul
  have hU_unit : IsUnit U := by
    have hF5_u : IsUnit (F5 ^ 6) := (isUnit_expand_pentagonalSeries Zeta5 (NeZero.ne 5)).pow 6
    have hF25_u : IsUnit (F25 ^ 6) := (isUnit_expand_pentagonalSeries Zeta5 (NeZero.ne 25)).pow 6
    rw [hmod5] at hF5_u
    exact isUnit_of_mul_isUnit_right hF5_u
  have hU_inv : Ring.inverse U = F25 ^ 6 * Ring.inverse F5 ^ 6 := by
    apply hU_unit.mul_left_cancel
    rw [Ring.mul_inverse_cancel _ hU_unit]
    symm
    calc U * (F25 ^ 6 * Ring.inverse F5 ^ 6)
        = (F25 ^ 6 * U) * Ring.inverse F5 ^ 6 := by ring
      _ = (F5 * Ring.inverse F5) ^ 6 := by rw [← hmod5]; ring
      _ = 1 := by
        rw [Ring.mul_inverse_cancel _ (isUnit_expand_pentagonalSeries Zeta5 (NeZero.ne 5)), one_pow]
  apply hU_unit.mul_right_cancel
  rw [hprod_mul]
  calc T ^ 5 * U - (X : Zeta5⟦X⟧) ^ 5 * (25 * T ^ 4 + 25 * T ^ 3 + 15 * T ^ 2 + 5 * T + 1)
      = T ^ 5 * U -
          ((X : Zeta5⟦X⟧) ^ 5 * (F25 ^ 6 * Ring.inverse F5 ^ 6) * U) *
            (25 * T ^ 4 + 25 * T ^ 3 + 15 * T ^ 2 + 5 * T + 1) := by
          rw [← hU_inv, mul_assoc ((X : Zeta5⟦X⟧) ^ 5), Ring.inverse_mul_cancel _ hU_unit, mul_one]
    _ = (T ^ 5 - vZeta * (25 * T ^ 4 + 25 * T ^ 3 + 15 * T ^ 2 + 5 * T + 1)) * U := by
          dsimp [vZeta, F5, F25]; ring

private lemma xiZeta_pow_five (r : ℕ) :
    xiZeta r ^ 5 =
      vZeta * (25 * xiZeta r ^ 4 + 25 * xiZeta r ^ 3 + 15 * xiZeta r ^ 2 + 5 * xiZeta r + 1) := by
  have h := xiZeta_charpoly (xiZeta r)
  have hzero : ∏ s ∈ Finset.range 5, (xiZeta r - xiZeta s) = 0 := by
    by_cases hr : r ∈ Finset.range 5
    · exact Finset.prod_eq_zero hr (sub_self _)
    · rw [Finset.mem_range, not_lt] at hr
      have hmod : r % 5 ∈ Finset.range 5 := Finset.mem_range.mpr (Nat.mod_lt r (by decide))
      refine Finset.prod_eq_zero hmod ?_
      have heq : xiZeta (r % 5) = xiZeta r := by
        rw [xiZeta_eq_rescale (r % 5), xiZeta_eq_rescale r, ← zeta5_pow_mod_five]
      rw [heq, sub_self]
  rw [hzero] at h
  linear_combination -h

private lemma newton_five_identities {R : Type*} [CommRing R] (x0 x1 x2 x3 x4 v : R)
    (hpoly : ∀ T : R,
      (T - x0) * (T - x1) * (T - x2) * (T - x3) * (T - x4) =
        T ^ 5 - v * (25 * T ^ 4 + 25 * T ^ 3 + 15 * T ^ 2 + 5 * T + 1))
    (htorsion : ∀ (m : ℕ), m ≠ 0 → ∀ (f g : R), (m : R) * f = (m : R) * g → f = g) :
    (x0 + x1 + x2 + x3 + x4 = 5 * (5 * v)) ∧
    (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 = 5 * (10 * v + 125 * v ^ 2)) ∧
    (x0 ^ 3 + x1 ^ 3 + x2 ^ 3 + x3 ^ 3 + x4 ^ 3 = 5 * (9 * v + 375 * v ^ 2 + 3125 * v ^ 3)) ∧
    (x0 ^ 4 + x1 ^ 4 + x2 ^ 4 + x3 ^ 4 + x4 ^ 4 =
      5 * (4 * v + 550 * v ^ 2 + 12500 * v ^ 3 + 78125 * v ^ 4)) ∧
    (x0 ^ 5 + x1 ^ 5 + x2 ^ 5 + x3 ^ 5 + x4 ^ 5 =
      5 * (v + 500 * v ^ 2 + 25000 * v ^ 3 + 390625 * v ^ 4 + 1953125 * v ^ 5)) := by
  set e1 := x0 + x1 + x2 + x3 + x4
  set e2 := x0 * x1 + x0 * x2 + x0 * x3 + x0 * x4 + x1 * x2 +
            x1 * x3 + x1 * x4 + x2 * x3 + x2 * x4 + x3 * x4
  set e3 := x0 * x1 * x2 + x0 * x1 * x3 + x0 * x1 * x4 + x0 * x2 * x3 + x0 * x2 * x4 +
            x0 * x3 * x4 + x1 * x2 * x3 + x1 * x2 * x4 + x1 * x3 * x4 + x2 * x3 * x4
  set e4 := x0 * x1 * x2 * x3 + x0 * x1 * x2 * x4 + x0 * x1 * x3 * x4 +
            x0 * x2 * x3 * x4 + x1 * x2 * x3 * x4
  set e5 := x0 * x1 * x2 * x3 * x4
  have hpoly' : ∀ T : R,
      T ^ 5 - e1 * T ^ 4 + e2 * T ^ 3 - e3 * T ^ 2 + e4 * T - e5 =
      T ^ 5 - v * (25 * T ^ 4 + 25 * T ^ 3 + 15 * T ^ 2 + 5 * T + 1) := by
    intro T
    calc T ^ 5 - e1 * T ^ 4 + e2 * T ^ 3 - e3 * T ^ 2 + e4 * T - e5
        = (T - x0) * (T - x1) * (T - x2) * (T - x3) * (T - x4) := by
          dsimp [e1, e2, e3, e4, e5]; ring
      _ = T ^ 5 - v * (25 * T ^ 4 + 25 * T ^ 3 + 15 * T ^ 2 + 5 * T + 1) := hpoly T
  have h0 := hpoly' 0
  have h1 := hpoly' 1
  have hm1 := hpoly' (-1)
  have h2 := hpoly' 2
  have hm2 := hpoly' (-2)
  have he5 : e5 = v := by linear_combination -h0
  have he1 : e1 = 25 * v := by
    apply htorsion 24 (by decide)
    dsimp [e1, e2, e3, e4, e5]
    linear_combination 4 * h1 + 4 * hm1 - h2 - hm2 - 6 * h0
  have he3 : e3 = 15 * v := by
    apply htorsion 24 (by decide)
    dsimp [e1, e2, e3, e4, e5]
    linear_combination -16 * h1 - 16 * hm1 + h2 + hm2 + 30 * h0
  have he2 : e2 = -25 * v := by
    apply htorsion 12 (by decide)
    dsimp [e1, e2, e3, e4, e5]
    linear_combination -2 * h1 + 2 * hm1 + h2 - hm2
  have he4 : e4 = -5 * v := by
    apply htorsion 12 (by decide)
    dsimp [e1, e2, e3, e4, e5]
    linear_combination 8 * h1 - 8 * hm1 - h2 + hm2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc x0 + x1 + x2 + x3 + x4 = e1 := rfl
      _ = 5 * (5 * v) := by rw [he1]; ring
  · calc x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2
        = e1 ^ 2 - 2 * e2 := by dsimp [e1, e2]; ring
      _ = 5 * (10 * v + 125 * v ^ 2) := by rw [he1, he2]; ring
  · calc x0 ^ 3 + x1 ^ 3 + x2 ^ 3 + x3 ^ 3 + x4 ^ 3
        = e1 ^ 3 - 3 * e1 * e2 + 3 * e3 := by dsimp [e1, e2, e3]; ring
      _ = 5 * (9 * v + 375 * v ^ 2 + 3125 * v ^ 3) := by rw [he1, he2, he3]; ring
  · calc x0 ^ 4 + x1 ^ 4 + x2 ^ 4 + x3 ^ 4 + x4 ^ 4
        = e1 ^ 4 - 4 * e1 ^ 2 * e2 + 2 * e2 ^ 2 + 4 * e1 * e3 - 4 * e4 := by
          dsimp [e1, e2, e3, e4]; ring
      _ = 5 * (4 * v + 550 * v ^ 2 + 12500 * v ^ 3 + 78125 * v ^ 4) := by
          rw [he1, he2, he3, he4]; ring
  · calc x0 ^ 5 + x1 ^ 5 + x2 ^ 5 + x3 ^ 5 + x4 ^ 5
        = e1 ^ 5 - 5 * e1 ^ 3 * e2 + 5 * e1 * e2 ^ 2 + 5 * e1 ^ 2 * e3 - 5 * e2 * e3 -
            5 * e1 * e4 + 5 * e5 := by dsimp [e1, e2, e3, e4, e5]; ring
      _ = 5 * (v + 500 * v ^ 2 + 25000 * v ^ 3 + 390625 * v ^ 4 + 1953125 * v ^ 5) := by
          rw [he1, he2, he3, he4, he5]; ring

private lemma sum_xiZeta_base :
    (∑ r ∈ Finset.range 5, xiZeta r ^ 1 = (5 : Zeta5) • (5 * vZeta)) ∧
    (∑ r ∈ Finset.range 5, xiZeta r ^ 2 = (5 : Zeta5) • (10 * vZeta + 125 * vZeta ^ 2)) ∧
    (∑ r ∈ Finset.range 5, xiZeta r ^ 3 =
      (5 : Zeta5) • (9 * vZeta + 375 * vZeta ^ 2 + 3125 * vZeta ^ 3)) ∧
    (∑ r ∈ Finset.range 5, xiZeta r ^ 4 =
      (5 : Zeta5) • (4 * vZeta + 550 * vZeta ^ 2 + 12500 * vZeta ^ 3 + 78125 * vZeta ^ 4)) ∧
    (∑ r ∈ Finset.range 5, xiZeta r ^ 5 =
      (5 : Zeta5) • (vZeta + 500 * vZeta ^ 2 + 25000 * vZeta ^ 3 +
        390625 * vZeta ^ 4 + 1953125 * vZeta ^ 5)) := by
  have hN := newton_five_identities (xiZeta 0) (xiZeta 1) (xiZeta 2) (xiZeta 3) (xiZeta 4) vZeta
    (fun T ↦ by
      have hc := xiZeta_charpoly T
      simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul] at hc
      exact hc)
    (fun m hm f g hfg ↦ by
      ext d
      have hd := congr_arg (coeff d) hfg
      rw [← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul, map_nsmul] at hd
      have hsub : (m : ℤ) • (coeff d f - coeff d g) = 0 := by
        rw [smul_sub, natCast_zsmul, natCast_zsmul, hd, sub_self]
      rcases smul_eq_zero.mp hsub with h0' | h0'
      · exact absurd (Nat.cast_eq_zero.mp h0') hm
      · exact sub_eq_zero.mp h0')
  simp only [smul_eq_C_mul, map_ofNat]
  simpa only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_one] using hN

/-- Cyclotomic $\mathbb{Z}[\zeta_5]$ huffing identity for $(q f_{25} / f_1)^i$. -/
theorem huffingFive_xiZeta_pow {i : ℕ} (hi : 1 ≤ i) :
    huffingFive (xiZeta 0 ^ i) =
      ∑ j ∈ Finset.Icc 1 i, (hhMatrix i j : Zeta5) • vZeta ^ j := by
  have hfive_cancel : ∀ f g : Zeta5⟦X⟧, (5 : Zeta5) • f = (5 : Zeta5) • g → f = g := by
    intro f g hfg
    ext d
    have hd := congr_arg (coeff d) hfg
    simp only [coeff_smul] at hd
    have hsub : (5 : ℤ) • (coeff d f - coeff d g) = 0 := by
      rw [zsmul_eq_mul]; push_cast; linear_combination hd
    rcases smul_eq_zero.mp hsub with h5 | h0
    · omega
    · exact sub_eq_zero.mp h0
  have hC_ofNat : ∀ (n : ℕ) [n.AtLeastTwo],
      (C (OfNat.ofNat n : Zeta5) : Zeta5⟦X⟧) = OfNat.ofNat n := fun n _ ↦ map_ofNat C n
  have hsum_five : ∀ m : ℕ,
      (5 : Zeta5) • huffingFive (xiZeta 0 ^ m) = ∑ r ∈ Finset.range 5, xiZeta r ^ m := by
    intro m
    rw [← sum_rescale_zeta5]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_pow, ← xiZeta_eq_rescale]
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    apply hfive_cancel
    rw [hsum_five i, Finset.smul_sum]
    obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := sum_xiZeta_base
    rcases i with _ | _ | _ | _ | _ | _ | i'
    · omega
    · rw [Finset.Icc_self, Finset.sum_singleton, hhMatrix, hb1]
      simp only [smul_eq_C_mul, Nat.cast_ofNat, pow_one, hC_ofNat]
    · rw [Finset.sum_Icc_succ_top (by decide), Finset.Icc_self, Finset.sum_singleton,
        hhMatrix, hhMatrix, hb2, smul_add]
      simp only [smul_eq_C_mul, pow_one, map_natCast]
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hC_ofNat]; ring
    · rw [Finset.sum_Icc_succ_top (by decide), Finset.sum_Icc_succ_top (by decide),
        Finset.Icc_self, Finset.sum_singleton, hhMatrix, hhMatrix, hhMatrix, hb3,
        smul_add, smul_add]
      simp only [smul_eq_C_mul, pow_one, map_natCast]
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hC_ofNat]; ring
    · rw [Finset.sum_Icc_succ_top (by decide), Finset.sum_Icc_succ_top (by decide),
        Finset.sum_Icc_succ_top (by decide), Finset.Icc_self, Finset.sum_singleton,
        hhMatrix, hhMatrix, hhMatrix, hhMatrix, hb4, smul_add, smul_add, smul_add]
      simp only [smul_eq_C_mul, pow_one, map_natCast]
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hC_ofNat]; ring
    · rw [Finset.sum_Icc_succ_top (by decide), Finset.sum_Icc_succ_top (by decide),
        Finset.sum_Icc_succ_top (by decide), Finset.sum_Icc_succ_top (by decide),
        Finset.Icc_self, Finset.sum_singleton,
        hhMatrix, hhMatrix, hhMatrix, hhMatrix, hhMatrix, hb5,
        smul_add, smul_add, smul_add, smul_add]
      simp only [smul_eq_C_mul, pow_one, map_natCast]
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hC_ofNat]; ring
    · set n := i' + 6
      have hn6 : 6 ≤ n := by omega
      have hrec_lhs : ∑ r ∈ Finset.range 5, xiZeta r ^ n =
          vZeta * (25 * ∑ r ∈ Finset.range 5, xiZeta r ^ (n - 1) +
            25 * ∑ r ∈ Finset.range 5, xiZeta r ^ (n - 2) +
            15 * ∑ r ∈ Finset.range 5, xiZeta r ^ (n - 3) +
            5 * ∑ r ∈ Finset.range 5, xiZeta r ^ (n - 4) +
            ∑ r ∈ Finset.range 5, xiZeta r ^ (n - 5)) := by
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hpow : xiZeta r ^ n = xiZeta r ^ 5 * xiZeta r ^ (i' + 1) := by
          rw [← pow_add]; congr 1; omega
        have hn1 : xiZeta r ^ (n - 1) = xiZeta r ^ 4 * xiZeta r ^ (i' + 1) := by
          rw [← pow_add]; congr 1; omega
        have hn2 : xiZeta r ^ (n - 2) = xiZeta r ^ 3 * xiZeta r ^ (i' + 1) := by
          rw [← pow_add]; congr 1; omega
        have hn3 : xiZeta r ^ (n - 3) = xiZeta r ^ 2 * xiZeta r ^ (i' + 1) := by
          rw [← pow_add]; congr 1; omega
        have hn4 : xiZeta r ^ (n - 4) = xiZeta r ^ 1 * xiZeta r ^ (i' + 1) := by
          rw [← pow_add]; congr 1; omega
        have hn5 : xiZeta r ^ (n - 5) = xiZeta r ^ (i' + 1) := by congr 1
        rw [hpow, hn1, hn2, hn3, hn4, hn5, xiZeta_pow_five]
        ring
      have hih : ∀ k ∈ ({1, 2, 3, 4, 5} : Finset ℕ),
          ∑ r ∈ Finset.range 5, xiZeta r ^ (n - k) =
            ∑ j ∈ Finset.Icc 1 (n - k),
              (5 : Zeta5) • ((hhMatrix (n - k) j : Zeta5) • vZeta ^ j) := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        have hstep := congr_arg ((5 : Zeta5) • ·) (ih (n - k) (by omega) (by omega))
        rw [Finset.smul_sum] at hstep
        rwa [hsum_five (n - k)] at hstep
      rw [hrec_lhs, hih 1 (by decide), hih 2 (by decide), hih 3 (by decide),
        hih 4 (by decide), hih 5 (by decide)]
      have hext : ∀ k ∈ ({1, 2, 3, 4, 5} : Finset ℕ),
          (∑ j ∈ Finset.Icc 1 (n - k), (5 : Zeta5) • ((hhMatrix (n - k) j : Zeta5) • vZeta ^ j)) =
          ∑ j ∈ Finset.Icc 1 (n - 1), (5 : Zeta5) • ((hhMatrix (n - k) j : Zeta5) • vZeta ^ j) := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun j hj hnot ↦ ?_
        rw [Finset.mem_Icc] at hj hnot; push Not at hnot
        have hgt := hnot hj.1
        rw [hhMatrix_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul, smul_zero]
      rw [hext 2 (by decide), hext 3 (by decide), hext 4 (by decide), hext 5 (by decide)]
      have hIcc_n : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      have hn1_sub : Finset.Ico 1 (n + 1) = insert 1 (Finset.Ico 2 (n + 1)) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIcc_n, hn1_sub, Finset.sum_insert (by simp)]
      have hm1 : hhMatrix n 1 = 0 := rfl
      rw [hm1, Nat.cast_zero, zero_smul, smul_zero, zero_add]
      have hshift : (∑ j ∈ Finset.Ico 2 (n + 1),
          (5 : Zeta5) • ((hhMatrix n j : Zeta5) • vZeta ^ j)) =
          ∑ j ∈ Finset.Icc 1 (n - 1),
            (5 : Zeta5) • ((hhMatrix n (j + 1) : Zeta5) • vZeta ^ (j + 1)) := by
        refine Finset.sum_nbij' (fun j ↦ j - 1) (fun j ↦ j + 1)
          (fun j hj ↦ by simp only [Finset.mem_Ico, Finset.mem_Icc] at hj ⊢; omega)
          (fun j hj ↦ by simp only [Finset.mem_Icc, Finset.mem_Ico] at hj ⊢; omega)
          (fun j hj ↦ by simp only [Finset.mem_Ico] at hj; omega)
          (fun j _ ↦ by omega)
          (fun j hj ↦ by
            simp only [Finset.mem_Ico] at hj
            rw [Nat.sub_add_cancel (by omega)])
      rw [hshift]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hrec_mat := hhMatrix_rec (i := n) (j := j + 1) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at hrec_mat
      rw [hrec_mat]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, smul_eq_C_mul, pow_succ',
        map_add, map_mul, hC_ofNat]
      ring

end Papers.arxiv_2503_10113
