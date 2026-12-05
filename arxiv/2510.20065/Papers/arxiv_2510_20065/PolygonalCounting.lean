module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Arbelaez, Martin Chuaqui, Rodrigo
   Hernandez, Willy Sierra, "On the localization of the poles of the best Mobius approximations
   of f", arXiv:2510.20065, https://arxiv.org/abs/2510.20065. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Complex.BlaschkeProduct
public import Mathlib.Analysis.Analytic.Order
public import Papers.arxiv_2510_20065.Basic
public import Papers.arxiv_2510_20065.ExteriorBoundary
public import Papers.arxiv_2510_20065.PolygonalBlaschke
public import Papers.arxiv_2510_20065.PolygonalTransport
public import Papers.arxiv_2510_20065.PolygonalWinding
public import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Finite Blaschke Rouché Counts and Polygonal Pre-Schwarzian Bridge

This module proves the analytic-order and Rouché multiplicity counts for finite Blaschke products
used in Section 4 (Theorems 4.12 and 4.14) of Hugo Arbeláez, Martin Chuaqui, Rodrigo Hernández, and
Willy Sierra, *On the localization of the poles of the best Möbius approximations of $f$*
(`arXiv:2510.20065v1`), together with the master interior polygonal bridge
`interior_polygonal_bridge` connecting Schwarz–Christoffel pre-Schwarzian sums to equation (16),
the Chuaqui–Duren–Osgood convex/concave vertex counts, and the `bmaPole` value counts.

## Main declarations

* `Papers.«arxiv-2510.20065».analyticOrderNatAt_blaschkeProduct`,
  `Papers.«arxiv-2510.20065».finsum_analyticOrderNatAt_blaschkeProduct`,
  `Papers.«arxiv-2510.20065».finsum_analyticOrderNatAt_pow_three_mul_blaschkeProduct`:
  analytic order of vanishing and unit-disk zero counts for `Complex.blaschkeProduct`.
* `Papers.«arxiv-2510.20065».theorem_4_12_i`,
  `Papers.«arxiv-2510.20065».theorem_4_12_ii`,
  `Papers.«arxiv-2510.20065».theorem_4_14_i`,
  `Papers.«arxiv-2510.20065».theorem_4_14_ii`: Rouché multiplicity counts for
  `B_m - w * B_k` and `z ^ 3 * B_k - w * B_m` on `Metric.ball (0 : ℂ) 1`.
* `Papers.«arxiv-2510.20065».interior_polygonal_bridge`: master bridge from any interior
  Schwarz–Christoffel pre-Schwarzian sum (`∑ i, e i = -2`) to equation (16), convex/concave vertex
  counts (`k + 1` and `m`), and exact `bmaPole` multiplicity counts.
-/

@[expose] public section

namespace Papers.arxiv_2510_20065

open Complex Filter Function Metric Set Topology
open scoped ComplexConjugate OnePoint Real

/-! ### Analytic order and Rouché counts for finite Blaschke products -/

section FiniteBlaschke

private lemma analyticOrderAt_blaschkeFactor {a z : ℂ} (ha : ‖a‖ < 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    analyticOrderAt (Complex.blaschkeFactor a) z = if a = z then 1 else 0 := by
  have hden : 1 - starRingEnd ℂ a * z ≠ 0 :=
    Complex.one_sub_conj_mul_ne_zero_of_isUnitDiscBlaschkeZeros
      (Complex.isUnitDiscBlaschkeZeros_singleton.mpr ha) (Multiset.mem_singleton_self a)
      (ball_subset_closedBall hz)
  split_ifs with h
  · subst h
    have hrew : Complex.blaschkeFactor a =
        (fun w : ℂ ↦ w - a) * (fun w : ℂ ↦ (1 - starRingEnd ℂ a * w)⁻¹) := by
      ext w; simp [Complex.blaschkeFactor_def, div_eq_mul_inv]
    have hinv : AnalyticAt ℂ (fun w : ℂ ↦ (1 - starRingEnd ℂ a * w)⁻¹) a :=
      (by fun_prop : AnalyticAt ℂ (fun w : ℂ ↦ 1 - starRingEnd ℂ a * w) a).inv hden
    rw [hrew, analyticOrderAt_mul (by fun_prop) hinv, analyticOrderAt_id_sub_const_self,
      hinv.analyticOrderAt_eq_zero.mpr (inv_ne_zero hden), add_zero]
  · exact (Complex.analyticOnNhd_blaschkeFactor a z fun heq ↦ hden (by
      rw [heq, sub_self])).analyticOrderAt_eq_zero.mpr (by
      rw [Complex.blaschkeFactor_def]; exact div_ne_zero (sub_ne_zero.mpr (Ne.symm h)) hden)

private lemma analyticOrderAt_blaschkeProduct (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    analyticOrderAt (Complex.blaschkeProduct u A) z = (A.count z : ENat) := by
  classical
  induction A using Multiset.induction_on with
  | empty =>
    rw [show Complex.blaschkeProduct u 0 = fun _ : ℂ ↦ (u : ℂ) from
        funext (Complex.blaschkeProduct_zero u),
      analyticAt_const.analyticOrderAt_eq_zero.mpr (Circle.coe_ne_zero u),
      Multiset.count_zero, Nat.cast_zero]
  | cons a s ih =>
    rw [Complex.isUnitDiscBlaschkeZeros_cons] at hA
    have hden : starRingEnd ℂ a * z ≠ 1 := fun heq ↦
      Complex.one_sub_conj_mul_ne_zero_of_isUnitDiscBlaschkeZeros
        (Complex.isUnitDiscBlaschkeZeros_singleton.mpr hA.1) (Multiset.mem_singleton_self a)
        (ball_subset_closedBall hz) (by rw [heq, sub_self])
    rw [show Complex.blaschkeProduct u (a ::ₘ s) = Complex.blaschkeFactor a *
        Complex.blaschkeProduct u s from funext (Complex.blaschkeProduct_cons u a s),
      analyticOrderAt_mul (Complex.analyticOnNhd_blaschkeFactor a z hden)
        (Complex.analyticOnNhd_blaschkeProduct_closedBall u hA.2 z (ball_subset_closedBall hz)),
      analyticOrderAt_blaschkeFactor hA.1 hz, ih hA.2]
    by_cases h : a = z
    · subst h; simp [Multiset.count_cons_self, add_comm]
    · simp [Multiset.count_cons_of_ne (Ne.symm h), h]

/-- At any point `z ∈ Metric.ball (0 : ℂ) 1`, the analytic order of vanishing of
`Complex.blaschkeProduct u A` equals `A.count z` when `Complex.IsUnitDiscBlaschkeZeros A`. -/
theorem analyticOrderNatAt_blaschkeProduct (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    analyticOrderNatAt (Complex.blaschkeProduct u A) z = A.count z := by
  classical
  rw [analyticOrderNatAt, analyticOrderAt_blaschkeProduct u hA hz, ENat.toNat_natCast]

/-- The total number of zeros of `Complex.blaschkeProduct u A` in `Metric.ball (0 : ℂ) 1`,
counted with multiplicity, equals `A.card` when `Complex.IsUnitDiscBlaschkeZeros A`. -/
theorem finsum_analyticOrderNatAt_blaschkeProduct (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) :
    (∑ᶠ z ∈ Metric.ball (0 : ℂ) 1, analyticOrderNatAt (Complex.blaschkeProduct u A) z) =
      A.card := by
  classical
  have hsub : (A.toFinset : Set ℂ) ⊆ Metric.ball (0 : ℂ) 1 := fun z hz ↦
    mem_ball_zero_iff.mpr (hA z (Multiset.mem_toFinset.mp hz))
  have hsum : (∑ᶠ z ∈ Metric.ball (0 : ℂ) 1, analyticOrderNatAt (Complex.blaschkeProduct u A) z) =
      ∑ z ∈ A.toFinset, analyticOrderNatAt (Complex.blaschkeProduct u A) z :=
    finsum_mem_eq_sum_of_subset _ (fun z ⟨hzb, hord⟩ ↦ by
      rw [Function.mem_support, analyticOrderNatAt_blaschkeProduct u hA hzb] at hord
      exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr (Multiset.count_ne_zero.mp hord))) hsub
  rw [hsum, Finset.sum_congr rfl fun z hz ↦ analyticOrderNatAt_blaschkeProduct u hA (hsub hz),
    Multiset.toFinset_sum_count_eq]

/-- The total number of zeros of `w ↦ w ^ 3 * Complex.blaschkeProduct u A w` in
`Metric.ball (0 : ℂ) 1`, counted with multiplicity, equals `A.card + 3` when
`Complex.IsUnitDiscBlaschkeZeros A`. -/
theorem finsum_analyticOrderNatAt_pow_three_mul_blaschkeProduct (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) :
    (∑ᶠ z ∈ Metric.ball (0 : ℂ) 1,
      analyticOrderNatAt (fun w ↦ w ^ 3 * Complex.blaschkeProduct u A w) z) = A.card + 3 := by
  classical
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hpt : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      analyticOrderNatAt (fun w : ℂ ↦ w ^ 3 * Complex.blaschkeProduct u A w) z =
        (if z = 0 then 3 else 0) + analyticOrderNatAt (Complex.blaschkeProduct u A) z := by
    intro z hz
    have hB := Complex.analyticOnNhd_blaschkeProduct_closedBall u hA z (ball_subset_closedBall hz)
    have hrew : (fun w : ℂ ↦ w ^ 3 * Complex.blaschkeProduct u A w) =
        (fun w : ℂ ↦ w ^ 3) * Complex.blaschkeProduct u A := rfl
    rw [analyticOrderNatAt, analyticOrderNatAt, hrew, analyticOrderAt_mul (by fun_prop) hB]
    split_ifs with hz0
    · subst hz0
      rw [show (fun w : ℂ ↦ w ^ 3) = ((· - (0 : ℂ)) ^ 3) from funext fun w ↦ by simp,
        analyticOrderAt_centeredMonomial, analyticOrderAt_blaschkeProduct u hA h0_mem,
        ENat.toNat_add (ENat.natCast_ne_top 3) (ENat.natCast_ne_top _),
        ENat.toNat_natCast, ENat.toNat_natCast]
    · rw [(by fun_prop : AnalyticAt ℂ (fun w : ℂ ↦ w ^ 3) z).analyticOrderAt_eq_zero.mpr
          (pow_ne_zero 3 hz0), zero_add, zero_add]
  have hsub0 : Metric.ball (0 : ℂ) 1 ∩
      Function.support (fun z : ℂ ↦ if z = 0 then (3 : ℕ) else 0) ⊆ ({0} : Finset ℂ) :=
    fun z ⟨_, hz⟩ ↦ by rw [Function.mem_support] at hz; by_contra h; simp_all
  have hsupp2 : (Metric.ball (0 : ℂ) 1 ∩
      Function.support (analyticOrderNatAt (Complex.blaschkeProduct u A))).Finite :=
    A.toFinset.finite_toSet.subset fun z ⟨hzb, hz⟩ ↦ by
      rw [Function.mem_support, analyticOrderNatAt_blaschkeProduct u hA hzb] at hz
      exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr (Multiset.count_ne_zero.mp hz))
  have hite : (∑ᶠ z ∈ Metric.ball (0 : ℂ) 1, if z = (0 : ℂ) then (3 : ℕ) else 0) = 3 := by
    rw [finsum_mem_eq_sum_of_subset _ hsub0 (by simp [h0_mem])]; simp
  rw [finsum_mem_congr rfl hpt,
    finsum_mem_add_distrib' (({0} : Finset ℂ).finite_toSet.subset hsub0) hsupp2, hite,
    finsum_analyticOrderNatAt_blaschkeProduct u hA, add_comm]

private lemma finsum_analyticOrderNatAt_const_mul {c : ℂ} (hc : c ≠ 0) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) 1)) :
    (∑ᶠ z ∈ Metric.ball (0 : ℂ) 1, analyticOrderNatAt (fun w ↦ c * g w) z) =
      ∑ᶠ z ∈ Metric.ball (0 : ℂ) 1, analyticOrderNatAt g z := by
  refine finsum_mem_congr rfl fun z hz ↦ ?_
  rw [analyticOrderNatAt, analyticOrderNatAt,
    show (fun w : ℂ ↦ c * g w) = (fun _ : ℂ ↦ c) * g from rfl,
    analyticOrderAt_mul analyticAt_const (hg z hz),
    analyticAt_const.analyticOrderAt_eq_zero.mpr hc, zero_add]

/-- **Theorem 4.12 (i) (Rouché count for `1 < ‖b‖`)**: the number of solutions in
`Metric.ball (0 : ℂ) 1` (counted with multiplicity) to `B_m z - b * B_k z = 0` equals `A_k.card`. -/
theorem theorem_4_12_i (u_k u_m : Circle) {A_k A_m : Multiset ℂ}
    (hA_k : Complex.IsUnitDiscBlaschkeZeros A_k) (hA_m : Complex.IsUnitDiscBlaschkeZeros A_m)
    {b : ℂ} (hb : 1 < ‖b‖) :
    (∑ᶠ z ∈ Metric.ball (0 : ℂ) 1,
      analyticOrderNatAt
        (fun z ↦ Complex.blaschkeProduct u_m A_m z - b * Complex.blaschkeProduct u_k A_k z)
        z) = A_k.card := by
  have han_k := Complex.analyticOnNhd_blaschkeProduct_closedBall u_k hA_k
  have han_m := Complex.analyticOnNhd_blaschkeProduct_closedBall u_m hA_m
  have hf1 : AnalyticOnNhd ℂ (fun z ↦ -b * Complex.blaschkeProduct u_k A_k z)
      (Metric.closedBall (0 : ℂ) 1) := (analyticOnNhd_const (v := -b)).mul han_k
  have hf2 : AnalyticOnNhd ℂ
      (fun z ↦ Complex.blaschkeProduct u_m A_m z - b * Complex.blaschkeProduct u_k A_k z)
      (Metric.closedBall (0 : ℂ) 1) := han_m.sub ((analyticOnNhd_const (v := b)).mul han_k)
  have hrouche := TauCeti.rouche hf1 hf2 fun z hz ↦ by
    rw [show -b * Complex.blaschkeProduct u_k A_k z -
        (Complex.blaschkeProduct u_m A_m z - b * Complex.blaschkeProduct u_k A_k z) =
        -Complex.blaschkeProduct u_m A_m z by ring,
      norm_neg, Complex.norm_blaschkeProduct_eq_one u_m hA_m hz, norm_mul, norm_neg,
      Complex.norm_blaschkeProduct_eq_one u_k hA_k hz, mul_one]
    exact hb
  rw [← hrouche, finsum_analyticOrderNatAt_const_mul
      (neg_ne_zero.mpr (norm_pos_iff.mp (zero_lt_one.trans hb)))
      (han_k.mono ball_subset_closedBall),
    finsum_analyticOrderNatAt_blaschkeProduct u_k hA_k]

/-- **Theorem 4.12 (ii) (Rouché count for `‖a‖ < 1`)**: the number of solutions in
`Metric.ball (0 : ℂ) 1` (counted with multiplicity) to `B_m z - a * B_k z = 0` equals `A_m.card`. -/
theorem theorem_4_12_ii (u_k u_m : Circle) {A_k A_m : Multiset ℂ}
    (hA_k : Complex.IsUnitDiscBlaschkeZeros A_k) (hA_m : Complex.IsUnitDiscBlaschkeZeros A_m)
    {a : ℂ} (ha : ‖a‖ < 1) :
    (∑ᶠ z ∈ Metric.ball (0 : ℂ) 1,
      analyticOrderNatAt
        (fun z ↦ Complex.blaschkeProduct u_m A_m z - a * Complex.blaschkeProduct u_k A_k z)
        z) = A_m.card := by
  have han_k := Complex.analyticOnNhd_blaschkeProduct_closedBall u_k hA_k
  have han_m := Complex.analyticOnNhd_blaschkeProduct_closedBall u_m hA_m
  have hf2 : AnalyticOnNhd ℂ
      (fun z ↦ Complex.blaschkeProduct u_m A_m z - a * Complex.blaschkeProduct u_k A_k z)
      (Metric.closedBall (0 : ℂ) 1) := han_m.sub ((analyticOnNhd_const (v := a)).mul han_k)
  have hrouche := TauCeti.rouche han_m hf2 fun z hz ↦ by
    rw [show Complex.blaschkeProduct u_m A_m z -
        (Complex.blaschkeProduct u_m A_m z - a * Complex.blaschkeProduct u_k A_k z) =
        a * Complex.blaschkeProduct u_k A_k z by ring,
      norm_mul, Complex.norm_blaschkeProduct_eq_one u_k hA_k hz, mul_one,
      Complex.norm_blaschkeProduct_eq_one u_m hA_m hz]
    exact ha
  rw [← hrouche, finsum_analyticOrderNatAt_blaschkeProduct u_m hA_m]

/-- **Theorem 4.14 (i) (Rouché count for `1 < ‖b‖`)**: the number of solutions in
`Metric.ball (0 : ℂ) 1` (counted with multiplicity) to `z ^ 3 * B_k z - b * B_m z = 0` equals
`A_m.card`. -/
theorem theorem_4_14_i (u_k u_m : Circle) {A_k A_m : Multiset ℂ}
    (hA_k : Complex.IsUnitDiscBlaschkeZeros A_k) (hA_m : Complex.IsUnitDiscBlaschkeZeros A_m)
    {b : ℂ} (hb : 1 < ‖b‖) :
    (∑ᶠ z ∈ Metric.ball (0 : ℂ) 1,
      analyticOrderNatAt
        (fun z ↦
          z ^ 3 * Complex.blaschkeProduct u_k A_k z - b * Complex.blaschkeProduct u_m A_m z)
        z) = A_m.card := by
  have han_k := Complex.analyticOnNhd_blaschkeProduct_closedBall u_k hA_k
  have han_m := Complex.analyticOnNhd_blaschkeProduct_closedBall u_m hA_m
  have hf1 : AnalyticOnNhd ℂ (fun z ↦ -b * Complex.blaschkeProduct u_m A_m z)
      (Metric.closedBall (0 : ℂ) 1) := (analyticOnNhd_const (v := -b)).mul han_m
  have hf2 : AnalyticOnNhd ℂ (fun z ↦
      z ^ 3 * Complex.blaschkeProduct u_k A_k z - b * Complex.blaschkeProduct u_m A_m z)
      (Metric.closedBall (0 : ℂ) 1) :=
    ((by fun_prop : AnalyticOnNhd ℂ (fun z : ℂ ↦ z ^ 3) (Metric.closedBall 0 1)).mul han_k).sub
      ((analyticOnNhd_const (v := b)).mul han_m)
  have hrouche := TauCeti.rouche hf1 hf2 fun z hz ↦ by
    rw [show -b * Complex.blaschkeProduct u_m A_m z -
        (z ^ 3 * Complex.blaschkeProduct u_k A_k z - b * Complex.blaschkeProduct u_m A_m z) =
        -(z ^ 3 * Complex.blaschkeProduct u_k A_k z) by ring,
      norm_neg, norm_mul, norm_pow, mem_sphere_zero_iff_norm.mp hz, one_pow, one_mul,
      Complex.norm_blaschkeProduct_eq_one u_k hA_k hz, norm_mul, norm_neg,
      Complex.norm_blaschkeProduct_eq_one u_m hA_m hz, mul_one]
    exact hb
  rw [← hrouche, finsum_analyticOrderNatAt_const_mul
      (neg_ne_zero.mpr (norm_pos_iff.mp (zero_lt_one.trans hb)))
      (han_m.mono ball_subset_closedBall),
    finsum_analyticOrderNatAt_blaschkeProduct u_m hA_m]

/-- **Theorem 4.14 (ii) (Rouché count for `‖a‖ < 1`)**: the number of solutions in
`Metric.ball (0 : ℂ) 1` (counted with multiplicity) to `z ^ 3 * B_k z - a * B_m z = 0` equals
`A_k.card + 3`. -/
theorem theorem_4_14_ii (u_k u_m : Circle) {A_k A_m : Multiset ℂ}
    (hA_k : Complex.IsUnitDiscBlaschkeZeros A_k) (hA_m : Complex.IsUnitDiscBlaschkeZeros A_m)
    {a : ℂ} (ha : ‖a‖ < 1) :
    (∑ᶠ z ∈ Metric.ball (0 : ℂ) 1,
      analyticOrderNatAt
        (fun z ↦
          z ^ 3 * Complex.blaschkeProduct u_k A_k z - a * Complex.blaschkeProduct u_m A_m z)
        z) = A_k.card + 3 := by
  have han_k := Complex.analyticOnNhd_blaschkeProduct_closedBall u_k hA_k
  have han_m := Complex.analyticOnNhd_blaschkeProduct_closedBall u_m hA_m
  have hf1 : AnalyticOnNhd ℂ (fun z ↦ z ^ 3 * Complex.blaschkeProduct u_k A_k z)
      (Metric.closedBall (0 : ℂ) 1) :=
    (by fun_prop : AnalyticOnNhd ℂ (fun z : ℂ ↦ z ^ 3) (Metric.closedBall 0 1)).mul han_k
  have hf2 : AnalyticOnNhd ℂ (fun z ↦
      z ^ 3 * Complex.blaschkeProduct u_k A_k z - a * Complex.blaschkeProduct u_m A_m z)
      (Metric.closedBall (0 : ℂ) 1) := hf1.sub ((analyticOnNhd_const (v := a)).mul han_m)
  have hrouche := TauCeti.rouche hf1 hf2 fun z hz ↦ by
    rw [show z ^ 3 * Complex.blaschkeProduct u_k A_k z -
        (z ^ 3 * Complex.blaschkeProduct u_k A_k z - a * Complex.blaschkeProduct u_m A_m z) =
        a * Complex.blaschkeProduct u_m A_m z by ring,
      norm_mul, Complex.norm_blaschkeProduct_eq_one u_m hA_m hz, mul_one, norm_mul, norm_pow,
      mem_sphere_zero_iff_norm.mp hz, one_pow, one_mul,
      Complex.norm_blaschkeProduct_eq_one u_k hA_k hz]
    exact ha
  rw [← hrouche, finsum_analyticOrderNatAt_pow_three_mul_blaschkeProduct u_k hA_k]

end FiniteBlaschke

/-! ### Master interior polygonal bridge -/

/-- Helper comparing `∑ᶠ` of a `ℕ`-valued multiplicity function over `{z ∈ S | P z}` against `S`
when the second function vanishes wherever `¬ P z`. -/
theorem finsum_analyticOrderNatAt_filter_eq {S : Set ℂ} {P : ℂ → Prop} {g₁ g₂ : ℂ → ℕ}
    (heq : ∀ z ∈ S, P z → g₁ z = g₂ z)
    (hzero : ∀ z ∈ S, ¬ P z → g₂ z = 0) :
    (∑ᶠ z ∈ {z ∈ S | P z}, g₁ z) = ∑ᶠ z ∈ S, g₂ z :=
  (finsum_mem_congr (s := {z ∈ S | P z}) (t := {z ∈ S | P z}) rfl fun z ⟨hz, hp⟩ ↦
    heq z hz hp).trans
    (finsum_mem_inter_support_eq' g₂ {z ∈ S | P z} S fun z hsupp ↦
      ⟨fun ⟨hz, _⟩ ↦ hz,
        fun hz ↦ ⟨hz, Classical.byContradiction fun hnp ↦ hsupp (hzero z hz hnp)⟩⟩)

/-- Master bridge from an interior Schwarz–Christoffel pre-Schwarzian sum (`∑ i, e i = -2`) to the
Chuaqui–Duren–Osgood Blaschke factorization (16), convex/concave vertex counts, and the direct
multiplicity-weighted counts of `bmaPole f z = w` on `{z ∈ ball 0 1 | f''(z) ≠ 0}`. -/
theorem interior_polygonal_bridge {ι : Type*} [Fintype ι] {f : ℂ → ℂ}
    (hlu : IsLocallyUnivalentOnDisc f) {w₀ : ι → Circle} (hw₀ : Injective w₀) {e : ι → ℝ}
    (hsum : ∑ i, e i = -2)
    (hpre : ∀ z ∈ Metric.ball (0 : ℂ) 1, preSchwarzian f z = ∑ i, (e i : ℂ) / (z - (w₀ i : ℂ))) :
    ∃ (u_k u_m : Circle) (A_k A_m : Multiset ℂ),
      Complex.IsUnitDiscBlaschkeZeros A_k ∧
      Complex.IsUnitDiscBlaschkeZeros A_m ∧
      Disjoint A_k A_m ∧
      A_k.card + 1 = (Finset.univ.filter fun i : ι ↦ e i < 0).card ∧
      A_m.card = (Finset.univ.filter fun i : ι ↦ 0 < e i).card ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        Complex.blaschkeProduct u_m A_m z - z * Complex.blaschkeProduct u_k A_k z ≠ 0 ∧
        preSchwarzian f z =
          2 * Complex.blaschkeProduct u_k A_k z /
            (Complex.blaschkeProduct u_m A_m z - z * Complex.blaschkeProduct u_k A_k z)) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        (iteratedDeriv 2 f z = 0 ↔ Complex.blaschkeProduct u_k A_k z = 0) ∧
        (iteratedDeriv 2 f z = 0 → bmaPoleSphere f z = OnePoint.infty) ∧
        (iteratedDeriv 2 f z ≠ 0 →
          bmaPole f z = Complex.blaschkeProduct u_m A_m z / Complex.blaschkeProduct u_k A_k z ∧
          bmaPoleSphere f z = ((bmaPole f z : ℂ) : OnePoint ℂ))) ∧
      (∀ b : ℂ, 1 < ‖b‖ →
        (∑ᶠ z ∈ {z ∈ Metric.ball (0 : ℂ) 1 | iteratedDeriv 2 f z ≠ 0},
          analyticOrderNatAt (fun ζ ↦ bmaPole f ζ - b) z) = A_k.card) ∧
      (∀ a : ℂ, ‖a‖ < 1 →
        (∑ᶠ z ∈ {z ∈ Metric.ball (0 : ℂ) 1 | iteratedDeriv 2 f z ≠ 0},
          analyticOrderNatAt (fun ζ ↦ bmaPole f ζ - a) z) = A_m.card) := by
  obtain ⟨M, w', e', hw', he', hsum', _, hpf', _, hcard_neg, hcard_pos⟩ :=
    filter_nonzero_exponents w₀ hw₀ e
  rw [hsum] at hsum'
  obtain ⟨u_k, u_m, A_k, A_m, hAk, hAm, hdisj, hcardM, _, hden_cl, hfac_cl, _, hsph⟩ :=
    exists_blaschkeQuotient_of_preSchwarzian_sum w' hw' e' he' hsum'
  obtain ⟨hvc_k, hvc_m⟩ := vertex_counts_of_interior_blaschkeQuotient w' hw' e' he' hsum'
    hAk hAm hcardM hsph
  let B_k := Complex.blaschkeProduct u_k A_k
  let B_m := Complex.blaschkeProduct u_m A_m
  have hnot_w' : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ j : Fin M, z ≠ (w' j : ℂ) := fun z hz j heq ↦ by
    have hn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    rw [heq, Circle.norm_coe] at hn; exact lt_irrefl 1 hn
  have hpre_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      B_m z - z * B_k z ≠ 0 ∧ preSchwarzian f z = 2 * B_k z / (B_m z - z * B_k z) := fun z hz ↦
    ⟨hden_cl z (ball_subset_closedBall hz) (hnot_w' z hz),
      (hpre z hz).trans ((hpf' z).symm.trans
        (hfac_cl z (ball_subset_closedBall hz) (hnot_w' z hz)))⟩
  have hpole_pt : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (iteratedDeriv 2 f z = 0 ↔ B_k z = 0) ∧
      (iteratedDeriv 2 f z = 0 → bmaPoleSphere f z = OnePoint.infty) ∧
      (iteratedDeriv 2 f z ≠ 0 →
        bmaPole f z = B_m z / B_k z ∧
        bmaPoleSphere f z = ((bmaPole f z : ℂ) : OnePoint ℂ)) := fun z hz ↦ by
    obtain ⟨hden_z, hpz⟩ := hpre_eq z hz
    have hdf : deriv f z ≠ 0 := hlu.2 z hz
    have hiff0 : iteratedDeriv 2 f z = 0 ↔ B_k z = 0 := by
      have hpz' := hpz
      rw [preSchwarzian_apply, div_eq_iff hdf] at hpz'
      rw [hpz', mul_eq_zero, or_iff_left hdf, div_eq_zero_iff, or_iff_left hden_z,
        mul_eq_zero, or_iff_right two_ne_zero]
    refine ⟨hiff0, fun hf2 ↦ bmaPoleSphere_of_iteratedDeriv_two_eq_zero hf2, fun hf2 ↦ ?_⟩
    have hBk_ne : B_k z ≠ 0 := mt hiff0.mpr hf2
    have hpole : bmaPole f z = B_m z / B_k z := by
      rw [bmaPole_eq_add_two_div_preSchwarzian, hpz]; field_simp [hBk_ne, hden_z]; ring
    exact ⟨hpole, by rw [bmaPoleSphere_of_iteratedDeriv_two_ne_zero hf2, hpole]⟩
  have hcount_eq : ∀ w : ℂ,
      (∑ᶠ z ∈ {z ∈ Metric.ball (0 : ℂ) 1 | iteratedDeriv 2 f z ≠ 0},
        analyticOrderNatAt (fun ζ ↦ bmaPole f ζ - w) z) =
      ∑ᶠ z ∈ Metric.ball (0 : ℂ) 1, analyticOrderNatAt (fun ζ ↦ B_m ζ - w * B_k ζ) z := fun w ↦ by
    have han_k := Complex.analyticOnNhd_blaschkeProduct_closedBall u_k hAk
    have han_m := Complex.analyticOnNhd_blaschkeProduct_closedBall u_m hAm
    refine finsum_analyticOrderNatAt_filter_eq (fun z hz hf2 ↦ ?_) (fun z hz hf2 ↦ ?_)
    · have hBk_z : B_k z ≠ 0 := mt (hpole_pt z hz).1.mpr hf2
      have hBk_ev : ∀ᶠ ζ in 𝓝 z, B_k ζ ≠ 0 :=
        (han_k z (ball_subset_closedBall hz)).continuousAt.eventually_ne hBk_z
      refine analyticOrderNatAt_quotient_sub (han_m z (ball_subset_closedBall hz))
        (han_k z (ball_subset_closedBall hz)) hBk_z ?_
      filter_upwards [isOpen_ball.mem_nhds hz, hBk_ev] with ζ hζb hBkζ
      exact ((hpole_pt ζ hζb).2.2 (mt (hpole_pt ζ hζb).1.mp hBkζ)).1
    · push Not at hf2
      have hBk0 : B_k z = 0 := (hpole_pt z hz).1.mp hf2
      have hBm_ne : B_m z ≠ 0 := fun hBm0 ↦ Multiset.disjoint_left.mp hdisj
        ((Complex.blaschkeProduct_eq_zero_iff u_k hAk hz).mp hBk0)
        ((Complex.blaschkeProduct_eq_zero_iff u_m hAm hz).mp hBm0)
      have han_sub : AnalyticAt ℂ (fun ζ ↦ B_m ζ - w * B_k ζ) z :=
        (han_m z (ball_subset_closedBall hz)).sub
          (analyticAt_const.mul (han_k z (ball_subset_closedBall hz)))
      have hval_ne : (fun ζ ↦ B_m ζ - w * B_k ζ) z ≠ 0 := by
        dsimp
        rw [hBk0, mul_zero, sub_zero]
        exact hBm_ne
      rw [analyticOrderNatAt, han_sub.analyticOrderAt_eq_zero.mpr hval_ne, ENat.toNat_zero]
  refine ⟨u_k, u_m, A_k, A_m, hAk, hAm, hdisj, hvc_k.trans hcard_neg, hvc_m.trans hcard_pos,
    hpre_eq, hpole_pt, fun b hb ↦ (hcount_eq b).trans (theorem_4_12_i u_k u_m hAk hAm hb),
    fun a ha ↦ (hcount_eq a).trans (theorem_4_12_ii u_k u_m hAk hAm ha)⟩

end Papers.arxiv_2510_20065
