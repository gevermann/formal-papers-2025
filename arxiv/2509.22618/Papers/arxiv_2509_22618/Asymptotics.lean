module

/- Source paper attribution (adapted work):
   Adapted from: A. David Christopher, "The Number of Parts in the (Distinct) Partitions with
   Parts from a Set", arXiv:2509.22618 (v1), https://arxiv.org/abs/2509.22618 (published in
   Integers, Vol. 21 (2021), #A41).
   Copyright (c) 2025 A. David Christopher, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author or licensors is implied. See
   Papers/arxiv-2509.22618/README.md.
-/

public import Papers.arxiv_2509_22618.Defs
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Asymptotic Estimate of Total Part Counts for Finite Part Sets

This module proves the quasi-polynomial representations and asymptotic formulas for the
`A`-restricted partition count $p_A(n)$ and total-part-count function $N_A^p(n)$ when
$A \subset \mathbb{N}$ is a finite set of positive integers with $\gcd(A) = 1$, establishing
Christopher–Christober's quasi-polynomial representation of $p_A(n)$, Netto's asymptotic
estimate, and the main asymptotic theorem for $N_A^p(n)$ unconditionally in Lean with standard
axioms.

## Main declarations

* `Papers.«arxiv-2509.22618».exists_poly_restrictedCount_mul_add`: quasi-polynomial representation
  of `restrictedCount (A : Set ℕ)` along each residue class modulo `∏ a ∈ A, a`.
* `Papers.«arxiv-2509.22618».isEquivalent_restrictedCount`,
  `Papers.«arxiv-2509.22618».tendsto_restrictedCount_div_pow`: Netto's asymptotic estimate for
  `restrictedCount (A : Set ℕ)`.
* `Papers.«arxiv-2509.22618».exists_poly_numParts_mul_add`,
  `Papers.«arxiv-2509.22618».leadingCoeff_numParts_eq`,
  `Papers.«arxiv-2509.22618».exists_poly_numParts_mul_add_erased_prod`: quasi-polynomial
  representation of `numParts (A : Set ℕ)` along each residue class modulo `∏ a ∈ A, a` and its
  erased-product leading-coefficient forms.
* `Papers.«arxiv-2509.22618».isEquivalent_numParts`,
  `Papers.«arxiv-2509.22618».tendsto_numParts_div_pow`,
  `Papers.«arxiv-2509.22618».tendsto_numParts_mul_add_div_pow`: main asymptotic estimate for
  `numParts (A : Set ℕ)` and its residue-class limit form.
* `Papers.«arxiv-2509.22618».pos_singleton_one`, `Papers.«arxiv-2509.22618».gcd_singleton_one`,
  `Papers.«arxiv-2509.22618».isEquivalent_numParts_singleton_one`,
  `Papers.«arxiv-2509.22618».pos_two_three`, `Papers.«arxiv-2509.22618».gcd_two_three`,
  `Papers.«arxiv-2509.22618».restrictedCount_two_three_degree_ne_two`,
  `Papers.«arxiv-2509.22618».isEquivalent_numParts_two_three`,
  `Papers.«arxiv-2509.22618».pos_two_three_five`, `Papers.«arxiv-2509.22618».gcd_two_three_five`,
  `Papers.«arxiv-2509.22618».isEquivalent_numParts_two_three_five`: concrete non-vacuity witnesses
  for `A = {1}`, `A = {2, 3}`, and `A = {2, 3, 5}`.

## Source correspondence

Source file: `manuscript-new.tex`, Section 3 (lines 536--702):

* Lemma 1 (lines 540--547):
  `Papers.«arxiv-2509.22618».exists_poly_restrictedCount_mul_add`,
  `Papers.«arxiv-2509.22618».restrictedCount_two_three_degree_ne_two`,
  `Papers.«arxiv-2509.22618».isEquivalent_restrictedCount`,
  `Papers.«arxiv-2509.22618».tendsto_restrictedCount_div_pow`.
* Theorem 8, Eq. (45) (lines 549--702): `Papers.«arxiv-2509.22618».exists_poly_numParts_mul_add`,
  `Papers.«arxiv-2509.22618».leadingCoeff_numParts_eq`,
  `Papers.«arxiv-2509.22618».exists_poly_numParts_mul_add_erased_prod`,
  `Papers.«arxiv-2509.22618».isEquivalent_numParts`,
  `Papers.«arxiv-2509.22618».tendsto_numParts_div_pow`,
  `Papers.«arxiv-2509.22618».tendsto_numParts_mul_add_div_pow`.

## Formalization Notes

In Section 3 of `manuscript-new.tex`, the informal summary on line 539 writes degree `k` for
the quasi-polynomial of `p_A` where Lemma 1 (line 546) states degree `k - 1` (witnessed
at `A = {2, 3}` by `Papers.«arxiv-2509.22618».restrictedCount_two_three_degree_ne_two`), and
displayed products in the proof of Theorem 8 (e.g. line 556) write `0 ≤ j ≤ k` for the
index range `1 ≤ j ≤ k`.
-/

@[expose] public section

namespace Papers.arxiv_2509_22618

open Nat.Partition
open scoped BigOperators Asymptotics Polynomial Topology

private lemma nonempty_of_gcd_eq_one {A : Finset ℕ} (hgcd : A.gcd id = 1) : A.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.gcd_empty] at hgcd
  exact Nat.zero_ne_one hgcd

/-! ### Generating functions for restricted counts and total part counts -/

private noncomputable def restrictedRatSeries (A : Set ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ (restrictedCount A n : ℚ)

private noncomputable def numPartsRatSeries (A : Set ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ (numParts A n : ℚ)

private noncomputable def partCountRatSeries (A : Set ℕ) (b : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ (partCount A b n : ℚ)

private noncomputable def multSeries (b : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ if b ∣ n then ((n / b : ℕ) : ℚ) else 0

private lemma coeff_restrictedRatSeries (A : Set ℕ) (n : ℕ) :
    PowerSeries.coeff n (restrictedRatSeries A) = (restrictedCount A n : ℚ) :=
  PowerSeries.coeff_mk _ _

private lemma coeff_numPartsRatSeries (A : Set ℕ) (n : ℕ) :
    PowerSeries.coeff n (numPartsRatSeries A) = (numParts A n : ℚ) :=
  PowerSeries.coeff_mk _ _

private lemma coeff_partCountRatSeries (A : Set ℕ) (b n : ℕ) :
    PowerSeries.coeff n (partCountRatSeries A b) = (partCount A b n : ℚ) :=
  PowerSeries.coeff_mk _ _

private lemma coeff_multSeries (b n : ℕ) :
    PowerSeries.coeff n (multSeries b) = if b ∣ n then ((n / b : ℕ) : ℚ) else 0 :=
  PowerSeries.coeff_mk _ _

private lemma restrictedRatSeries_empty : restrictedRatSeries (∅ : Set ℕ) = 1 := by
  ext n
  rw [coeff_restrictedRatSeries, restrictedCount_empty, PowerSeries.coeff_one]
  split_ifs <;> simp

private lemma restrictedRatSeries_singleton_mul_one_sub {a : ℕ} (ha : 0 < a) :
    restrictedRatSeries ({a} : Set ℕ) * (1 - PowerSeries.X ^ a) = 1 := by
  ext n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', coeff_restrictedRatSeries,
    coeff_restrictedRatSeries, PowerSeries.coeff_one, restrictedCount_singleton ha,
    restrictedCount_singleton ha]
  by_cases hle : a ≤ n
  · have hne : n ≠ 0 := by omega
    by_cases hdvd : a ∣ n
    · have hdvd' : a ∣ n - a := Nat.dvd_sub hdvd (dvd_refl a)
      simp [hle, hne, hdvd, hdvd']
    · have hndvd' : ¬ a ∣ n - a := fun h ↦ hdvd (by
        rw [← Nat.sub_add_cancel hle]; exact dvd_add h (dvd_refl a))
      simp [hle, hne, hdvd, hndvd']
  · have hlt : n < a := lt_of_not_ge hle
    rcases eq_or_ne n 0 with rfl | hne
    · simp [hle]
    · have hndvd : ¬ a ∣ n := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hne) hlt
      simp [hle, hne, hndvd]

private lemma restrictedRatSeries_union {A B : Set ℕ} (hAB : Disjoint (A \ {0}) (B \ {0})) :
    restrictedRatSeries (A ∪ B) = restrictedRatSeries A * restrictedRatSeries B := by
  ext n
  rw [coeff_restrictedRatSeries, restrictedCount_union_eq_sum hAB n, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y ↦ PowerSeries.coeff x (restrictedRatSeries A) *
        PowerSeries.coeff y (restrictedRatSeries B)) n]
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_restrictedRatSeries, coeff_restrictedRatSeries]

private lemma restrictedRatSeries_mul_prod_one_sub (A : Finset ℕ) (hpos : ∀ a ∈ A, 0 < a) :
    restrictedRatSeries (A : Set ℕ) * ∏ a ∈ A, (1 - PowerSeries.X ^ a) = 1 := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [restrictedRatSeries_empty]
  | @insert a s has ih =>
    have ha_pos : 0 < a := hpos a (Finset.mem_insert_self a s)
    have hs_pos : ∀ b ∈ s, 0 < b := fun b hb ↦ hpos b (Finset.mem_insert_of_mem hb)
    have hdisj : Disjoint (({a} : Set ℕ) \ {0}) ((s : Set ℕ) \ {0}) := by
      rw [Set.disjoint_left]
      rintro x ⟨rfl, _⟩ ⟨hxs, _⟩
      exact has hxs
    have hset : ((insert a s : Finset ℕ) : Set ℕ) = ({a} : Set ℕ) ∪ (s : Set ℕ) := by
      ext x; simp
    rw [hset, restrictedRatSeries_union hdisj, Finset.prod_insert has]
    calc
      (restrictedRatSeries {a} * restrictedRatSeries (s : Set ℕ)) *
          ((1 - PowerSeries.X ^ a) * ∏ b ∈ s, (1 - PowerSeries.X ^ b))
        = (restrictedRatSeries {a} * (1 - PowerSeries.X ^ a)) *
            (restrictedRatSeries (s : Set ℕ) * ∏ b ∈ s, (1 - PowerSeries.X ^ b)) := by ring
      _ = 1 * 1 := by rw [restrictedRatSeries_singleton_mul_one_sub ha_pos, ih hs_pos]
      _ = 1 := mul_one 1

private lemma multSeries_mul_one_sub {b : ℕ} (hb : 0 < b) :
    multSeries b * (1 - PowerSeries.X ^ b) = restrictedRatSeries {b} * PowerSeries.X ^ b := by
  ext n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul_X_pow',
    coeff_multSeries, coeff_multSeries, coeff_restrictedRatSeries, restrictedCount_singleton hb]
  by_cases hle : b ≤ n
  · by_cases hbn : b ∣ n
    · have hbn' : b ∣ n - b := Nat.dvd_sub hbn (dvd_refl b)
      have hdiv : (n - b) / b + 1 = n / b := by
        rcases hbn with ⟨k, rfl⟩
        have hk : 1 ≤ k := by nlinarith
        rw [show b * k - b = b * (k - 1) by rw [Nat.mul_sub_left_distrib, mul_one],
          Nat.mul_div_cancel_left _ hb, Nat.mul_div_cancel_left _ hb]
        omega
      simp only [hle, hbn, hbn', ↓reduceIte, Nat.cast_one]
      rw [← hdiv, Nat.cast_add, Nat.cast_one]
      ring
    · have hnbn' : ¬ b ∣ n - b := fun h ↦ hbn (by
        rw [← Nat.sub_add_cancel hle]; exact dvd_add h (dvd_refl b))
      simp [hle, hbn, hnbn']
  · have hlt : n < b := lt_of_not_ge hle
    rcases eq_or_ne n 0 with rfl | hne
    · simp [hle]
    · have hndvd : ¬ b ∣ n := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hne) hlt
      simp [hle, hndvd]

private lemma multSeries_mul_one_sub_sq {b : ℕ} (hb : 0 < b) :
    multSeries b * (1 - PowerSeries.X ^ b) ^ 2 = PowerSeries.X ^ b := by
  calc
    multSeries b * (1 - PowerSeries.X ^ b) ^ 2
      = (multSeries b * (1 - PowerSeries.X ^ b)) * (1 - PowerSeries.X ^ b) := by ring
    _ = (restrictedRatSeries {b} * PowerSeries.X ^ b) * (1 - PowerSeries.X ^ b) := by
        rw [multSeries_mul_one_sub hb]
    _ = (restrictedRatSeries {b} * (1 - PowerSeries.X ^ b)) * PowerSeries.X ^ b := by ring
    _ = 1 * PowerSeries.X ^ b := by rw [restrictedRatSeries_singleton_mul_one_sub hb]
    _ = PowerSeries.X ^ b := one_mul _

private lemma partCountRatSeries_eq_multSeries_mul (A : Finset ℕ) {b : ℕ} (hbA : b ∈ A)
    (hb : 0 < b) :
    partCountRatSeries (A : Set ℕ) b =
      multSeries b * restrictedRatSeries ((A.erase b : Finset ℕ) : Set ℕ) := by
  ext n
  rw [coeff_partCountRatSeries, partCount_eq_sum_restrictedCount_sdiff hbA hb n,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y ↦ PowerSeries.coeff x (multSeries b) *
        PowerSeries.coeff y (restrictedRatSeries ((A.erase b : Finset ℕ) : Set ℕ))) n]
  rw [show ((A : Set ℕ) \ {b}) = ((A.erase b : Finset ℕ) : Set ℕ) by ext x; simp [and_comm]]
  simp_rw [coeff_multSeries, coeff_restrictedRatSeries]
  symm
  calc
    ∑ j ∈ Finset.range (n + 1),
        (if b ∣ j then ((j / b : ℕ) : ℚ) else 0) *
          (restrictedCount ((A.erase b : Finset ℕ) : Set ℕ) (n - j) : ℚ)
      = ∑ j ∈ ((Finset.range (n + 1)).filter (b ∣ ·)).filter (0 < ·),
          ((j / b : ℕ) : ℚ) *
            (restrictedCount ((A.erase b : Finset ℕ) : Set ℕ) (n - j) : ℚ) := by
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj0 : j = 0
        · simp [hj0]
        · by_cases hbj : b ∣ j <;> simp [Nat.pos_of_ne_zero hj0, hbj]
    _ = ∑ k ∈ Finset.Icc 1 (n / b),
          ((k : ℕ) : ℚ) *
            (restrictedCount ((A.erase b : Finset ℕ) : Set ℕ) (n - k * b) : ℚ) := by
        refine Finset.sum_bij (fun j _ ↦ j / b)
          (fun j hj ↦ by
            rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at hj
            exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hj.2 hj.1.2) hb,
              Nat.div_le_div_right (Nat.lt_succ_iff.mp hj.1.1)⟩)
          (fun j₁ hj₁ j₂ hj₂ hEq ↦ by
            rw [Finset.mem_filter, Finset.mem_filter] at hj₁ hj₂
            rw [← Nat.div_mul_cancel hj₁.1.2, ← Nat.div_mul_cancel hj₂.1.2, hEq])
          (fun k hk ↦ by
            rw [Finset.mem_Icc] at hk
            refine ⟨k * b, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hb).mp hk.2)),
                dvd_mul_left b k⟩, Nat.mul_pos hk.1 hb⟩, Nat.mul_div_cancel k hb⟩)
          (fun j hj ↦ by
            rw [Finset.mem_filter, Finset.mem_filter] at hj
            rw [Nat.div_mul_cancel hj.1.2])
    _ = ((∑ k ∈ Finset.Icc 1 (n / b),
          k * restrictedCount ((A.erase b : Finset ℕ) : Set ℕ) (n - k * b) : ℕ) : ℚ) := by
        push_cast; rfl

private lemma numPartsRatSeries_eq_sum (A : Finset ℕ) (hpos : ∀ a ∈ A, 0 < a) :
    numPartsRatSeries (A : Set ℕ) = ∑ b ∈ A, partCountRatSeries (A : Set ℕ) b := by
  classical
  ext n
  rw [coeff_numPartsRatSeries, ← sum_partCount_eq_numParts (A : Set ℕ) n, map_sum]
  simp_rw [coeff_partCountRatSeries]
  norm_cast
  have h1 : ∑ b ∈ Finset.Icc 1 n, partCount (A : Set ℕ) b n =
      ∑ b ∈ A ∪ Finset.Icc 1 n, partCount (A : Set ℕ) b n :=
    Finset.sum_subset Finset.subset_union_right fun b hbU hbI ↦ by
      rcases Finset.mem_union.mp hbU with hbA | hbI'
      · exact partCount_eq_zero_of_lt (A : Set ℕ)
          (by by_contra hle; exact hbI (Finset.mem_Icc.mpr ⟨hpos b hbA, le_of_not_gt hle⟩))
      · exact absurd hbI' hbI
  have h2 : ∑ b ∈ A, partCount (A : Set ℕ) b n =
      ∑ b ∈ A ∪ Finset.Icc 1 n, partCount (A : Set ℕ) b n :=
    Finset.sum_subset Finset.subset_union_left fun b _ hb ↦
      partCount_eq_zero_of_notMem (by simpa using hb) n
  exact h1.trans h2.symm

/-! ### Polynomial numerators over powers of `(1 - X ^ P)` -/

private noncomputable def quotPoly (P a : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.range (P / a), Polynomial.X ^ (j * a)

private lemma one_sub_X_pow_mul_quotPoly_aux (a q : ℕ) :
    (1 - Polynomial.X ^ a : ℚ[X]) * ∑ j ∈ Finset.range q, Polynomial.X ^ (j * a) =
      1 - Polynomial.X ^ (q * a) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, mul_add, ih, add_mul, one_mul, mul_comm (1 - Polynomial.X ^ a),
      mul_sub, mul_one, ← pow_add, show q * a + a = (q + 1) * a by ring]
    ring

private lemma one_sub_X_pow_mul_quotPoly {P a : ℕ} (hdvd : a ∣ P) :
    (1 - Polynomial.X ^ a : ℚ[X]) * quotPoly P a = 1 - Polynomial.X ^ P := by
  rw [quotPoly, one_sub_X_pow_mul_quotPoly_aux, Nat.div_mul_cancel hdvd]

private lemma natDegree_quotPoly_le {P a : ℕ} (hdvd : a ∣ P) :
    (quotPoly P a).natDegree ≤ P - a := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  refine (Polynomial.natDegree_X_pow_le _).trans ?_
  have hmul : (j + 1) * a ≤ (P / a) * a := Nat.mul_le_mul_right a (Finset.mem_range.mp hj)
  rw [Nat.div_mul_cancel hdvd, add_mul, one_mul] at hmul
  omega

private noncomputable def restrictedNumer (A : Finset ℕ) : ℚ[X] :=
  ∏ a ∈ A, quotPoly (∏ x ∈ A, x) a

private noncomputable def numPartsNumer (A : Finset ℕ) : ℚ[X] :=
  restrictedNumer A * ∑ b ∈ A, Polynomial.X ^ b * quotPoly (∏ x ∈ A, x) b

private lemma prod_one_sub_mul_restrictedNumer (A : Finset ℕ) :
    (∏ a ∈ A, (1 - PowerSeries.X ^ a : PowerSeries ℚ)) *
        (restrictedNumer A : PowerSeries ℚ) =
      (1 - PowerSeries.X ^ (∏ x ∈ A, x)) ^ A.card := by
  set P := ∏ x ∈ A, x
  have hpoly : (∏ a ∈ A, (1 - Polynomial.X ^ a : ℚ[X])) * restrictedNumer A =
      (1 - Polynomial.X ^ P : ℚ[X]) ^ A.card := by
    rw [restrictedNumer, ← Finset.prod_mul_distrib]
    calc
      ∏ a ∈ A, (1 - Polynomial.X ^ a : ℚ[X]) * quotPoly P a
        = ∏ _a ∈ A, (1 - Polynomial.X ^ P : ℚ[X]) :=
          Finset.prod_congr rfl fun a ha ↦
            one_sub_X_pow_mul_quotPoly (Finset.dvd_prod_of_mem id ha)
      _ = (1 - Polynomial.X ^ P : ℚ[X]) ^ A.card := Finset.prod_const _
  have hps := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℚ)) hpoly
  simpa only [Polynomial.coeToPowerSeries.ringHom_apply, map_mul, map_prod, map_pow, map_sub,
    map_one, Polynomial.coe_X] using hps

private lemma restrictedRatSeries_mul_one_sub_X_pow (A : Finset ℕ) (hpos : ∀ a ∈ A, 0 < a) :
    restrictedRatSeries (A : Set ℕ) * (1 - PowerSeries.X ^ (∏ x ∈ A, x)) ^ A.card =
      (restrictedNumer A : PowerSeries ℚ) := by
  rw [← prod_one_sub_mul_restrictedNumer A, ← mul_assoc,
    restrictedRatSeries_mul_prod_one_sub A hpos, one_mul]

private lemma numPartsRatSeries_mul_one_sub_X_pow (A : Finset ℕ) (hpos : ∀ a ∈ A, 0 < a) :
    numPartsRatSeries (A : Set ℕ) * (1 - PowerSeries.X ^ (∏ x ∈ A, x)) ^ (A.card + 1) =
      (numPartsNumer A : PowerSeries ℚ) := by
  classical
  set P := ∏ x ∈ A, x
  have hcoe_sum :
      ((∑ b ∈ A, Polynomial.X ^ b * quotPoly P b : ℚ[X]) : PowerSeries ℚ) =
        ∑ b ∈ A, ((Polynomial.X ^ b * quotPoly P b : ℚ[X]) : PowerSeries ℚ) := by
    simpa only [Polynomial.coeToPowerSeries.ringHom_apply] using
      map_sum (Polynomial.coeToPowerSeries.ringHom (R := ℚ))
        (fun b ↦ Polynomial.X ^ b * quotPoly P b) A
  rw [numPartsRatSeries_eq_sum A hpos, Finset.sum_mul, numPartsNumer, Polynomial.coe_mul,
    hcoe_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hb_pos : 0 < b := hpos b hb
  have hquot : (1 - PowerSeries.X ^ b : PowerSeries ℚ) * (quotPoly P b : PowerSeries ℚ) =
      1 - PowerSeries.X ^ P := by
    have hps := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℚ))
      (one_sub_X_pow_mul_quotPoly (Finset.dvd_prod_of_mem (fun x ↦ x) hb))
    simpa only [Polynomial.coeToPowerSeries.ringHom_apply, map_mul, map_pow, map_sub, map_one,
      Polynomial.coe_X] using hps
  have hcore : partCountRatSeries (A : Set ℕ) b * (1 - PowerSeries.X ^ b) *
      ∏ a ∈ A, (1 - PowerSeries.X ^ a) = PowerSeries.X ^ b := by
    rw [partCountRatSeries_eq_multSeries_mul A hb hb_pos, ← Finset.mul_prod_erase A _ hb]
    have hs_pos : ∀ a ∈ A.erase b, 0 < a := fun a ha ↦ hpos a (Finset.mem_of_mem_erase ha)
    calc
      multSeries b * restrictedRatSeries ((A.erase b : Finset ℕ) : Set ℕ) *
          (1 - PowerSeries.X ^ b) *
          ((1 - PowerSeries.X ^ b) * ∏ a ∈ A.erase b, (1 - PowerSeries.X ^ a))
        = (multSeries b * (1 - PowerSeries.X ^ b) ^ 2) *
            (restrictedRatSeries ((A.erase b : Finset ℕ) : Set ℕ) *
              ∏ a ∈ A.erase b, (1 - PowerSeries.X ^ a)) := by ring
      _ = PowerSeries.X ^ b * 1 := by
          rw [multSeries_mul_one_sub_sq hb_pos, restrictedRatSeries_mul_prod_one_sub _ hs_pos]
      _ = PowerSeries.X ^ b := mul_one _
  calc
    partCountRatSeries (A : Set ℕ) b * (1 - PowerSeries.X ^ P) ^ (A.card + 1)
      = partCountRatSeries (A : Set ℕ) b *
          ((1 - PowerSeries.X ^ P) * (1 - PowerSeries.X ^ P) ^ A.card) := by
        rw [pow_succ, mul_comm ((1 - PowerSeries.X ^ P) ^ A.card)]
    _ = partCountRatSeries (A : Set ℕ) b *
          (((1 - PowerSeries.X ^ b) * (quotPoly P b : PowerSeries ℚ)) *
            ((∏ a ∈ A, (1 - PowerSeries.X ^ a)) * (restrictedNumer A : PowerSeries ℚ))) := by
        rw [hquot, prod_one_sub_mul_restrictedNumer]
    _ = (partCountRatSeries (A : Set ℕ) b * (1 - PowerSeries.X ^ b) *
          ∏ a ∈ A, (1 - PowerSeries.X ^ a)) *
          ((quotPoly P b : PowerSeries ℚ) * (restrictedNumer A : PowerSeries ℚ)) := by ring
    _ = PowerSeries.X ^ b *
          ((quotPoly P b : PowerSeries ℚ) * (restrictedNumer A : PowerSeries ℚ)) := by
        rw [hcore]
    _ = (restrictedNumer A : PowerSeries ℚ) *
          ((Polynomial.X ^ b * quotPoly P b : ℚ[X]) : PowerSeries ℚ) := by
        simp [mul_left_comm, mul_comm]

private lemma natDegree_restrictedNumer_lt {A : Finset ℕ} (hne : A.Nonempty)
    (hpos : ∀ a ∈ A, 0 < a) :
    (restrictedNumer A).natDegree < A.card * (∏ x ∈ A, x) := by
  set P := ∏ x ∈ A, x
  have hP : 0 < P := Finset.prod_pos hpos
  have hle : (restrictedNumer A).natDegree ≤ ∑ a ∈ A, (P - a) :=
    (Polynomial.natDegree_prod_le _ _).trans
      (Finset.sum_le_sum fun a ha ↦ natDegree_quotPoly_le (Finset.dvd_prod_of_mem (fun x ↦ x) ha))
  have hsum_add : (∑ a ∈ A, (P - a)) + ∑ a ∈ A, a = A.card * P := by
    rw [← Finset.sum_add_distrib]
    calc
      ∑ a ∈ A, (P - a + a) = ∑ _a ∈ A, P := Finset.sum_congr rfl fun a ha ↦
        Nat.sub_add_cancel (Nat.le_of_dvd hP (Finset.dvd_prod_of_mem (fun x ↦ x) ha))
      _ = A.card * P := by simp
  have hsum_pos : 0 < ∑ a ∈ A, a := Finset.sum_pos (fun a ha ↦ hpos a ha) hne
  omega

private lemma natDegree_numPartsNumer_lt {A : Finset ℕ} (hne : A.Nonempty)
    (hpos : ∀ a ∈ A, 0 < a) :
    (numPartsNumer A).natDegree < (A.card + 1) * (∏ x ∈ A, x) := by
  set P := ∏ x ∈ A, x
  have hP : 0 < P := Finset.prod_pos hpos
  have hsum_le : (∑ b ∈ A, Polynomial.X ^ b * quotPoly P b).natDegree ≤ P := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun b hb ↦ ?_
    refine Polynomial.natDegree_mul_le.trans ?_
    have hbd : b ∣ P := Finset.dvd_prod_of_mem (fun x ↦ x) hb
    have hq : (quotPoly P b).natDegree ≤ P - b := natDegree_quotPoly_le hbd
    have hbx : (Polynomial.X ^ b : ℚ[X]).natDegree ≤ b := Polynomial.natDegree_X_pow_le b
    have hbP : b ≤ P := Nat.le_of_dvd hP hbd
    omega
  have hmul_le : (numPartsNumer A).natDegree ≤ (restrictedNumer A).natDegree + P :=
    Polynomial.natDegree_mul_le.trans (Nat.add_le_add_left hsum_le _)
  have hlt : (restrictedNumer A).natDegree < A.card * P := natDegree_restrictedNumer_lt hne hpos
  change (numPartsNumer A).natDegree < (A.card + 1) * P
  rw [add_mul, one_mul]
  omega

/-! ### Quasi-polynomial extraction via binomial basis polynomials -/

private noncomputable def binomPoly (m j : ℕ) : ℚ[X] :=
  Polynomial.C (m.factorial : ℚ)⁻¹ *
    ∏ i ∈ Finset.range m, (Polynomial.X + Polynomial.C ((i + 1 : ℚ) - (j : ℚ)))

private lemma prod_add_succ_eq_choose_mul_factorial (n m : ℕ) :
    ∏ i ∈ Finset.range m, (n + 1 + i) = Nat.choose (m + n) m * m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    have hch := Nat.add_one_mul_choose_eq (m + n) m
    rw [show n + 1 + m = m + n + 1 by omega, show m + 1 + n = m + n + 1 by omega]
    nlinarith

private lemma eval_binomPoly_natCast (m j l : ℕ) (hjm : j ≤ m) :
    (binomPoly m j).eval (l : ℚ) = if j ≤ l then (Nat.choose (m + (l - j)) m : ℚ) else 0 := by
  simp only [binomPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
    Polynomial.eval_add, Polynomial.eval_X]
  split_ifs with hjl
  · have hprod : (∏ i ∈ Finset.range m, ((l : ℚ) + ((i + 1 : ℚ) - (j : ℚ)))) =
        ((∏ i ∈ Finset.range m, ((l - j) + 1 + i) : ℕ) : ℚ) := by
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hjl]
      push_cast
      ring
    rw [hprod, prod_add_succ_eq_choose_mul_factorial, Nat.cast_mul]
    have hfac : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp
  · have hlt : l < j := lt_of_not_ge hjl
    have hi : j - l - 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
    have hzero : (l : ℚ) + (((j - l - 1 : ℕ) : ℚ) + 1 - (j : ℚ)) = 0 := by
      rw [Nat.cast_sub (by omega : 1 ≤ j - l), Nat.cast_sub hlt.le]
      push_cast
      ring
    rw [Finset.prod_eq_zero hi hzero, mul_zero]

private lemma natDegree_binomPoly_le (m j : ℕ) : (binomPoly m j).natDegree ≤ m := by
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  calc
    ∑ i ∈ Finset.range m, (Polynomial.X + Polynomial.C ((i + 1 : ℚ) - (j : ℚ))).natDegree
      = ∑ _i ∈ Finset.range m, 1 :=
        Finset.sum_congr rfl fun _ _ ↦ Polynomial.natDegree_X_add_C _
    _ ≤ m := by simp

private lemma coeff_binomPoly_self (m j : ℕ) :
    (binomPoly m j).coeff m = (m.factorial : ℚ)⁻¹ := by
  set p : ℚ[X] := ∏ i ∈ Finset.range m, (Polynomial.X + Polynomial.C ((i + 1 : ℚ) - (j : ℚ)))
  have hmon : p.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_add_C _
  have hdeg : p.natDegree = m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_add_C _]
    calc
      ∑ i ∈ Finset.range m, (Polynomial.X + Polynomial.C ((i + 1 : ℚ) - (j : ℚ))).natDegree
        = ∑ _i ∈ Finset.range m, 1 :=
          Finset.sum_congr rfl fun _ _ ↦ Polynomial.natDegree_X_add_C _
      _ = m := by simp
  have hlead : p.coeff m = 1 := by
    rw [← hdeg]
    exact hmon.leadingCoeff
  rw [binomPoly, Polynomial.coeff_C_mul, hlead, mul_one]

private noncomputable def extractPoly (N : ℚ[X]) (P m r : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.range (m + 1), Polynomial.C (N.coeff (P * j + r)) * binomPoly m j

private lemma extractPoly_eval {F : PowerSeries ℚ} {N : ℚ[X]} {P m r : ℕ}
    (hP : 0 < P) (hr : r < P) (hdeg : N.natDegree < (m + 1) * P)
    (hF : F * (1 - PowerSeries.X ^ P) ^ (m + 1) = (N : PowerSeries ℚ)) (l : ℕ) :
    PowerSeries.coeff (P * l + r) F = (extractPoly N P m r).eval (l : ℚ) := by
  let invPow : PowerSeries ℚ :=
    PowerSeries.expand P hP.ne' (PowerSeries.invOneSubPow ℚ (m + 1)).val
  have hinv_mul : invPow * (1 - PowerSeries.X ^ P) ^ (m + 1) = 1 := by
    have h1 := congrArg (PowerSeries.expand P hP.ne')
      (PowerSeries.invOneSubPow ℚ (m + 1)).val_inv
    simpa only [map_mul, PowerSeries.invOneSubPow_inv_eq_one_sub_pow, map_pow, map_sub, map_one,
      PowerSeries.expand_X] using h1
  have hF_eq : F = (N : PowerSeries ℚ) * invPow := by
    calc
      F = F * (invPow * (1 - PowerSeries.X ^ P) ^ (m + 1)) := by rw [hinv_mul, mul_one]
      _ = (F * (1 - PowerSeries.X ^ P) ^ (m + 1)) * invPow := by ring
      _ = (N : PowerSeries ℚ) * invPow := by rw [hF]
  have hcoeff_inv (n : ℕ) : PowerSeries.coeff n invPow =
      if P ∣ n then (Nat.choose (m + n / P) m : ℚ) else 0 := by
    dsimp [invPow]
    rw [PowerSeries.coeff_expand, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
      PowerSeries.coeff_mk]
  have hLHS : PowerSeries.coeff (P * l + r) F =
      ∑ j ∈ Finset.range (l + 1),
        N.coeff (P * j + r) * (Nat.choose (m + (l - j)) m : ℚ) := by
    rw [hF_eq, PowerSeries.coeff_mul]
    simp_rw [Polynomial.coeff_coe, hcoeff_inv]
    rw [show ∑ p ∈ Finset.antidiagonal (P * l + r),
        N.coeff p.1 * (if P ∣ p.2 then (Nat.choose (m + p.2 / P) m : ℚ) else 0) =
        ∑ p ∈ (Finset.antidiagonal (P * l + r)).filter (fun p ↦ P ∣ p.2),
          N.coeff p.1 * (Nat.choose (m + p.2 / P) m : ℚ) from by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp]
    symm
    refine Finset.sum_bij (fun j _ ↦ (P * j + r, P * (l - j)))
      (fun j hj ↦ by
        rw [Finset.mem_filter, Finset.mem_antidiagonal]
        have hjle : j ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact ⟨by calc P * j + r + P * (l - j) = P * (j + (l - j)) + r := by ring
          _ = P * l + r := by rw [Nat.add_sub_of_le hjle], dvd_mul_right P _⟩)
      (fun _ _ _ _ hEq ↦ Nat.mul_left_cancel hP (by have h1 := congrArg Prod.fst hEq; omega))
      (fun p hp ↦ by
        rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp
        rcases hp with ⟨hsum, k, hk⟩
        have hkle : k ≤ l := Nat.lt_succ_iff.mp <| Nat.lt_of_mul_lt_mul_left <| by
          calc P * k ≤ p.1 + P * k := Nat.le_add_left _ _
            _ = P * l + r := by rw [← hk, hsum]
            _ < P * (l + 1) := by linarith
        refine ⟨l - k, Finset.mem_range.mpr (by omega), ?_⟩
        ext <;> dsimp only
        · exact Nat.add_right_cancel (by
            calc P * (l - k) + r + P * k = P * ((l - k) + k) + r := by ring
              _ = P * l + r := by rw [Nat.sub_add_cancel hkle]
              _ = p.1 + P * k := by rw [← hk, hsum])
        · rw [show l - (l - k) = k by omega, hk])
      (fun j _ ↦ by simp [Nat.mul_div_cancel_left _ hP])
  have hRHS : (extractPoly N P m r).eval (l : ℚ) =
      ∑ j ∈ Finset.range (m + 1),
        N.coeff (P * j + r) * (if j ≤ l then (Nat.choose (m + (l - j)) m : ℚ) else 0) := by
    rw [extractPoly, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C,
      eval_binomPoly_natCast m j l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  rw [hLHS, hRHS]
  have hmin1 :
      ∑ j ∈ Finset.range (l + 1), N.coeff (P * j + r) * (Nat.choose (m + (l - j)) m : ℚ) =
        ∑ j ∈ Finset.range (min m l + 1),
          N.coeff (P * j + r) * (Nat.choose (m + (l - j)) m : ℚ) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hjn ↦ ?_
    rw [Finset.mem_range] at hj hjn
    have hmj : (m + 1) * P ≤ P * j + r := calc
      (m + 1) * P ≤ j * P := Nat.mul_le_mul_right P (by omega)
      _ = P * j := mul_comm j P
      _ ≤ P * j + r := Nat.le_add_right _ _
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg hmj)]
  have hmin2 :
      ∑ j ∈ Finset.range (m + 1),
          N.coeff (P * j + r) * (if j ≤ l then (Nat.choose (m + (l - j)) m : ℚ) else 0) =
        ∑ j ∈ Finset.range (min m l + 1),
          N.coeff (P * j + r) * (Nat.choose (m + (l - j)) m : ℚ) := by
    have hsub :
        ∑ j ∈ Finset.range (m + 1),
            N.coeff (P * j + r) * (if j ≤ l then (Nat.choose (m + (l - j)) m : ℚ) else 0) =
          ∑ j ∈ Finset.range (min m l + 1),
            N.coeff (P * j + r) * (if j ≤ l then (Nat.choose (m + (l - j)) m : ℚ) else 0) :=
      (Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hjn ↦ by
        rw [Finset.mem_range] at hj hjn
        simp [show ¬ j ≤ l by omega]).symm
    rw [hsub]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjl : j ≤ l := by rw [Finset.mem_range] at hj; omega
    simp [hjl]
  exact hmin1.trans hmin2.symm

private lemma extractPoly_natDegree_and_leadingCoeff (N : ℚ[X]) (P m r : ℕ)
    (hsum : ∑ j ∈ Finset.range (m + 1), N.coeff (P * j + r) ≠ 0) :
    (extractPoly N P m r).natDegree = m ∧
      (extractPoly N P m r).leadingCoeff =
        (∑ j ∈ Finset.range (m + 1), N.coeff (P * j + r)) / (m.factorial : ℚ) := by
  have hcoeff_m : (extractPoly N P m r).coeff m =
      (∑ j ∈ Finset.range (m + 1), N.coeff (P * j + r)) / (m.factorial : ℚ) := by
    rw [extractPoly, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul, coeff_binomPoly_self, ← Finset.sum_mul, div_eq_mul_inv]
  have hcoeff_ne : (extractPoly N P m r).coeff m ≠ 0 := by
    rw [hcoeff_m]
    exact div_ne_zero hsum (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  have hdeg_le : (extractPoly N P m r).natDegree ≤ m :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
      (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_binomPoly_le m j)
  have hdeg : (extractPoly N P m r).natDegree = m :=
    le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero hcoeff_ne)
  exact ⟨hdeg, by rw [Polynomial.leadingCoeff, hdeg, hcoeff_m]⟩

/-! ### Residue-class sum evaluation in `AddMonoidAlgebra ℚ (ZMod P)` -/

private noncomputable def evalZMod (P : ℕ) :
    ℚ[X] →ₐ[ℚ] AddMonoidAlgebra ℚ (ZMod P) :=
  Polynomial.aeval (AddMonoidAlgebra.single (1 : ZMod P) (1 : ℚ))

private noncomputable def subgroupSum (P d : ℕ) : AddMonoidAlgebra ℚ (ZMod P) :=
  ∑ j ∈ Finset.range (P / d), AddMonoidAlgebra.single ((j * d : ℕ) : ZMod P) (1 : ℚ)

private lemma coeff_smul_alg {M : Type*} (c : ℚ) (x : AddMonoidAlgebra ℚ M) (z : M) :
    (c • x).coeff z = c * x.coeff z :=
  rfl

private lemma finsupp_finsetSum_apply {ι M R : Type*} [AddCommMonoid R] (s : Finset ι)
    (f : ι → M →₀ R) (z : M) : (∑ i ∈ s, f i) z = ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finsupp.coe_add, Pi.add_apply, ih, Finset.sum_insert hi]

private lemma evalZMod_X_pow (P : ℕ) (d : ℕ) :
    evalZMod P (Polynomial.X ^ d) = AddMonoidAlgebra.single (d : ZMod P) (1 : ℚ) := by
  induction d with
  | zero => rw [pow_zero, map_one, Nat.cast_zero, AddMonoidAlgebra.one_def]
  | succ d ih =>
    rw [pow_succ, map_mul, ih, evalZMod, Polynomial.aeval_X,
      AddMonoidAlgebra.single_mul_single, mul_one, Nat.cast_add, Nat.cast_one]

private lemma evalZMod_quotPoly (P a : ℕ) :
    evalZMod P (quotPoly P a) = subgroupSum P a := by
  simp [quotPoly, subgroupSum, map_sum, evalZMod_X_pow]

private lemma coeff_evalZMod_natCast {P : ℕ} [NeZero P] (N : ℚ[X]) {m r : ℕ}
    (hdeg : N.natDegree < (m + 1) * P) (hr : r < P) :
    (evalZMod P N).coeff (r : ZMod P) = ∑ j ∈ Finset.range (m + 1), N.coeff (P * j + r) := by
  have hP : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  have hN := Polynomial.as_sum_range' N ((m + 1) * P) hdeg
  have heval : evalZMod P N =
      ∑ d ∈ Finset.range ((m + 1) * P),
        AddMonoidAlgebra.single (d : ZMod P) (N.coeff d) := by
    conv_lhs => rw [hN]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, evalZMod, Polynomial.aeval_C, ← evalZMod,
      evalZMod_X_pow, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, AddMonoidAlgebra.single_mul_single, zero_add,
      mul_one]
  rw [heval, AddMonoidAlgebra.coeff_sum, finsupp_finsetSum_apply]
  simp_rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hfilt : (∑ x ∈ Finset.range ((m + 1) * P),
      if (x : ZMod P) = (r : ZMod P) then N.coeff x else 0) =
      ∑ x ∈ (Finset.range ((m + 1) * P)).filter (fun d : ℕ ↦ (d : ZMod P) = (r : ZMod P)),
        N.coeff x :=
    (Finset.sum_filter (p := fun d : ℕ ↦ (d : ZMod P) = (r : ZMod P))
      (s := Finset.range ((m + 1) * P)) (f := fun d ↦ N.coeff d)).symm
  rw [hfilt]
  symm
  refine Finset.sum_bij (fun j _ ↦ P * j + r) (fun j hj ↦ ?_) (fun j₁ _ j₂ _ hEq ↦ ?_)
    (fun d hd ↦ ?_) (fun _ _ ↦ rfl)
  · rw [Finset.mem_range] at hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by nlinarith), by simp⟩
  · exact Nat.mul_left_cancel hP (by omega)
  · rw [Finset.mem_filter, Finset.mem_range] at hd
    have hmod : d % P = r := by
      have h := (ZMod.natCast_eq_natCast_iff' d r P).mp hd.2
      rwa [Nat.mod_eq_of_lt hr] at h
    have hdiv : d / P < m + 1 :=
      Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.mul_div_le d P) (mul_comm (m + 1) P ▸ hd.1))
    have hdm := Nat.div_add_mod d P
    exact ⟨d / P, Finset.mem_range.mpr hdiv, by omega⟩

private lemma zmod_val_mul_add {P q k : ℕ} [NeZero q] (hqk : q * k = P) (x y : ZMod q) :
    (((x + y).val * k : ℕ) : ZMod P) = ((x.val * k + y.val * k : ℕ) : ZMod P) := by
  rw [ZMod.val_add]
  have hsplit : (x.val + y.val) % q * k + (x.val + y.val) / q * P = x.val * k + y.val * k := calc
    (x.val + y.val) % q * k + (x.val + y.val) / q * P
      = ((x.val + y.val) % q + q * ((x.val + y.val) / q)) * k := by rw [← hqk]; ring
    _ = (x.val + y.val) * k := by rw [Nat.mod_add_div]
    _ = x.val * k + y.val * k := add_mul _ _ _
  simpa [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self] using
    congrArg (Nat.cast (R := ZMod P)) hsplit

private lemma zmod_mul_modEq {P d : ℕ} [NeZero (P / d)] (hdP : d ∣ P) (z : ℤ) :
    (((z : ZMod (P / d)).val : ℤ) * (d : ℤ)) ≡ z * (d : ℤ) [ZMOD (P : ℤ)] := by
  have hxd : (((z : ZMod (P / d)).val : ℤ) % ((P / d : ℕ) : ℤ)) = z % ((P / d : ℕ) : ℤ) := by
    rw [← ZMod.intCast_eq_intCast_iff', Int.cast_natCast, ZMod.natCast_zmod_val]
  have hpd : (((P / d : ℕ) : ℤ)) ∣ ((z : ZMod (P / d)).val : ℤ) - z :=
    Int.modEq_iff_dvd.mp hxd.symm
  have heq : (((P / d : ℕ) : ℤ)) * (d : ℤ) = (P : ℤ) := by
    exact_mod_cast Nat.div_mul_cancel hdP
  have hdv : (P : ℤ) ∣ ((z : ZMod (P / d)).val : ℤ) * (d : ℤ) - z * (d : ℤ) := by
    rw [← sub_mul, ← heq]
    exact mul_dvd_mul_right hpd (d : ℤ)
  exact (Int.modEq_iff_dvd.mpr hdv).symm

private lemma subgroupSum_eq_sum_zmod (P d : ℕ) [NeZero (P / d)] :
    subgroupSum P d =
      ∑ x : ZMod (P / d), AddMonoidAlgebra.single ((x.val * d : ℕ) : ZMod P) (1 : ℚ) := by
  symm
  refine Finset.sum_bij (fun x _ ↦ x.val) (fun x _ ↦ Finset.mem_range.mpr (ZMod.val_lt x))
    (fun _ _ _ _ h ↦ ZMod.val_injective (P / d) h) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  exact ⟨(j : ZMod (P / d)), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩

private lemma mul_lt_of_lt_div {P g j : ℕ} (hg : 0 < g) (hgP : g ∣ P) (hj : j < P / g) :
    j * g < P :=
  (Nat.mul_lt_mul_of_pos_right hj hg).trans_eq (Nat.div_mul_cancel hgP)

private lemma coeff_subgroupSum {P g : ℕ} (hP : 0 < P) (hg : 0 < g) (hgP : g ∣ P)
    (z : ZMod P) :
    (subgroupSum P g).coeff z = if g ∣ z.val then 1 else 0 := by
  have : NeZero P := ⟨hP.ne'⟩
  rw [subgroupSum, AddMonoidAlgebra.coeff_sum, finsupp_finsetSum_apply]
  simp_rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with hgz
  · rcases hgz with ⟨k, hk⟩
    have hk_lt : k < P / g := Nat.lt_of_mul_lt_mul_right <| by
      rw [Nat.div_mul_cancel hgP, mul_comm, ← hk]; exact ZMod.val_lt z
    refine (Finset.sum_eq_single k (fun j hj hjk ↦ ?_) fun hkmem ↦
      (hkmem (Finset.mem_range.mpr hk_lt)).elim).trans ?_
    · have hne : ((j : ZMod P) * (g : ZMod P)) ≠ z := fun hEq ↦ by
        rw [← Nat.cast_mul] at hEq
        have hv := congrArg ZMod.val hEq
        rw [ZMod.val_natCast_of_lt (mul_lt_of_lt_div hg hgP (Finset.mem_range.mp hj))] at hv
        exact hjk (Nat.mul_right_cancel hg (by rw [hv, hk, mul_comm]))
      simp [hne]
    · have hk_eq : ((k : ZMod P) * (g : ZMod P)) = z := by
        rw [← Nat.cast_mul, mul_comm, ← hk, ZMod.natCast_zmod_val]
      simp [hk_eq]
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hne : ((j : ZMod P) * (g : ZMod P)) ≠ z := fun hEq ↦ by
      rw [← Nat.cast_mul] at hEq
      have hv := congrArg ZMod.val hEq
      rw [ZMod.val_natCast_of_lt (mul_lt_of_lt_div hg hgP (Finset.mem_range.mp hj))] at hv
      exact hgz ⟨j, by rw [← hv, mul_comm]⟩
    simp [hne]

private lemma subgroupSum_mul_subgroupSum {P d a : ℕ} (hP : 0 < P) (hd : 0 < d) (ha : 0 < a)
    (hdP : d ∣ P) (haP : a ∣ P) :
    subgroupSum P d * subgroupSum P a =
      (((P * Nat.gcd d a) / (d * a) : ℕ) : ℚ) • subgroupSum P (Nat.gcd d a) := by
  set g := Nat.gcd d a
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left a hd
  have hgd : g ∣ d := Nat.gcd_dvd_left d a
  have hga : g ∣ a := Nat.gcd_dvd_right d a
  have hgP : g ∣ P := hgd.trans hdP
  have : NeZero P := ⟨hP.ne'⟩
  have : NeZero (P / d) := ⟨(Nat.div_pos (Nat.le_of_dvd hP hdP) hd).ne'⟩
  have : NeZero (P / a) := ⟨(Nat.div_pos (Nat.le_of_dvd hP haP) ha).ne'⟩
  have : NeZero (P / g) := ⟨(Nat.div_pos (Nat.le_of_dvd hP hgP) hg_pos).ne'⟩
  let ψ : ZMod (P / d) × ZMod (P / a) →+ ZMod P :=
    { toFun := fun p ↦ ((p.1.val * d + p.2.val * a : ℕ) : ZMod P)
      map_zero' := by simp
      map_add' := fun p q ↦ by
        have h1 := zmod_val_mul_add (Nat.div_mul_cancel hdP) p.1 q.1
        have h2 := zmod_val_mul_add (Nat.div_mul_cancel haP) p.2 q.2
        change (((p.1 + q.1).val * d + (p.2 + q.2).val * a : ℕ) : ZMod P) =
          ((p.1.val * d + p.2.val * a : ℕ) : ZMod P) +
            ((q.1.val * d + q.2.val * a : ℕ) : ZMod P)
        rw [Nat.cast_add, h1, h2]; push_cast; ring }
  have hmul_eq : subgroupSum P d * subgroupSum P a =
      ∑ p : ZMod (P / d) × ZMod (P / a), AddMonoidAlgebra.single (ψ p) (1 : ℚ) := by
    rw [subgroupSum_eq_sum_zmod P d, subgroupSum_eq_sum_zmod P a, Finset.sum_mul]
    simp_rw [Finset.mul_sum, AddMonoidAlgebra.single_mul_single, mul_one,
      ← Nat.cast_add (R := ZMod P)]
    rw [← Fintype.sum_prod_type']; rfl
  have hrange : ∀ z : ZMod P, g ∣ z.val → ∃ p : ZMod (P / d) × ZMod (P / a), ψ p = z := by
    intro z ⟨k, hk⟩
    let u : ℤ := Nat.gcdA d a
    let v : ℤ := Nat.gcdB d a
    refine ⟨(((k : ℤ) * u : ZMod (P / d)), ((k : ℤ) * v : ZMod (P / a))), ?_⟩
    have hsum_mod := (zmod_mul_modEq hdP ((k : ℤ) * u)).add (zmod_mul_modEq haP ((k : ℤ) * v))
    have hcomb : (k : ℤ) * u * (d : ℤ) + (k : ℤ) * v * (a : ℤ) = (z.val : ℤ) := by
      have hbez : (g : ℤ) = (d : ℤ) * u + (a : ℤ) * v := Nat.gcd_eq_gcd_ab d a
      calc (k : ℤ) * u * (d : ℤ) + (k : ℤ) * v * (a : ℤ)
          = (k : ℤ) * ((d : ℤ) * u + (a : ℤ) * v) := by ring
        _ = (k : ℤ) * (g : ℤ) := by rw [hbez]
        _ = (z.val : ℤ) := by exact_mod_cast (by rw [hk, mul_comm])
    rw [hcomb] at hsum_mod
    simpa [ψ, ZMod.natCast_zmod_val] using (ZMod.intCast_eq_intCast_iff _ _ P).mpr hsum_mod
  have hfiber_eq : ∀ z ∈ Finset.univ.image ψ,
      (Finset.univ.filter (fun p ↦ ψ p = z)).card =
        (Finset.univ.filter (fun p ↦ ψ p = 0)).card := fun z hz ↦ by
    obtain ⟨p₀, _, hp₀⟩ := Finset.mem_image.mp hz
    refine Finset.card_bij (fun p _ ↦ p - p₀)
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [map_sub, (Finset.mem_filter.mp hp).2, hp₀, sub_self]⟩)
      (fun _ _ _ _ hEq ↦ sub_left_injective hEq)
      (fun q hq ↦ ⟨q + p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [map_add, (Finset.mem_filter.mp hq).2, hp₀, zero_add]⟩, add_sub_cancel_right q p₀⟩)
  have himg : Finset.univ.image ψ = Finset.univ.filter (fun z : ZMod P ↦ g ∣ z.val) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨?_, hrange z⟩
    rintro ⟨p, rfl⟩
    rw [show (ψ p).val = (p.1.val * d + p.2.val * a) % P from ZMod.val_natCast _ _]
    exact (Nat.dvd_mod_iff hgP).mpr
      (dvd_add (dvd_mul_of_dvd_right hgd _) (dvd_mul_of_dvd_right hga _))
  have himg_card : (Finset.univ.image ψ).card = P / g := by
    rw [himg, ← Finset.card_range (P / g)]
    symm
    refine Finset.card_bij (fun k _ ↦ ((k * g : ℕ) : ZMod P))
      (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [ZMod.val_natCast_of_lt (mul_lt_of_lt_div hg_pos hgP (Finset.mem_range.mp hk))]
        exact dvd_mul_left g k⟩)
      (fun k₁ hk₁ k₂ hk₂ hEq ↦ by
        have hv := congrArg ZMod.val hEq
        rw [ZMod.val_natCast_of_lt (mul_lt_of_lt_div hg_pos hgP (Finset.mem_range.mp hk₁)),
          ZMod.val_natCast_of_lt (mul_lt_of_lt_div hg_pos hgP (Finset.mem_range.mp hk₂))] at hv
        exact Nat.mul_right_cancel hg_pos hv)
      (fun z hz ↦ by
        rcases (Finset.mem_filter.mp hz).2 with ⟨k, hk⟩
        have hk_lt : k < P / g := Nat.lt_of_mul_lt_mul_right <| by
          rw [Nat.div_mul_cancel hgP, mul_comm, ← hk]; exact ZMod.val_lt z
        exact ⟨k, Finset.mem_range.mpr hk_lt, by rw [mul_comm, ← hk, ZMod.natCast_zmod_val]⟩)
  have hprod_div : (P / d) * (P / a) = (P / g) * ((P * g) / (d * a)) := by
    have had_dvd : d * a ∣ P * g := by
      rw [← Nat.gcd_mul_lcm d a, mul_comm g]; exact mul_dvd_mul_right (Nat.lcm_dvd hdP haP) g
    apply Nat.mul_right_cancel (Nat.mul_pos hd ha)
    calc (P / d) * (P / a) * (d * a) = ((P / d) * d) * ((P / a) * a) := by ring
      _ = P * P := by rw [Nat.div_mul_cancel hdP, Nat.div_mul_cancel haP]
      _ = (P / g * g) * P := by rw [Nat.div_mul_cancel hgP]
      _ = (P / g) * (P * g) := by ring
      _ = (P / g) * ((P * g) / (d * a)) * (d * a) := by
          rw [mul_assoc, Nat.div_mul_cancel had_dvd]
  have hker_card : (Finset.univ.filter (fun p ↦ ψ p = 0)).card = (P * g) / (d * a) := by
    have hcard_univ := Finset.card_eq_sum_card_fiberwise (f := ψ) (s := Finset.univ)
      (t := Finset.univ.image ψ) fun p _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hsum_const :
        ∑ z ∈ Finset.univ.image ψ, (Finset.univ.filter (fun p ↦ ψ p = z)).card =
          (P / g) * (Finset.univ.filter (fun p ↦ ψ p = 0)).card := by
      rw [Finset.sum_congr rfl hfiber_eq, Finset.sum_const, smul_eq_mul, himg_card]
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card, ZMod.card, hprod_div, hsum_const]
      at hcard_univ
    exact Nat.mul_left_cancel (Nat.div_pos (Nat.le_of_dvd hP hgP) hg_pos) hcard_univ.symm
  ext z
  rw [hmul_eq, AddMonoidAlgebra.coeff_sum, finsupp_finsetSum_apply]
  simp_rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [coeff_smul_alg, coeff_subgroupSum hP hg_pos hgP, ← Finset.sum_filter (p := fun p ↦ ψ p = z)]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  split_ifs with hgz
  · have hz_img : z ∈ Finset.univ.image ψ := by
      rw [himg, Finset.mem_filter]; exact ⟨Finset.mem_univ z, hgz⟩
    rw [hfiber_eq z hz_img, hker_card, mul_one]
  · have hempty : Finset.univ.filter (fun p ↦ ψ p = z) = ∅ := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hpz
      have hz_img : z ∈ Finset.univ.image ψ := Finset.mem_image.mpr ⟨p, Finset.mem_univ _, hpz⟩
      rw [himg, Finset.mem_filter] at hz_img
      exact hgz hz_img.2
    rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero]

private lemma prod_subgroupSum (T : Finset ℕ) {P : ℕ} (hP : 0 < P) (hne : T.Nonempty)
    (hpos : ∀ a ∈ T, 0 < a) (hdvd : ∀ a ∈ T, a ∣ P) :
    ∏ a ∈ T, subgroupSum P a =
      (((∏ a ∈ T, (P / a : ℚ)) / ((P / T.gcd id : ℕ) : ℚ))) • subgroupSum P (T.gcd id) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hne).elim
  | @insert a s has ih =>
    have ha_pos : 0 < a := hpos a (Finset.mem_insert_self a s)
    have haP : a ∣ P := hdvd a (Finset.mem_insert_self a s)
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · have hgcd : ({a} : Finset ℕ).gcd id = a := by simp
      have hdiv_cast : ((P / a : ℕ) : ℚ) = (P : ℚ) / (a : ℚ) := by
        have hnat : ((P / a : ℕ) : ℚ) * (a : ℚ) = (P : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel haP
        exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr ha_pos.ne') hnat
      have hdiv_ne : (P : ℚ) / (a : ℚ) ≠ 0 :=
        div_ne_zero (Nat.cast_ne_zero.mpr hP.ne') (Nat.cast_ne_zero.mpr ha_pos.ne')
      rw [Finset.prod_insert (Finset.notMem_empty a), Finset.prod_empty, mul_one,
        Finset.prod_insert (Finset.notMem_empty a), Finset.prod_empty, mul_one]
      change subgroupSum P a = (((P : ℚ) / (a : ℚ)) / ((P / ({a} : Finset ℕ).gcd id : ℕ) : ℚ)) •
        subgroupSum P (({a} : Finset ℕ).gcd id)
      rw [hgcd, hdiv_cast, div_self hdiv_ne, one_smul]
    · have hs_pos : ∀ b ∈ s, 0 < b := fun b hb ↦ hpos b (Finset.mem_insert_of_mem hb)
      have hsP : ∀ b ∈ s, b ∣ P := fun b hb ↦ hdvd b (Finset.mem_insert_of_mem hb)
      have ih_s := ih hs_ne hs_pos hsP
      set d := s.gcd id
      have hd_pos : 0 < d := by
        obtain ⟨b, hb⟩ := hs_ne
        exact Nat.pos_of_dvd_of_pos (Finset.gcd_dvd hb) (hs_pos b hb)
      have hdP : d ∣ P := by
        obtain ⟨b, hb⟩ := hs_ne
        exact (Finset.gcd_dvd hb).trans (hsP b hb)
      have hgcd_ins : (insert a s).gcd id = Nat.gcd a d := by rw [Finset.gcd_insert]; rfl
      set g := Nat.gcd a d
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d ha_pos
      have hgP : g ∣ P := (Nat.gcd_dvd_left a d).trans haP
      rw [Finset.prod_insert has, ih_s, mul_smul_comm,
        subgroupSum_mul_subgroupSum hP ha_pos hd_pos haP hdP, smul_smul, hgcd_ins]
      congr 1
      have ha_ne : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha_pos.ne'
      have hPg_ne : ((P / g : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd hP hgP) hg_pos).ne'
      have hPd_ne : ((P / d : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd hP hdP) hd_pos).ne'
      have had_dvd : a * d ∣ P * g := by
        rw [← Nat.gcd_mul_lcm a d, mul_comm g]
        exact mul_dvd_mul_right (Nat.lcm_dvd haP hdP) g
      have hnat_mul : (P / g) * ((P * g) / (a * d)) = (P / a) * (P / d) := by
        apply Nat.mul_right_cancel (Nat.mul_pos ha_pos hd_pos)
        calc
          (P / g) * ((P * g) / (a * d)) * (a * d)
            = (P / g) * (P * g) := by rw [mul_assoc, Nat.div_mul_cancel had_dvd]
          _ = ((P / g) * g) * P := by ring
          _ = P * P := by rw [Nat.div_mul_cancel hgP]
          _ = (P / a) * (P / d) * (a * d) := by
              have h1 := Nat.div_mul_cancel haP
              have h2 := Nat.div_mul_cancel hdP
              nlinarith
      have hPa_eq : ((P / a : ℕ) : ℚ) = (P : ℚ) / (a : ℚ) := by
        have hnat : ((P / a : ℕ) : ℚ) * (a : ℚ) = (P : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel haP
        exact eq_div_of_mul_eq ha_ne hnat
      have hq_mul : ((P / g : ℕ) : ℚ) * (((P * g) / (a * d) : ℕ) : ℚ) =
          ((P : ℚ) / (a : ℚ)) * ((P / d : ℕ) : ℚ) := by
        rw [← hPa_eq]
        exact_mod_cast hnat_mul
      calc
        ((∏ x ∈ s, (P : ℚ) / (x : ℚ)) / ((P / d : ℕ) : ℚ)) *
            (((P * g) / (a * d) : ℕ) : ℚ)
          = (∏ x ∈ s, (P : ℚ) / (x : ℚ)) *
              ((((P * g) / (a * d) : ℕ) : ℚ) / ((P / d : ℕ) : ℚ)) := by ring
        _ = (∏ x ∈ s, (P : ℚ) / (x : ℚ)) * (((P : ℚ) / (a : ℚ)) / ((P / g : ℕ) : ℚ)) := by
            congr 1
            rw [div_eq_div_iff hPd_ne hPg_ne, mul_comm (((P * g) / (a * d) : ℕ) : ℚ), hq_mul]
        _ = (∏ x ∈ insert a s, (P : ℚ) / (x : ℚ)) / ((P / g : ℕ) : ℚ) := by
            rw [Finset.prod_insert has]; ring

private lemma evalZMod_restrictedNumer {A : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a)
    (hgcd : A.gcd id = 1) :
    evalZMod (∏ a ∈ A, a) (restrictedNumer A) =
      (((∏ a ∈ A, a : ℕ) : ℚ) ^ ((A.card : ℤ) - 2)) • subgroupSum (∏ a ∈ A, a) 1 := by
  have hne := nonempty_of_gcd_eq_one hgcd
  set P := ∏ a ∈ A, a
  have hP : 0 < P := Finset.prod_pos hpos
  have hP_ne : (P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  rw [restrictedNumer, map_prod]
  simp_rw [show (∏ x ∈ A, x) = P from rfl, evalZMod_quotPoly]
  rw [prod_subgroupSum A hP hne hpos (fun a ha ↦ Finset.dvd_prod_of_mem (fun x ↦ x) ha),
    hgcd, Nat.div_one]
  congr 1
  have hprod_div : ∏ a ∈ A, (P : ℚ) / (a : ℚ) = (P : ℚ) ^ (A.card - 1) := by
    rw [Finset.prod_div_distrib]
    simp only [Finset.prod_const, show (∏ a ∈ A, (a : ℚ)) = (P : ℚ) by simp [P]]
    have hk : 1 ≤ A.card := Finset.card_pos.mpr hne
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ, mul_div_cancel_right₀ _ hP_ne]
  rw [hprod_div]
  have hk : 1 ≤ A.card := Finset.card_pos.mpr hne
  have hexp : ((A.card - 1 : ℕ) : ℤ) - 1 = (A.card : ℤ) - 2 := by omega
  rw [← zpow_natCast (P : ℚ) (A.card - 1), div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ hP_ne,
    ← hexp]
  rfl

private lemma subgroupSum_one_mul_single {P : ℕ} [NeZero P] (z : ZMod P) :
    subgroupSum P 1 * AddMonoidAlgebra.single z (1 : ℚ) = subgroupSum P 1 := by
  have hsub : subgroupSum P 1 = ∑ w : ZMod P, AddMonoidAlgebra.single w (1 : ℚ) := by
    rw [subgroupSum, Nat.div_one]
    symm
    refine Finset.sum_bij (fun w _ ↦ w.val) (fun w _ ↦ Finset.mem_range.mpr (ZMod.val_lt w))
      (fun _ _ _ _ h ↦ ZMod.val_injective P h)
      (fun j hj ↦
        ⟨(j : ZMod P), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩)
      fun w _ ↦ by simp
  rw [hsub, Finset.sum_mul]
  simp_rw [AddMonoidAlgebra.single_mul_single, mul_one]
  exact Fintype.sum_equiv (Equiv.addRight z) _ _ fun _ ↦ rfl

private lemma evalZMod_numPartsNumer {A : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a)
    (hgcd : A.gcd id = 1) [NeZero (∏ a ∈ A, a)] :
    evalZMod (∏ a ∈ A, a) (numPartsNumer A) =
      (((∏ a ∈ A, a : ℕ) : ℚ) ^ (A.card - 1) * ∑ a ∈ A, (a : ℚ)⁻¹) •
        subgroupSum (∏ a ∈ A, a) 1 := by
  have hne := nonempty_of_gcd_eq_one hgcd
  set P := ∏ a ∈ A, a
  have hP : 0 < P := Finset.prod_pos hpos
  have hP_ne : (P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  rw [numPartsNumer, map_mul, evalZMod_restrictedNumer hpos hgcd, map_sum, smul_mul_assoc,
    Finset.mul_sum]
  have hterm : ∀ b ∈ A,
      subgroupSum P 1 * evalZMod P (Polynomial.X ^ b * quotPoly P b) =
        ((P : ℚ) * (b : ℚ)⁻¹) • subgroupSum P 1 := by
    intro b hb
    have hb_pos : 0 < b := hpos b hb
    have hbP : b ∣ P := Finset.dvd_prod_of_mem id hb
    have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
    rw [map_mul, evalZMod_X_pow, evalZMod_quotPoly, ← mul_assoc, subgroupSum_one_mul_single,
      subgroupSum_mul_subgroupSum hP Nat.one_pos hb_pos (one_dvd P) hbP]
    simp only [Nat.gcd_one_left, Nat.mul_one, Nat.one_mul]
    congr 1
    have hq : ((P / b : ℕ) : ℚ) * (b : ℚ) = (P : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hbP
    rw [← div_eq_mul_inv]
    exact eq_div_of_mul_eq hb_ne hq
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, smul_smul]
  congr 1
  rw [← Finset.mul_sum]
  have hk : 1 ≤ A.card := Finset.card_pos.mpr hne
  have hexp : (A.card : ℤ) - 2 + 1 = ((A.card - 1 : ℕ) : ℤ) := by omega
  calc
    (P : ℚ) ^ ((A.card : ℤ) - 2) * ((P : ℚ) * ∑ x ∈ A, (x : ℚ)⁻¹)
      = ((P : ℚ) ^ ((A.card : ℤ) - 2) * (P : ℚ) ^ (1 : ℤ)) * ∑ x ∈ A, (x : ℚ)⁻¹ := by
        rw [zpow_one]; ring
    _ = (P : ℚ) ^ ((A.card : ℤ) - 2 + 1) * ∑ x ∈ A, (x : ℚ)⁻¹ := by
        rw [← zpow_add₀ hP_ne]
    _ = (P : ℚ) ^ (A.card - 1) * ∑ x ∈ A, (x : ℚ)⁻¹ := by rw [hexp, zpow_natCast]

/-! ### Quasi-polynomial representation of `restrictedCount` and `numParts` -/

/-- Quasi-polynomial representation of $p_A(n)$ along each residue class modulo
`P = ∏ a ∈ A, a`: for `r < P`, `restrictedCount (A : Set ℕ) (P * l + r)` is a polynomial in `l`
of degree `A.card - 1` with leading coefficient `P ^ (A.card - 2) / (A.card - 1)!`. -/
theorem exists_poly_restrictedCount_mul_add {A : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a)
    (hgcd : A.gcd id = 1) {r : ℕ} (hr : r < ∏ a ∈ A, a) :
    ∃ Q : ℚ[X],
      Q.natDegree = A.card - 1 ∧
      Q.leadingCoeff =
        ((∏ a ∈ A, a : ℕ) : ℚ) ^ ((A.card : ℤ) - 2) / ((A.card - 1).factorial : ℚ) ∧
      ∀ l : ℕ, (restrictedCount (A : Set ℕ) ((∏ a ∈ A, a) * l + r) : ℚ) = Q.eval (l : ℚ) := by
  have hne := nonempty_of_gcd_eq_one hgcd
  set P := ∏ a ∈ A, a
  have hP : 0 < P := Finset.prod_pos hpos
  have : NeZero P := ⟨hP.ne'⟩
  have hk : 1 ≤ A.card := Finset.card_pos.mpr hne
  have hm_succ : A.card - 1 + 1 = A.card := Nat.sub_add_cancel hk
  have hdeg : (restrictedNumer A).natDegree < (A.card - 1 + 1) * P := by
    rw [hm_succ]
    exact natDegree_restrictedNumer_lt hne hpos
  have hser : restrictedRatSeries (A : Set ℕ) * (1 - PowerSeries.X ^ P) ^ (A.card - 1 + 1) =
      (restrictedNumer A : PowerSeries ℚ) := by
    rw [hm_succ]
    exact restrictedRatSeries_mul_one_sub_X_pow A hpos
  have hsum_val :
      ∑ j ∈ Finset.range (A.card - 1 + 1), (restrictedNumer A).coeff (P * j + r) =
        (P : ℚ) ^ ((A.card : ℤ) - 2) := by
    rw [← coeff_evalZMod_natCast (restrictedNumer A) hdeg hr,
      evalZMod_restrictedNumer hpos hgcd, coeff_smul_alg,
      coeff_subgroupSum hP Nat.one_pos (one_dvd P), ite_eq_left (one_dvd _), mul_one]
  have hsum_ne :
      ∑ j ∈ Finset.range (A.card - 1 + 1), (restrictedNumer A).coeff (P * j + r) ≠ 0 := by
    rw [hsum_val]
    exact zpow_ne_zero _ (Nat.cast_ne_zero.mpr hP.ne')
  obtain ⟨hdegQ, hleadQ⟩ :=
    extractPoly_natDegree_and_leadingCoeff (restrictedNumer A) P (A.card - 1) r hsum_ne
  refine ⟨extractPoly (restrictedNumer A) P (A.card - 1) r, hdegQ, ?_, fun l ↦ ?_⟩
  · rw [hleadQ, hsum_val]
  · rw [← coeff_restrictedRatSeries]
    exact extractPoly_eval hP hr hdeg hser l

/-- Quasi-polynomial representation of $N_A^p(n)$ along each residue class modulo
`P = ∏ a ∈ A, a`: for `r < P`, `numParts (A : Set ℕ) (P * l + r)` is a polynomial in `l` of
degree `A.card` with leading coefficient `(P ^ (A.card - 1) * ∑ a ∈ A, a⁻¹) / A.card!`. -/
theorem exists_poly_numParts_mul_add {A : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a)
    (hgcd : A.gcd id = 1) {r : ℕ} (hr : r < ∏ a ∈ A, a) :
    ∃ Q : ℚ[X],
      Q.natDegree = A.card ∧
      Q.leadingCoeff =
        (((∏ a ∈ A, a : ℕ) : ℚ) ^ (A.card - 1) * ∑ a ∈ A, (a : ℚ)⁻¹) /
          (A.card.factorial : ℚ) ∧
      ∀ l : ℕ, (numParts (A : Set ℕ) ((∏ a ∈ A, a) * l + r) : ℚ) = Q.eval (l : ℚ) := by
  have hne := nonempty_of_gcd_eq_one hgcd
  set P := ∏ a ∈ A, a
  have hP : 0 < P := Finset.prod_pos hpos
  have : NeZero P := ⟨hP.ne'⟩
  have hdeg : (numPartsNumer A).natDegree < (A.card + 1) * P :=
    natDegree_numPartsNumer_lt hne hpos
  have hser := numPartsRatSeries_mul_one_sub_X_pow A hpos
  have hsum_val :
      ∑ j ∈ Finset.range (A.card + 1), (numPartsNumer A).coeff (P * j + r) =
        (P : ℚ) ^ (A.card - 1) * ∑ a ∈ A, (a : ℚ)⁻¹ := by
    rw [← coeff_evalZMod_natCast (numPartsNumer A) hdeg hr,
      evalZMod_numPartsNumer hpos hgcd, coeff_smul_alg,
      coeff_subgroupSum hP Nat.one_pos (one_dvd P), ite_eq_left (one_dvd _), mul_one]
  have hinv_pos : 0 < ∑ a ∈ A, (a : ℚ)⁻¹ :=
    Finset.sum_pos (fun a ha ↦ inv_pos.mpr (Nat.cast_pos.mpr (hpos a ha))) hne
  have hsum_ne :
      ∑ j ∈ Finset.range (A.card + 1), (numPartsNumer A).coeff (P * j + r) ≠ 0 := by
    rw [hsum_val]
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hP.ne')) hinv_pos.ne'
  obtain ⟨hdegQ, hleadQ⟩ :=
    extractPoly_natDegree_and_leadingCoeff (numPartsNumer A) P A.card r hsum_ne
  refine ⟨extractPoly (numPartsNumer A) P A.card r, hdegQ, ?_, fun l ↦ ?_⟩
  · rw [hleadQ, hsum_val]
  · rw [← coeff_numPartsRatSeries]
    exact extractPoly_eval hP hr hdeg hser l

/-- Algebraic equivalence between the reciprocal-sum leading coefficient and the erased-product
leading coefficient of `numParts (A : Set ℕ)` along arithmetic progressions. -/
theorem leadingCoeff_numParts_eq {A : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a) :
    (((∏ a ∈ A, a : ℕ) : ℚ) ^ (A.card - 1) * ∑ a ∈ A, (a : ℚ)⁻¹) /
      (A.card.factorial : ℚ) =
    (∑ a ∈ A, (a : ℚ) ^ ((A.card : ℤ) - 2) * ∏ b ∈ A.erase a, (b : ℚ) ^ (A.card - 1)) /
      (A.card.factorial : ℚ) := by
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha_ne : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos a ha).ne'
  have hk : 1 ≤ A.card := Finset.card_pos.mpr ⟨a, ha⟩
  have hprod : (∏ b ∈ A, (b : ℚ)) = (a : ℚ) * ∏ b ∈ A.erase a, (b : ℚ) := by
    exact_mod_cast (Finset.mul_prod_erase A (fun b ↦ (b : ℚ)) ha).symm
  have hexp : ((A.card - 1 : ℕ) : ℤ) - 1 = (A.card : ℤ) - 2 := by omega
  calc
    ((∏ b ∈ A, b : ℕ) : ℚ) ^ (A.card - 1) * (a : ℚ)⁻¹
      = (∏ b ∈ A, (b : ℚ)) ^ (A.card - 1) * (a : ℚ)⁻¹ := by push_cast; rfl
    _ = ((a : ℚ) * ∏ b ∈ A.erase a, (b : ℚ)) ^ (A.card - 1) * (a : ℚ)⁻¹ := by rw [hprod]
    _ = ((a : ℚ) ^ (A.card - 1) * (a : ℚ)⁻¹) * (∏ b ∈ A.erase a, (b : ℚ)) ^ (A.card - 1) := by
        rw [mul_pow]; ring
    _ = (a : ℚ) ^ ((A.card : ℤ) - 2) * ∏ b ∈ A.erase a, (b : ℚ) ^ (A.card - 1) := by
        rw [Finset.prod_pow, ← zpow_natCast (a : ℚ) (A.card - 1), ← zpow_neg_one,
          ← zpow_add₀ ha_ne, ← hexp]
        rfl

/-- Quasi-polynomial representation of $N_A^p(n)$ along each residue class modulo
`P = ∏ a ∈ A, a` with the erased-product leading coefficient
`(∑ a ∈ A, a ^ (|A| - 2) * ∏ b ∈ A.erase a, b ^ (|A| - 1)) / |A|!` from Section 3 of
`manuscript-new.tex`. -/
theorem exists_poly_numParts_mul_add_erased_prod {A : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a)
    (hgcd : A.gcd id = 1) {r : ℕ} (hr : r < ∏ a ∈ A, a) :
    ∃ Q : ℚ[X],
      Q.natDegree = A.card ∧
      Q.leadingCoeff =
        (∑ a ∈ A, (a : ℚ) ^ ((A.card : ℤ) - 2) * ∏ b ∈ A.erase a, (b : ℚ) ^ (A.card - 1)) /
          (A.card.factorial : ℚ) ∧
      ∀ l : ℕ, (numParts (A : Set ℕ) ((∏ a ∈ A, a) * l + r) : ℚ) = Q.eval (l : ℚ) := by
  obtain ⟨Q, hdeg, hlead, hQ⟩ := exists_poly_numParts_mul_add hpos hgcd hr
  exact ⟨Q, hdeg, hlead.trans (leadingCoeff_numParts_eq hpos), hQ⟩

/-! ### Asymptotic estimates via residue-class limit assembly -/

private lemma tendsto_sum_range_zero {d : ℕ} {f : ℕ → ℕ → ℝ}
    (hf : ∀ i < d, Filter.Tendsto (f i) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun l : ℕ ↦ ∑ i ∈ Finset.range d, f i l) Filter.atTop (𝓝 0) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h0 := ih fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)
    have h1 := hf d (Nat.lt_succ_self d)
    simpa [Finset.sum_range_succ] using h0.add h1

private lemma tendsto_eval_real_div_pow (Q : ℚ[X]) {d : ℕ} (hdeg : Q.natDegree = d) :
    Filter.Tendsto
      (fun l : ℕ ↦ ((Q.eval (l : ℚ) : ℚ) : ℝ) / ((l : ℝ) ^ d))
      Filter.atTop (𝓝 (Q.leadingCoeff : ℝ)) := by
  have hsum : ∀ l : ℕ, 1 ≤ l →
      ((Q.eval (l : ℚ) : ℚ) : ℝ) / ((l : ℝ) ^ d) =
        (Q.leadingCoeff : ℝ) +
          ∑ i ∈ Finset.range d, (Q.coeff i : ℝ) * ((l : ℝ)⁻¹ ^ (d - i)) := by
    intro l hl
    have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have heval : ((Q.eval (l : ℚ) : ℚ) : ℝ) =
        ∑ i ∈ Finset.range (d + 1), (Q.coeff i : ℝ) * (l : ℝ) ^ i := by
      rw [← hdeg, Polynomial.eval_eq_sum_range]
      push_cast
      rfl
    rw [heval, Finset.sum_range_succ, add_div, Finset.sum_div,
      show Q.coeff d = Q.leadingCoeff by rw [← hdeg, Polynomial.leadingCoeff]]
    rw [mul_div_cancel_right₀ _ (pow_ne_zero d hl0), add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hid : i < d := Finset.mem_range.mp hi
    have hpow : (l : ℝ) ^ d = (l : ℝ) ^ i * (l : ℝ) ^ (d - i) := by
      rw [← pow_add, Nat.add_sub_of_le hid.le]
    rw [hpow]
    field_simp [pow_ne_zero i hl0]
    rw [one_div, mul_assoc, ← mul_pow, mul_inv_cancel₀ hl0, one_pow, mul_one]
  have hterm : ∀ i < d,
      Filter.Tendsto (fun l : ℕ ↦ (Q.coeff i : ℝ) * ((l : ℝ)⁻¹ ^ (d - i)))
        Filter.atTop (𝓝 0) := by
    intro i hi
    have hid : 0 < d - i := Nat.sub_pos_of_lt hi
    have hinv : Filter.Tendsto (fun l : ℕ ↦ (l : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hpow : Filter.Tendsto (fun l : ℕ ↦ (l : ℝ)⁻¹ ^ (d - i)) Filter.atTop (𝓝 0) := by
      simpa [zero_pow hid.ne'] using hinv.pow (d - i)
    simpa using hpow.const_mul (Q.coeff i : ℝ)
  have hsum_tendsto :
      Filter.Tendsto
        (fun l : ℕ ↦ (Q.leadingCoeff : ℝ) +
          ∑ i ∈ Finset.range d, (Q.coeff i : ℝ) * ((l : ℝ)⁻¹ ^ (d - i)))
        Filter.atTop (𝓝 (Q.leadingCoeff : ℝ)) := by
    simpa using tendsto_const_nhds.add (tendsto_sum_range_zero hterm)
  exact hsum_tendsto.congr' (Filter.eventually_atTop.mpr ⟨1, fun l hl ↦ (hsum l hl).symm⟩)

private lemma tendsto_mul_add_div_pow_of_poly {f : ℕ → ℕ} {P r d : ℕ} (hP : 0 < P)
    (Q : ℚ[X]) (hdeg : Q.natDegree = d)
    (hQ : ∀ l : ℕ, (f (P * l + r) : ℚ) = Q.eval (l : ℚ)) :
    Filter.Tendsto
      (fun l : ℕ ↦ (f (P * l + r) : ℝ) / (((P * l + r : ℕ) : ℝ) ^ d))
      Filter.atTop (𝓝 ((Q.leadingCoeff : ℝ) / (P : ℝ) ^ d)) := by
  have hP_ne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  have hQ_tend := tendsto_eval_real_div_pow Q hdeg
  have hden_tend :
      Filter.Tendsto (fun l : ℕ ↦ ((l : ℝ) / ((P * l + r : ℕ) : ℝ)) ^ d)
        Filter.atTop (𝓝 ((P : ℝ)⁻¹ ^ d)) := by
    have hinv : Filter.Tendsto (fun l : ℕ ↦ (P : ℝ) + (r : ℝ) * (l : ℝ)⁻¹)
        Filter.atTop (𝓝 (P : ℝ)) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (r : ℝ))
    have hratio : Filter.Tendsto (fun l : ℕ ↦ (l : ℝ) / ((P * l + r : ℕ) : ℝ))
        Filter.atTop (𝓝 (P : ℝ)⁻¹) := by
      refine (hinv.inv₀ hP_ne).congr' (Filter.eventually_atTop.mpr ⟨1, fun l hl ↦ ?_⟩)
      have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hl0]
    exact hratio.pow d
  have hprod := hQ_tend.mul hden_tend
  rw [show (Q.leadingCoeff : ℝ) * (P : ℝ)⁻¹ ^ d = (Q.leadingCoeff : ℝ) / (P : ℝ) ^ d by
    rw [inv_pow, div_eq_mul_inv]] at hprod
  refine hprod.congr' (Filter.eventually_atTop.mpr ⟨1, fun l hl ↦ ?_⟩)
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf_eq : (f (P * l + r) : ℝ) = ((Q.eval (l : ℚ) : ℚ) : ℝ) := by exact_mod_cast hQ l
  dsimp only
  rw [hf_eq, div_pow]
  field_simp [pow_ne_zero d hl0]

private lemma tendsto_of_tendsto_mul_add {g : ℕ → ℝ} {P : ℕ} (hP : 0 < P) {L : ℝ}
    (hg : ∀ r < P, Filter.Tendsto (fun l : ℕ ↦ g (P * l + r)) Filter.atTop (𝓝 L)) :
    Filter.Tendsto g Filter.atTop (𝓝 L) := by
  rw [Filter.tendsto_atTop']
  intro U hU
  choose N hN using fun r (hr : r < P) ↦ Filter.tendsto_atTop'.mp (hg r hr) U hU
  let M : ℕ := (Finset.range P).sup fun r ↦ if hr : r < P then N r hr else 0
  refine ⟨P * M, fun n hn ↦ ?_⟩
  have hmod : n % P < P := Nat.mod_lt n hP
  have hdiv : M ≤ n / P := (Nat.le_div_iff_mul_le hP).mpr (by rwa [mul_comm])
  have hNM : N (n % P) hmod ≤ M := by
    have hle := Finset.le_sup (f := fun r ↦ if hr : r < P then N r hr else 0)
      (Finset.mem_range.mpr hmod)
    simpa [hmod] using hle
  have hmem := hN (n % P) hmod (n / P) (hNM.trans hdiv)
  rwa [Nat.div_add_mod n P] at hmem

/-- Netto's asymptotic limit for `restrictedCount`:
$p_A(n) / n^{|A|-1} \to 1 / ((|A|-1)!\, \prod_{a \in A} a)$. -/
theorem tendsto_restrictedCount_div_pow {A : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a)
    (hgcd : A.gcd id = 1) :
    Filter.Tendsto
      (fun n : ℕ ↦ (restrictedCount (A : Set ℕ) n : ℝ) / ((n : ℝ) ^ (A.card - 1)))
      Filter.atTop
      (𝓝 (1 / ((∏ a ∈ A, (a : ℝ)) * ((A.card - 1).factorial : ℝ)))) := by
  have hne := nonempty_of_gcd_eq_one hgcd
  set P := ∏ a ∈ A, a
  have hP : 0 < P := Finset.prod_pos hpos
  refine tendsto_of_tendsto_mul_add hP fun r hr ↦ ?_
  obtain ⟨Q, hdeg, hlead, hQ⟩ := exists_poly_restrictedCount_mul_add hpos hgcd hr
  have ht := tendsto_mul_add_div_pow_of_poly hP Q hdeg hQ
  have hlim : (Q.leadingCoeff : ℝ) / (P : ℝ) ^ (A.card - 1) =
      1 / ((∏ a ∈ A, (a : ℝ)) * ((A.card - 1).factorial : ℝ)) := by
    have hP_eq : (P : ℝ) = ∏ a ∈ A, (a : ℝ) := by simp [P]
    have hP_ne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
    have hfac_ne : ((A.card - 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hk : 1 ≤ A.card := Finset.card_pos.mpr hne
    have hexp : ((A.card : ℤ) - 2) - ((A.card - 1 : ℕ) : ℤ) = -1 := by omega
    rw [hlead]
    push_cast
    rw [← hP_eq, div_div, mul_comm ((A.card - 1).factorial : ℝ), ← div_div,
      ← zpow_natCast (P : ℝ) (A.card - 1), ← zpow_sub₀ hP_ne, hexp, zpow_neg_one]
    field_simp [hP_ne, hfac_ne]
  rwa [← hlim]

/-- Netto's asymptotic equivalence for `restrictedCount`:
$p_A(n) \sim n^{|A|-1} / ((|A|-1)!\, \prod_{a \in A} a)$. -/
theorem isEquivalent_restrictedCount {A : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a)
    (hgcd : A.gcd id = 1) :
    (fun n : ℕ ↦ (restrictedCount (A : Set ℕ) n : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (A.card - 1) /
        ((∏ a ∈ A, (a : ℝ)) * ((A.card - 1).factorial : ℝ))) := by
  set c : ℝ := (∏ a ∈ A, (a : ℝ)) * ((A.card - 1).factorial : ℝ)
  have hc_pos : 0 < c := mul_pos (Finset.prod_pos fun a ha ↦ Nat.cast_pos.mpr (hpos a ha))
    (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hne : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (A.card - 1) / c ≠ 0 :=
    Filter.eventually_atTop.mpr ⟨1, fun n hn ↦
      div_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))) hc_pos.ne'⟩
  refine (Asymptotics.isEquivalent_iff_tendsto_one hne).mpr ?_
  have ht := (tendsto_restrictedCount_div_pow hpos hgcd).mul_const c
  rw [one_div, inv_mul_cancel₀ hc_pos.ne'] at ht
  refine ht.congr fun n ↦ ?_
  dsimp only [Pi.div_apply]
  rw [div_div_eq_mul_div]
  ring

/-- Residue-class asymptotic limit for `numParts`: for each `r < ∏ a ∈ A, a`,
$N_A^p(P l + r) / (P l + r)^{|A|} \to \frac{1}{|A|!} \frac{\sum_{a \in A} 1/a}{\prod_{a \in A} a}$.
-/
theorem tendsto_numParts_mul_add_div_pow {A : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a)
    (hgcd : A.gcd id = 1) {r : ℕ} (hr : r < ∏ a ∈ A, a) :
    Filter.Tendsto
      (fun l : ℕ ↦ (numParts (A : Set ℕ) ((∏ a ∈ A, a) * l + r) : ℝ) /
        ((((∏ a ∈ A, a) * l + r : ℕ) : ℝ) ^ A.card))
      Filter.atTop
      (𝓝 ((1 / (A.card.factorial : ℝ)) *
        ((∑ a ∈ A, (1 : ℝ) / (a : ℝ)) / (∏ a ∈ A, (a : ℝ))))) := by
  have hne := nonempty_of_gcd_eq_one hgcd
  set P := ∏ a ∈ A, a
  have hP : 0 < P := Finset.prod_pos hpos
  obtain ⟨Q, hdeg, hlead, hQ⟩ := exists_poly_numParts_mul_add hpos hgcd hr
  have ht := tendsto_mul_add_div_pow_of_poly hP Q hdeg hQ
  have hlim : (Q.leadingCoeff : ℝ) / (P : ℝ) ^ A.card =
      (1 / (A.card.factorial : ℝ)) *
        ((∑ a ∈ A, (1 : ℝ) / (a : ℝ)) / (∏ a ∈ A, (a : ℝ))) := by
    have hP_eq : (P : ℝ) = ∏ a ∈ A, (a : ℝ) := by simp [P]
    have hP_ne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
    have hk : 1 ≤ A.card := Finset.card_pos.mpr hne
    have hP_pow : (P : ℝ) ^ A.card = (P : ℝ) ^ (A.card - 1) * (P : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    rw [hlead]
    push_cast
    rw [← hP_eq, hP_pow]
    simp_rw [one_div]
    have hfac_ne : (A.card.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hpow_ne : (P : ℝ) ^ (A.card - 1) ≠ 0 := pow_ne_zero _ hP_ne
    field_simp [hfac_ne, hpow_ne, hP_ne]
  rwa [← hlim]

/-- Main asymptotic limit for `numParts`:
$N_A^p(n) / n^{|A|} \to \frac{1}{|A|!} \frac{\sum_{a \in A} 1/a}{\prod_{a \in A} a}$. -/
theorem tendsto_numParts_div_pow {A : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a)
    (hgcd : A.gcd id = 1) :
    Filter.Tendsto
      (fun n : ℕ ↦ (numParts (A : Set ℕ) n : ℝ) / ((n : ℝ) ^ A.card))
      Filter.atTop
      (𝓝 ((1 / (A.card.factorial : ℝ)) *
        ((∑ a ∈ A, (1 : ℝ) / (a : ℝ)) / (∏ a ∈ A, (a : ℝ))))) :=
  tendsto_of_tendsto_mul_add (Finset.prod_pos hpos) fun _ hr ↦
    tendsto_numParts_mul_add_div_pow hpos hgcd hr

/-- Main asymptotic equivalence for `numParts`:
$N_A^p(n) \sim \frac{1}{|A|!} \frac{\sum_{a \in A} 1/a}{\prod_{a \in A} a} n^{|A|}$. -/
theorem isEquivalent_numParts {A : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a)
    (hgcd : A.gcd id = 1) :
    (fun n : ℕ ↦ (numParts (A : Set ℕ) n : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ (1 / (A.card.factorial : ℝ)) *
        ((∑ a ∈ A, (1 : ℝ) / (a : ℝ)) / (∏ a ∈ A, (a : ℝ))) * (n : ℝ) ^ A.card) := by
  have hne_A := nonempty_of_gcd_eq_one hgcd
  set L : ℝ := (1 / (A.card.factorial : ℝ)) *
    ((∑ a ∈ A, (1 : ℝ) / (a : ℝ)) / (∏ a ∈ A, (a : ℝ)))
  have hsum_pos : (0 : ℝ) < ∑ a ∈ A, (1 : ℝ) / (a : ℝ) :=
    Finset.sum_pos (fun a ha ↦ by
      have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (hpos a ha)
      positivity) hne_A
  have hprod_pos : (0 : ℝ) < ∏ a ∈ A, (a : ℝ) :=
    Finset.prod_pos fun a ha ↦ Nat.cast_pos.mpr (hpos a ha)
  have hL_pos : (0 : ℝ) < L := by
    dsimp only [L]
    positivity
  have hne : ∀ᶠ n : ℕ in Filter.atTop, L * (n : ℝ) ^ A.card ≠ 0 :=
    Filter.eventually_atTop.mpr ⟨1, fun n hn ↦
      mul_ne_zero hL_pos.ne' (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))⟩
  refine (Asymptotics.isEquivalent_iff_tendsto_one hne).mpr ?_
  have ht := (tendsto_numParts_div_pow hpos hgcd).div_const L
  rw [div_self hL_pos.ne'] at ht
  refine ht.congr fun n ↦ ?_
  dsimp only [Pi.div_apply]
  rw [div_div, mul_comm L ((n : ℝ) ^ A.card)]

/-! ### Concrete non-vacuity witnesses -/

/-- Every element of `{1}` is strictly positive. -/
theorem pos_singleton_one : ∀ a ∈ ({1} : Finset ℕ), 0 < a := by decide

/-- The set `{1}` has greatest common divisor `1`. -/
theorem gcd_singleton_one : ({1} : Finset ℕ).gcd id = 1 := by decide

/-- Concrete `k = 1` instantiation of `isEquivalent_numParts` on `A = {1}`:
$N_{\{1\}}^p(n) \sim n$. -/
theorem isEquivalent_numParts_singleton_one :
    (fun n : ℕ ↦ (numParts (({1} : Finset ℕ) : Set ℕ) n : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  have h := isEquivalent_numParts pos_singleton_one gcd_singleton_one
  have hcard : ({1} : Finset ℕ).card = 1 := by decide
  have hconst : (1 / ((1 : ℕ).factorial : ℝ)) *
      ((∑ a ∈ ({1} : Finset ℕ), (1 : ℝ) / (a : ℝ)) /
        (∏ a ∈ ({1} : Finset ℕ), (a : ℝ))) = 1 := by
    simp
  rw [hcard, hconst] at h
  simpa using h

/-- Every element of `{2, 3}` is strictly positive. -/
theorem pos_two_three : ∀ a ∈ ({2, 3} : Finset ℕ), 0 < a := by decide

/-- The set `{2, 3}` has greatest common divisor `1`. -/
theorem gcd_two_three : ({2, 3} : Finset ℕ).gcd id = 1 := by decide

/-- Witness showing that for `A = {2, 3}` (`|A| = 2`), the quasi-polynomial representing
`restrictedCount ({2, 3}) (6 * l)` has degree `1 ≠ 2`, matching `|A| - 1` rather than `|A|`. -/
theorem restrictedCount_two_three_degree_ne_two :
    ∃ Q : ℚ[X], Q.natDegree = 1 ∧
      (∀ l : ℕ, (restrictedCount (({2, 3} : Finset ℕ) : Set ℕ) (6 * l) : ℚ) = Q.eval (l : ℚ)) ∧
      Q.natDegree ≠ 2 := by
  have h := exists_poly_restrictedCount_mul_add pos_two_three gcd_two_three (r := 0) (by decide)
  have hp : ∏ a ∈ ({2, 3} : Finset ℕ), a = 6 := by decide
  have hc : ({2, 3} : Finset ℕ).card = 2 := by decide
  rw [hp, hc] at h
  rcases h with ⟨Q, hdeg, _, hev⟩
  exact ⟨Q, by omega, fun l ↦ by simpa using hev l, by omega⟩

/-- Concrete `k = 2` instantiation of `isEquivalent_numParts` on `A = {2, 3}`:
$N_{\{2,3\}}^p(n) \sim \frac{5}{72} n^2$. -/
theorem isEquivalent_numParts_two_three :
    (fun n : ℕ ↦ (numParts (({2, 3} : Finset ℕ) : Set ℕ) n : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ (5 / 72 : ℝ) * (n : ℝ) ^ 2) := by
  have h := isEquivalent_numParts pos_two_three gcd_two_three
  have hcard : ({2, 3} : Finset ℕ).card = 2 := by decide
  have hconst : (1 / ((2 : ℕ).factorial : ℝ)) *
      ((∑ a ∈ ({2, 3} : Finset ℕ), (1 : ℝ) / (a : ℝ)) /
        (∏ a ∈ ({2, 3} : Finset ℕ), (a : ℝ))) = (5 / 72 : ℝ) := by
    simp only [Finset.sum_pair (by decide : (2 : ℕ) ≠ 3),
      Finset.prod_pair (by decide : (2 : ℕ) ≠ 3)]
    norm_num
  rw [hcard, hconst] at h
  exact h

/-- Every element of `{2, 3, 5}` is strictly positive. -/
theorem pos_two_three_five : ∀ a ∈ ({2, 3, 5} : Finset ℕ), 0 < a := by decide

/-- The set `{2, 3, 5}` has greatest common divisor `1`. -/
theorem gcd_two_three_five : ({2, 3, 5} : Finset ℕ).gcd id = 1 := by decide

/-- Concrete `k = 3` instantiation of `isEquivalent_numParts` on `A = {2, 3, 5}`:
$N_{\{2,3,5\}}^p(n) \sim \frac{31}{5400} n^3$. -/
theorem isEquivalent_numParts_two_three_five :
    (fun n : ℕ ↦ (numParts (({2, 3, 5} : Finset ℕ) : Set ℕ) n : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ (31 / 5400 : ℝ) * (n : ℝ) ^ 3) := by
  have h := isEquivalent_numParts pos_two_three_five gcd_two_three_five
  have hcard : ({2, 3, 5} : Finset ℕ).card = 3 := by decide
  have hconst : (1 / ((3 : ℕ).factorial : ℝ)) *
      ((∑ a ∈ ({2, 3, 5} : Finset ℕ), (1 : ℝ) / (a : ℝ)) /
        (∏ a ∈ ({2, 3, 5} : Finset ℕ), (a : ℝ))) = (31 / 5400 : ℝ) := by
    simp only [Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 5} : Finset ℕ)),
      Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3, 5} : Finset ℕ)),
      Finset.sum_pair (by decide : (3 : ℕ) ≠ 5),
      Finset.prod_pair (by decide : (3 : ℕ) ≠ 5)]
    norm_num
  rw [hcard, hconst] at h
  exact h

end Papers.arxiv_2509_22618
