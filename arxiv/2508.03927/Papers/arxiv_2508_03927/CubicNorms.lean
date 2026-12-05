module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishnu Paudel, James A. Sellers, Haiyang
   Wang, "Elementary Proofs of Recent Congruences for Overpartitions Wherein Non-Overlined Parts
   are Not Divisible by 6", arXiv:2508.03927, https://arxiv.org/abs/2508.03927. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2508_03927.ThreeDissectionsBase

import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Cubic Norm Identities over the Eisenstein Integers for Formal $q$-Series

This module constructs the Eisenstein integers $\mathbb{Z}[\omega]$ and proves the three cubic
norm identities for the formal $q$-series $f_1, f_2$ and their 3-dissections used in Section 1 of
`Overpartitions6-regular.tex` (`arXiv:2508.03927`).

## Main declarations

* `Papers.arxiv_2508_03927.fSeries_cube_norm_phi`: cubic norm identity derived from the
  3-dissection of $f_1^2 / f_2$.
* `Papers.arxiv_2508_03927.fSeries_cube_norm_psi`: cubic norm identity derived from the
  3-dissection of $f_2^2 / f_1$.
* `Papers.arxiv_2508_03927.fSeries_cube_norm_cube`: cubic norm identity derived from the
  3-dissection of $f_1^3$.

## Source correspondence

Corresponds to Section 1 (lines 210–216) of
`Overpartitions6-regular.tex` (`arXiv:2508.03927`):

* Auxiliary cubic norm identities from Lemma 1.5, eqs. (7), (8), (11):
  `Papers.arxiv_2508_03927.fSeries_cube_norm_phi`,
  `Papers.arxiv_2508_03927.fSeries_cube_norm_psi`,
  `Papers.arxiv_2508_03927.fSeries_cube_norm_cube`.
-/

@[expose] public section

namespace Papers.arxiv_2508_03927

open PowerSeries
open scoped PowerSeries.WithPiTopology

section EisensteinCubicNorm

@[ext]
private structure EisensteinInt where
  re : ℤ
  im : ℤ

namespace EisensteinInt

private instance : Zero EisensteinInt := ⟨⟨0, 0⟩⟩
private instance : One EisensteinInt := ⟨⟨1, 0⟩⟩
private instance : Add EisensteinInt := ⟨fun x y ↦ ⟨x.re + y.re, x.im + y.im⟩⟩
private instance : Neg EisensteinInt := ⟨fun x ↦ ⟨-x.re, -x.im⟩⟩
private instance : Sub EisensteinInt := ⟨fun x y ↦ ⟨x.re - y.re, x.im - y.im⟩⟩
private instance : Mul EisensteinInt :=
  ⟨fun x y ↦ ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩⟩
private instance : NatCast EisensteinInt := ⟨fun n ↦ ⟨n, 0⟩⟩
private instance : IntCast EisensteinInt := ⟨fun n ↦ ⟨n, 0⟩⟩

private lemma re_zero : (0 : EisensteinInt).re = 0 := rfl
private lemma im_zero : (0 : EisensteinInt).im = 0 := rfl
private lemma re_one : (1 : EisensteinInt).re = 1 := rfl
private lemma im_one : (1 : EisensteinInt).im = 0 := rfl
private lemma re_add (x y : EisensteinInt) : (x + y).re = x.re + y.re := rfl
private lemma im_add (x y : EisensteinInt) : (x + y).im = x.im + y.im := rfl
private lemma re_neg (x : EisensteinInt) : (-x).re = -x.re := rfl
private lemma im_neg (x : EisensteinInt) : (-x).im = -x.im := rfl
private lemma re_sub (x y : EisensteinInt) : (x - y).re = x.re - y.re := rfl
private lemma im_sub (x y : EisensteinInt) : (x - y).im = x.im - y.im := rfl
private lemma re_mul (x y : EisensteinInt) : (x * y).re = x.re * y.re - x.im * y.im := rfl
private lemma im_mul (x y : EisensteinInt) :
    (x * y).im = x.re * y.im + x.im * y.re - x.im * y.im := rfl
private lemma re_natCast (n : ℕ) : (n : EisensteinInt).re = n := rfl
private lemma im_natCast (n : ℕ) : (n : EisensteinInt).im = 0 := rfl
private lemma re_intCast (n : ℤ) : (n : EisensteinInt).re = n := rfl
private lemma im_intCast (n : ℤ) : (n : EisensteinInt).im = 0 := rfl

private instance : CommRing EisensteinInt where
  nsmul := @nsmulRec EisensteinInt ⟨0⟩ ⟨(· + ·)⟩
  zsmul := @zsmulRec EisensteinInt ⟨0⟩ ⟨(· + ·)⟩ ⟨Neg.neg⟩
    (@nsmulRec EisensteinInt ⟨0⟩ ⟨(· + ·)⟩)
  npow := @npowRec EisensteinInt ⟨1⟩ ⟨(· * ·)⟩
  add_assoc a b c := by
    ext <;> simp only [re_add, im_add] <;> ring
  zero_add a := by
    ext <;> simp only [re_add, im_add, re_zero, im_zero, zero_add]
  add_zero a := by
    ext <;> simp only [re_add, im_add, re_zero, im_zero, add_zero]
  neg_add_cancel a := by
    ext <;> simp only [re_add, im_add, re_neg, im_neg, re_zero, im_zero, neg_add_cancel]
  add_comm a b := by
    ext <;> simp only [re_add, im_add] <;> ring
  sub_eq_add_neg a b := by
    ext <;> simp only [re_sub, im_sub, re_add, im_add, re_neg, im_neg] <;> ring
  left_distrib a b c := by
    ext <;> simp only [re_mul, im_mul, re_add, im_add] <;> ring
  right_distrib a b c := by
    ext <;> simp only [re_mul, im_mul, re_add, im_add] <;> ring
  zero_mul a := by
    ext <;> simp only [re_mul, im_mul, re_zero, im_zero] <;> ring
  mul_zero a := by
    ext <;> simp only [re_mul, im_mul, re_zero, im_zero] <;> ring
  mul_assoc a b c := by
    ext <;> simp only [re_mul, im_mul] <;> ring
  one_mul a := by
    ext <;> simp only [re_mul, im_mul, re_one, im_one] <;> ring
  mul_one a := by
    ext <;> simp only [re_mul, im_mul, re_one, im_one] <;> ring
  mul_comm a b := by
    ext <;> simp only [re_mul, im_mul] <;> ring
  natCast_zero := by
    ext <;> simp only [re_natCast, im_natCast, re_zero, im_zero, Nat.cast_zero]
  natCast_succ n := by
    ext <;> simp only [re_natCast, im_natCast, re_add, im_add, re_one, im_one, Nat.cast_succ,
      add_zero]
  intCast_ofNat n := by
    ext <;> simp only [re_intCast, im_intCast, re_natCast, im_natCast]
  intCast_negSucc n := by
    ext
    · simp only [re_intCast, re_neg, re_natCast, Int.negSucc_eq]
      push_cast
      rfl
    · simp only [im_intCast, im_neg, im_natCast, neg_zero]

private def ω : EisensteinInt := ⟨0, 1⟩

private lemma ω_sq : ω ^ 2 = -ω - 1 := by
  ext
  · change (ω * ω).re = (-ω - 1).re
    simp only [re_mul, re_sub, re_neg, re_one, ω]
    norm_num
  · change (ω * ω).im = (-ω - 1).im
    simp only [im_mul, im_sub, im_neg, im_one, ω]
    norm_num

private lemma one_add_ω_add_ω_sq : 1 + ω + ω ^ 2 = 0 := by
  rw [ω_sq]
  ring

private lemma ω_cube : ω ^ 3 = 1 := by
  calc ω ^ 3 = ω * ω ^ 2 := by ring
    _ = ω * (-ω - 1) := by rw [ω_sq]
    _ = -(ω ^ 2) - ω := by ring
    _ = -(-ω - 1) - ω := by rw [ω_sq]
    _ = 1 := by ring

private lemma prod_one_sub_cubic_roots {A : Type*} [CommRing A] {w : A}
    (hw : 1 + w + w ^ 2 = 0) (z : A) :
    (1 - z) * (1 - w * z) * (1 - w ^ 2 * z) = 1 - z ^ 3 := by
  have h : (1 - z) * (1 - w * z) * (1 - w ^ 2 * z) - (1 - z ^ 3) =
      -(1 + w + w ^ 2) * z + w * (1 + w + w ^ 2) * z ^ 2 -
        (w - 1) * (1 + w + w ^ 2) * z ^ 3 := by ring
  rw [hw] at h
  have h0 : (1 - z) * (1 - w * z) * (1 - w ^ 2 * z) - (1 - z ^ 3) = 0 := by
    simpa only [neg_zero, zero_mul, add_zero, mul_zero, sub_zero] using h
  exact sub_eq_zero.mp h0

private lemma prod_add_cubic_roots {A : Type*} [CommRing A] {w : A}
    (hw : 1 + w + w ^ 2 = 0) (u v : A) :
    (u + v) * (u + w * v) * (u + w ^ 2 * v) = u ^ 3 + v ^ 3 := by
  have h : (u + v) * (u + w * v) * (u + w ^ 2 * v) - (u ^ 3 + v ^ 3) =
      (1 + w + w ^ 2) * u ^ 2 * v + w * (1 + w + w ^ 2) * u * v ^ 2 +
        (w - 1) * (1 + w + w ^ 2) * v ^ 3 := by ring
  rw [hw] at h
  have h0 : (u + v) * (u + w * v) * (u + w ^ 2 * v) - (u ^ 3 + v ^ 3) = 0 := by
    simpa only [zero_mul, add_zero, mul_zero] using h
  exact sub_eq_zero.mp h0

private lemma prod_one_sub (z : EisensteinInt) :
    (1 - z) * (1 - ω * z) * (1 - ω ^ 2 * z) = 1 - z ^ 3 :=
  prod_one_sub_cubic_roots one_add_ω_add_ω_sq z

private lemma map_toEisenstein_injective :
    Function.Injective (PowerSeries.map (Int.castRingHom EisensteinInt)) := by
  intro f g h
  ext n
  have hn := congrArg (PowerSeries.coeff n) h
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at hn
  exact congrArg EisensteinInt.re hn

end EisensteinInt

open EisensteinInt

private noncomputable def cubicNorm (F : EisensteinInt⟦X⟧) : EisensteinInt⟦X⟧ :=
  F * PowerSeries.rescale ω F * PowerSeries.rescale (ω ^ 2) F

private lemma cubicNorm_one : cubicNorm 1 = 1 := by
  simp only [cubicNorm, map_one, mul_one]

private lemma cubicNorm_mul (F G : EisensteinInt⟦X⟧) :
    cubicNorm (F * G) = cubicNorm F * cubicNorm G := by
  simp only [cubicNorm, map_mul]
  ring

private lemma cubicNorm_pow (F : EisensteinInt⟦X⟧) (n : ℕ) :
    cubicNorm (F ^ n) = cubicNorm F ^ n := by
  induction n with
  | zero => simp only [pow_zero, cubicNorm_one]
  | succ n ih => rw [pow_succ, cubicNorm_mul, ih, pow_succ]

private lemma cubicNorm_eq_of_mul_eq_one {F G : EisensteinInt⟦X⟧} (h : F * G = 1)
    {N : EisensteinInt⟦X⟧} (hN : cubicNorm F * N = 1) : cubicNorm G = N := by
  have hFG : cubicNorm F * cubicNorm G = 1 := by
    rw [← cubicNorm_mul, h, cubicNorm_one]
  calc cubicNorm G = (cubicNorm F * N) * cubicNorm G := by rw [hN, one_mul]
    _ = (cubicNorm F * cubicNorm G) * N := by ring
    _ = N := by rw [hFG, one_mul]

private lemma ω_pow_three_mul (k : ℕ) : ω ^ (3 * k) = 1 := by
  rw [pow_mul, ω_cube, one_pow]

private lemma prod_one_sub_eisenstein_mod3_zero (n : ℕ) :
    (1 - (PowerSeries.X : EisensteinInt⟦X⟧) ^ (3 * n + 0 + 1)) *
        (1 - PowerSeries.C (ω ^ (3 * n + 0 + 1)) *
          (PowerSeries.X : EisensteinInt⟦X⟧) ^ (3 * n + 0 + 1)) *
        (1 - PowerSeries.C ((ω ^ 2) ^ (3 * n + 0 + 1)) *
          (PowerSeries.X : EisensteinInt⟦X⟧) ^ (3 * n + 0 + 1)) =
      1 - (PowerSeries.X : EisensteinInt⟦X⟧) ^ (9 * n + 3) := by
  have hC_sum : 1 + PowerSeries.C ω + PowerSeries.C ω ^ 2 = (0 : EisensteinInt⟦X⟧) := by
    rw [← map_one PowerSeries.C, ← map_pow, ← map_add, ← map_add, one_add_ω_add_ω_sq, map_zero]
  have hw1 : ω ^ (3 * n + 0 + 1) = ω := by
    rw [add_zero, pow_succ, ω_pow_three_mul, one_mul]
  have hw2 : (ω ^ 2) ^ (3 * n + 0 + 1) = ω ^ 2 := by
    rw [add_zero, ← pow_mul, show 2 * (3 * n + 1) = 3 * (2 * n) + 2 by omega,
      pow_add, ω_pow_three_mul, one_mul]
  rw [hw1, hw2, map_pow PowerSeries.C ω]
  have hsub := prod_one_sub_cubic_roots hC_sum ((PowerSeries.X : EisensteinInt⟦X⟧) ^ (3 * n + 1))
  simpa only [add_zero, ← pow_mul, show (3 * n + 1) * 3 = 9 * n + 3 by omega] using hsub

private lemma prod_one_sub_eisenstein_mod3_one (n : ℕ) :
    (1 - (PowerSeries.X : EisensteinInt⟦X⟧) ^ (3 * n + 1 + 1)) *
        (1 - PowerSeries.C (ω ^ (3 * n + 1 + 1)) *
          (PowerSeries.X : EisensteinInt⟦X⟧) ^ (3 * n + 1 + 1)) *
        (1 - PowerSeries.C ((ω ^ 2) ^ (3 * n + 1 + 1)) *
          (PowerSeries.X : EisensteinInt⟦X⟧) ^ (3 * n + 1 + 1)) =
      1 - (PowerSeries.X : EisensteinInt⟦X⟧) ^ (9 * n + 6) := by
  have hC_sum : 1 + PowerSeries.C ω + PowerSeries.C ω ^ 2 = (0 : EisensteinInt⟦X⟧) := by
    rw [← map_one PowerSeries.C, ← map_pow, ← map_add, ← map_add, one_add_ω_add_ω_sq, map_zero]
  have hw1 : ω ^ (3 * n + 1 + 1) = ω ^ 2 := by
    rw [show 3 * n + 1 + 1 = 3 * n + 2 by omega, pow_add, ω_pow_three_mul, one_mul]
  have hw2 : (ω ^ 2) ^ (3 * n + 1 + 1) = ω := by
    rw [← pow_mul, show 2 * (3 * n + 1 + 1) = 3 * (2 * n + 1) + 1 by omega,
      pow_succ, ω_pow_three_mul, one_mul]
  rw [hw1, hw2, map_pow PowerSeries.C ω]
  have hcomm :
      (1 - (PowerSeries.X : EisensteinInt⟦X⟧) ^ (3 * n + 1 + 1)) *
          (1 - PowerSeries.C ω ^ 2 * (PowerSeries.X : EisensteinInt⟦X⟧) ^ (3 * n + 1 + 1)) *
          (1 - PowerSeries.C ω * (PowerSeries.X : EisensteinInt⟦X⟧) ^ (3 * n + 1 + 1)) =
        (1 - (PowerSeries.X : EisensteinInt⟦X⟧) ^ (3 * n + 1 + 1)) *
          (1 - PowerSeries.C ω * (PowerSeries.X : EisensteinInt⟦X⟧) ^ (3 * n + 1 + 1)) *
          (1 - PowerSeries.C ω ^ 2 * (PowerSeries.X : EisensteinInt⟦X⟧) ^ (3 * n + 1 + 1)) := by
    ring
  rw [hcomm, prod_one_sub_cubic_roots hC_sum, ← pow_mul,
    show (3 * n + 1 + 1) * 3 = 9 * n + 6 by omega]

private lemma prod_one_sub_eisenstein_mod3_two (n : ℕ) :
    (1 - (PowerSeries.X : EisensteinInt⟦X⟧) ^ (3 * n + 2 + 1)) *
        (1 - PowerSeries.C (ω ^ (3 * n + 2 + 1)) *
          (PowerSeries.X : EisensteinInt⟦X⟧) ^ (3 * n + 2 + 1)) *
        (1 - PowerSeries.C ((ω ^ 2) ^ (3 * n + 2 + 1)) *
          (PowerSeries.X : EisensteinInt⟦X⟧) ^ (3 * n + 2 + 1)) =
      (1 - (PowerSeries.X : EisensteinInt⟦X⟧) ^ (3 * (n + 1))) ^ 2 *
        (1 - (PowerSeries.X : EisensteinInt⟦X⟧) ^ (3 * (n + 1))) := by
  have hw1 : ω ^ (3 * n + 2 + 1) = 1 := by
    rw [show 3 * n + 2 + 1 = 3 * (n + 1) by omega, ω_pow_three_mul]
  have hw2 : (ω ^ 2) ^ (3 * n + 2 + 1) = 1 := by
    rw [← pow_mul, show 2 * (3 * n + 2 + 1) = 3 * (2 * n + 2) by omega, ω_pow_three_mul]
  rw [hw1, hw2, map_one, one_mul, show 3 * n + 2 + 1 = 3 * (n + 1) by omega]
  ring

private lemma fSeries_three_eq_tprod_split {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    fSeries 3 R =
      (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (9 * n + 3))) *
        (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (9 * n + 6))) *
        fSeries 9 R := by
  have hdvd3 : ∀ d, ∃ B, ∀ i, B ≤ i →
      (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣
        (1 - (PowerSeries.X : R⟦X⟧) ^ (3 * (i + 1))) - 1 := fun d ↦
    ⟨d, fun i hi ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (pow_dvd_pow PowerSeries.X (by omega))⟩
  have hr0 : (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (3 * (3 * n + 0 + 1)))) =
      ∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (9 * n + 3)) :=
    tprod_congr fun n ↦ by congr 2; omega
  have hr1 : (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (3 * (3 * n + 1 + 1)))) =
      ∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (9 * n + 6)) :=
    tprod_congr fun n ↦ by congr 2; omega
  have hr2 : (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (3 * (3 * n + 2 + 1)))) =
      fSeries 9 R := by
    rw [fSeries_eq_tprod 9 R]
    exact tprod_congr fun n ↦ by congr 2; omega
  rw [fSeries_eq_tprod 3 R,
    PowerSeries.tprod_eq_prod_range_tprod_mul_add (NeZero.ne 3) hdvd3,
    Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one, hr0, hr1, hr2]

private lemma cubicNorm_fSeries_one :
    cubicNorm (fSeries 1 EisensteinInt) =
      fSeries 3 EisensteinInt ^ 4 * invFSeries 9 EisensteinInt := by
  let _ : TopologicalSpace EisensteinInt := ⊥
  have _ : DiscreteTopology EisensteinInt := ⟨rfl⟩
  have h1 : fSeries 1 EisensteinInt =
      ∏' n : ℕ, (1 - (PowerSeries.X : EisensteinInt⟦X⟧) ^ (n + 1)) := by
    simpa only [one_mul] using fSeries_eq_tprod 1 EisensteinInt
  have hm1 : Multipliable fun n : ℕ ↦ (1 - (PowerSeries.X : EisensteinInt⟦X⟧) ^ (n + 1)) :=
    PowerSeries.multipliable_one_sub_pow_succ PowerSeries.constantCoeff_X
  have hr_eq (a : EisensteinInt) :
      PowerSeries.rescale a (fSeries 1 EisensteinInt) =
        ∏' n : ℕ, (1 - PowerSeries.C (a ^ (n + 1)) *
          (PowerSeries.X : EisensteinInt⟦X⟧) ^ (n + 1)) := by
    rw [h1, PowerSeries.rescale_tprod hm1 a]
    refine tprod_congr fun n ↦ ?_
    rw [map_sub, map_one, map_pow, PowerSeries.rescale_X, mul_pow, ← map_pow]
  have hdvd1 : ∀ d, ∃ B, ∀ i, B ≤ i →
      (PowerSeries.X : EisensteinInt⟦X⟧) ^ (d + 1) ∣
        (1 - (PowerSeries.X : EisensteinInt⟦X⟧) ^ (i + 1)) - 1 := fun d ↦
    ⟨d, fun i hi ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (pow_dvd_pow PowerSeries.X (by omega))⟩
  have hdvd_a (a : EisensteinInt) :
      ∀ d, ∃ B, ∀ i, B ≤ i →
        (PowerSeries.X : EisensteinInt⟦X⟧) ^ (d + 1) ∣
          (1 - PowerSeries.C (a ^ (i + 1)) * (PowerSeries.X : EisensteinInt⟦X⟧) ^ (i + 1)) - 1 :=
    fun d ↦ ⟨d, fun i hi ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow PowerSeries.X (by omega)) _)⟩
  have hm12 : ∀ d, ∃ B, ∀ i, B ≤ i →
      (PowerSeries.X : EisensteinInt⟦X⟧) ^ (d + 1) ∣
        ((1 - (PowerSeries.X : EisensteinInt⟦X⟧) ^ (i + 1)) *
          (1 - PowerSeries.C (ω ^ (i + 1)) *
            (PowerSeries.X : EisensteinInt⟦X⟧) ^ (i + 1))) - 1 := fun d ↦ by
    refine ⟨d, fun i hi ↦ ?_⟩
    set x := (PowerSeries.X : EisensteinInt⟦X⟧) ^ (i + 1)
    have hsub : (1 - x) * (1 - PowerSeries.C (ω ^ (i + 1)) * x) - 1 =
        x * (-1 - PowerSeries.C (ω ^ (i + 1)) + PowerSeries.C (ω ^ (i + 1)) * x) := by ring
    rw [hsub]
    exact dvd_mul_of_dvd_left (pow_dvd_pow PowerSeries.X (by omega)) _
  have hP_dvd : ∀ d, ∃ B, ∀ i, B ≤ i →
      (PowerSeries.X : EisensteinInt⟦X⟧) ^ (d + 1) ∣
        ((1 - (PowerSeries.X : EisensteinInt⟦X⟧) ^ (i + 1)) *
          (1 - PowerSeries.C (ω ^ (i + 1)) * (PowerSeries.X : EisensteinInt⟦X⟧) ^ (i + 1)) *
          (1 - PowerSeries.C ((ω ^ 2) ^ (i + 1)) *
            (PowerSeries.X : EisensteinInt⟦X⟧) ^ (i + 1))) - 1 := fun d ↦ by
    refine ⟨d, fun i hi ↦ ?_⟩
    set x := (PowerSeries.X : EisensteinInt⟦X⟧) ^ (i + 1)
    set c1 := PowerSeries.C (ω ^ (i + 1))
    set c2 := PowerSeries.C ((ω ^ 2) ^ (i + 1))
    have hsub : (1 - x) * (1 - c1 * x) * (1 - c2 * x) - 1 =
        x * (-(1 + c1 + c2) + (c1 + c2 + c1 * c2) * x - c1 * c2 * x ^ 2) := by ring
    rw [hsub]
    exact dvd_mul_of_dvd_left (pow_dvd_pow PowerSeries.X (by omega)) _
  have hprod :
      cubicNorm (fSeries 1 EisensteinInt) =
        ∏' i : ℕ, ((1 - (PowerSeries.X : EisensteinInt⟦X⟧) ^ (i + 1)) *
          (1 - PowerSeries.C (ω ^ (i + 1)) * (PowerSeries.X : EisensteinInt⟦X⟧) ^ (i + 1)) *
          (1 - PowerSeries.C ((ω ^ 2) ^ (i + 1)) *
            (PowerSeries.X : EisensteinInt⟦X⟧) ^ (i + 1))) := by
    rw [cubicNorm, hr_eq ω, hr_eq (ω ^ 2)]
    nth_rw 1 [h1]
    rw [PowerSeries.tprod_mul_tprod hdvd1 (hdvd_a ω),
      PowerSeries.tprod_mul_tprod hm12 (hdvd_a (ω ^ 2))]
  have hr0 : (∏' n : ℕ,
      ((1 - (PowerSeries.X : EisensteinInt⟦X⟧) ^ (3 * n + 0 + 1)) *
        (1 - PowerSeries.C (ω ^ (3 * n + 0 + 1)) *
          (PowerSeries.X : EisensteinInt⟦X⟧) ^ (3 * n + 0 + 1)) *
        (1 - PowerSeries.C ((ω ^ 2) ^ (3 * n + 0 + 1)) *
          (PowerSeries.X : EisensteinInt⟦X⟧) ^ (3 * n + 0 + 1)))) =
      ∏' n : ℕ, (1 - (PowerSeries.X : EisensteinInt⟦X⟧) ^ (9 * n + 3)) :=
    tprod_congr prod_one_sub_eisenstein_mod3_zero
  have hr1 : (∏' n : ℕ,
      ((1 - (PowerSeries.X : EisensteinInt⟦X⟧) ^ (3 * n + 1 + 1)) *
        (1 - PowerSeries.C (ω ^ (3 * n + 1 + 1)) *
          (PowerSeries.X : EisensteinInt⟦X⟧) ^ (3 * n + 1 + 1)) *
        (1 - PowerSeries.C ((ω ^ 2) ^ (3 * n + 1 + 1)) *
          (PowerSeries.X : EisensteinInt⟦X⟧) ^ (3 * n + 1 + 1)))) =
      ∏' n : ℕ, (1 - (PowerSeries.X : EisensteinInt⟦X⟧) ^ (9 * n + 6)) :=
    tprod_congr prod_one_sub_eisenstein_mod3_one
  have hr2 : (∏' n : ℕ,
      ((1 - (PowerSeries.X : EisensteinInt⟦X⟧) ^ (3 * n + 2 + 1)) *
        (1 - PowerSeries.C (ω ^ (3 * n + 2 + 1)) *
          (PowerSeries.X : EisensteinInt⟦X⟧) ^ (3 * n + 2 + 1)) *
        (1 - PowerSeries.C ((ω ^ 2) ^ (3 * n + 2 + 1)) *
          (PowerSeries.X : EisensteinInt⟦X⟧) ^ (3 * n + 2 + 1)))) =
      fSeries 3 EisensteinInt ^ 3 := by
    have hdvd3 : ∀ d, ∃ B, ∀ i, B ≤ i →
        (PowerSeries.X : EisensteinInt⟦X⟧) ^ (d + 1) ∣
          (1 - (PowerSeries.X : EisensteinInt⟦X⟧) ^ (3 * (i + 1))) - 1 := fun d ↦
      ⟨d, fun i hi ↦ by
        rw [sub_sub_cancel_left]
        exact dvd_neg.mpr (pow_dvd_pow PowerSeries.X (by omega))⟩
    have hdvd3_sq : ∀ d, ∃ B, ∀ i, B ≤ i →
        (PowerSeries.X : EisensteinInt⟦X⟧) ^ (d + 1) ∣
          (1 - (PowerSeries.X : EisensteinInt⟦X⟧) ^ (3 * (i + 1))) ^ 2 - 1 := fun d ↦
      ⟨d, fun i hi ↦ by
        set x := (PowerSeries.X : EisensteinInt⟦X⟧) ^ (3 * (i + 1))
        rw [show (1 - x) ^ 2 - 1 = x * (x - 2) by ring]
        exact dvd_mul_of_dvd_left (pow_dvd_pow PowerSeries.X (by omega)) _⟩
    rw [tprod_congr prod_one_sub_eisenstein_mod3_two,
      ← PowerSeries.tprod_mul_tprod hdvd3_sq hdvd3]
    have hsq : (∏' n : ℕ, (1 - (PowerSeries.X : EisensteinInt⟦X⟧) ^ (3 * (n + 1))) ^ 2) =
        (∏' n : ℕ, (1 - (PowerSeries.X : EisensteinInt⟦X⟧) ^ (3 * (n + 1)))) ^ 2 := by
      rw [sq, PowerSeries.tprod_mul_tprod hdvd3 hdvd3]
      exact tprod_congr fun n ↦ by ring
    rw [hsq, ← fSeries_eq_tprod 3 EisensteinInt, ← pow_succ]
  rw [PowerSeries.tprod_eq_prod_range_tprod_mul_add (NeZero.ne 3) hP_dvd,
    Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one, hr0, hr1, hr2] at hprod
  have hmul9 : cubicNorm (fSeries 1 EisensteinInt) * fSeries 9 EisensteinInt =
      fSeries 3 EisensteinInt ^ 4 := by
    rw [hprod]
    calc (∏' n : ℕ, (1 - (PowerSeries.X : EisensteinInt⟦X⟧) ^ (9 * n + 3))) *
          (∏' n : ℕ, (1 - (PowerSeries.X : EisensteinInt⟦X⟧) ^ (9 * n + 6))) *
          fSeries 3 EisensteinInt ^ 3 * fSeries 9 EisensteinInt
        = ((∏' n : ℕ, (1 - (PowerSeries.X : EisensteinInt⟦X⟧) ^ (9 * n + 3))) *
            (∏' n : ℕ, (1 - (PowerSeries.X : EisensteinInt⟦X⟧) ^ (9 * n + 6))) *
            fSeries 9 EisensteinInt) * fSeries 3 EisensteinInt ^ 3 := by ring
      _ = fSeries 3 EisensteinInt ^ 4 := by
          rw [← fSeries_three_eq_tprod_split]; ring
  calc cubicNorm (fSeries 1 EisensteinInt)
      = cubicNorm (fSeries 1 EisensteinInt) *
          (fSeries 9 EisensteinInt * invFSeries 9 EisensteinInt) := by
        rw [fSeries_mul_invFSeries, mul_one]
    _ = (cubicNorm (fSeries 1 EisensteinInt) * fSeries 9 EisensteinInt) *
          invFSeries 9 EisensteinInt := by ring
    _ = fSeries 3 EisensteinInt ^ 4 * invFSeries 9 EisensteinInt := by rw [hmul9]

private lemma cubicNorm_expand_two (G : EisensteinInt⟦X⟧) :
    cubicNorm (PowerSeries.expand 2 (NeZero.ne 2) G) =
      PowerSeries.expand 2 (NeZero.ne 2) (cubicNorm G) := by
  have h1 : PowerSeries.rescale ω (PowerSeries.expand 2 (NeZero.ne 2) G) =
      PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.rescale (ω ^ 2) G) :=
    PowerSeries.rescale_expand 2 (NeZero.ne 2) ω G
  have h2 : PowerSeries.rescale (ω ^ 2) (PowerSeries.expand 2 (NeZero.ne 2) G) =
      PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.rescale ω G) := by
    rw [PowerSeries.rescale_expand 2 (NeZero.ne 2) (ω ^ 2) G,
      show (ω ^ 2) ^ 2 = ω ^ 3 * ω by ring, ω_cube, one_mul]
  rw [cubicNorm, cubicNorm, h1, h2, map_mul, map_mul]
  ring

private lemma cubicNorm_fSeries_two :
    cubicNorm (fSeries 2 EisensteinInt) =
      fSeries 6 EisensteinInt ^ 4 * invFSeries 18 EisensteinInt := by
  have hf2 : fSeries 2 EisensteinInt =
      PowerSeries.expand 2 (NeZero.ne 2) (fSeries 1 EisensteinInt) := by
    simpa only [mul_one] using (expand_fSeries 2 1 (R := EisensteinInt)).symm
  rw [hf2, cubicNorm_expand_two, cubicNorm_fSeries_one, map_mul, map_pow, expand_fSeries,
    expand_invFSeries]

private lemma cubicNorm_invFSeries_one :
    cubicNorm (invFSeries 1 EisensteinInt) =
      invFSeries 3 EisensteinInt ^ 4 * fSeries 9 EisensteinInt := by
  refine cubicNorm_eq_of_mul_eq_one (fSeries_mul_invFSeries 1 EisensteinInt) ?_
  rw [cubicNorm_fSeries_one]
  calc (fSeries 3 EisensteinInt ^ 4 * invFSeries 9 EisensteinInt) *
        (invFSeries 3 EisensteinInt ^ 4 * fSeries 9 EisensteinInt)
      = (fSeries 3 EisensteinInt * invFSeries 3 EisensteinInt) ^ 4 *
          (fSeries 9 EisensteinInt * invFSeries 9 EisensteinInt) := by ring
    _ = 1 := by simp only [fSeries_mul_invFSeries, one_pow, mul_one]

private lemma cubicNorm_invFSeries_two :
    cubicNorm (invFSeries 2 EisensteinInt) =
      invFSeries 6 EisensteinInt ^ 4 * fSeries 18 EisensteinInt := by
  refine cubicNorm_eq_of_mul_eq_one (fSeries_mul_invFSeries 2 EisensteinInt) ?_
  rw [cubicNorm_fSeries_two]
  calc (fSeries 6 EisensteinInt ^ 4 * invFSeries 18 EisensteinInt) *
        (invFSeries 6 EisensteinInt ^ 4 * fSeries 18 EisensteinInt)
      = (fSeries 6 EisensteinInt * invFSeries 6 EisensteinInt) ^ 4 *
          (fSeries 18 EisensteinInt * invFSeries 18 EisensteinInt) := by ring
    _ = 1 := by simp only [fSeries_mul_invFSeries, one_pow, mul_one]

private lemma cubicNorm_expand_three_add (A₀ B₀ : EisensteinInt⟦X⟧) :
    cubicNorm (PowerSeries.expand 3 (NeZero.ne 3) A₀ +
        PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3) B₀) =
      PowerSeries.expand 3 (NeZero.ne 3) (A₀ ^ 3 + PowerSeries.X * B₀ ^ 3) := by
  let U := PowerSeries.expand 3 (NeZero.ne 3) A₀
  let V := PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3) B₀
  have hω2_cube : (ω ^ 2) ^ 3 = 1 := by
    rw [← pow_mul, mul_comm 2 3, pow_mul, ω_cube, one_pow]
  have hrU1 : PowerSeries.rescale ω U = U := by
    dsimp [U]
    rw [PowerSeries.rescale_expand 3 (NeZero.ne 3) ω A₀, ω_cube, PowerSeries.rescale_one,
      RingHom.id_apply]
  have hrU2 : PowerSeries.rescale (ω ^ 2) U = U := by
    dsimp [U]
    rw [PowerSeries.rescale_expand 3 (NeZero.ne 3) (ω ^ 2) A₀, hω2_cube, PowerSeries.rescale_one,
      RingHom.id_apply]
  have hrV1 : PowerSeries.rescale ω V = PowerSeries.C ω * V := by
    dsimp [V]
    rw [map_mul, PowerSeries.rescale_X, PowerSeries.rescale_expand 3 (NeZero.ne 3) ω B₀,
      ω_cube, PowerSeries.rescale_one, RingHom.id_apply, mul_assoc]
  have hrV2 : PowerSeries.rescale (ω ^ 2) V = PowerSeries.C ω ^ 2 * V := by
    dsimp [V]
    rw [map_mul, PowerSeries.rescale_X, PowerSeries.rescale_expand 3 (NeZero.ne 3) (ω ^ 2) B₀,
      hω2_cube, PowerSeries.rescale_one, RingHom.id_apply, map_pow, mul_assoc]
  have hC_sum : 1 + PowerSeries.C ω + PowerSeries.C ω ^ 2 = (0 : EisensteinInt⟦X⟧) := by
    rw [← map_one PowerSeries.C, ← map_pow, ← map_add, ← map_add, one_add_ω_add_ω_sq, map_zero]
  have hU3 : U ^ 3 = PowerSeries.expand 3 (NeZero.ne 3) (A₀ ^ 3) := by
    dsimp [U]
    rw [map_pow]
  have hV3 : V ^ 3 = PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.X * B₀ ^ 3) := by
    dsimp [V]
    rw [mul_pow, ← PowerSeries.expand_X 3 (NeZero.ne 3), ← map_pow (PowerSeries.expand 3 _),
      ← map_mul]
  change cubicNorm (U + V) = _
  rw [cubicNorm, map_add, map_add, hrU1, hrU2, hrV1, hrV2,
    prod_add_cubic_roots hC_sum U V, hU3, hV3, ← map_add]

private lemma cubicNorm_expand_three_add_X_mul_expand_three {F A B : ℤ⟦X⟧}
    (hF : F = PowerSeries.expand 3 (NeZero.ne 3) A +
      PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3) B) :
    cubicNorm (PowerSeries.map (Int.castRingHom EisensteinInt) F) =
      PowerSeries.map (Int.castRingHom EisensteinInt)
        (PowerSeries.expand 3 (NeZero.ne 3) (A ^ 3 + PowerSeries.X * B ^ 3)) := by
  rw [hF, map_add, map_mul, PowerSeries.map_X, PowerSeries.map_expand, PowerSeries.map_expand,
    cubicNorm_expand_three_add, PowerSeries.map_expand]
  congr 1
  simp only [map_add, map_mul, map_pow, PowerSeries.map_X]

private lemma fSeries_cube_norm_phi_int :
    fSeries 2 ℤ ^ 4 * fSeries 3 ℤ ^ 9 -
        8 * PowerSeries.X * fSeries 1 ℤ ^ 3 * fSeries 2 ℤ * fSeries 6 ℤ ^ 9 =
      fSeries 1 ℤ ^ 8 * fSeries 3 ℤ * fSeries 6 ℤ ^ 4 := by
  let A : ℤ⟦X⟧ := fSeries 3 ℤ ^ 2 * invFSeries 6 ℤ
  let B : ℤ⟦X⟧ := -2 * fSeries 1 ℤ * fSeries 6 ℤ ^ 2 * invFSeries 2 ℤ * invFSeries 3 ℤ
  have hF : fSeries 1 ℤ ^ 2 * invFSeries 2 ℤ =
      PowerSeries.expand 3 (NeZero.ne 3) A +
        PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3) B := by
    rw [fSeries_one_sq_mul_invFSeries_two]
    dsimp [A, B]
    simp only [map_mul, map_pow, map_neg, map_ofNat, expand_fSeries, expand_invFSeries,
      Nat.reduceMul]
    ring
  have hnorm := cubicNorm_expand_three_add_X_mul_expand_three hF
  have hlhs :
      cubicNorm (PowerSeries.map (Int.castRingHom EisensteinInt)
          (fSeries 1 ℤ ^ 2 * invFSeries 2 ℤ)) =
        PowerSeries.map (Int.castRingHom EisensteinInt)
          (PowerSeries.expand 3 (NeZero.ne 3)
            (fSeries 1 ℤ ^ 8 * invFSeries 3 ℤ ^ 2 * invFSeries 2 ℤ ^ 4 * fSeries 6 ℤ)) := by
    simp only [map_mul, map_pow, map_fSeries, map_invFSeries, cubicNorm_mul, cubicNorm_pow,
      cubicNorm_fSeries_one, cubicNorm_invFSeries_two, PowerSeries.map_expand]
    simp only [expand_fSeries, expand_invFSeries, Nat.reduceMul]
    ring
  have heq : A ^ 3 + PowerSeries.X * B ^ 3 =
      fSeries 1 ℤ ^ 8 * invFSeries 3 ℤ ^ 2 * invFSeries 2 ℤ ^ 4 * fSeries 6 ℤ := by
    apply PowerSeries.expand_injective 3 (NeZero.ne 3)
    apply map_toEisenstein_injective
    rw [← hnorm, hlhs]
  have hclear := congrArg
    (fun s ↦ s * (fSeries 2 ℤ ^ 4 * fSeries 3 ℤ ^ 3 * fSeries 6 ℤ ^ 3)) heq
  dsimp [A, B] at hclear
  calc fSeries 2 ℤ ^ 4 * fSeries 3 ℤ ^ 9 -
        8 * PowerSeries.X * fSeries 1 ℤ ^ 3 * fSeries 2 ℤ * fSeries 6 ℤ ^ 9
      = ((fSeries 3 ℤ ^ 2 * invFSeries 6 ℤ) ^ 3 +
          PowerSeries.X * (-2 * fSeries 1 ℤ * fSeries 6 ℤ ^ 2 *
            invFSeries 2 ℤ * invFSeries 3 ℤ) ^ 3) *
          (fSeries 2 ℤ ^ 4 * fSeries 3 ℤ ^ 3 * fSeries 6 ℤ ^ 3) := by
        have h1 : fSeries 2 ℤ * invFSeries 2 ℤ = 1 := fSeries_mul_invFSeries 2 ℤ
        have h3 : fSeries 3 ℤ * invFSeries 3 ℤ = 1 := fSeries_mul_invFSeries 3 ℤ
        have h6 : fSeries 6 ℤ * invFSeries 6 ℤ = 1 := fSeries_mul_invFSeries 6 ℤ
        calc fSeries 2 ℤ ^ 4 * fSeries 3 ℤ ^ 9 -
              8 * PowerSeries.X * fSeries 1 ℤ ^ 3 * fSeries 2 ℤ * fSeries 6 ℤ ^ 9
            = fSeries 2 ℤ ^ 4 * fSeries 3 ℤ ^ 9 * (fSeries 6 ℤ * invFSeries 6 ℤ) ^ 3 -
                8 * PowerSeries.X * fSeries 1 ℤ ^ 3 * fSeries 2 ℤ * fSeries 6 ℤ ^ 9 *
                  (fSeries 2 ℤ * invFSeries 2 ℤ) ^ 3 * (fSeries 3 ℤ * invFSeries 3 ℤ) ^ 3 := by
              rw [h1, h3, h6]; ring
          _ = _ := by ring
    _ = (fSeries 1 ℤ ^ 8 * invFSeries 3 ℤ ^ 2 * invFSeries 2 ℤ ^ 4 * fSeries 6 ℤ) *
          (fSeries 2 ℤ ^ 4 * fSeries 3 ℤ ^ 3 * fSeries 6 ℤ ^ 3) := hclear
    _ = fSeries 1 ℤ ^ 8 * fSeries 3 ℤ * fSeries 6 ℤ ^ 4 := by
        have h1 : fSeries 2 ℤ * invFSeries 2 ℤ = 1 := fSeries_mul_invFSeries 2 ℤ
        have h3 : fSeries 3 ℤ * invFSeries 3 ℤ = 1 := fSeries_mul_invFSeries 3 ℤ
        calc (fSeries 1 ℤ ^ 8 * invFSeries 3 ℤ ^ 2 * invFSeries 2 ℤ ^ 4 * fSeries 6 ℤ) *
              (fSeries 2 ℤ ^ 4 * fSeries 3 ℤ ^ 3 * fSeries 6 ℤ ^ 3)
            = fSeries 1 ℤ ^ 8 * fSeries 3 ℤ * fSeries 6 ℤ ^ 4 *
                (fSeries 2 ℤ * invFSeries 2 ℤ) ^ 4 * (fSeries 3 ℤ * invFSeries 3 ℤ) ^ 2 := by ring
          _ = fSeries 1 ℤ ^ 8 * fSeries 3 ℤ * fSeries 6 ℤ ^ 4 := by
              rw [h1, h3]; ring

private lemma fSeries_cube_norm_psi_int :
    fSeries 1 ℤ * fSeries 2 ℤ ^ 3 * fSeries 3 ℤ ^ 9 +
        PowerSeries.X * fSeries 1 ℤ ^ 4 * fSeries 6 ℤ ^ 9 =
      fSeries 2 ℤ ^ 8 * fSeries 3 ℤ ^ 4 * fSeries 6 ℤ := by
  let A : ℤ⟦X⟧ := fSeries 2 ℤ * fSeries 3 ℤ ^ 2 * invFSeries 1 ℤ * invFSeries 6 ℤ
  let B : ℤ⟦X⟧ := fSeries 6 ℤ ^ 2 * invFSeries 3 ℤ
  have hF : fSeries 2 ℤ ^ 2 * invFSeries 1 ℤ =
      PowerSeries.expand 3 (NeZero.ne 3) A +
        PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3) B := by
    rw [fSeries_two_sq_mul_invFSeries_one]
    dsimp [A, B]
    simp only [map_mul, map_pow, expand_fSeries, expand_invFSeries, Nat.reduceMul]
    ring
  have hnorm := cubicNorm_expand_three_add_X_mul_expand_three hF
  have hlhs :
      cubicNorm (PowerSeries.map (Int.castRingHom EisensteinInt)
          (fSeries 2 ℤ ^ 2 * invFSeries 1 ℤ)) =
        PowerSeries.map (Int.castRingHom EisensteinInt)
          (PowerSeries.expand 3 (NeZero.ne 3)
            (fSeries 2 ℤ ^ 8 * invFSeries 6 ℤ ^ 2 * invFSeries 1 ℤ ^ 4 * fSeries 3 ℤ)) := by
    simp only [map_mul, map_pow, map_fSeries, map_invFSeries, cubicNorm_mul, cubicNorm_pow,
      cubicNorm_fSeries_two, cubicNorm_invFSeries_one, PowerSeries.map_expand]
    simp only [expand_fSeries, expand_invFSeries, Nat.reduceMul]
    ring
  have heq : A ^ 3 + PowerSeries.X * B ^ 3 =
      fSeries 2 ℤ ^ 8 * invFSeries 6 ℤ ^ 2 * invFSeries 1 ℤ ^ 4 * fSeries 3 ℤ := by
    apply PowerSeries.expand_injective 3 (NeZero.ne 3)
    apply map_toEisenstein_injective
    rw [← hnorm, hlhs]
  have hclear := congrArg
    (fun s ↦ s * (fSeries 1 ℤ ^ 4 * fSeries 3 ℤ ^ 3 * fSeries 6 ℤ ^ 3)) heq
  dsimp [A, B] at hclear
  calc fSeries 1 ℤ * fSeries 2 ℤ ^ 3 * fSeries 3 ℤ ^ 9 +
        PowerSeries.X * fSeries 1 ℤ ^ 4 * fSeries 6 ℤ ^ 9
      = ((fSeries 2 ℤ * fSeries 3 ℤ ^ 2 * invFSeries 1 ℤ * invFSeries 6 ℤ) ^ 3 +
          PowerSeries.X * (fSeries 6 ℤ ^ 2 * invFSeries 3 ℤ) ^ 3) *
          (fSeries 1 ℤ ^ 4 * fSeries 3 ℤ ^ 3 * fSeries 6 ℤ ^ 3) := by
        have h1 : fSeries 1 ℤ * invFSeries 1 ℤ = 1 := fSeries_mul_invFSeries 1 ℤ
        have h3 : fSeries 3 ℤ * invFSeries 3 ℤ = 1 := fSeries_mul_invFSeries 3 ℤ
        have h6 : fSeries 6 ℤ * invFSeries 6 ℤ = 1 := fSeries_mul_invFSeries 6 ℤ
        calc fSeries 1 ℤ * fSeries 2 ℤ ^ 3 * fSeries 3 ℤ ^ 9 +
              PowerSeries.X * fSeries 1 ℤ ^ 4 * fSeries 6 ℤ ^ 9
            = fSeries 1 ℤ * fSeries 2 ℤ ^ 3 * fSeries 3 ℤ ^ 9 *
                (fSeries 1 ℤ * invFSeries 1 ℤ) ^ 3 * (fSeries 6 ℤ * invFSeries 6 ℤ) ^ 3 +
                PowerSeries.X * fSeries 1 ℤ ^ 4 * fSeries 6 ℤ ^ 9 *
                  (fSeries 3 ℤ * invFSeries 3 ℤ) ^ 3 := by
              rw [h1, h3, h6]; ring
          _ = _ := by ring
    _ = (fSeries 2 ℤ ^ 8 * invFSeries 6 ℤ ^ 2 * invFSeries 1 ℤ ^ 4 * fSeries 3 ℤ) *
          (fSeries 1 ℤ ^ 4 * fSeries 3 ℤ ^ 3 * fSeries 6 ℤ ^ 3) := hclear
    _ = fSeries 2 ℤ ^ 8 * fSeries 3 ℤ ^ 4 * fSeries 6 ℤ := by
        have h1 : fSeries 1 ℤ * invFSeries 1 ℤ = 1 := fSeries_mul_invFSeries 1 ℤ
        have h6 : fSeries 6 ℤ * invFSeries 6 ℤ = 1 := fSeries_mul_invFSeries 6 ℤ
        calc (fSeries 2 ℤ ^ 8 * invFSeries 6 ℤ ^ 2 * invFSeries 1 ℤ ^ 4 * fSeries 3 ℤ) *
              (fSeries 1 ℤ ^ 4 * fSeries 3 ℤ ^ 3 * fSeries 6 ℤ ^ 3)
            = fSeries 2 ℤ ^ 8 * fSeries 3 ℤ ^ 4 * fSeries 6 ℤ *
                (fSeries 1 ℤ * invFSeries 1 ℤ) ^ 4 * (fSeries 6 ℤ * invFSeries 6 ℤ) ^ 2 := by ring
          _ = fSeries 2 ℤ ^ 8 * fSeries 3 ℤ ^ 4 * fSeries 6 ℤ := by
              rw [h1, h6]; ring

private lemma fSeries_cube_norm_cube_int :
    (fSeries 2 ℤ * fSeries 3 ℤ ^ 6 * invFSeries 1 ℤ * invFSeries 6 ℤ ^ 3 +
          4 * PowerSeries.X * fSeries 1 ℤ ^ 2 * fSeries 6 ℤ ^ 6 *
            invFSeries 2 ℤ ^ 2 * invFSeries 3 ℤ ^ 3) ^ 3 -
        27 * PowerSeries.X * fSeries 3 ℤ ^ 9 =
      fSeries 1 ℤ ^ 12 * invFSeries 3 ℤ ^ 3 := by
  let A : ℤ⟦X⟧ :=
    fSeries 2 ℤ * fSeries 3 ℤ ^ 6 * invFSeries 1 ℤ * invFSeries 6 ℤ ^ 3 +
      4 * PowerSeries.X * fSeries 1 ℤ ^ 2 * fSeries 6 ℤ ^ 6 *
        invFSeries 2 ℤ ^ 2 * invFSeries 3 ℤ ^ 3
  let B : ℤ⟦X⟧ := -3 * fSeries 3 ℤ ^ 3
  have hF : fSeries 1 ℤ ^ 3 =
      PowerSeries.expand 3 (NeZero.ne 3) A +
        PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3) B := by
    rw [fSeries_one_cube_dissect_three]
    dsimp [A, B]
    simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, PowerSeries.expand_X,
      expand_fSeries, expand_invFSeries, Nat.reduceMul]
    ring
  have hnorm := cubicNorm_expand_three_add_X_mul_expand_three hF
  have hlhs :
      cubicNorm (PowerSeries.map (Int.castRingHom EisensteinInt) (fSeries 1 ℤ ^ 3)) =
        PowerSeries.map (Int.castRingHom EisensteinInt)
          (PowerSeries.expand 3 (NeZero.ne 3) (fSeries 1 ℤ ^ 12 * invFSeries 3 ℤ ^ 3)) := by
    simp only [map_pow, map_mul, map_fSeries, map_invFSeries, cubicNorm_pow,
      cubicNorm_fSeries_one, PowerSeries.map_expand]
    simp only [expand_fSeries, expand_invFSeries, Nat.reduceMul]
    ring
  have heq : A ^ 3 + PowerSeries.X * B ^ 3 = fSeries 1 ℤ ^ 12 * invFSeries 3 ℤ ^ 3 := by
    apply PowerSeries.expand_injective 3 (NeZero.ne 3)
    apply map_toEisenstein_injective
    rw [← hnorm, hlhs]
  dsimp [A, B] at heq
  simpa only [mul_pow, neg_pow, Odd.neg_one_pow (by decide : Odd 3)] using
    (by
      calc (fSeries 2 ℤ * fSeries 3 ℤ ^ 6 * invFSeries 1 ℤ * invFSeries 6 ℤ ^ 3 +
              4 * PowerSeries.X * fSeries 1 ℤ ^ 2 * fSeries 6 ℤ ^ 6 *
                invFSeries 2 ℤ ^ 2 * invFSeries 3 ℤ ^ 3) ^ 3 -
            27 * PowerSeries.X * fSeries 3 ℤ ^ 9
          = A ^ 3 + PowerSeries.X * B ^ 3 := by dsimp [A, B]; ring
        _ = fSeries 1 ℤ ^ 12 * invFSeries 3 ℤ ^ 3 := heq)

/-- Cubic norm identity derived from the 3-dissection of $f_1^2 / f_2$:
$f_2^4 f_3^9 - 8 X f_1^3 f_2 f_6^9 = f_1^8 f_3 f_6^4$ over any commutative ring `R`. -/
theorem fSeries_cube_norm_phi (R : Type*) [CommRing R] :
    fSeries 2 R ^ 4 * fSeries 3 R ^ 9 -
        8 * PowerSeries.X * fSeries 1 R ^ 3 * fSeries 2 R * fSeries 6 R ^ 9 =
      fSeries 1 R ^ 8 * fSeries 3 R * fSeries 6 R ^ 4 := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) fSeries_cube_norm_phi_int
  simpa only [map_sub, map_mul, map_pow, map_ofNat, PowerSeries.map_X, map_fSeries] using h

/-- Cubic norm identity derived from the 3-dissection of $f_2^2 / f_1$:
$f_1 f_2^3 f_3^9 + X f_1^4 f_6^9 = f_2^8 f_3^4 f_6$ over any commutative ring `R`. -/
theorem fSeries_cube_norm_psi (R : Type*) [CommRing R] :
    fSeries 1 R * fSeries 2 R ^ 3 * fSeries 3 R ^ 9 +
        PowerSeries.X * fSeries 1 R ^ 4 * fSeries 6 R ^ 9 =
      fSeries 2 R ^ 8 * fSeries 3 R ^ 4 * fSeries 6 R := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) fSeries_cube_norm_psi_int
  simpa only [map_add, map_mul, map_pow, PowerSeries.map_X, map_fSeries] using h

/-- Cubic norm identity derived from the 3-dissection of $f_1^3$:
$(f_2 f_3^6 f_1^{-1} f_6^{-3} + 4 X f_1^2 f_6^6 f_2^{-2} f_3^{-3})^3 - 27 X f_3^9 =
f_1^{12} f_3^{-3}$ over any commutative ring `R`. -/
theorem fSeries_cube_norm_cube (R : Type*) [CommRing R] :
    (fSeries 2 R * fSeries 3 R ^ 6 * invFSeries 1 R * invFSeries 6 R ^ 3 +
          4 * PowerSeries.X * fSeries 1 R ^ 2 * fSeries 6 R ^ 6 *
            invFSeries 2 R ^ 2 * invFSeries 3 R ^ 3) ^ 3 -
        27 * PowerSeries.X * fSeries 3 R ^ 9 =
      fSeries 1 R ^ 12 * invFSeries 3 R ^ 3 := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) fSeries_cube_norm_cube_int
  simpa only [map_sub, map_add, map_mul, map_pow, map_ofNat, PowerSeries.map_X, map_fSeries,
    map_invFSeries] using h

end EisensteinCubicNorm

end Papers.arxiv_2508_03927
