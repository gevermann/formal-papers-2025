module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, Mircea Merca, "From
   crank to congruences", arXiv:2505.19991, https://arxiv.org/abs/2505.19991. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.PentagonalDissectionExt

/-!
# Quintisections of $\phi(X)$ and $5$-Dissections of $f_1 f_5$ and $f_2 f_{10}$

This module establishes the formal quintisection expansions of $\phi(X^2)^2$ and $\phi(X)^3$
(`Lemma 1` (a)--(b)) and the $5$-dissection identities for $f_1 f_5$ and $f_2 f_{10}$
(Section 7.4) in `R⟦X⟧` over any commutative ring `R` for `arXiv:2505.19991v1` ("From crank to
congruences" by T. Amdeberhan and M. Merca), built on
`PaperLib.NumberTheory.QSeries.PentagonalDissectionExt` and proved in Lean with standard Lean
axioms:

1. **Quintisection expansions (`Lemma 1` (a)--(b))**:
   `expand_two_pentagonalSeries_sq_quintisection` and `pentagonalSeries_cube_quintisection`.
2. **$5$-dissection identities for $f_1 f_5$ and $f_2 f_{10}$ (Section 7.4)**:
   `pentagonalSeries_mul_expand_five_eq`, `expand_two_pentagonalSeries_mul_expand_ten_eq`, and
   `dissect_five_one_three_f2_f10`.

## Main declarations

* `Papers.«arxiv-2505.19991».expand_two_pentagonalSeries_sq_quintisection`,
  `Papers.«arxiv-2505.19991».pentagonalSeries_cube_quintisection`,
  `Papers.«arxiv-2505.19991».pentagonalSeries_mul_expand_five_eq`,
  `Papers.«arxiv-2505.19991».expand_two_pentagonalSeries_mul_expand_ten_eq`,
  `Papers.«arxiv-2505.19991».dissect_five_one_three_f2_f10`.

## Source correspondence

* Section 1 (`Lemma 1` (a)--(b), lines 139--160 of `main.tex`):
  `expand_two_pentagonalSeries_sq_quintisection`, `pentagonalSeries_cube_quintisection`.
* Section 7.4 (`main.tex` lines 961--965): `pentagonalSeries_mul_expand_five_eq`,
  `expand_two_pentagonalSeries_mul_expand_ten_eq`, `dissect_five_one_three_f2_f10`.
-/

public section

namespace Papers.arxiv_2505_19991

open scoped PowerSeries PowerSeries.WithPiTopology

/-! ### Quintisections of $\phi(X^2)^2$ and $\phi(X)^3$, and $f_1 f_5$ / $f_2 f_{10}$ Dissections -/

section RamanujanFiveDissection

private lemma expand_expand_eq {R : Type*} [CommRing R] {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0)
    (f : R⟦X⟧) :
    PowerSeries.expand p hp (PowerSeries.expand q hq f) =
      PowerSeries.expand (p * q) (mul_ne_zero hp hq) f :=
  (PowerSeries.expand_mul (p := p) (hp := hp) q hq f).symm

/-- **Quintisection expansion of $\phi(X^2)^2$** (`Lemma 1 (a)` of `arXiv:2505.19991`) in `R⟦X⟧`. -/
theorem expand_two_pentagonalSeries_sq_quintisection (R : Type*) [CommRing R] :
    PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) ^ 2 =
      PowerSeries.expand 50 (NeZero.ne 50) (PowerSeries.pentagonalSeries R) ^ 2 *
        (PowerSeries.expand 10 (NeZero.ne 10)
            (Ring.inverse (PowerSeries.rogersRamanujan R)) ^ 2 +
          2 * PowerSeries.X ^ 6 *
            PowerSeries.expand 10 (NeZero.ne 10) (PowerSeries.rogersRamanujan R) -
          2 * PowerSeries.X ^ 2 *
            PowerSeries.expand 10 (NeZero.ne 10)
              (Ring.inverse (PowerSeries.rogersRamanujan R)) +
          PowerSeries.X ^ 8 *
            PowerSeries.expand 10 (NeZero.ne 10) (PowerSeries.rogersRamanujan R) ^ 2 -
          PowerSeries.X ^ 4) := by
  have h5 := congrArg (PowerSeries.expand 2 (NeZero.ne 2))
    (PowerSeries.pentagonalSeries_eq_expand_twentyFive_mul R)
  rw [← PowerSeries.expand_ringInverse_rogersRamanujan R,
    PowerSeries.rogersRamanujanFive_def R] at h5
  simp only [map_mul, map_sub, PowerSeries.expand_X, map_pow, expand_expand_eq] at h5
  have hinv : PowerSeries.expand 10 (NeZero.ne 10)
        (Ring.inverse (PowerSeries.rogersRamanujan R)) *
      PowerSeries.expand 10 (NeZero.ne 10) (PowerSeries.rogersRamanujan R) = 1 := by
    rw [← map_mul, PowerSeries.ringInverse_mul_rogersRamanujan, map_one]
  set P50 := PowerSeries.expand 50 (NeZero.ne 50) (PowerSeries.pentagonalSeries R)
  set A := PowerSeries.expand 10 (NeZero.ne 10) (Ring.inverse (PowerSeries.rogersRamanujan R))
  set B := PowerSeries.expand 10 (NeZero.ne 10) (PowerSeries.rogersRamanujan R)
  rw [h5]
  change (P50 * (A - PowerSeries.X ^ 2 - (PowerSeries.X ^ 2) ^ 2 * B)) ^ 2 =
    P50 ^ 2 * (A ^ 2 + 2 * PowerSeries.X ^ 6 * B - 2 * PowerSeries.X ^ 2 * A +
      PowerSeries.X ^ 8 * B ^ 2 - PowerSeries.X ^ 4)
  calc (P50 * (A - PowerSeries.X ^ 2 - (PowerSeries.X ^ 2) ^ 2 * B)) ^ 2
      = P50 ^ 2 * (A ^ 2 + 2 * PowerSeries.X ^ 6 * B - 2 * PowerSeries.X ^ 2 * A +
          PowerSeries.X ^ 8 * B ^ 2 + PowerSeries.X ^ 4 -
          2 * PowerSeries.X ^ 4 * (A * B)) := by ring
    _ = P50 ^ 2 * (A ^ 2 + 2 * PowerSeries.X ^ 6 * B - 2 * PowerSeries.X ^ 2 * A +
          PowerSeries.X ^ 8 * B ^ 2 - PowerSeries.X ^ 4) := by rw [hinv]; ring

private lemma quintic_cube_alg {R : Type*} [CommRing R] (A B X : R) (h : A * B = 1) :
    (A - X - X ^ 2 * B) ^ 3 =
      A ^ 3 - 3 * X ^ 5 * B ^ 2 - 3 * X * A ^ 2 - X ^ 6 * B ^ 3 + 5 * X ^ 3 := by
  calc (A - X - X ^ 2 * B) ^ 3
      = A ^ 3 - 3 * X ^ 5 * B ^ 2 - 3 * X * A ^ 2 - X ^ 6 * B ^ 3 - X ^ 3 +
          3 * X ^ 2 * A * (A * B) + 3 * X ^ 4 * B * (A * B) -
          3 * X ^ 2 * A - 3 * X ^ 4 * B + 6 * X ^ 3 * (A * B) -
          (6 * X ^ 2 * A * (A * B) - 6 * X ^ 2 * A) := by ring
    _ = A ^ 3 - 3 * X ^ 5 * B ^ 2 - 3 * X * A ^ 2 - X ^ 6 * B ^ 3 + 5 * X ^ 3 := by
        rw [h]; ring

/-- **Quintisection expansion of $\phi(X)^3$** (`Lemma 1 (b)` of `arXiv:2505.19991`) in `R⟦X⟧`. -/
theorem pentagonalSeries_cube_quintisection (R : Type*) [CommRing R] :
    PowerSeries.pentagonalSeries R ^ 3 =
      PowerSeries.expand 25 (NeZero.ne 25) (PowerSeries.pentagonalSeries R) ^ 3 *
        (PowerSeries.expand 5 (NeZero.ne 5)
            (Ring.inverse (PowerSeries.rogersRamanujan R)) ^ 3 -
          3 * PowerSeries.X ^ 5 *
            PowerSeries.expand 5 (NeZero.ne 5) (PowerSeries.rogersRamanujan R) ^ 2 -
          3 * PowerSeries.X *
            PowerSeries.expand 5 (NeZero.ne 5)
              (Ring.inverse (PowerSeries.rogersRamanujan R)) ^ 2 -
          PowerSeries.X ^ 6 *
            PowerSeries.expand 5 (NeZero.ne 5) (PowerSeries.rogersRamanujan R) ^ 3 +
          5 * PowerSeries.X ^ 3) := by
  have hinv : PowerSeries.expand 5 (NeZero.ne 5)
        (Ring.inverse (PowerSeries.rogersRamanujan R)) *
      PowerSeries.expand 5 (NeZero.ne 5) (PowerSeries.rogersRamanujan R) = 1 := by
    rw [← map_mul, PowerSeries.ringInverse_mul_rogersRamanujan, map_one]
  have h5 := PowerSeries.pentagonalSeries_eq_expand_twentyFive_mul R
  rw [← PowerSeries.expand_ringInverse_rogersRamanujan R,
    PowerSeries.rogersRamanujanFive_def R] at h5
  conv_lhs => rw [h5, mul_pow, quintic_cube_alg _ _ _ hinv]

private lemma jacobiProd1_mul_jacobiProd2 (R : Type*) [CommRing R] :
    PowerSeries.jacobiProd1 R * PowerSeries.jacobiProd2 R =
      PowerSeries.pentagonalSeries R *
        PowerSeries.expand 5 (NeZero.ne 5) (PowerSeries.pentagonalSeries R) := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have hsplit := PowerSeries.tprod_eq_prod_range_tprod_mul_add (R := R) (NeZero.ne 5)
    (g := fun i : ℕ ↦ 1 - (PowerSeries.X : R⟦X⟧) ^ (i + 1)) fun d ↦ ⟨d + 1, fun i hi ↦ by
      rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow _ (by omega))⟩
  rw [PowerSeries.WithPiTopology.tprod_one_sub_X_pow] at hsplit
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_one] at hsplit
  rw [PowerSeries.jacobiProd1_def, PowerSeries.jacobiProd2_def,
    PowerSeries.qPochhammerMod_eq_tprod R 1 (by decide),
    PowerSeries.qPochhammerMod_eq_tprod R 4 (by decide),
    PowerSeries.qPochhammerMod_eq_tprod R 2 (by decide),
    PowerSeries.qPochhammerMod_eq_tprod R 3 (by decide),
    PowerSeries.expand_pentagonalSeries_eq_tprod (by decide : 5 ≠ 0), hsplit]
  have e0 : (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (5 * n + 0 + 1))) =
      ∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (5 * n + 1)) := tprod_congr fun _ ↦ rfl
  have e1 : (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (5 * n + 1 + 1))) =
      ∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (5 * n + 2)) := tprod_congr fun _ ↦ rfl
  have e2 : (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (5 * n + 2 + 1))) =
      ∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (5 * n + 3)) := tprod_congr fun _ ↦ rfl
  have e3 : (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (5 * n + 3 + 1))) =
      ∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (5 * n + 4)) := tprod_congr fun _ ↦ rfl
  have e4 : (∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (5 * n + 4 + 1))) =
      ∏' n : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (5 * (n + 1))) :=
    tprod_congr fun n ↦ by rw [show 5 * n + 4 + 1 = 5 * (n + 1) by omega]
  rw [e0, e1, e2, e3, e4]; ring

private lemma pentagonalSeries_mul_expand_five_jacobiProd (R : Type*) [CommRing R] :
    PowerSeries.pentagonalSeries R *
        PowerSeries.expand 5 (NeZero.ne 5) (PowerSeries.pentagonalSeries R) =
      PowerSeries.expand 5 (NeZero.ne 5) (PowerSeries.jacobiProd2 R) ^ 2 -
        PowerSeries.X * PowerSeries.expand 5 (NeZero.ne 5) (PowerSeries.pentagonalSeries R) *
          PowerSeries.expand 25 (NeZero.ne 25) (PowerSeries.pentagonalSeries R) -
        PowerSeries.X ^ 2 * PowerSeries.expand 5 (NeZero.ne 5) (PowerSeries.jacobiProd1 R) ^ 2 := by
  set J1 := PowerSeries.expand 5 (NeZero.ne 5) (PowerSeries.jacobiProd1 R)
  set J2 := PowerSeries.expand 5 (NeZero.ne 5) (PowerSeries.jacobiProd2 R)
  set R5 := PowerSeries.rogersRamanujanFive R
  set B5 := Ring.inverse (PowerSeries.rogersRamanujanFive R)
  set P5 := PowerSeries.expand 5 (NeZero.ne 5) (PowerSeries.pentagonalSeries R)
  set P25 := PowerSeries.expand 25 (NeZero.ne 25) (PowerSeries.pentagonalSeries R)
  have hP : P5 * P25 = J1 * J2 := by
    have h := congrArg (PowerSeries.expand 5 (NeZero.ne 5)) (jacobiProd1_mul_jacobiProd2 R)
    simpa only [map_mul, expand_expand_eq] using h.symm
  have hR5 : R5 * J2 = J1 := by
    have h := congrArg (PowerSeries.expand 5 (NeZero.ne 5))
      (PowerSeries.rogersRamanujan_mul_jacobiProd2 R)
    rw [map_mul] at h
    exact h
  have hB5 : B5 * J1 = J2 := by
    calc B5 * J1 = B5 * (R5 * J2) := by rw [hR5]
      _ = (B5 * R5) * J2 := by ring
      _ = J2 := by rw [PowerSeries.ringInverse_mul_rogersRamanujanFive, one_mul]
  rw [PowerSeries.pentagonalSeries_eq_expand_twentyFive_mul R]
  change P25 * (B5 - PowerSeries.X - PowerSeries.X ^ 2 * R5) * P5 =
    J2 ^ 2 - PowerSeries.X * P5 * P25 - PowerSeries.X ^ 2 * J1 ^ 2
  calc P25 * (B5 - PowerSeries.X - PowerSeries.X ^ 2 * R5) * P5
      = B5 * (P5 * P25) - PowerSeries.X * P5 * P25 -
          PowerSeries.X ^ 2 * (R5 * (P5 * P25)) := by ring
    _ = B5 * (J1 * J2) - PowerSeries.X * P5 * P25 -
          PowerSeries.X ^ 2 * (R5 * (J1 * J2)) := by rw [hP]
    _ = (B5 * J1) * J2 - PowerSeries.X * P5 * P25 -
          PowerSeries.X ^ 2 * ((R5 * J2) * J1) := by ring
    _ = J2 ^ 2 - PowerSeries.X * P5 * P25 - PowerSeries.X ^ 2 * J1 ^ 2 := by
        rw [hB5, hR5]; ring

/-- **$5$-dissection identity for $f_1 f_5$** (`main.tex` Section 7.4):
$f_1 f_5 = (X^{10}, X^{15}, X^{25}; X^{25})_\infty^2 - X f_5 f_{25} -
X^2 (X^5, X^{20}, X^{25}; X^{25})_\infty^2$ in `R⟦X⟧`. -/
theorem pentagonalSeries_mul_expand_five_eq (R : Type*) [CommRing R] :
    PowerSeries.pentagonalSeries R *
        PowerSeries.expand 5 (NeZero.ne 5) (PowerSeries.pentagonalSeries R) =
      (PowerSeries.qPochhammerMod R 10 25 * PowerSeries.qPochhammerMod R 15 25 *
          PowerSeries.expand 25 (NeZero.ne 25) (PowerSeries.pentagonalSeries R)) ^ 2 -
        PowerSeries.X * PowerSeries.expand 5 (NeZero.ne 5) (PowerSeries.pentagonalSeries R) *
          PowerSeries.expand 25 (NeZero.ne 25) (PowerSeries.pentagonalSeries R) -
        PowerSeries.X ^ 2 *
          (PowerSeries.qPochhammerMod R 5 25 * PowerSeries.qPochhammerMod R 20 25 *
            PowerSeries.expand 25 (NeZero.ne 25) (PowerSeries.pentagonalSeries R)) ^ 2 := by
  have h := pentagonalSeries_mul_expand_five_jacobiProd R
  rw [PowerSeries.jacobiProd1_def, PowerSeries.jacobiProd2_def, map_mul, map_mul, map_mul, map_mul,
    PowerSeries.expand_qPochhammerMod R 1 (by decide) 5 (NeZero.ne 5),
    PowerSeries.expand_qPochhammerMod R 4 (by decide) 5 (NeZero.ne 5),
    PowerSeries.expand_qPochhammerMod R 2 (by decide) 5 (NeZero.ne 5),
    PowerSeries.expand_qPochhammerMod R 3 (by decide) 5 (NeZero.ne 5),
    expand_expand_eq] at h
  exact h

/-- **$5$-dissection identity for $f_2 f_{10}$** (`main.tex` Section 7.4):
$f_2 f_{10} = (X^{20}, X^{30}, X^{50}; X^{50})_\infty^2 - X^2 f_{10} f_{50} -
X^4 (X^{10}, X^{40}, X^{50}; X^{50})_\infty^2$ in `R⟦X⟧`. -/
theorem expand_two_pentagonalSeries_mul_expand_ten_eq (R : Type*) [CommRing R] :
    PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) *
        PowerSeries.expand 10 (NeZero.ne 10) (PowerSeries.pentagonalSeries R) =
      (PowerSeries.qPochhammerMod R 20 50 * PowerSeries.qPochhammerMod R 30 50 *
          PowerSeries.expand 50 (NeZero.ne 50) (PowerSeries.pentagonalSeries R)) ^ 2 -
        PowerSeries.X ^ 2 * PowerSeries.expand 10 (NeZero.ne 10)
            (PowerSeries.pentagonalSeries R) *
          PowerSeries.expand 50 (NeZero.ne 50) (PowerSeries.pentagonalSeries R) -
        PowerSeries.X ^ 4 *
          (PowerSeries.qPochhammerMod R 10 50 * PowerSeries.qPochhammerMod R 40 50 *
            PowerSeries.expand 50 (NeZero.ne 50) (PowerSeries.pentagonalSeries R)) ^ 2 := by
  have h := congrArg (PowerSeries.expand 2 (NeZero.ne 2)) (pentagonalSeries_mul_expand_five_eq R)
  simp only [map_mul, map_sub, map_pow, PowerSeries.expand_X, expand_expand_eq,
    show ((PowerSeries.X : R⟦X⟧) ^ 2) ^ 2 = PowerSeries.X ^ 4 by ring] at h
  rw [PowerSeries.expand_qPochhammerMod R 10 (by decide) 2 (NeZero.ne 2),
    PowerSeries.expand_qPochhammerMod R 15 (by decide) 2 (NeZero.ne 2),
    PowerSeries.expand_qPochhammerMod R 5 (by decide) 2 (NeZero.ne 2),
    PowerSeries.expand_qPochhammerMod R 20 (by decide) 2 (NeZero.ne 2)] at h
  exact h

private lemma dissect_five_X_pow_mul_expand {R : Type*} [CommRing R] (k r : ℕ)
    (hk : k < 5) (hr : r < 5) (hkr : r ≠ k) (g : R⟦X⟧) :
    PowerSeries.dissect 5 r (PowerSeries.X ^ k * PowerSeries.expand 5 (NeZero.ne 5) g) = 0 := by
  ext n; rw [PowerSeries.coeff_dissect, map_zero, PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · refine PowerSeries.coeff_expand_of_not_dvd _ _ _ fun ⟨q, hq⟩ ↦ ?_
    have : (5 * n + r - k) % 5 = (5 * q) % 5 := congrArg (· % 5) hq
    omega
  · rfl

/-- Vanishing of the $r = 1$ and $r = 3$ $5$-dissection components of $f_2 f_{10}$. -/
theorem dissect_five_one_three_f2_f10 (R : Type*) [CommRing R] :
    PowerSeries.dissect 5 1 (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) *
        PowerSeries.expand 10 (NeZero.ne 10) (PowerSeries.pentagonalSeries R)) = 0 ∧
      PowerSeries.dissect 5 3 (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) *
        PowerSeries.expand 10 (NeZero.ne 10) (PowerSeries.pentagonalSeries R)) = 0 := by
  have h := congrArg (PowerSeries.expand 2 (NeZero.ne 2))
    (pentagonalSeries_mul_expand_five_jacobiProd R)
  simp only [map_mul, map_sub, map_pow, PowerSeries.expand_X, expand_expand_eq,
    show ((PowerSeries.X : R⟦X⟧) ^ 2) ^ 2 = PowerSeries.X ^ 4 by ring] at h
  have hrew10 : ∀ g : R⟦X⟧, PowerSeries.expand (2 * 5)
        (mul_ne_zero (NeZero.ne 2) (NeZero.ne 5)) g =
      PowerSeries.expand 5 (NeZero.ne 5) (PowerSeries.expand 2 (NeZero.ne 2) g) :=
    fun g ↦ (expand_expand_eq (NeZero.ne 5) (NeZero.ne 2) g).symm
  have hrew50 : ∀ g : R⟦X⟧, PowerSeries.expand (2 * 25)
        (mul_ne_zero (NeZero.ne 2) (NeZero.ne 25)) g =
      PowerSeries.expand 5 (NeZero.ne 5) (PowerSeries.expand 10 (NeZero.ne 10) g) :=
    fun g ↦ (expand_expand_eq (NeZero.ne 5) (NeZero.ne 10) g).symm
  rw [h]
  refine ⟨?_, ?_⟩
  · rw [PowerSeries.dissect_sub, PowerSeries.dissect_sub, hrew10, hrew10, hrew10, hrew50,
      ← map_pow, mul_assoc (PowerSeries.X ^ 2),
      ← map_mul (PowerSeries.expand 5 (NeZero.ne 5)),
      PowerSeries.dissect_expand_of_pos_of_lt (NeZero.ne 5) (by omega) (by omega),
      dissect_five_X_pow_mul_expand 2 1 (by decide) (by decide) (by decide),
      ← map_pow,
      dissect_five_X_pow_mul_expand 4 1 (by decide) (by decide) (by decide),
      sub_zero, sub_zero]
  · rw [PowerSeries.dissect_sub, PowerSeries.dissect_sub, hrew10, hrew10, hrew10, hrew50,
      ← map_pow, mul_assoc (PowerSeries.X ^ 2),
      ← map_mul (PowerSeries.expand 5 (NeZero.ne 5)),
      PowerSeries.dissect_expand_of_pos_of_lt (NeZero.ne 5) (by omega) (by omega),
      dissect_five_X_pow_mul_expand 2 3 (by decide) (by decide) (by decide),
      ← map_pow,
      dissect_five_X_pow_mul_expand 4 3 (by decide) (by decide) (by decide),
      sub_zero, sub_zero]

end RamanujanFiveDissection

end Papers.arxiv_2505_19991
