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

public import Papers.arxiv_2508_03927.Basic
public import Papers.arxiv_2508_03927.ThreeDissectionsBase
public import Papers.arxiv_2508_03927.CubicNorms

/-!
# Remaining 3-Dissections and `(3n + 2)`-Dissection for 6-Regular Overpartitions

This module derives the 3-dissections for $f_2 / f_1^2$ and $1 / f_1^3$ from the cubic norm
identities in `CubicNorms`, and extracts the 3-dissection at residue class $2 \pmod 3$ for
$\overline{R_6^*}(n)$.

## Main declarations

* `Papers.arxiv_2508_03927.fSeries_two_mul_invFSeries_one_sq`: 3-dissection of $f_2 / f_1^2$.
* `Papers.arxiv_2508_03927.invFSeries_one_cube`: 3-dissection of $1 / f_1^3$.
* `Papers.arxiv_2508_03927.overpartitionNonDivSeries_six_eq`: generating series identity
  `overpartitionNonDivSeries 6 R = fSeries 2 R * fSeries 6 R * invFSeries 1 R ^ 2`.
* `Papers.arxiv_2508_03927.dissect_three_two_overpartitionNonDivSeries_six`: 3-dissection
  $\sum_{n \ge 0} \overline{R_6^*}(3n + 2) q^n = 4 f_2^3 f_6^3 / f_1^6$.
* `Papers.arxiv_2508_03927.overpartitionNonDivCount_six_three_mul_add_two`: coefficientwise
  extraction of $\overline{R_6^*}(3n + 2)$ over $\mathbb{Z}$.

## Source correspondence

Corresponds to Section 1 (lines 212, 215–216) and Section 2 (lines 235–243) of
`Overpartitions6-regular.tex` (`arXiv:2508.03927`):

* `\eqref{f2/f12}` (line 212): `Papers.arxiv_2508_03927.fSeries_two_mul_invFSeries_one_sq`.
* `\eqref{1/f13}` (lines 215–216): `Papers.arxiv_2508_03927.invFSeries_one_cube`.
* Line 237 (`\sum_{n=0}^\infty \overline{R_6^*}(n) q^n = f_2 f_6 / f_1^2`):
  `Papers.arxiv_2508_03927.overpartitionNonDivSeries_six_eq`.
* `\eqref{R63n2}` (line 243):
  `Papers.arxiv_2508_03927.dissect_three_two_overpartitionNonDivSeries_six`,
  `Papers.arxiv_2508_03927.overpartitionNonDivCount_six_three_mul_add_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_03927

open PowerSeries

section Dissections

/-- **3-dissection of $f_2 / f_1^2$**: over any commutative ring `R`,
$f_2 / f_1^2 = f_6^4 f_9^6 / (f_3^8 f_{18}^3) + 2 X f_6^3 f_9^3 / f_3^7 +
4 X^2 f_6^2 f_{18}^3 / f_3^6$. -/
theorem fSeries_two_mul_invFSeries_one_sq (R : Type*) [CommRing R] :
    fSeries 2 R * invFSeries 1 R ^ 2 =
      fSeries 6 R ^ 4 * fSeries 9 R ^ 6 * invFSeries 3 R ^ 8 * invFSeries 18 R ^ 3 +
        2 * PowerSeries.X * fSeries 6 R ^ 3 * fSeries 9 R ^ 3 * invFSeries 3 R ^ 7 +
        4 * PowerSeries.X ^ 2 * fSeries 6 R ^ 2 * fSeries 18 R ^ 3 * invFSeries 3 R ^ 6 := by
  set f1 := fSeries 1 R; set i1 := invFSeries 1 R
  set f2 := fSeries 2 R; set i2 := invFSeries 2 R
  set f3 := fSeries 3 R; set i3 := invFSeries 3 R
  set f6 := fSeries 6 R; set i6 := invFSeries 6 R
  set f9 := fSeries 9 R; set i9 := invFSeries 9 R
  set f18 := fSeries 18 R; set i18 := invFSeries 18 R
  have hi1 : f1 * i1 = 1 := fSeries_mul_invFSeries 1 R
  have hi2 : f2 * i2 = 1 := fSeries_mul_invFSeries 2 R
  have hi3 : f3 * i3 = 1 := fSeries_mul_invFSeries 3 R
  have hi6 : f6 * i6 = 1 := fSeries_mul_invFSeries 6 R
  have hi9 : f9 * i9 = 1 := fSeries_mul_invFSeries 9 R
  have hi18 : f18 * i18 = 1 := fSeries_mul_invFSeries 18 R
  let P : R⟦X⟧ := f9 ^ 2 * i18
  let Q : R⟦X⟧ := 2 * PowerSeries.X * f3 * f18 ^ 2 * i6 * i9
  have hphi : f1 ^ 2 * i2 = P - Q := fSeries_one_sq_mul_invFSeries_two R
  have hnorm3 := congrArg (PowerSeries.expand 3 (NeZero.ne 3)) (fSeries_cube_norm_phi R)
  simp only [map_sub, map_mul, map_pow, map_ofNat, PowerSeries.expand_X, expand_fSeries,
    Nat.reduceMul] at hnorm3
  have hPQ : P ^ 3 - Q ^ 3 = f3 ^ 8 * f18 * i6 ^ 4 * i9 ^ 2 := by
    have hmul : (f6 ^ 4 * f9 ^ 9 - 8 * PowerSeries.X ^ 3 * f3 ^ 3 * f6 * f18 ^ 9) *
          (i6 ^ 4 * i9 ^ 3 * i18 ^ 3) =
        (f3 ^ 8 * f9 * f18 ^ 4) * (i6 ^ 4 * i9 ^ 3 * i18 ^ 3) :=
      congrArg (· * (i6 ^ 4 * i9 ^ 3 * i18 ^ 3)) hnorm3
    calc P ^ 3 - Q ^ 3
        = f9 ^ 6 * i18 ^ 3 * (f6 * i6) ^ 4 * (f9 * i9) ^ 3 -
            8 * PowerSeries.X ^ 3 * f3 ^ 3 * f18 ^ 6 * i6 ^ 3 * i9 ^ 3 *
              (f6 * i6) * (f18 * i18) ^ 3 := by
          rw [hi6, hi9, hi18]; dsimp [P, Q]; ring
      _ = (f6 ^ 4 * f9 ^ 9 - 8 * PowerSeries.X ^ 3 * f3 ^ 3 * f6 * f18 ^ 9) *
            (i6 ^ 4 * i9 ^ 3 * i18 ^ 3) := by ring
      _ = (f3 ^ 8 * f9 * f18 ^ 4) * (i6 ^ 4 * i9 ^ 3 * i18 ^ 3) := hmul
      _ = f3 ^ 8 * f18 * i6 ^ 4 * i9 ^ 2 * (f9 * i9) * (f18 * i18) ^ 3 := by ring
      _ = f3 ^ 8 * f18 * i6 ^ 4 * i9 ^ 2 := by rw [hi9, hi18]; ring
  have hdiff : (f1 ^ 2 * i2) * (P ^ 2 + P * Q + Q ^ 2) = f3 ^ 8 * f18 * i6 ^ 4 * i9 ^ 2 := by
    rw [hphi]
    calc (P - Q) * (P ^ 2 + P * Q + Q ^ 2) = P ^ 3 - Q ^ 3 := by ring
      _ = f3 ^ 8 * f18 * i6 ^ 4 * i9 ^ 2 := hPQ
  have hscaled := congrArg (· * (f2 * i1 ^ 2 * (f6 ^ 4 * f9 ^ 2 * i3 ^ 8 * i18))) hdiff
  have hPQ_expand : (P ^ 2 + P * Q + Q ^ 2) * (f6 ^ 4 * f9 ^ 2 * i3 ^ 8 * i18) =
      f6 ^ 4 * f9 ^ 6 * i3 ^ 8 * i18 ^ 3 +
        2 * PowerSeries.X * f6 ^ 3 * f9 ^ 3 * i3 ^ 7 +
        4 * PowerSeries.X ^ 2 * f6 ^ 2 * f18 ^ 3 * i3 ^ 6 := by
    calc (P ^ 2 + P * Q + Q ^ 2) * (f6 ^ 4 * f9 ^ 2 * i3 ^ 8 * i18)
        = f6 ^ 4 * f9 ^ 6 * i3 ^ 8 * i18 ^ 3 +
            2 * PowerSeries.X * f6 ^ 3 * f9 ^ 3 * i3 ^ 7 *
              (f3 * i3) * (f6 * i6) * (f9 * i9) * (f18 * i18) ^ 2 +
            4 * PowerSeries.X ^ 2 * f6 ^ 2 * f18 ^ 3 * i3 ^ 6 *
              (f3 * i3) ^ 2 * (f6 * i6) ^ 2 * (f9 * i9) ^ 2 * (f18 * i18) := by
          dsimp [P, Q]; ring
      _ = f6 ^ 4 * f9 ^ 6 * i3 ^ 8 * i18 ^ 3 +
            2 * PowerSeries.X * f6 ^ 3 * f9 ^ 3 * i3 ^ 7 +
            4 * PowerSeries.X ^ 2 * f6 ^ 2 * f18 ^ 3 * i3 ^ 6 := by
          rw [hi3, hi6, hi9, hi18]; ring
  calc f2 * i1 ^ 2
      = (f3 ^ 8 * f18 * i6 ^ 4 * i9 ^ 2) * (f2 * i1 ^ 2 * (f6 ^ 4 * f9 ^ 2 * i3 ^ 8 * i18)) := by
        calc f2 * i1 ^ 2
            = f2 * i1 ^ 2 * (f3 * i3) ^ 8 * (f6 * i6) ^ 4 * (f9 * i9) ^ 2 * (f18 * i18) := by
              rw [hi3, hi6, hi9, hi18]; ring
          _ = _ := by ring
    _ = ((f1 ^ 2 * i2) * (P ^ 2 + P * Q + Q ^ 2)) *
          (f2 * i1 ^ 2 * (f6 ^ 4 * f9 ^ 2 * i3 ^ 8 * i18)) := hscaled.symm
    _ = (P ^ 2 + P * Q + Q ^ 2) * (f6 ^ 4 * f9 ^ 2 * i3 ^ 8 * i18) *
          (f1 * i1) ^ 2 * (f2 * i2) := by ring
    _ = (P ^ 2 + P * Q + Q ^ 2) * (f6 ^ 4 * f9 ^ 2 * i3 ^ 8 * i18) := by
        rw [hi1, hi2]; ring
    _ = _ := hPQ_expand

/-- **3-dissection of $1 / f_1^3$**: over any commutative ring `R`,
$f_1^{-3} = f_6^2 f_9^{15} / (f_3^{14} f_{18}^6) + 3 X f_6 f_9^{12} / (f_3^{13} f_{18}^3) +
9 X^2 f_9^9 / f_3^{12} + 8 X^3 f_9^6 f_{18}^3 / (f_3^{11} f_6) +
12 X^4 f_9^3 f_{18}^6 / (f_3^{10} f_6^2) +
16 X^6 f_{18}^{12} / (f_3^8 f_6^4 f_9^3)$. -/
theorem invFSeries_one_cube (R : Type*) [CommRing R] :
    invFSeries 1 R ^ 3 =
      fSeries 6 R ^ 2 * fSeries 9 R ^ 15 * invFSeries 3 R ^ 14 * invFSeries 18 R ^ 6 +
        3 * PowerSeries.X * fSeries 6 R * fSeries 9 R ^ 12 *
          invFSeries 3 R ^ 13 * invFSeries 18 R ^ 3 +
        9 * PowerSeries.X ^ 2 * fSeries 9 R ^ 9 * invFSeries 3 R ^ 12 +
        8 * PowerSeries.X ^ 3 * fSeries 9 R ^ 6 * fSeries 18 R ^ 3 *
          invFSeries 3 R ^ 11 * invFSeries 6 R +
        12 * PowerSeries.X ^ 4 * fSeries 9 R ^ 3 * fSeries 18 R ^ 6 *
          invFSeries 3 R ^ 10 * invFSeries 6 R ^ 2 +
        16 * PowerSeries.X ^ 6 * fSeries 18 R ^ 12 *
          invFSeries 3 R ^ 8 * invFSeries 6 R ^ 4 * invFSeries 9 R ^ 3 := by
  set f1 := fSeries 1 R; set i1 := invFSeries 1 R
  set f3 := fSeries 3 R; set i3 := invFSeries 3 R
  set f6 := fSeries 6 R; set i6 := invFSeries 6 R
  set f9 := fSeries 9 R; set i9 := invFSeries 9 R
  set f18 := fSeries 18 R; set i18 := invFSeries 18 R
  have hi1 : f1 * i1 = 1 := fSeries_mul_invFSeries 1 R
  have hi3 : f3 * i3 = 1 := fSeries_mul_invFSeries 3 R
  have hi6 : f6 * i6 = 1 := fSeries_mul_invFSeries 6 R
  have hi9 : f9 * i9 = 1 := fSeries_mul_invFSeries 9 R
  have hi18 : f18 * i18 = 1 := fSeries_mul_invFSeries 18 R
  let u1 : R⟦X⟧ := f6 * f9 ^ 6 * i3 * i18 ^ 3
  let u2 : R⟦X⟧ := 4 * PowerSeries.X ^ 3 * f3 ^ 2 * f18 ^ 6 * i6 ^ 2 * i9 ^ 3
  let W : R⟦X⟧ := 3 * PowerSeries.X * f9 ^ 3
  have hf13 : f1 ^ 3 = (u1 + u2) - W := by
    rw [fSeries_one_cube_dissect_three R]
    dsimp [u1, u2, W]
    ring
  have hnorm3 := congrArg (PowerSeries.expand 3 (NeZero.ne 3)) (fSeries_cube_norm_cube R)
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, PowerSeries.expand_X, expand_fSeries,
    expand_invFSeries, Nat.reduceMul] at hnorm3
  have hUW : (u1 + u2) ^ 3 - W ^ 3 = f3 ^ 12 * i9 ^ 3 := by
    calc (u1 + u2) ^ 3 - W ^ 3
        = (f6 * f9 ^ 6 * i3 * i18 ^ 3 +
              4 * PowerSeries.X ^ 3 * f3 ^ 2 * f18 ^ 6 * i6 ^ 2 * i9 ^ 3) ^ 3 -
            27 * PowerSeries.X ^ 3 * f9 ^ 9 := by
          dsimp [u1, u2, W]; ring
      _ = f3 ^ 12 * i9 ^ 3 := hnorm3
  have hdiff : f1 ^ 3 * ((u1 + u2) ^ 2 + (u1 + u2) * W + W ^ 2) = f3 ^ 12 * i9 ^ 3 := by
    rw [hf13]
    calc ((u1 + u2) - W) * ((u1 + u2) ^ 2 + (u1 + u2) * W + W ^ 2)
        = (u1 + u2) ^ 3 - W ^ 3 := by ring
      _ = f3 ^ 12 * i9 ^ 3 := hUW
  have hscaled := congrArg (· * (i1 ^ 3 * f9 ^ 3 * i3 ^ 12)) hdiff
  have hUW_expand : ((u1 + u2) ^ 2 + (u1 + u2) * W + W ^ 2) * f9 ^ 3 * i3 ^ 12 =
      f6 ^ 2 * f9 ^ 15 * i3 ^ 14 * i18 ^ 6 +
        3 * PowerSeries.X * f6 * f9 ^ 12 * i3 ^ 13 * i18 ^ 3 +
        9 * PowerSeries.X ^ 2 * f9 ^ 9 * i3 ^ 12 +
        8 * PowerSeries.X ^ 3 * f9 ^ 6 * f18 ^ 3 * i3 ^ 11 * i6 +
        12 * PowerSeries.X ^ 4 * f9 ^ 3 * f18 ^ 6 * i3 ^ 10 * i6 ^ 2 +
        16 * PowerSeries.X ^ 6 * f18 ^ 12 * i3 ^ 8 * i6 ^ 4 * i9 ^ 3 := by
    calc ((u1 + u2) ^ 2 + (u1 + u2) * W + W ^ 2) * f9 ^ 3 * i3 ^ 12
        = f6 ^ 2 * f9 ^ 15 * i3 ^ 14 * i18 ^ 6 +
            3 * PowerSeries.X * f6 * f9 ^ 12 * i3 ^ 13 * i18 ^ 3 +
            9 * PowerSeries.X ^ 2 * f9 ^ 9 * i3 ^ 12 +
            8 * PowerSeries.X ^ 3 * f9 ^ 6 * f18 ^ 3 * i3 ^ 11 * i6 *
              (f3 * i3) ^ 2 * (f6 * i6) * (f9 * i9) ^ 3 * (f18 * i18) ^ 3 +
            12 * PowerSeries.X ^ 4 * f9 ^ 3 * f18 ^ 6 * i3 ^ 10 * i6 ^ 2 *
              (f3 * i3) ^ 2 * (f9 * i9) ^ 3 +
            16 * PowerSeries.X ^ 6 * f18 ^ 12 * i3 ^ 8 * i6 ^ 4 * i9 ^ 3 *
              (f3 * i3) ^ 4 * (f9 * i9) ^ 3 := by
          dsimp [u1, u2, W]; ring
      _ = f6 ^ 2 * f9 ^ 15 * i3 ^ 14 * i18 ^ 6 +
            3 * PowerSeries.X * f6 * f9 ^ 12 * i3 ^ 13 * i18 ^ 3 +
            9 * PowerSeries.X ^ 2 * f9 ^ 9 * i3 ^ 12 +
            8 * PowerSeries.X ^ 3 * f9 ^ 6 * f18 ^ 3 * i3 ^ 11 * i6 +
            12 * PowerSeries.X ^ 4 * f9 ^ 3 * f18 ^ 6 * i3 ^ 10 * i6 ^ 2 +
            16 * PowerSeries.X ^ 6 * f18 ^ 12 * i3 ^ 8 * i6 ^ 4 * i9 ^ 3 := by
          rw [hi3, hi6, hi9, hi18]; ring
  calc i1 ^ 3
      = (f3 ^ 12 * i9 ^ 3) * (i1 ^ 3 * f9 ^ 3 * i3 ^ 12) := by
        calc i1 ^ 3 = i1 ^ 3 * (f3 * i3) ^ 12 * (f9 * i9) ^ 3 := by rw [hi3, hi9]; ring
          _ = _ := by ring
    _ = (f1 ^ 3 * ((u1 + u2) ^ 2 + (u1 + u2) * W + W ^ 2)) * (i1 ^ 3 * f9 ^ 3 * i3 ^ 12) :=
        hscaled.symm
    _ = ((u1 + u2) ^ 2 + (u1 + u2) * W + W ^ 2) * f9 ^ 3 * i3 ^ 12 * (f1 * i1) ^ 3 := by ring
    _ = ((u1 + u2) ^ 2 + (u1 + u2) * W + W ^ 2) * f9 ^ 3 * i3 ^ 12 := by rw [hi1]; ring
    _ = _ := hUW_expand

/-- Generating function identity for $\overline{R_6^*}(n)$ over any commutative ring `R`:
`overpartitionNonDivSeries 6 R = fSeries 2 R * fSeries 6 R * invFSeries 1 R ^ 2`. -/
theorem overpartitionNonDivSeries_six_eq (R : Type*) [CommRing R] :
    overpartitionNonDivSeries 6 R =
      fSeries 2 R * fSeries 6 R * invFSeries 1 R ^ 2 := by
  have hmul := overpartitionNonDivSeries_mul_pentagonalSeries_sq 6 (NeZero.ne 6) R
  rw [← fSeries_def 2 R, ← fSeries_def 6 R, ← fSeries_one R] at hmul
  calc overpartitionNonDivSeries 6 R
      = overpartitionNonDivSeries 6 R *
          (fSeries 1 R * invFSeries 1 R) ^ 2 := by
        rw [fSeries_mul_invFSeries, one_pow, mul_one]
    _ = (overpartitionNonDivSeries 6 R * fSeries 1 R ^ 2) *
          invFSeries 1 R ^ 2 := by ring
    _ = fSeries 2 R * fSeries 6 R * invFSeries 1 R ^ 2 := by rw [hmul]

/-- **3-dissection at residue class `2 (mod 3)`** of the generating series of
$\overline{R_6^*}(n)$:
$\sum_{n=0}^{\infty} \overline{R_6^*}(3n + 2) X^n = 4 f_2^3 f_6^3 / f_1^6$. -/
theorem dissect_three_two_overpartitionNonDivSeries_six (R : Type*) [CommRing R] :
    PowerSeries.dissect 3 2 (overpartitionNonDivSeries 6 R) =
      4 * fSeries 2 R ^ 3 * fSeries 6 R ^ 3 * invFSeries 1 R ^ 6 := by
  have hdecomp : overpartitionNonDivSeries 6 R =
      PowerSeries.expand 3 (NeZero.ne 3)
          (fSeries 2 R ^ 5 * fSeries 3 R ^ 6 * invFSeries 1 R ^ 8 * invFSeries 6 R ^ 3) +
        PowerSeries.X * PowerSeries.expand 3 (NeZero.ne 3)
          (2 * fSeries 2 R ^ 4 * fSeries 3 R ^ 3 * invFSeries 1 R ^ 7) +
        PowerSeries.X ^ 2 * PowerSeries.expand 3 (NeZero.ne 3)
          (4 * fSeries 2 R ^ 3 * fSeries 6 R ^ 3 * invFSeries 1 R ^ 6) := by
    rw [overpartitionNonDivSeries_six_eq R, mul_right_comm, fSeries_two_mul_invFSeries_one_sq R]
    simp only [map_mul, map_pow, map_ofNat, expand_fSeries, expand_invFSeries, Nat.reduceMul]
    ring
  have hx : PowerSeries.dissect 3 2 (PowerSeries.X : R⟦X⟧) = 0 := by
    ext n
    rw [PowerSeries.coeff_dissect, map_zero, PowerSeries.coeff_X]
    split_ifs with h
    · omega
    · rfl
  rw [hdecomp, PowerSeries.dissect_add, PowerSeries.dissect_add,
    PowerSeries.dissect_expand_of_pos_of_lt (NeZero.ne 3) (by decide) (by decide), zero_add,
    PowerSeries.dissect_mul_expand (NeZero.ne 3) (by decide), hx, zero_mul, zero_add,
    PowerSeries.dissect_X_pow_mul, PowerSeries.dissect_expand_zero]

/-- Coefficientwise extraction of $\overline{R_6^*}(3n + 2)$ over $\mathbb{Z}$:
`overpartitionNonDivCount 6 (3 * n + 2)` equals the `n`-th coefficient of
$4 f_2^3 f_6^3 / f_1^6$. -/
theorem overpartitionNonDivCount_six_three_mul_add_two (n : ℕ) :
    (overpartitionNonDivCount 6 (3 * n + 2) : ℤ) =
      (4 * fSeries 2 ℤ ^ 3 * fSeries 6 ℤ ^ 3 * invFSeries 1 ℤ ^ 6).coeff n := by
  have h := congrArg (PowerSeries.coeff n) (dissect_three_two_overpartitionNonDivSeries_six ℤ)
  rw [PowerSeries.coeff_dissect, coeff_overpartitionNonDivSeries] at h
  exact h

end Dissections

end Papers.arxiv_2508_03927
