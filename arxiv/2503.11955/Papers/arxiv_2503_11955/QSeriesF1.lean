module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Shibukawa, S. Tsuchimi, "A
   generalization of Zwegers' multivariable $\mu$-function", arXiv:2503.11955,
   https://arxiv.org/abs/2503.11955v1. Original paper copyright (c) 2025 G. Shibukawa and
   S. Tsuchimi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11955.QSeriesBasic

import PaperLib.NumberTheory.ModularForms.WeierstrassZeta
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# $q$-Difference, Shift, and Inversion Identities for $f_1$

Formalization of Lemma 2 (`lemma: f1`, eqs. (2.12), (2.14)–(2.20)) and foundational helpers for
(2.11) and (2.13) for the one-variable specialization $f_1(x_0, x_1; a; q)$ from G. Shibukawa and
S. Tsuchimi, *"A generalization of Zwegers' multivariable $\mu$-function"* (`arXiv:2503.11955`).

## Main declarations

* Shift and inversion identities: `fMulti_one_shift` (2.12), `fMulti_one_inversion` (2.14).
* $q$-difference equations: `fMulti_one_qdiff_1` (2.15), `fMulti_one_qdiff_2` (2.16),
  `fMulti_one_qdiff_3` (2.17), `fMulti_one_qdiff_4` (2.18), `fMulti_one_qdiff_5` (2.19), and
  `fMulti_one_qdiff_6` (repaired eq. (2.20) with constant term $+q$).
* Cleared series helpers for (2.11): `f1SubShiftCoeff`, `summable_f1SubShiftTerm`,
  `summable_appellSum_ball`.

## Source correspondence

* `main.tex` (`arXiv:2503.11955v1`), Section 2, Lemma 2
  (`lemma: f1`, `L918-1003`, eqs. (2.12), (2.14)–(2.20)).

## Formalization Notes

* Eq. (2.20) (`main.tex:1000`): the constant term in
  $[(1 - aq)T_a^2 - (1 + (1 - a + a^2 x)q)T_a + 1]f_1 = 0$ is $+q$ rather than $+1$;
  `fMulti_one_qdiff_6` proves the corrected identity with $+q$.
-/

namespace Papers.arxiv_2503_11955

open Complex Filter MeasureTheory Set Topology
open scoped Real UpperHalfPlane

public section

/-! ### Part A: Shift (2.12), $q$-Difference Equations (2.15)–(2.20), and Inversion (2.14) -/

/-- Shift identity (2.12): $f_1(x_0 q, x_1; a) = f_1(x_0, x_1 q; a)$. -/
theorem fMulti_one_shift (x₀ x₁ a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hx₁ : x₁ ≠ 0) :
    fMulti ![x₀ * q, x₁] a q = fMulti ![x₀, x₁ * q] a q := by
  rw [fMulti_fin_one_eq, fMulti_fin_one_eq]
  nth_rw 2 [← (Equiv.addRight (1 : ℤ)).tsum_eq]
  refine tsum_congr fun n ↦ ?_; dsimp only [Equiv.coe_addRight, Function.comp_apply]
  have hθ := QCalculus.qThetaSeries_mul_q hq hq0 hx₁
  have hxq : (x₁ * q) ^ (-(n + 1)) = x₁⁻¹ * x₁ ^ (-n) * q ^ (-(n + 1)) := by
    rw [mul_zpow, neg_add, zpow_add₀ hx₁, zpow_neg_one]; ring
  have hqinv : q ^ (-(n + 1)) * q ^ (n + 1) = 1 := by
    rw [← zpow_add₀ hq0, neg_add_cancel, zpow_zero]
  rw [show -a * (x₀ * q) * q ^ n = -a * x₀ * q ^ (n + 1) by rw [zpow_add_one₀ hq0]; ring,
    show -(x₀ * q) * q ^ n = -x₀ * q ^ (n + 1) by rw [zpow_add_one₀ hq0]; ring,
    zpow_tri_succ q hq0 n, hxq]
  congr 1
  by_cases h0 : QCalculus.qThetaSeries q (x₁ * q) = 0
  · simp [hθ, h0]
  · rw [hθ, show x₁⁻¹ * x₁ ^ (-n) * q ^ (-(n + 1)) * (q ^ (n + 1) * q ^ (n * (n + 1) / 2)) =
      x₁⁻¹ * x₁ ^ (-n) * (q ^ (-(n + 1)) * q ^ (n + 1)) * q ^ (n * (n + 1) / 2) by ring,
      hqinv, mul_one]
    field_simp [hx₁, h0]

/-- $q$-difference equation (2.15): $[T_{x_0} T_a + a x_0 x_1 T_a - T_{x_0}] f_1 = 0$. -/
theorem fMulti_one_qdiff_1 (x₀ x₁ a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hx₀ : ∀ k : ℤ, -x₀ * q ^ k ≠ 1) (hx₁ : x₁ ≠ 0) :
    fMulti ![x₀ * q, x₁] (a * q) q + a * x₀ * x₁ * fMulti ![x₀, x₁] (a * q) q -
        fMulti ![x₀ * q, x₁] a q = 0 := by
  have hx₀q := hx_mul_q_ne_one hq0 hx₀
  have hs1 := summable_fMulti_one (a := a * q) hq hq0 hx₀q hx₁
  have hs2 : Summable fun c : ℤ ↦ a * x₀ * x₁ *
      (TauCeti.qPochhammerInf (-(a * q) * x₀ * q ^ (Equiv.addRight (1 : ℤ) c)) q /
          TauCeti.qPochhammerInf (-x₀ * q ^ (Equiv.addRight (1 : ℤ) c)) q *
        (x₁ ^ (-(Equiv.addRight (1 : ℤ) c)) *
          q ^ (Equiv.addRight (1 : ℤ) c * (Equiv.addRight (1 : ℤ) c + 1) / 2) /
            QCalculus.qThetaSeries q x₁)) :=
    (Equiv.addRight (1 : ℤ)).summable_iff.mpr
      ((summable_fMulti_one (a := a * q) hq hq0 hx₀ hx₁).mul_left (a * x₀ * x₁))
  have hs3 := summable_fMulti_one (a := a) hq hq0 hx₀q hx₁
  rw [fMulti_fin_one_eq, fMulti_fin_one_eq, fMulti_fin_one_eq, ← tsum_mul_left]
  nth_rw 2 [← (Equiv.addRight (1 : ℤ)).tsum_eq]
  rw [← hs1.tsum_add hs2, ← (hs1.add hs2).tsum_sub hs3]
  refine (tsum_congr fun n ↦ ?_).trans tsum_zero
  dsimp only [Equiv.coe_addRight]
  have hshift := TauCeti.qPochhammerInf_eq_mul_shift hq (-a * (x₀ * q) * q ^ n)
  rw [show -a * (x₀ * q) * q ^ n * q = -(a * q) * x₀ * q ^ (n + 1) by
      rw [zpow_add_one₀ hq0]; ring] at hshift
  rw [show -(a * q) * (x₀ * q) * q ^ n = -(a * q) * x₀ * q ^ (n + 1) by
      rw [zpow_add_one₀ hq0]; ring,
    show -(x₀ * q) * q ^ n = -x₀ * q ^ (n + 1) by rw [zpow_add_one₀ hq0]; ring,
    zpow_tri_succ q hq0 n,
    show x₁ ^ (-(n + 1)) = x₁⁻¹ * x₁ ^ (-n) by rw [neg_add, zpow_add₀ hx₁, zpow_neg_one]; ring,
    hshift, show 1 - -a * (x₀ * q) * q ^ n = 1 + a * x₀ * q ^ (n + 1) by
      rw [zpow_add_one₀ hq0]; ring]
  have hx1_cancel : a * x₀ * x₁ * x₁⁻¹ = a * x₀ := by field_simp [hx₁]
  simp only [div_eq_mul_inv]
  set P := TauCeti.qPochhammerInf (-(a * q) * x₀ * q ^ (n + 1)) q *
    (TauCeti.qPochhammerInf (-x₀ * q ^ (n + 1)) q)⁻¹
  linear_combination P * x₁ ^ (-n) * q ^ (n * (n + 1) / 2) * q ^ (n + 1) *
    (QCalculus.qThetaSeries q x₁)⁻¹ * hx1_cancel

/-- $q$-difference equation (2.18): $[(1 - a) T_a + a T_{x_0} - 1] f_1 = 0$. -/
theorem fMulti_one_qdiff_4 (x₀ x₁ a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hx₀ : ∀ k : ℤ, -x₀ * q ^ k ≠ 1) (hx₁ : x₁ ≠ 0) :
    (1 - a) * fMulti ![x₀, x₁] (a * q) q + a * fMulti ![x₀ * q, x₁] a q -
        fMulti ![x₀, x₁] a q = 0 := by
  have hx₀q := hx_mul_q_ne_one hq0 hx₀
  have hs1 := (summable_fMulti_one (a := a * q) hq hq0 hx₀ hx₁).mul_left (1 - a)
  have hs2 := (summable_fMulti_one (a := a) hq hq0 hx₀q hx₁).mul_left a
  have hs3 := summable_fMulti_one (a := a) hq hq0 hx₀ hx₁
  rw [fMulti_fin_one_eq, fMulti_fin_one_eq, fMulti_fin_one_eq, ← tsum_mul_left, ← tsum_mul_left,
    ← hs1.tsum_add hs2, ← (hs1.add hs2).tsum_sub hs3]
  refine (tsum_congr fun n ↦ ?_).trans tsum_zero
  have hnum := TauCeti.qPochhammerInf_eq_mul_shift hq (-a * x₀ * q ^ n)
  have hden := TauCeti.qPochhammerInf_eq_mul_shift hq (-x₀ * q ^ n)
  rw [show -a * x₀ * q ^ n * q = -(a * q) * x₀ * q ^ n by ring,
    show 1 - -a * x₀ * q ^ n = 1 + a * x₀ * q ^ n by ring] at hnum
  rw [show -x₀ * q ^ n * q = -(x₀ * q) * q ^ n by ring,
    show 1 - -x₀ * q ^ n = 1 + x₀ * q ^ n by ring] at hden
  rw [show -a * (x₀ * q) * q ^ n = -(a * q) * x₀ * q ^ n by ring]
  have h1x : 1 + x₀ * q ^ n ≠ 0 := by
    rw [← sub_neg_eq_add, ← neg_mul]; exact sub_ne_zero.mpr (hx₀ n).symm
  have hd' : TauCeti.qPochhammerInf (-(x₀ * q) * q ^ n) q ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero hq fun r hr ↦ hx₀ (n + 1 + r) ?_
    rwa [show -x₀ * q ^ (n + 1 + r) = -(x₀ * q) * q ^ n * q ^ r by
      rw [zpow_add₀ hq0, zpow_add_one₀ hq0, zpow_natCast]; ring]
  rw [hnum, hden]; field_simp [h1x, hd']; ring

/-- $q$-difference equation (2.16): $[(1 - a + a^2 x_0 x_1) T_a + a T_a T_{x_0} - 1] f_1 = 0$. -/
theorem fMulti_one_qdiff_2 (x₀ x₁ a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hx₀ : ∀ k : ℤ, -x₀ * q ^ k ≠ 1) (hx₁ : x₁ ≠ 0) :
    (1 - a + a ^ 2 * x₀ * x₁) * fMulti ![x₀, x₁] (a * q) q +
        a * fMulti ![x₀ * q, x₁] (a * q) q - fMulti ![x₀, x₁] a q = 0 := by
  linear_combination fMulti_one_qdiff_4 x₀ x₁ a hq hq0 hx₀ hx₁ +
    a * fMulti_one_qdiff_1 x₀ x₁ a hq hq0 hx₀ hx₁

/-- $q$-difference equation (2.17):
$[(1 - a + a^2 x_0 x_1) T_{x_0} - (1 - a) T_a T_{x_0} - a x_0 x_1] f_1 = 0$. -/
theorem fMulti_one_qdiff_3 (x₀ x₁ a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hx₀ : ∀ k : ℤ, -x₀ * q ^ k ≠ 1) (hx₁ : x₁ ≠ 0) :
    (1 - a + a ^ 2 * x₀ * x₁) * fMulti ![x₀ * q, x₁] a q -
        (1 - a) * fMulti ![x₀ * q, x₁] (a * q) q - a * x₀ * x₁ * fMulti ![x₀, x₁] a q = 0 := by
  linear_combination a * x₀ * x₁ * fMulti_one_qdiff_4 x₀ x₁ a hq hq0 hx₀ hx₁ -
    (1 - a) * fMulti_one_qdiff_1 x₀ x₁ a hq hq0 hx₀ hx₁

/-- $q$-difference equation (2.19): $[T_{x_0}^2 - (1 - a x_0 x_1) T_{x_0} - x_0 x_1] f_1 = 0$. -/
theorem fMulti_one_qdiff_5 (x₀ x₁ a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hx₀ : ∀ k : ℤ, -x₀ * q ^ k ≠ 1) (hx₁ : x₁ ≠ 0) :
    fMulti ![x₀ * q ^ 2, x₁] a q - (1 - a * x₀ * x₁) * fMulti ![x₀ * q, x₁] a q -
        x₀ * x₁ * fMulti ![x₀, x₁] a q = 0 := by
  have hx₀q := hx_mul_q_ne_one hq0 hx₀
  by_cases ha : a = 0
  · subst ha; simp only [zero_mul, sub_zero, one_mul]
    have hs2 := summable_fMulti_one (x₀ := x₀ * q ^ 2) (x₁ := x₁) (a := 0) hq hq0
      (by simpa only [mul_assoc, sq] using hx_mul_q_ne_one hq0 hx₀q) hx₁
    have hs1 := summable_fMulti_one (x₀ := x₀ * q) (x₁ := x₁) (a := 0) hq hq0 hx₀q hx₁
    have hs0 : Summable fun c : ℤ ↦ x₀ * x₁ *
        (TauCeti.qPochhammerInf (-0 * x₀ * q ^ (Equiv.addRight (1 : ℤ) c)) q /
            TauCeti.qPochhammerInf (-x₀ * q ^ (Equiv.addRight (1 : ℤ) c)) q *
          (x₁ ^ (-(Equiv.addRight (1 : ℤ) c)) *
            q ^ (Equiv.addRight (1 : ℤ) c * (Equiv.addRight (1 : ℤ) c + 1) / 2) /
              QCalculus.qThetaSeries q x₁)) :=
      (Equiv.addRight (1 : ℤ)).summable_iff.mpr
        ((summable_fMulti_one (x₀ := x₀) (x₁ := x₁) (a := 0) hq hq0 hx₀ hx₁).mul_left (x₀ * x₁))
    rw [fMulti_fin_one_eq, fMulti_fin_one_eq, fMulti_fin_one_eq, ← tsum_mul_left]
    nth_rw 3 [← (Equiv.addRight (1 : ℤ)).tsum_eq]
    rw [← hs2.tsum_sub hs1, ← (hs2.sub hs1).tsum_sub hs0]
    refine (tsum_congr fun n ↦ ?_).trans tsum_zero
    dsimp only [Equiv.coe_addRight]
    have hden := TauCeti.qPochhammerInf_eq_mul_shift hq (-x₀ * q ^ (n + 1))
    rw [show -x₀ * q ^ (n + 1) * q = -(x₀ * q ^ 2) * q ^ n by
        rw [sq, zpow_add_one₀ hq0]; ring,
      show 1 - -x₀ * q ^ (n + 1) = 1 + x₀ * q ^ (n + 1) by ring] at hden
    rw [show -(x₀ * q) * q ^ n = -x₀ * q ^ (n + 1) by rw [zpow_add_one₀ hq0]; ring,
      zpow_tri_succ q hq0 n,
      show x₁ ^ (-(n + 1)) = x₁⁻¹ * x₁ ^ (-n) by rw [neg_add, zpow_add₀ hx₁, zpow_neg_one]; ring]
    simp only [neg_zero, zero_mul, TauCeti.qPochhammerInf_zero_left]
    have h1x : 1 + x₀ * q ^ (n + 1) ≠ 0 := by
      rw [← sub_neg_eq_add, ← neg_mul]; exact sub_ne_zero.mpr (hx₀ (n + 1)).symm
    have hfac : 1 - (1 + x₀ * q ^ (n + 1))⁻¹ -
        x₀ * x₁ * (x₁⁻¹ * (1 + x₀ * q ^ (n + 1))⁻¹ * q ^ (n + 1)) = 0 := by
      field_simp [hx₁, h1x]; ring
    rw [hden]; simp only [div_eq_mul_inv, mul_inv]
    linear_combination x₁ ^ (-n) * q ^ (n * (n + 1) / 2) *
      (TauCeti.qPochhammerInf (-(x₀ * q ^ 2) * q ^ n) q)⁻¹ *
      (QCalculus.qThetaSeries q x₁)⁻¹ * hfac
  · apply mul_left_cancel₀ ha
    have h4a := fMulti_one_qdiff_4 x₀ x₁ a hq hq0 hx₀ hx₁
    have h4b := fMulti_one_qdiff_4 (x₀ * q) x₁ a hq hq0 hx₀q hx₁
    have h1 := fMulti_one_qdiff_1 x₀ x₁ a hq hq0 hx₀ hx₁
    rw [show x₀ * q * q = x₀ * q ^ 2 by rw [sq, mul_assoc]] at h4b
    linear_combination h4b - (1 - a) * h1 + a * x₀ * x₁ * h4a

/-- $q$-difference equation (2.20) (corrected constant term $+q$):
$[(1 - a q) T_a^2 - (1 + (1 - a + a^2 x_0 x_1) q) T_a + q] f_1 = 0$. -/
theorem fMulti_one_qdiff_6 (x₀ x₁ a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hx₀ : ∀ k : ℤ, -x₀ * q ^ k ≠ 1) (hx₁ : x₁ ≠ 0) :
    (1 - a * q) * fMulti ![x₀, x₁] (a * q ^ 2) q -
        (1 + (1 - a + a ^ 2 * x₀ * x₁) * q) * fMulti ![x₀, x₁] (a * q) q +
        q * fMulti ![x₀, x₁] a q = 0 := by
  have h4a := fMulti_one_qdiff_4 x₀ x₁ a hq hq0 hx₀ hx₁
  have h4aq := fMulti_one_qdiff_4 x₀ x₁ (a * q) hq hq0 hx₀ hx₁
  have h1 := fMulti_one_qdiff_1 x₀ x₁ a hq hq0 hx₀ hx₁
  rw [show a * q * q = a * q ^ 2 by rw [sq, mul_assoc]] at h4aq
  linear_combination h4aq - a * q * h1 - q * h4a

/-- Inversion identity (2.14):
$f_1(x_0, x_1; a) = \frac{\theta_q(a x_0)\theta_q(a x_1)}{\theta_q(x_0)\theta_q(x_1)}
f_1(q / (a x_0), q / (a x_1); a)$. -/
theorem fMulti_one_inversion (x₀ x₁ a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha : a ≠ 0) (hx₀ : x₀ ≠ 0) (hx₁ : x₁ ≠ 0)
    (hθx₀ : QCalculus.qThetaSeries q x₀ ≠ 0) (hθx₁ : QCalculus.qThetaSeries q x₁ ≠ 0)
    (hθax₀ : QCalculus.qThetaSeries q (a * x₀) ≠ 0)
    (hθax₁ : QCalculus.qThetaSeries q (a * x₁) ≠ 0) :
    fMulti ![x₀, x₁] a q =
      (QCalculus.qThetaSeries q (a * x₀) * QCalculus.qThetaSeries q (a * x₁) /
          (QCalculus.qThetaSeries q x₀ * QCalculus.qThetaSeries q x₁)) *
        fMulti ![q / (a * x₀), q / (a * x₁)] a q := by
  have hθ_qax₁ : QCalculus.qThetaSeries q (q / (a * x₁)) = QCalculus.qThetaSeries q (a * x₁) := by
    have haxq : a * x₁ / q ≠ 0 := div_ne_zero (mul_ne_zero ha hx₁) hq0
    have h1 := QCalculus.qThetaSeries_inv hq haxq
    have h2 := QCalculus.qThetaSeries_mul_q hq hq0 haxq
    rw [show (a * x₁ / q)⁻¹ = q / (a * x₁) by field_simp [ha, hx₁, hq0]] at h1
    rw [show a * x₁ / q * q = a * x₁ by field_simp [hq0]] at h2
    exact mul_left_cancel₀ haxq (h1.symm.trans h2)
  rw [fMulti_fin_one_eq, fMulti_fin_one_eq, ← tsum_mul_left]
  nth_rw 2 [← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.neg_apply]
  have hqinf : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have haxn : a * x₀ * q ^ n ≠ 0 := mul_ne_zero (mul_ne_zero ha hx₀) (zpow_ne_zero n hq0)
  have hxn : x₀ * q ^ n ≠ 0 := mul_ne_zero hx₀ (zpow_ne_zero n hq0)
  have hθ_ax₀n_ne : QCalculus.qThetaSeries q (a * x₀ * q ^ n) ≠ 0 := by
    rw [QCalculus.qThetaSeries_mul_zpow hq hq0 (mul_ne_zero ha hx₀) n]
    exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (mul_ne_zero ha hx₀)) (zpow_ne_zero _ hq0))
      hθax₀
  have hθ_x₀n_ne : QCalculus.qThetaSeries q (x₀ * q ^ n) ≠ 0 := by
    rw [QCalculus.qThetaSeries_mul_zpow hq hq0 hx₀ n]
    exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hx₀) (zpow_ne_zero _ hq0)) hθx₀
  rw [QCalculus.qThetaSeries_eq_tripleProduct hq haxn] at hθ_ax₀n_ne
  rw [QCalculus.qThetaSeries_eq_tripleProduct hq hxn] at hθ_x₀n_ne
  have hdiv2 : -q / (a * x₀ * q ^ n) = -(q / (a * x₀)) * q ^ (-n) := by
    rw [zpow_neg]; field_simp [ha, hx₀, hq0, zpow_ne_zero n hq0]
  have hdiv3 : -q / (x₀ * q ^ n) = -a * (q / (a * x₀)) * q ^ (-n) := by
    rw [zpow_neg]; field_simp [ha, hx₀, hq0, zpow_ne_zero n hq0]
  set P1 := TauCeti.qPochhammerInf (-a * x₀ * q ^ n) q
  set P2 := TauCeti.qPochhammerInf (-(q / (a * x₀)) * q ^ (-n)) q
  set P3 := TauCeti.qPochhammerInf (-x₀ * q ^ n) q
  set P4 := TauCeti.qPochhammerInf (-a * (q / (a * x₀)) * q ^ (-n)) q
  have hP2 : P2 ≠ 0 := by
    dsimp only [P2]; rw [← hdiv2]; exact right_ne_zero_of_mul hθ_ax₀n_ne
  have hP3 : P3 ≠ 0 := by
    dsimp only [P3]; rw [show -x₀ * q ^ n = -(x₀ * q ^ n) by ring]
    exact right_ne_zero_of_mul (left_ne_zero_of_mul hθ_x₀n_ne)
  have hP4 : P4 ≠ 0 := by
    dsimp only [P4]; rw [← hdiv3]; exact right_ne_zero_of_mul hθ_x₀n_ne
  have htheta_ratio :
      (QCalculus.qThetaSeries q (a * x₀) / QCalculus.qThetaSeries q x₀) * (P4 / P2) =
        a ^ n * (P1 / P3) := by
    have hq_cancel :
        QCalculus.qThetaSeries q (a * x₀ * q ^ n) / QCalculus.qThetaSeries q (x₀ * q ^ n) =
          a ^ (-n) * (QCalculus.qThetaSeries q (a * x₀) / QCalculus.qThetaSeries q x₀) := by
      rw [QCalculus.qThetaSeries_mul_zpow hq hq0 (mul_ne_zero ha hx₀) n,
        QCalculus.qThetaSeries_mul_zpow hq hq0 hx₀ n, mul_zpow]
      field_simp [zpow_ne_zero _ ha, zpow_ne_zero _ hx₀, zpow_ne_zero _ hq0, hθx₀]
    rw [QCalculus.qThetaSeries_eq_tripleProduct hq haxn,
      QCalculus.qThetaSeries_eq_tripleProduct hq hxn,
      show -(a * x₀ * q ^ n) = -a * x₀ * q ^ n by ring,
      show -(x₀ * q ^ n) = -x₀ * q ^ n by ring, hdiv2, hdiv3] at hq_cancel
    change TauCeti.qPochhammerInf q q * P1 * P2 / (TauCeti.qPochhammerInf q q * P3 * P4) = _
      at hq_cancel
    rw [mul_assoc (TauCeti.qPochhammerInf q q), mul_assoc (TauCeti.qPochhammerInf q q),
      mul_div_mul_left _ _ hqinf, zpow_neg] at hq_cancel
    field_simp [hP2, hP3, hP4, hθx₀, zpow_ne_zero n ha] at hq_cancel ⊢
    exact hq_cancel.symm
  have hpow_part : a ^ n * ((q / (a * x₁)) ^ (-(-n)) * q ^ ((-n) * (-n + 1) / 2)) =
      x₁ ^ (-n) * q ^ (n * (n + 1) / 2) := by
    rw [neg_neg, div_zpow, mul_zpow]
    have hqp : q ^ n * q ^ (-n * (-n + 1) / 2) = q ^ (n * (n + 1) / 2) := by
      rw [← zpow_add₀ hq0]; congr 1
      have : n * (n + 1) = -n * (-n + 1) + 2 * n := by ring
      rw [this, Int.add_mul_ediv_left _ _ (by norm_num)]; ring
    rw [show a ^ n * (q ^ n / (a ^ n * x₁ ^ n) * q ^ (-n * (-n + 1) / 2)) =
      (a ^ n / a ^ n) * (x₁ ^ n)⁻¹ * (q ^ n * q ^ (-n * (-n + 1) / 2)) by ring,
      div_self (zpow_ne_zero n ha), one_mul, hqp, zpow_neg]
  rw [hθ_qax₁]
  change (P1 / P3) *
    (x₁ ^ (-n) * q ^ (n * (n + 1) / 2) / QCalculus.qThetaSeries q x₁) = _
  rw [show QCalculus.qThetaSeries q (a * x₀) * QCalculus.qThetaSeries q (a * x₁) /
        (QCalculus.qThetaSeries q x₀ * QCalculus.qThetaSeries q x₁) *
        (P4 / P2 * ((q / (a * x₁)) ^ (-(-n)) * q ^ (-n * (-n + 1) / 2) /
          QCalculus.qThetaSeries q (a * x₁))) =
      (((QCalculus.qThetaSeries q (a * x₀) / QCalculus.qThetaSeries q x₀) * (P4 / P2)) *
        ((q / (a * x₁)) ^ (-(-n)) * q ^ (-n * (-n + 1) / 2)) *
        (QCalculus.qThetaSeries q (a * x₁) / QCalculus.qThetaSeries q (a * x₁))) /
        QCalculus.qThetaSeries q x₁ by ring,
    ← mul_div_assoc, div_left_inj₀ hθx₁, htheta_ratio, div_self hθax₁, mul_one]
  linear_combination -(P1 / P3) * hpow_part

/-! ### Part B: Cleared Polynomial Coefficients, Analytic Continuation, and (2.11), (2.13) -/

/-- Cleared numerator polynomial $\prod_{k=0}^{m-1} (q^{2k+1} - a q^k)$ of the series
$(q/a)_\infty^{-1} \theta_q(-a) {}_1\phi_1(q/a; 0; q; a x_0 x_1)$ in (2.11). -/
def f1SubShiftCoeff (a q : ℂ) (m : ℕ) : ℂ :=
  ∏ k ∈ Finset.range m, (q ^ (2 * k + 1) - a * q ^ k)

lemma f1SubShiftCoeff_def (a q : ℂ) (m : ℕ) :
    f1SubShiftCoeff a q m = ∏ k ∈ Finset.range m, (q ^ (2 * k + 1) - a * q ^ k) := by
  rw [f1SubShiftCoeff]

@[simp]
lemma f1SubShiftCoeff_zero (a q : ℂ) : f1SubShiftCoeff a q 0 = 1 := by
  rw [f1SubShiftCoeff_def, Finset.range_zero, Finset.prod_empty]

lemma f1SubShiftCoeff_succ (a q : ℂ) (m : ℕ) :
    f1SubShiftCoeff a q (m + 1) = f1SubShiftCoeff a q m * (q ^ (2 * m + 1) - a * q ^ m) := by
  rw [f1SubShiftCoeff_def, Finset.prod_range_succ, f1SubShiftCoeff_def]

lemma f1SubShiftCoeff_q_shift (a q : ℂ) (m : ℕ) :
    f1SubShiftCoeff (a * q) q (m + 1) - f1SubShiftCoeff a q (m + 1) =
      a * q ^ m * (1 - q ^ (m + 1)) * f1SubShiftCoeff a q m := by
  have h1 : f1SubShiftCoeff (a * q) q (m + 1) =
      q ^ (2 * m + 1) * (1 - a) * f1SubShiftCoeff a q m := by
    rw [f1SubShiftCoeff_def, Finset.prod_range_succ', f1SubShiftCoeff_def]
    have hprod : ∏ k ∈ Finset.range m, (q ^ (2 * (k + 1) + 1) - a * q * q ^ (k + 1)) =
        q ^ (2 * m) * ∏ k ∈ Finset.range m, (q ^ (2 * k + 1) - a * q ^ k) := by
      have hterm : ∀ k : ℕ, q ^ (2 * (k + 1) + 1) - a * q * q ^ (k + 1) =
          q ^ 2 * (q ^ (2 * k + 1) - a * q ^ k) := fun k ↦ by
        rw [show 2 * (k + 1) + 1 = 2 + (2 * k + 1) by omega, pow_add, pow_succ', mul_sub]; ring
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← pow_mul]
    rw [hprod]; simp only [mul_zero, pow_zero, zero_add, pow_one, mul_one]
    rw [show 2 * m + 1 = 1 + 2 * m by omega, pow_add, pow_one]; ring
  rw [h1, f1SubShiftCoeff_succ]; ring

lemma f1SubShiftCoeff_eq_qPochhammer {a q : ℂ} (ha : a ≠ 0) (hq0 : q ≠ 0) (m : ℕ) :
    TauCeti.qPochhammer (q / a) q m * (-1 : ℂ) ^ m * q ^ (m.choose 2) * a ^ m =
      f1SubShiftCoeff a q m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hch : (m + 1).choose 2 = m.choose 2 + m := by
      rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right, add_comm]
    rw [TauCeti.qPochhammer_succ, pow_succ', hch, pow_add, pow_succ' a m, f1SubShiftCoeff_succ,
      ← ih]
    have hfac : (1 - (q / a) * q ^ m) * (-1 : ℂ) * q ^ m * a = q ^ (2 * m + 1) - a * q ^ m := by
      rw [show 2 * m + 1 = m + m + 1 by omega, pow_add, pow_add, pow_one]
      field_simp [ha, hq0]; ring
    linear_combination (TauCeti.qPochhammer (q / a) q m * (-1 : ℂ) ^ m * q ^ (m.choose 2) *
      a ^ m) * hfac

lemma f1SubShiftCoeff_at_q (q : ℂ) {m : ℕ} (hm : 0 < m) :
    f1SubShiftCoeff q q m = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [f1SubShiftCoeff_def, Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos k))]
  simp

private lemma norm_f1SubShiftCoeff_le {a q : ℂ} (hq : ‖q‖ < 1) {R₀ : ℝ} (ha : ‖a‖ ≤ R₀)
    (m : ℕ) : ‖f1SubShiftCoeff a q m‖ ≤ (1 + R₀) ^ m * ‖q‖ ^ (m.choose 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hch : (m + 1).choose 2 = m.choose 2 + m := by
      rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right, add_comm]
    have hfac : ‖q ^ (2 * m + 1) - a * q ^ m‖ ≤ (1 + R₀) * ‖q‖ ^ m := by
      rw [show 2 * m + 1 = m + 1 + m by omega, pow_add, ← sub_mul, norm_mul, norm_pow]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg q) m)
      have hq1 : ‖q ^ (m + 1)‖ ≤ 1 := by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
      exact (norm_sub_le _ _).trans (add_le_add hq1 ha)
    have hR₀ : 0 ≤ 1 + R₀ := by have := norm_nonneg a; linarith
    rw [f1SubShiftCoeff_succ, norm_mul]
    refine (mul_le_mul ih hfac (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [pow_succ', hch, pow_add]; ring

lemma exists_summable_bound_f1SubShiftTerm {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) (R₀ : ℝ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ a : ℂ, ‖a‖ ≤ R₀ → ∀ m : ℕ,
      ‖(f1SubShiftCoeff a q m / TauCeti.qPochhammer q q m) * z ^ m‖ ≤ u m := by
  set M₀ : ℝ := max R₀ 0
  have hM₀ : 0 ≤ M₀ := le_max_right _ _
  have hbase : Summable fun m : ℕ ↦
      ‖QCalculus.basicHypergeomTerm ![0] ![0] q (((1 + M₀ : ℂ) * z)) m‖ :=
    QCalculus.summable_norm_basicHypergeomTerm_of_le (le_rfl : 1 ≤ 1) ![0]
      (b := ![0]) hq (fun _ _ ↦ by simp) _
  refine ⟨fun m ↦ ‖QCalculus.basicHypergeomTerm ![0] ![0] q (((1 + M₀ : ℂ) * z)) m‖,
    hbase, fun a ha m ↦ ?_⟩
  have ha' : ‖a‖ ≤ M₀ := ha.trans (le_max_left _ _)
  have hcoeff := norm_f1SubShiftCoeff_le hq ha' m
  have hM1 : ‖(1 + (M₀ : ℂ))‖ = 1 + M₀ := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  have h_eq : ‖QCalculus.basicHypergeomTerm ![0] ![0] q (((1 + M₀ : ℂ) * z)) m‖ =
      ‖TauCeti.qPochhammer q q m‖⁻¹ * (‖q‖ ^ (m.choose 2) * ((1 + M₀) ^ m * ‖z‖ ^ m)) := by
    rw [QCalculus.basicHypergeomTerm_def]
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero, TauCeti.qPochhammer_zero_left, mul_one,
      one_div, norm_mul, norm_pow, norm_inv, hM1]
    norm_num
    rw [mul_pow]
    ring
  dsimp only
  rw [h_eq, norm_mul, norm_div, norm_pow, div_eq_mul_inv, mul_comm ‖f1SubShiftCoeff a q m‖]
  calc ‖TauCeti.qPochhammer q q m‖⁻¹ * ‖f1SubShiftCoeff a q m‖ * ‖z‖ ^ m
      ≤ ‖TauCeti.qPochhammer q q m‖⁻¹ * ((1 + M₀) ^ m * ‖q‖ ^ (m.choose 2)) * ‖z‖ ^ m := by
        gcongr
    _ = ‖TauCeti.qPochhammer q q m‖⁻¹ * (‖q‖ ^ (m.choose 2) * ((1 + M₀) ^ m * ‖z‖ ^ m)) := by
        ring

lemma summable_f1SubShiftTerm {q : ℂ} (hq : ‖q‖ < 1) (a z : ℂ) :
    Summable fun m : ℕ ↦ (f1SubShiftCoeff a q m / TauCeti.qPochhammer q q m) * z ^ m := by
  obtain ⟨u, hu, hb⟩ := exists_summable_bound_f1SubShiftTerm hq z ‖a‖
  exact (hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hb a le_rfl)).of_norm

lemma exists_upperHalfPlane_cexp_eq {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    ∃ τ : ℍ, cexp (2 * π * I * (τ : ℂ)) = q := by
  set z : ℂ := Complex.log q / (2 * π * I)
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have him : 0 < z.im := by
    have hlog : Complex.log q = (Real.log ‖q‖ : ℂ) + (Complex.arg q : ℂ) * I := by
      simpa [Complex.log_re, Complex.log_im] using (Complex.re_add_im (Complex.log q)).symm
    have hzim : z.im = -Real.log ‖q‖ / (2 * π) := by
      have hz' : z = ((Complex.arg q / (2 * π) : ℝ) : ℂ) +
          ((-Real.log ‖q‖ / (2 * π) : ℝ) : ℂ) * I := by
        dsimp only [z]; rw [hlog]; push_cast
        have hI2 : I ^ 2 = -1 := I_sq
        field_simp [h2pi, Real.pi_ne_zero]; linear_combination (Real.log ‖q‖ : ℂ) * hI2
      rw [hz']
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    rw [hzim]; exact div_pos (neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hq0) hq)) (by positivity)
  refine ⟨UpperHalfPlane.mk z him, ?_⟩
  rw [UpperHalfPlane.coe_mk]; dsimp only [z]; rw [mul_div_cancel₀ _ h2pi, Complex.exp_log hq0]

lemma exists_cexp_eq {z : ℂ} (hz : z ≠ 0) : ∃ w : ℂ, cexp (2 * π * I * w) = z := by
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  refine ⟨Complex.log z / (2 * π * I), ?_⟩
  rw [mul_div_cancel₀ _ h2pi, Complex.exp_log hz]

lemma notMem_lattice_of_qThetaSeries_neg_xCoord {τ : ℍ} {u : ℂ}
    (hθ : QCalculus.qThetaSeries (qParam τ) (-xCoord u) ≠ 0) :
    u ∉ τ.periodPair.lattice := by
  intro hm
  apply hθ
  rw [qThetaSeries_neg_xCoord, (UpperHalfPlane.jacobiOddTheta_eq_zero_iff τ u).mpr hm, mul_zero]

lemma summable_norm_zpow_neg_mul_q_tri' {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0)
    {R : ℝ} (hR : 1 ≤ R) :
    Summable fun m : ℤ ↦ R ^ m.natAbs * ‖z ^ (-m) * q ^ (m * (m + 1) / 2)‖ := by
  have hterm : ∀ (c : ℝ) (hc : 0 < c) (m : ℤ),
      ‖((c : ℂ) * z) ^ (-m) * q ^ ((-m) * ((-m) - 1) / 2)‖ =
        c ^ (-m) * ‖z ^ (-m) * q ^ (m * (m + 1) / 2)‖ := fun c hc m ↦ by
    rw [show (-m) * ((-m) - 1) / 2 = m * (m + 1) / 2 by congr 1; ring, mul_zpow, mul_assoc,
      norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hc.le]
  have h1 := (QCalculus.summable_norm_qThetaSeries hq
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity : R⁻¹ ≠ 0)) hz)).comp_injective
      neg_injective
  have h2 := (QCalculus.summable_norm_qThetaSeries hq
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith : R ≠ 0)) hz)).comp_injective
      neg_injective
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) (h1.add h2)
  dsimp only [Function.comp_apply]
  rw [hterm R⁻¹ (by positivity) m, hterm R (by linarith) m, inv_zpow, zpow_neg R m, inv_inv,
    ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  cases m with
  | ofNat k =>
    simp only [Int.natAbs_natCast, Int.ofNat_eq_natCast, zpow_natCast]
    exact le_add_of_nonneg_right (inv_nonneg.mpr (pow_nonneg (by linarith) k))
  | negSucc k =>
    rw [Int.negSucc_eq, show (-((k : ℤ) + 1)).natAbs = k + 1 by omega, ← zpow_natCast R (k + 1),
      zpow_neg, inv_inv, Nat.cast_add, Nat.cast_one]
    exact le_add_of_nonneg_left (inv_nonneg.mpr (zpow_nonneg (by linarith) ((k : ℤ) + 1)))

lemma summable_appellSum_ball {x₀ x₁ q z₀ : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hx₀ : x₀ ≠ 0) (hx₁ : x₁ ≠ 0) :
    ∃ M₀ : ℕ, ∀ w ∈ Metric.ball z₀ 1,
      (∀ n : ℤ, ¬(n ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)) →
        ‖(1 + x₀ * (xCoord w)⁻¹ * q ^ n)⁻¹‖ ≤ 2) ∧
      ∃ u : ℤ → ℝ, Summable u ∧ ∀ w ∈ Metric.ball z₀ 1, ∀ n : ℤ,
        (if n ∈ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ) then 0 else
          ‖(x₁ * xCoord w) ^ (-n) * q ^ (n * (n + 1) / 2) /
            (1 + x₀ * (xCoord w)⁻¹ * q ^ n)‖) ≤ u n := by
  set B₁ : ℝ := Real.exp (2 * π * (|z₀.im| + 1))
  have hB₁_pos : 0 < B₁ := Real.exp_pos _
  have hB₁_ge : 1 ≤ B₁ := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by positivity)
  have hxCoord_bd : ∀ w ∈ Metric.ball z₀ 1,
      ‖xCoord w‖ ≤ B₁ ∧ ‖(xCoord w)⁻¹‖ ≤ B₁ := fun w hw ↦ by
    have him : |w.im| ≤ |z₀.im| + 1 := by
      have h1 : |w.im - z₀.im| ≤ ‖w - z₀‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - z₀)
      have h2 : ‖w - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have h3 := abs_sub_abs_le_abs_sub w.im z₀.im
      linarith
    have him_b : 2 * π * (-w.im) ≤ 2 * π * (|z₀.im| + 1) := by
      nlinarith [Real.pi_pos, (abs_le.mp him).1]
    have him_t : 2 * π * w.im ≤ 2 * π * (|z₀.im| + 1) := by
      nlinarith [Real.pi_pos, (abs_le.mp him).2]
    rw [xCoord_def, norm_inv, Complex.norm_exp,
      show (2 * π * I * w).re = -(2 * π * w.im) by simp [Complex.mul_re]]
    constructor
    · exact Real.exp_le_exp.mpr (by linarith)
    · rw [← Real.exp_neg]; exact Real.exp_le_exp.mpr (by linarith)
  set C₀ : ℝ := max (‖x₀‖ * B₁) (‖x₀⁻¹‖ * B₁) + 1
  have hC₀_pos : 0 < C₀ := by positivity
  have htend : Tendsto (fun m : ℕ ↦ C₀ * ‖q‖ ^ m) atTop (𝓝 (C₀ * 0)) :=
    tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by simpa using hq : ‖‖q‖‖ < 1))
  rw [mul_zero] at htend
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num)
  have hqM₀ : C₀ * ‖q‖ ^ M₀ < 1 / 2 := by
    have hM₀' := hM₀ M₀ le_rfl
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg hC₀_pos.le (pow_nonneg (norm_nonneg q) _))] at hM₀'
  let s : Finset ℤ := Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)
  have hden : ∀ w ∈ Metric.ball z₀ 1, ∀ n : ℤ, n ∉ s →
      ‖(1 + x₀ * (xCoord w)⁻¹ * q ^ n)⁻¹‖ ≤ 2 := fun w hw n hns ↦ by
    have hns' : n < -(M₀ : ℤ) ∨ (M₀ : ℤ) < n := by
      simp only [s, Finset.mem_Icc, not_and_or, not_le] at hns; exact hns
    have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
    rcases hns' with hn_neg | hn_pos
    · have hmn : M₀ ≤ (-n).natAbs := by omega
      have hqpow : ‖q ^ (-n)‖ ≤ ‖q‖ ^ M₀ := by
        rw [show (-n) = ((-n).natAbs : ℤ) by omega, zpow_natCast, norm_pow]
        exact pow_le_pow_of_le_one hqpos.le hq.le hmn
      have hinv : ‖x₀⁻¹ * xCoord w * q ^ (-n)‖ ≤ 1 / 2 := by
        rw [norm_mul, norm_mul]
        calc ‖x₀⁻¹‖ * ‖xCoord w‖ * ‖q ^ (-n)‖
            ≤ (‖x₀⁻¹‖ * B₁) * ‖q‖ ^ M₀ := by gcongr; exact (hxCoord_bd w hw).1
          _ ≤ C₀ * ‖q‖ ^ M₀ := by
              gcongr; exact (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
          _ ≤ 1 / 2 := hqM₀.le
      have hsub := norm_sub_norm_le (1 : ℂ) (-((x₀⁻¹ * xCoord w) * q ^ (-n)))
      rw [sub_neg_eq_add, norm_one, norm_neg] at hsub
      have hden_ge : 1 / 2 ≤ ‖1 + x₀⁻¹ * xCoord w * q ^ (-n)‖ := by linarith
      have hid : (1 + x₀ * (xCoord w)⁻¹ * q ^ n)⁻¹ =
          (x₀⁻¹ * xCoord w * q ^ (-n)) / (1 + x₀⁻¹ * xCoord w * q ^ (-n)) := by
        rw [zpow_neg]
        have hnz : 1 + x₀⁻¹ * xCoord w * (q ^ n)⁻¹ ≠ 0 := by
          rw [← zpow_neg]
          intro h0; rw [h0, norm_zero] at hden_ge; linarith
        field_simp [hx₀, xCoord_ne_zero w, zpow_ne_zero n hq0, hnz]; ring
      rw [hid, norm_div]
      exact (div_le_div₀ (by norm_num) hinv (by positivity) hden_ge).trans (by norm_num)
    · have hmn : M₀ ≤ n.natAbs := by omega
      have hqpow : ‖q ^ n‖ ≤ ‖q‖ ^ M₀ := by
        rw [show n = (n.natAbs : ℤ) by omega, zpow_natCast, norm_pow]
        exact pow_le_pow_of_le_one hqpos.le hq.le hmn
      have hval : ‖x₀ * (xCoord w)⁻¹ * q ^ n‖ ≤ 1 / 2 := by
        rw [norm_mul, norm_mul]
        calc ‖x₀‖ * ‖(xCoord w)⁻¹‖ * ‖q ^ n‖
            ≤ (‖x₀‖ * B₁) * ‖q‖ ^ M₀ := by gcongr; exact (hxCoord_bd w hw).2
          _ ≤ C₀ * ‖q‖ ^ M₀ := by
              gcongr; exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
          _ ≤ 1 / 2 := hqM₀.le
      have hsub := norm_sub_norm_le (1 : ℂ) (-(x₀ * (xCoord w)⁻¹ * q ^ n))
      rw [sub_neg_eq_add, norm_one, norm_neg] at hsub
      have hden_ge : 1 / 2 ≤ ‖1 + x₀ * (xCoord w)⁻¹ * q ^ n‖ := by linarith
      rw [norm_inv]
      exact (inv_le_of_inv_le₀ (by norm_num : (0 : ℝ) < 2)
        (by linarith : (2 : ℝ)⁻¹ ≤ ‖1 + x₀ * (xCoord w)⁻¹ * q ^ n‖)).trans_eq (by norm_num)
  refine ⟨M₀, fun w hw ↦ ⟨hden w hw, ?_⟩⟩
  refine ⟨fun n ↦ 2 * (B₁ ^ n.natAbs * ‖x₁ ^ (-n) * q ^ (n * (n + 1) / 2)‖),
    (summable_norm_zpow_neg_mul_q_tri' hq hx₁ hB₁_ge).mul_left 2, fun w hw n ↦ ?_⟩
  by_cases hns : n ∈ s
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hns h]; positivity
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hns, norm_div, div_eq_mul_inv,
      mul_comm _ (‖_‖⁻¹), ← norm_inv]
    have hpow : ‖(x₁ * xCoord w) ^ (-n) * q ^ (n * (n + 1) / 2)‖ ≤
        B₁ ^ n.natAbs * ‖x₁ ^ (-n) * q ^ (n * (n + 1) / 2)‖ := by
      rw [mul_zpow, mul_comm (x₁ ^ (-n)), mul_assoc, norm_mul, norm_zpow]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      cases n with
      | ofNat k =>
        simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast, zpow_neg, zpow_natCast, ← inv_pow,
          ← norm_inv]
        exact pow_le_pow_left₀ (norm_nonneg _) (hxCoord_bd w hw).2 k
      | negSucc k =>
        rw [Int.negSucc_eq, neg_neg, show (-((k : ℤ) + 1)).natAbs = k + 1 by omega,
          ← Nat.cast_add_one, zpow_natCast]
        exact pow_le_pow_left₀ (norm_nonneg _) (hxCoord_bd w hw).1 (k + 1)
    exact mul_le_mul (hden w hw n hns) hpow (norm_nonneg _) (by norm_num)

lemma tsum_eq_sum_add_tsum_ite (s : Finset ℤ) (f : ℤ → ℂ) (hf : Summable f) :
    (∑' n : ℤ, f n) = (∑ n ∈ s, f n) + ∑' n : ℤ, (if n ∈ s then 0 else f n) := by
  have h1 : Summable fun n : ℤ ↦ if n ∈ s then f n else 0 :=
    summable_of_ne_finset_zero (s := s) fun n hn ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hn
  have h2 : Summable fun n : ℤ ↦ if n ∈ s then 0 else f n :=
    (hf.sub h1).congr fun n ↦ by by_cases h : n ∈ s <;> simp [h]
  have hs : (∑' n : ℤ, if n ∈ s then f n else 0) = ∑ n ∈ s, f n := by
    rw [tsum_eq_sum fun n hn ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    exact Finset.sum_congr rfl fun n hn ↦ ite_eq_left_iff.mpr fun h ↦ absurd hn h
  rw [← hs, ← h1.tsum_add h2]
  exact tsum_congr fun n ↦ by by_cases h : n ∈ s <;> simp [h]


end

end Papers.arxiv_2503_11955
