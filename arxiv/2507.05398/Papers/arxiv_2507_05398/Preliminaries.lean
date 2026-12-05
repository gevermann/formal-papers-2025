module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: M. H. M. Rashid, "Certain Upper Bounds on
the A-Numerical Radius of Operators in Semi-Hilbertian Spaces and Their Applications",
arXiv:2507.05398 (v1), https://arxiv.org/abs/2507.05398v1. Original paper copyright (c) 2025
M. H. M. Rashid, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See Papers/arxiv_2507_05398/README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.SemiHilbert

import PaperLib.Analysis.InnerProductSpace.HolderMcCarthy

/-!
# Preliminaries and Complementary Results

This module formalizes the preliminary vector and operator inequalities for positive operators
`0 ≤ A` on semi-Hilbertian spaces from Section 1 and Section 2 of M. H. M. Rashid,
*Certain Upper Bounds on the A-Numerical Radius of Operators in Semi-Hilbertian Spaces and Their
Applications* (`arXiv:2507.05398v1`).

Given `0 ≤ A`, `A.deformedInner x y = ⟪x, A y⟫_𝕜` and `A.deformedNorm x = √(re ⟪x, A x⟫_𝕜)` satisfy
conjugate symmetry (`conj (A.deformedInner x y) = A.deformedInner y x`), so `‖A.deformedInner x y‖`
and `A.deformedNorm x` agree identically with `|⟨x, y⟩_A|` and `‖x‖_A` in the source paper. We prove
the semi-Hilbertian Buzano inequality, its convex and `r`-power interpolations, the two-parameter
`(α, β)` squared and `2r`-power refinements (together with the sharp `α = 0, β = 0` specialization
and a counterexample to the printed coefficient `2` in Remark 2.5), the mixed `A`-adjoint
Cauchy--Schwarz inequality, the `max`-type and Euclidean-norm sum inequalities for
`‖A.deformedInner a e‖ + ‖A.deformedInner e b‖`, the `A`-numerical radius equivalence `(IN-1)` and
power inequality `(IN-2)`, and the semi-Hilbertian Hölder--McCarthy inequalities via
`EnergySpace A`.

## Main declarations

* `Papers.arxiv_2507_05398.norm_deformedInner_mul_le_half`
* `Papers.arxiv_2507_05398.norm_deformedInner_mul_le_convex`
* `Papers.arxiv_2507_05398.norm_deformedInner_mul_rpow_le`
* `Papers.arxiv_2507_05398.sq_norm_deformedInner_mul_le`
* `Papers.arxiv_2507_05398.sq_norm_deformedInner_mul_le_zero_zero`
* `Papers.arxiv_2507_05398.exists_counterexample_remark25_coeff_two`
* `Papers.arxiv_2507_05398.norm_deformedInner_mul_two_mul_rpow_le`
* `Papers.arxiv_2507_05398.norm_deformedInner_mul_two_mul_rpow_le_pure`
* `Papers.arxiv_2507_05398.norm_deformedInner_mul_two_mul_rpow_le_mixed`
* `Papers.arxiv_2507_05398.sq_norm_deformedInner_apply_le_sqrt`
* `Papers.arxiv_2507_05398.sq_norm_deformedInner_add_sq_le_max`
* `Papers.arxiv_2507_05398.norm_deformedInner_add_le_sqrt_max`
* `Papers.arxiv_2507_05398.sq_norm_deformedInner_add_le_sqrt_add_convex`
* `Papers.arxiv_2507_05398.half_deformedOpSeminorm_le_semiNumericalRadius`
* `Papers.arxiv_2507_05398.semiNumericalRadius_le_deformedOpSeminorm`
* `Papers.arxiv_2507_05398.semiNumericalRadius_pow_le`
* `Papers.arxiv_2507_05398.re_deformedInner_rpow_le_semiInduced`
* `Papers.arxiv_2507_05398.re_deformedInner_pow_le`

## Source correspondence

Cites `arXiv:2507.05398v1` (`MOHD-2.tex`, Section 1 and Section 2):
* Section 1, eq. `(IN-1)`:
  `Papers.arxiv_2507_05398.half_deformedOpSeminorm_le_semiNumericalRadius` and
  `Papers.arxiv_2507_05398.semiNumericalRadius_le_deformedOpSeminorm` (recalled from
  `PaperLib.Analysis.InnerProductSpace.SemiHilbert`).
* Section 1, eq. `(IN-2)`: `Papers.arxiv_2507_05398.semiNumericalRadius_pow_le`, together with
  the semi-Hilbertian Hölder--McCarthy bridges
  `Papers.arxiv_2507_05398.re_deformedInner_rpow_le_semiInduced` and
  `Papers.arxiv_2507_05398.re_deformedInner_pow_le`.
* Lemma 2.1 (`KR0`, `max2`): `Papers.arxiv_2507_05398.norm_deformedInner_mul_le_half`.
* Lemma 2.2 (`Lemma3.18`, eq. `MD1`): `Papers.arxiv_2507_05398.norm_deformedInner_mul_le_convex`.
* Lemma 2.3 (`Lemma3.19`, eq. `MD2`): `Papers.arxiv_2507_05398.norm_deformedInner_mul_rpow_le`.
* Lemma 2.4 (`Lemma2.4`, eq. `eq:main_inequality`):
  `Papers.arxiv_2507_05398.sq_norm_deformedInner_mul_le`.
* Remark 2.5 (`MOHD-2.tex:340-346`):
  `Papers.arxiv_2507_05398.sq_norm_deformedInner_mul_le_zero_zero` (sharp `α = 0, β = 0`
  specialization) and `Papers.arxiv_2507_05398.exists_counterexample_remark25_coeff_two`
  (counterexample refuting the printed coefficient `2`).
* Corollary 2.6 (`COLLORY-ONE`):
  `Papers.arxiv_2507_05398.norm_deformedInner_mul_two_mul_rpow_le`.
* Lemma 2.7 (`Lemma2.5`, eq. `Major-1`):
  `Papers.arxiv_2507_05398.norm_deformedInner_mul_two_mul_rpow_le_pure`.
* Corollary 2.9 (`Corollary2.7`):
  `Papers.arxiv_2507_05398.norm_deformedInner_mul_two_mul_rpow_le_mixed`.
* Lemma 2.10 (unlabelled lemma in Section 2):
  `Papers.arxiv_2507_05398.sq_norm_deformedInner_apply_le_sqrt`.
* Section 2, eq. `(max1)` and Lemma 2.11 (`Qadri1`, eq. `Result1`):
  `Papers.arxiv_2507_05398.sq_norm_deformedInner_add_sq_le_max`,
  `Papers.arxiv_2507_05398.norm_deformedInner_add_le_sqrt_max`.
* Lemma 2.12 (`Comb1`, eq. `COmb-A1`):
  `Papers.arxiv_2507_05398.sq_norm_deformedInner_add_le_sqrt_add_convex`.

## Formalization Notes

* **Remark 2.5 (`MOHD-2.tex:340-346`, `arXiv:2507.05398v1`)**: Setting `α = 0` and `β = 0` in
  Lemma 2.4 (`eq:main_inequality`) yields coefficient
  `(1 - 0) * (2 + (1 + 0) * (1 + 2 * 0)) / (1 + 0) = 3` on
  `‖A.deformedInner a b‖ * A.deformedNorm a * A.deformedNorm b` (formalized in
  `Papers.arxiv_2507_05398.sq_norm_deformedInner_mul_le_zero_zero`), rather than the printed
  coefficient `2`. For `A = 1` and `a = b = e = EuclideanSpace.single 0 1` on
  `EuclideanSpace ℂ (Fin 2)`, the left-hand side equals `1` while the Remark 2.5 right-hand side
  with coefficient `2` equals `3 / 4 < 1` (formalized in
  `Papers.arxiv_2507_05398.exists_counterexample_remark25_coeff_two`).
-/

public section

namespace Papers.arxiv_2507_05398

open ContinuousLinearMap
open scoped ComplexConjugate InnerProductSpace

/-! ### Scalar Convexity Helper -/

private lemma rpow_le_convex_comb {z x y w₁ w₂ r : ℝ} (hz : 0 ≤ z) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) (hr : 1 ≤ r)
    (hle : z ≤ w₁ * x + w₂ * y) :
    z ^ r ≤ w₁ * x ^ r + w₂ * y ^ r :=
  (Real.rpow_le_rpow hz hle (zero_le_one.trans hr)).trans
    ((convexOn_rpow hr).2 hx hy hw₁ hw₂ hw)

/-! ### Semi-Hilbertian Vector Inequalities -/

section VectorInequalities

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma deformedInner_self_eq_ofReal_sq {A : H →L[𝕜] H} (hA : 0 ≤ A) (x : H) :
    A.deformedInner x x = ((A.deformedNorm x ^ 2 : ℝ) : 𝕜) := by
  have hconj : (RCLike.re (A.deformedInner x x) : 𝕜) = A.deformedInner x x :=
    RCLike.conj_eq_iff_re.mp (deformedInner_conj hA x x)
  rw [sq_deformedNorm hA x, ← deformedInner_apply, hconj]

private lemma norm_deformedInner_self {A : H →L[𝕜] H} (hA : 0 ≤ A) (x : H) :
    ‖A.deformedInner x x‖ = A.deformedNorm x ^ 2 := by
  rw [deformedInner_self_eq_ofReal_sq hA x, RCLike.norm_ofReal,
    abs_of_nonneg (sq_nonneg (A.deformedNorm x))]

private lemma norm_deformedInner_comm {A : H →L[𝕜] H} (hA : 0 ≤ A) (x y : H) :
    ‖A.deformedInner x y‖ = ‖A.deformedInner y x‖ := by
  rw [← deformedInner_conj hA y x, RCLike.norm_conj]

private lemma re_deformedInner_comm {A : H →L[𝕜] H} (hA : 0 ≤ A) (x y : H) :
    RCLike.re (A.deformedInner x y) = RCLike.re (A.deformedInner y x) := by
  rw [← deformedInner_conj hA y x, RCLike.conj_re]

/-- **Semi-Hilbertian Buzano inequality**: for a positive operator `0 ≤ A`, any vectors `x, y : H`,
and any `A`-unit vector `z` (`A.deformedNorm z = 1`), `‖A.deformedInner x z * A.deformedInner z y‖`
is bounded above by `(1 / 2) * (A.deformedNorm x * A.deformedNorm y + ‖A.deformedInner x y‖)`. -/
theorem norm_deformedInner_mul_le_half {A : H →L[𝕜] H} (hA : 0 ≤ A) (x y : H) {z : H}
    (hz : A.deformedNorm z = 1) :
    ‖A.deformedInner x z * A.deformedInner z y‖ ≤
      (1 / 2) * (A.deformedNorm x * A.deformedNorm y + ‖A.deformedInner x y‖) := by
  set c : 𝕜 := 2 * A.deformedInner z x
  set v : H := x - c • z
  have hzz : ⟪z, A z⟫_𝕜 = 1 := by
    rw [← deformedInner_apply, deformedInner_self_eq_ofReal_sq hA z, hz, one_pow, RCLike.ofReal_one]
  have hvv : ⟪v, A v⟫_𝕜 = ⟪x, A x⟫_𝕜 := by
    have hzx : ⟪x, A z⟫_𝕜 = conj ⟪z, A x⟫_𝕜 := by
      rw [← deformedInner_apply, ← deformedInner_apply, deformedInner_conj hA z x]
    dsimp only [v, c]
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, hzz, hzx, deformedInner_apply, map_mul, map_ofNat, mul_one]
    ring
  have hv_norm : A.deformedNorm v = A.deformedNorm x := by
    rw [deformedNorm_def, deformedNorm_def, deformedInner_apply, deformedInner_apply, hvv]
  have hdiff : A.deformedInner x y - A.deformedInner v y =
      2 * (A.deformedInner x z * A.deformedInner z y) := by
    have hconj : conj (A.deformedInner z x) = A.deformedInner x z := deformedInner_conj hA z x
    rw [deformedInner_apply, deformedInner_apply, ← inner_sub_left,
      show x - v = c • z by simp [v], inner_smul_left]
    dsimp only [c]
    rw [map_mul, map_ofNat, hconj, ← deformedInner_apply, mul_assoc]
  have htwo : 2 * ‖A.deformedInner x z * A.deformedInner z y‖ ≤
      A.deformedNorm x * A.deformedNorm y + ‖A.deformedInner x y‖ := by
    calc 2 * ‖A.deformedInner x z * A.deformedInner z y‖
        = ‖(2 : 𝕜) * (A.deformedInner x z * A.deformedInner z y)‖ := by simp
      _ = ‖A.deformedInner x y - A.deformedInner v y‖ := by rw [← hdiff]
      _ ≤ ‖A.deformedInner x y‖ + ‖A.deformedInner v y‖ := norm_sub_le _ _
      _ ≤ ‖A.deformedInner x y‖ + A.deformedNorm v * A.deformedNorm y := by
        gcongr
        exact norm_deformedInner_le hA v y
      _ = A.deformedNorm x * A.deformedNorm y + ‖A.deformedInner x y‖ := by
        rw [hv_norm, add_comm]
  linarith

/-- Convex interpolation between Cauchy--Schwarz and Buzano's inequality for `0 ≤ A`, an `A`-unit
vector `e`, and parameter `α ∈ [0, 1]`. -/
theorem norm_deformedInner_mul_le_convex {A : H →L[𝕜] H} (hA : 0 ≤ A) (a b : H) {e : H}
    (he : A.deformedNorm e = 1) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ‖A.deformedInner a e * A.deformedInner e b‖ ≤
      ((1 + α) / 2) * A.deformedNorm a * A.deformedNorm b +
        ((1 - α) / 2) * ‖A.deformedInner a b‖ := by
  have hcs : ‖A.deformedInner a e * A.deformedInner e b‖ ≤
      A.deformedNorm a * A.deformedNorm b := by
    rw [norm_mul]
    calc ‖A.deformedInner a e‖ * ‖A.deformedInner e b‖
        ≤ (A.deformedNorm a * A.deformedNorm e) * (A.deformedNorm e * A.deformedNorm b) :=
          mul_le_mul (norm_deformedInner_le hA a e) (norm_deformedInner_le hA e b)
            (norm_nonneg _) (mul_nonneg (deformedNorm_nonneg A a) (deformedNorm_nonneg A e))
      _ = A.deformedNorm a * A.deformedNorm b := by rw [he, mul_one, one_mul]
  have hbuz := norm_deformedInner_mul_le_half hA a b he
  nlinarith [hα.1, hα.2]

/-- Power-convexity extension of `norm_deformedInner_mul_le_convex` for `0 ≤ A`,
`A.deformedNorm e = 1`, `α ∈ [0, 1]`, and real exponent `1 ≤ r`. -/
theorem norm_deformedInner_mul_rpow_le {A : H →L[𝕜] H} (hA : 0 ≤ A) (a b : H) {e : H}
    (he : A.deformedNorm e = 1) {α r : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hr : 1 ≤ r) :
    ‖A.deformedInner a e * A.deformedInner e b‖ ^ r ≤
      ((1 + α) / 2) * A.deformedNorm a ^ r * A.deformedNorm b ^ r +
        ((1 - α) / 2) * ‖A.deformedInner a b‖ ^ r := by
  have hconv := rpow_le_convex_comb (w₁ := (1 + α) / 2) (w₂ := (1 - α) / 2) (norm_nonneg _)
    (mul_nonneg (deformedNorm_nonneg A a) (deformedNorm_nonneg A b)) (norm_nonneg _)
    (by linarith [hα.1]) (by linarith [hα.2]) (by ring) hr
    (by simpa only [mul_assoc] using norm_deformedInner_mul_le_convex hA a b he hα)
  rwa [Real.mul_rpow (deformedNorm_nonneg A a) (deformedNorm_nonneg A b), ← mul_assoc] at hconv

/-- Two-parameter `(α, β)` squared Buzano refinement for `0 ≤ A`, `A.deformedNorm e = 1`,
`α ∈ [0, 1]`, and `0 ≤ β`. -/
theorem sq_norm_deformedInner_mul_le {A : H →L[𝕜] H} (hA : 0 ≤ A) (a b : H) {e : H}
    (he : A.deformedNorm e = 1) {α β : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : 0 ≤ β) :
    ‖A.deformedInner a e * A.deformedInner e b‖ ^ 2 ≤
      (1 / 4) * (((2 * β + 1) * (1 + α ^ 2) + 2 * α) / (1 + β) *
          A.deformedNorm a ^ 2 * A.deformedNorm b ^ 2 +
        (1 - α) * (2 + (1 + α) * (1 + 2 * β)) / (1 + β) *
          A.deformedNorm a * A.deformedNorm b * ‖A.deformedInner a b‖) := by
  set N : ℝ := A.deformedNorm a * A.deformedNorm b
  set M : ℝ := ‖A.deformedInner a b‖
  have hN : 0 ≤ N := mul_nonneg (deformedNorm_nonneg A a) (deformedNorm_nonneg A b)
  have hM : 0 ≤ M := norm_nonneg _
  have hMN : M ≤ N := norm_deformedInner_le hA a b
  have hbase : ‖A.deformedInner a e * A.deformedInner e b‖ ^ 2 ≤
      (((1 + α) / 2) * N + ((1 - α) / 2) * M) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      (by simpa only [N, M, mul_assoc] using norm_deformedInner_mul_le_convex hA a b he hα) 2
  refine hbase.trans ?_
  have hβ1 : 0 < 1 + β := by linarith
  have hdiff : 0 ≤ (1 / 4) * (((2 * β + 1) * (1 + α ^ 2) + 2 * α) / (1 + β) *
        A.deformedNorm a ^ 2 * A.deformedNorm b ^ 2 +
      (1 - α) * (2 + (1 + α) * (1 + 2 * β)) / (1 + β) *
        A.deformedNorm a * A.deformedNorm b * ‖A.deformedInner a b‖) -
      (((1 + α) / 2) * N + ((1 - α) / 2) * M) ^ 2 := by
    have hident : (1 / 4) * (((2 * β + 1) * (1 + α ^ 2) + 2 * α) / (1 + β) *
          A.deformedNorm a ^ 2 * A.deformedNorm b ^ 2 +
        (1 - α) * (2 + (1 + α) * (1 + 2 * β)) / (1 + β) *
          A.deformedNorm a * A.deformedNorm b * ‖A.deformedInner a b‖) -
        (((1 + α) / 2) * N + ((1 - α) / 2) * M) ^ 2 =
        (1 - α) ^ 2 * (N - M) * (β * N + (1 + β) * M) / (4 * (1 + β)) := by
      dsimp only [N, M]
      field_simp [hβ1.ne']
      ring
    rw [hident]
    have hsub : 0 ≤ N - M := sub_nonneg.mpr hMN
    positivity
  linarith

/-- True `α = 0, β = 0` specialization of `sq_norm_deformedInner_mul_le` (correcting Remark 2.5):
for `0 ≤ A` and `A.deformedNorm e = 1`, `‖A.deformedInner a e * A.deformedInner e b‖ ^ 2` is
bounded above by `(1 / 4) * (A.deformedNorm a ^ 2 * A.deformedNorm b ^ 2 +
3 * A.deformedNorm a * A.deformedNorm b * ‖A.deformedInner a b‖)`. -/
theorem sq_norm_deformedInner_mul_le_zero_zero {A : H →L[𝕜] H} (hA : 0 ≤ A) (a b : H) {e : H}
    (he : A.deformedNorm e = 1) :
    ‖A.deformedInner a e * A.deformedInner e b‖ ^ 2 ≤
      (1 / 4) * (A.deformedNorm a ^ 2 * A.deformedNorm b ^ 2 +
        3 * A.deformedNorm a * A.deformedNorm b * ‖A.deformedInner a b‖) := by
  have h := sq_norm_deformedInner_mul_le hA a b he (α := 0) (β := 0) ⟨le_rfl, zero_le_one⟩ le_rfl
  have hc1 : ((2 * (0 : ℝ) + 1) * (1 + (0 : ℝ) ^ 2) + 2 * 0) / (1 + 0) = 1 := by norm_num
  have hc2 : (1 - (0 : ℝ)) * (2 + (1 + 0) * (1 + 2 * 0)) / (1 + 0) = 3 := by norm_num
  rw [hc1, hc2, one_mul] at h
  exact h

/-- Two-parameter `(α, β)` power refinement of `sq_norm_deformedInner_mul_le` for `0 ≤ A`,
`A.deformedNorm e = 1`, `α ∈ [0, 1]`, `1 ≤ r`, and `0 ≤ β`. -/
theorem norm_deformedInner_mul_two_mul_rpow_le {A : H →L[𝕜] H} (hA : 0 ≤ A) (a b : H) {e : H}
    (he : A.deformedNorm e = 1) {α r β : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hr : 1 ≤ r)
    (hβ : 0 ≤ β) :
    ‖A.deformedInner a e * A.deformedInner e b‖ ^ (2 * r) ≤
      (1 / 4) * (((2 * β + 1) * (1 + α ^ 2) + 2 * α) / (1 + β) *
          A.deformedNorm a ^ (2 * r) * A.deformedNorm b ^ (2 * r) +
        (1 - α) * (2 + (1 + α) * (1 + 2 * β)) / (1 + β) *
          A.deformedNorm a ^ r * A.deformedNorm b ^ r * ‖A.deformedInner a b‖ ^ r) := by
  have hβ1 : 0 < 1 + β := by linarith
  set w₁ : ℝ := ((2 * β + 1) * (1 + α ^ 2) + 2 * α) / (4 * (1 + β))
  set w₂ : ℝ := (1 - α) * (2 + (1 + α) * (1 + 2 * β)) / (4 * (1 + β))
  have hw₁ : 0 ≤ w₁ := by dsimp only [w₁]; have := hα.1; positivity
  have hw₂ : 0 ≤ w₂ := by
    dsimp only [w₂]
    have h1 : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
    have h2 : 0 ≤ 1 + α := by linarith [hα.1]
    positivity
  have hw : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; field_simp [hβ1.ne']; ring
  set x : ℝ := A.deformedNorm a ^ 2 * A.deformedNorm b ^ 2
  set y : ℝ := A.deformedNorm a * A.deformedNorm b * ‖A.deformedInner a b‖
  have hle : ‖A.deformedInner a e * A.deformedInner e b‖ ^ 2 ≤ w₁ * x + w₂ * y := by
    refine (sq_norm_deformedInner_mul_le hA a b he hα hβ).trans_eq ?_
    dsimp only [w₁, w₂, x, y]
    field_simp [hβ1.ne']
  have hconv := rpow_le_convex_comb (sq_nonneg _) (by dsimp only [x]; positivity)
    (mul_nonneg (mul_nonneg (deformedNorm_nonneg A a) (deformedNorm_nonneg A b)) (norm_nonneg _))
    hw₁ hw₂ hw hr hle
  have hlhs : (‖A.deformedInner a e * A.deformedInner e b‖ ^ 2) ^ r =
      ‖A.deformedInner a e * A.deformedInner e b‖ ^ (2 * r) := by
    rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
  have hx_rpow : x ^ r = A.deformedNorm a ^ (2 * r) * A.deformedNorm b ^ (2 * r) := by
    dsimp only [x]
    rw [Real.mul_rpow (sq_nonneg _) (sq_nonneg _), ← Real.rpow_two, ← Real.rpow_two,
      ← Real.rpow_mul (deformedNorm_nonneg A a), ← Real.rpow_mul (deformedNorm_nonneg A b)]
  have hy_rpow : y ^ r =
      A.deformedNorm a ^ r * A.deformedNorm b ^ r * ‖A.deformedInner a b‖ ^ r := by
    dsimp only [y]
    rw [Real.mul_rpow (mul_nonneg (deformedNorm_nonneg A a) (deformedNorm_nonneg A b))
        (norm_nonneg _),
      Real.mul_rpow (deformedNorm_nonneg A a) (deformedNorm_nonneg A b)]
  rw [hlhs, hx_rpow, hy_rpow] at hconv
  refine hconv.trans_eq ?_
  dsimp only [w₁, w₂]
  field_simp [hβ1.ne']

/-- Two-parameter `(α, β)` pure `2r`-power Buzano bound for `0 ≤ A`, `A.deformedNorm e = 1`,
`α ∈ [0, 1]`, `1 ≤ r`, and `0 ≤ β`. -/
theorem norm_deformedInner_mul_two_mul_rpow_le_pure {A : H →L[𝕜] H} (hA : 0 ≤ A) (a b : H)
    {e : H} (he : A.deformedNorm e = 1) {α r β : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hr : 1 ≤ r)
    (hβ : 0 ≤ β) :
    ‖A.deformedInner a e * A.deformedInner e b‖ ^ (2 * r) ≤
      ((1 + α + 2 * β) / (2 * (1 + β))) * A.deformedNorm a ^ (2 * r) *
          A.deformedNorm b ^ (2 * r) +
        ((1 - α) / (2 * (1 + β))) * ‖A.deformedInner a b‖ ^ (2 * r) := by
  have h2r : 1 ≤ 2 * r := by linarith
  have hbase := norm_deformedInner_mul_rpow_le hA a b he hα h2r
  set U : ℝ := A.deformedNorm a ^ (2 * r) * A.deformedNorm b ^ (2 * r)
  set V : ℝ := ‖A.deformedInner a b‖ ^ (2 * r)
  have hVU : V ≤ U := by
    dsimp only [U, V]
    rw [← Real.mul_rpow (deformedNorm_nonneg A a) (deformedNorm_nonneg A b)]
    exact Real.rpow_le_rpow (norm_nonneg _) (norm_deformedInner_le hA a b) (by positivity)
  have hβ1 : 0 < 1 + β := by linarith
  have hdiff : 0 ≤ ((1 + α + 2 * β) / (2 * (1 + β))) * U +
      ((1 - α) / (2 * (1 + β))) * V - (((1 + α) / 2) * U + ((1 - α) / 2) * V) := by
    have hident : ((1 + α + 2 * β) / (2 * (1 + β))) * U +
        ((1 - α) / (2 * (1 + β))) * V - (((1 + α) / 2) * U + ((1 - α) / 2) * V) =
        β * (1 - α) * (U - V) / (2 * (1 + β)) := by
      field_simp [hβ1.ne']
      ring
    rw [hident]
    have h1 : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
    have h2 : 0 ≤ U - V := sub_nonneg.mpr hVU
    positivity
  dsimp only [U, V] at hdiff
  linarith

/-- Two-parameter `(α, β)` mixed `r`-power Buzano bound for `0 ≤ A`, `A.deformedNorm e = 1`,
`α ∈ [0, 1]`, `1 ≤ r`, and `0 ≤ β`. -/
theorem norm_deformedInner_mul_two_mul_rpow_le_mixed {A : H →L[𝕜] H} (hA : 0 ≤ A) (a b : H)
    {e : H} (he : A.deformedNorm e = 1) {α r β : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hr : 1 ≤ r)
    (hβ : 0 ≤ β) :
    ‖A.deformedInner a e * A.deformedInner e b‖ ^ (2 * r) ≤
      ((1 + α + 2 * β) / (2 * (1 + β))) * A.deformedNorm a ^ (2 * r) *
          A.deformedNorm b ^ (2 * r) +
        ((1 - α) / (2 * (1 + β))) * ‖A.deformedInner a b‖ ^ r *
          A.deformedNorm a ^ r * A.deformedNorm b ^ r := by
  refine (norm_deformedInner_mul_two_mul_rpow_le_pure hA a b he hα hr hβ).trans ?_
  have hr₀ : 0 ≤ r := zero_le_one.trans hr
  have hcs_r : ‖A.deformedInner a b‖ ^ r ≤ A.deformedNorm a ^ r * A.deformedNorm b ^ r := by
    rw [← Real.mul_rpow (deformedNorm_nonneg A a) (deformedNorm_nonneg A b)]
    exact Real.rpow_le_rpow (norm_nonneg _) (norm_deformedInner_le hA a b) hr₀
  have hpow : ‖A.deformedInner a b‖ ^ (2 * r) ≤
      ‖A.deformedInner a b‖ ^ r * (A.deformedNorm a ^ r * A.deformedNorm b ^ r) := by
    have h2 : ‖A.deformedInner a b‖ ^ (2 * r) =
        ‖A.deformedInner a b‖ ^ r * ‖A.deformedInner a b‖ ^ r := by
      rw [← Real.rpow_add' (norm_nonneg _) (by linarith), two_mul]
    rw [h2]
    exact mul_le_mul_of_nonneg_left hcs_r (Real.rpow_nonneg (norm_nonneg _) r)
  have hcoef : 0 ≤ (1 - α) / (2 * (1 + β)) :=
    div_nonneg (sub_nonneg.mpr hα.2) (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hpow hcoef
  linarith

private lemma sq_add_sq_norm_deformedInner_le {A : H →L[𝕜] H} (hA : 0 ≤ A) (x y z : H) :
    (‖A.deformedInner x z‖ ^ 2 + ‖A.deformedInner y z‖ ^ 2) ^ 2 ≤
      A.deformedNorm z ^ 2 *
        (‖A.deformedInner x z‖ ^ 2 * A.deformedNorm x ^ 2 +
          ‖A.deformedInner y z‖ ^ 2 * A.deformedNorm y ^ 2 +
          2 * ‖A.deformedInner x z‖ * ‖A.deformedInner y z‖ * ‖A.deformedInner x y‖) := by
  set cx : 𝕜 := A.deformedInner x z
  set cy : 𝕜 := A.deformedInner y z
  set u : H := cx • x + cy • y
  have hzu : ⟪z, A u⟫_𝕜 = ((‖cx‖ ^ 2 + ‖cy‖ ^ 2 : ℝ) : 𝕜) := by
    have hzx : ⟪z, A x⟫_𝕜 = conj cx := (deformedInner_conj hA x z).symm
    have hzy : ⟪z, A y⟫_𝕜 = conj cy := (deformedInner_conj hA y z).symm
    dsimp only [u]
    rw [map_add, map_smul, map_smul, inner_add_right, inner_smul_right, inner_smul_right,
      hzx, hzy, mul_comm cx, mul_comm cy, RCLike.conj_mul, RCLike.conj_mul,
      ← RCLike.ofReal_pow, ← RCLike.ofReal_pow, RCLike.ofReal_add]
  have hlhs : (‖cx‖ ^ 2 + ‖cy‖ ^ 2) ^ 2 ≤
      A.deformedNorm z ^ 2 * RCLike.re ⟪u, A u⟫_𝕜 := by
    have hcs := sq_norm_deformedInner_le hA z u
    rw [hzu, RCLike.norm_ofReal, abs_of_nonneg (by positivity), ← sq_deformedNorm hA z] at hcs
    exact hcs
  have huu : RCLike.re ⟪u, A u⟫_𝕜 ≤
      ‖cx‖ ^ 2 * A.deformedNorm x ^ 2 + ‖cy‖ ^ 2 * A.deformedNorm y ^ 2 +
        2 * ‖cx‖ * ‖cy‖ * ‖A.deformedInner x y‖ := by
    have hxx : RCLike.re (cx * (conj cx * ⟪x, A x⟫_𝕜)) = ‖cx‖ ^ 2 * A.deformedNorm x ^ 2 := by
      rw [← mul_assoc, mul_comm cx, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.re_ofReal_mul,
        sq_deformedNorm hA x]
    have hyy : RCLike.re (cy * (conj cy * ⟪y, A y⟫_𝕜)) = ‖cy‖ ^ 2 * A.deformedNorm y ^ 2 := by
      rw [← mul_assoc, mul_comm cy, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.re_ofReal_mul,
        sq_deformedNorm hA y]
    have hyx : cx * (conj cy * ⟪y, A x⟫_𝕜) = conj (cy * (conj cx * ⟪x, A y⟫_𝕜)) := by
      have hsymm : ⟪y, A x⟫_𝕜 = conj ⟪x, A y⟫_𝕜 := by
        rw [← deformedInner_apply, ← deformedInner_apply, ← deformedInner_conj hA x y]
      rw [hsymm, map_mul, map_mul, RCLike.conj_conj]; ring
    have hxy : RCLike.re (cy * (conj cx * ⟪x, A y⟫_𝕜)) ≤
        ‖cx‖ * ‖cy‖ * ‖A.deformedInner x y‖ := by
      calc RCLike.re (cy * (conj cx * ⟪x, A y⟫_𝕜))
          ≤ ‖cy * (conj cx * ⟪x, A y⟫_𝕜)‖ := RCLike.re_le_norm _
        _ = ‖cx‖ * ‖cy‖ * ‖A.deformedInner x y‖ := by
          rw [norm_mul, norm_mul, RCLike.norm_conj, ← deformedInner_apply]; ring
    dsimp only [u]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, mul_add]
    rw [hxx, hyy, hyx, RCLike.conj_re]
    linarith
  exact hlhs.trans (mul_le_mul_of_nonneg_left huu (sq_nonneg _))

/-- Sum-of-squares `max` inequality for `A.deformedInner` when `0 ≤ A`: for all `x, y, z : H`,
`‖A.deformedInner x z‖ ^ 2 + ‖A.deformedInner y z‖ ^ 2` is bounded above by the product of
`A.deformedNorm z ^ 2` and
`max (A.deformedNorm x ^ 2) (A.deformedNorm y ^ 2) + ‖A.deformedInner x y‖`. -/
theorem sq_norm_deformedInner_add_sq_le_max {A : H →L[𝕜] H} (hA : 0 ≤ A) (x y z : H) :
    ‖A.deformedInner x z‖ ^ 2 + ‖A.deformedInner y z‖ ^ 2 ≤
      A.deformedNorm z ^ 2 * (max (A.deformedNorm x ^ 2) (A.deformedNorm y ^ 2) +
        ‖A.deformedInner x y‖) := by
  set s : ℝ := ‖A.deformedInner x z‖
  set t : ℝ := ‖A.deformedInner y z‖
  set M : ℝ := max (A.deformedNorm x ^ 2) (A.deformedNorm y ^ 2)
  have hbase := sq_add_sq_norm_deformedInner_le hA x y z
  have hstep : s ^ 2 * A.deformedNorm x ^ 2 + t ^ 2 * A.deformedNorm y ^ 2 +
      2 * s * t * ‖A.deformedInner x y‖ ≤ (s ^ 2 + t ^ 2) * (M + ‖A.deformedInner x y‖) := by
    have hxM : s ^ 2 * A.deformedNorm x ^ 2 ≤ s ^ 2 * M :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg s)
    have hyM : t ^ 2 * A.deformedNorm y ^ 2 ≤ t ^ 2 * M :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg t)
    have h2st : 2 * s * t * ‖A.deformedInner x y‖ ≤ (s ^ 2 + t ^ 2) * ‖A.deformedInner x y‖ :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (s - t)]) (norm_nonneg _)
    linarith
  have hsq : (s ^ 2 + t ^ 2) ^ 2 ≤
      (s ^ 2 + t ^ 2) * (A.deformedNorm z ^ 2 * (M + ‖A.deformedInner x y‖)) := by
    calc (s ^ 2 + t ^ 2) ^ 2
        ≤ A.deformedNorm z ^ 2 * (s ^ 2 * A.deformedNorm x ^ 2 + t ^ 2 * A.deformedNorm y ^ 2 +
            2 * s * t * ‖A.deformedInner x y‖) := hbase
      _ ≤ A.deformedNorm z ^ 2 * ((s ^ 2 + t ^ 2) * (M + ‖A.deformedInner x y‖)) :=
          mul_le_mul_of_nonneg_left hstep (sq_nonneg _)
      _ = (s ^ 2 + t ^ 2) * (A.deformedNorm z ^ 2 * (M + ‖A.deformedInner x y‖)) := by ring
  rcases (add_nonneg (sq_nonneg s) (sq_nonneg t)).eq_or_lt with h0 | hpos
  · rw [← h0]
    have hM : 0 ≤ M := le_trans (sq_nonneg _) (le_max_left _ _)
    positivity
  · exact le_of_mul_le_mul_left (by simpa only [sq] using hsq) hpos

/-- Square-root `max` upper bound on `‖A.deformedInner a e‖ + ‖A.deformedInner e b‖` for `0 ≤ A`
and an `A`-unit vector `e`. -/
theorem norm_deformedInner_add_le_sqrt_max {A : H →L[𝕜] H} (hA : 0 ≤ A) (a b : H) {e : H}
    (he : A.deformedNorm e = 1) :
    ‖A.deformedInner a e‖ + ‖A.deformedInner e b‖ ≤
      Real.sqrt ((A.deformedNorm a + A.deformedNorm b) *
        max (A.deformedNorm a) (A.deformedNorm b) + 2 * ‖A.deformedInner a b‖) := by
  refine Real.le_sqrt_of_sq_le ?_
  have h1 := sq_norm_deformedInner_add_sq_le_max hA a b e
  rw [he, one_pow, one_mul, norm_deformedInner_comm hA b e] at h1
  have h2 := norm_deformedInner_mul_le_half hA a b he
  rw [norm_mul] at h2
  have hmax : max (A.deformedNorm a ^ 2) (A.deformedNorm b ^ 2) +
      A.deformedNorm a * A.deformedNorm b =
      (A.deformedNorm a + A.deformedNorm b) * max (A.deformedNorm a) (A.deformedNorm b) := by
    rcases le_total (A.deformedNorm a) (A.deformedNorm b) with hab | hba
    · rw [max_eq_right hab,
        max_eq_right (pow_le_pow_left₀ (deformedNorm_nonneg A a) hab 2)]
      ring
    · rw [max_eq_left hba,
        max_eq_left (pow_le_pow_left₀ (deformedNorm_nonneg A b) hba 2)]
      ring
  calc (‖A.deformedInner a e‖ + ‖A.deformedInner e b‖) ^ 2
      = (‖A.deformedInner a e‖ ^ 2 + ‖A.deformedInner e b‖ ^ 2) +
          2 * (‖A.deformedInner a e‖ * ‖A.deformedInner e b‖) := by ring
    _ ≤ (max (A.deformedNorm a ^ 2) (A.deformedNorm b ^ 2) + ‖A.deformedInner a b‖) +
          (A.deformedNorm a * A.deformedNorm b + ‖A.deformedInner a b‖) := by linarith
    _ = (A.deformedNorm a + A.deformedNorm b) *
          max (A.deformedNorm a) (A.deformedNorm b) + 2 * ‖A.deformedInner a b‖ := by
        linarith [hmax]

/-- Combined Euclidean-norm and `α`-convex upper bound on
`(‖A.deformedInner a e‖ + ‖A.deformedInner e b‖) ^ 2` for `0 ≤ A`, `A.deformedNorm e = 1`, and
`α ∈ [0, 1]`. -/
theorem sq_norm_deformedInner_add_le_sqrt_add_convex {A : H →L[𝕜] H} (hA : 0 ≤ A) (a b : H)
    {e : H} (he : A.deformedNorm e = 1) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (‖A.deformedInner a e‖ + ‖A.deformedInner e b‖) ^ 2 ≤
      Real.sqrt (‖A.deformedInner a a‖ ^ 2 + ‖A.deformedInner b b‖ ^ 2 +
        2 * ‖A.deformedInner a b‖ ^ 2) +
        (1 + α) * A.deformedNorm a * A.deformedNorm b +
        (1 - α) * ‖A.deformedInner a b‖ := by
  set s : ℝ := ‖A.deformedInner a e‖
  set t : ℝ := ‖A.deformedInner b e‖
  set X : ℝ := A.deformedNorm a ^ 2
  set Y : ℝ := A.deformedNorm b ^ 2
  set Z : ℝ := ‖A.deformedInner a b‖
  have hsum_sqrt : s ^ 2 + t ^ 2 ≤ Real.sqrt (X ^ 2 + Y ^ 2 + 2 * Z ^ 2) := by
    rcases (add_nonneg (sq_nonneg s) (sq_nonneg t)).eq_or_lt with h0 | hpos
    · rw [← h0]
      exact Real.sqrt_nonneg _
    · refine Real.le_sqrt_of_sq_le ?_
      have hbase := sq_add_sq_norm_deformedInner_le hA a b e
      rw [he, one_pow, one_mul] at hbase
      have hsq4 : ((s ^ 2 + t ^ 2) ^ 2) ^ 2 ≤
          (s ^ 2 * X + t ^ 2 * Y + 2 * s * t * Z) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) hbase 2
      have hcs : (s ^ 2 * X + t ^ 2 * Y + 2 * s * t * Z) ^ 2 ≤
          (s ^ 2 + t ^ 2) ^ 2 * (X ^ 2 + Y ^ 2 + 2 * Z ^ 2) := by
        have hdiff : (s ^ 2 + t ^ 2) ^ 2 * (X ^ 2 + Y ^ 2 + 2 * Z ^ 2) -
            (s ^ 2 * X + t ^ 2 * Y + 2 * s * t * Z) ^ 2 =
            (s ^ 2 * Y - t ^ 2 * X) ^ 2 + 2 * (s ^ 2 * Z - s * t * X) ^ 2 +
              2 * (t ^ 2 * Z - s * t * Y) ^ 2 := by ring
        linarith [sq_nonneg (s ^ 2 * Y - t ^ 2 * X), sq_nonneg (s ^ 2 * Z - s * t * X),
          sq_nonneg (t ^ 2 * Z - s * t * Y)]
      exact le_of_mul_le_mul_left (by simpa only [sq] using hsq4.trans hcs) (sq_pos_of_pos hpos)
  have hX : ‖A.deformedInner a a‖ = X := norm_deformedInner_self hA a
  have hY : ‖A.deformedInner b b‖ = Y := norm_deformedInner_self hA b
  have htb : ‖A.deformedInner e b‖ = t := norm_deformedInner_comm hA e b
  have hconv := norm_deformedInner_mul_le_convex hA a b he hα
  rw [norm_mul, htb] at hconv
  rw [htb, hX, hY]
  calc (s + t) ^ 2
      = (s ^ 2 + t ^ 2) + 2 * (s * t) := by ring
    _ ≤ Real.sqrt (X ^ 2 + Y ^ 2 + 2 * Z ^ 2) +
          ((1 + α) * A.deformedNorm a * A.deformedNorm b + (1 - α) * Z) := by
        linarith
    _ = Real.sqrt (X ^ 2 + Y ^ 2 + 2 * Z ^ 2) +
          (1 + α) * A.deformedNorm a * A.deformedNorm b + (1 - α) * Z := by ring

end VectorInequalities

/-! ### Complete Semi-Hilbertian Operator Inequalities -/

section CompleteSemiHilbert

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Mixed `A`-adjoint Cauchy--Schwarz inequality: for `0 ≤ A`, an `A`-adjointable operator `T`,
and `A`-unit vectors `x, y : H`, `‖A.deformedInner (T x) y‖ ^ 2` is bounded above by the geometric
mean of `re (A.deformedInner ((A.semiAdjoint T ∘L T) x) x)` and
`re (A.deformedInner ((T ∘L A.semiAdjoint T) y) y)`. -/
theorem sq_norm_deformedInner_apply_le_sqrt {A T : H →L[𝕜] H} (hA : 0 ≤ A)
    (hT : A.HasSemiAdjoint T) {x y : H} (hx : A.deformedNorm x = 1) (hy : A.deformedNorm y = 1) :
    ‖A.deformedInner (T x) y‖ ^ 2 ≤
      Real.sqrt (RCLike.re (A.deformedInner ((A.semiAdjoint T ∘L T) x) x) *
        RCLike.re (A.deformedInner ((T ∘L A.semiAdjoint T) y) y)) := by
  have h1 : ‖A.deformedInner (T x) y‖ ≤ A.deformedNorm (T x) := by
    simpa only [deformedInner_apply, hy, mul_one] using norm_deformedInner_le hA (T x) y
  have h2 : ‖A.deformedInner (T x) y‖ ≤ A.deformedNorm (A.semiAdjoint T y) := by
    rw [deformedInner_apply, ← deformedInner_semiAdjoint_right hA hT x y]
    simpa only [hx, one_mul] using norm_deformedInner_le hA x (A.semiAdjoint T y)
  have hrex : RCLike.re (A.deformedInner ((A.semiAdjoint T ∘L T) x) x) =
      A.deformedNorm (T x) ^ 2 := by
    rw [re_deformedInner_comm hA, deformedInner_apply,
      re_deformedInner_semiAdjoint_comp_self hA hT x]
  have hrey : RCLike.re (A.deformedInner ((T ∘L A.semiAdjoint T) y) y) =
      A.deformedNorm (A.semiAdjoint T y) ^ 2 := by
    rw [re_deformedInner_comm hA, deformedInner_apply,
      re_deformedInner_self_comp_semiAdjoint hA hT y]
  rw [hrex, hrey, ← mul_pow,
    Real.sqrt_sq (mul_nonneg (deformedNorm_nonneg A (T x))
      (deformedNorm_nonneg A (A.semiAdjoint T y))), sq]
  exact mul_le_mul h1 h2 (norm_nonneg _) (deformedNorm_nonneg A (T x))

/-- **Integer-power semi-Hilbertian Hölder--McCarthy inequality**: for `0 ≤ A`, an `A^{1/2}`-bounded
`A`-positive operator `B`, integer exponent `1 ≤ n`, and an `A`-unit vector `x`,
`(re (A.deformedInner x (B x))) ^ n ≤ re (A.deformedInner x ((B ^ n) x))`. -/
theorem re_deformedInner_pow_le {A B : H →L[𝕜] H} (hA : 0 ≤ A) (hB : A.IsSemiBounded B)
    (hpos : A.IsSemiPositive B) {n : ℕ} (hn : 1 ≤ n) {x : H} (hx : A.deformedNorm x = 1) :
    (RCLike.re (A.deformedInner x (B x))) ^ n ≤ RCLike.re (A.deformedInner x ((B ^ n) x)) := by
  have hP : 0 ≤ A.semiInduced hA B hB := (nonneg_semiInduced_iff hA hB).mpr hpos
  have hu : ‖energyEmbedding A x‖ = 1 := (norm_energyEmbedding_eq_deformedNorm hA x).trans hx
  have hhm := re_inner_pow_le hP hn hu
  rwa [inner_semiInduced_energyEmbedding hA B hB x x, ← deformedInner_apply,
    ← semiInduced_pow hA hB n (hB.pow n),
    inner_semiInduced_energyEmbedding hA (B ^ n) (hB.pow n) x x, ← deformedInner_apply] at hhm

end CompleteSemiHilbert

section ComplexSemiHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Semi-Hilbertian numerical radius power inequality**: for `0 ≤ A`, an `A^{1/2}`-bounded
operator `T` on a complex Hilbert space `H`, and every `n : ℕ`,
`A.semiNumericalRadius (T ^ n) ≤ A.semiNumericalRadius T ^ n`. -/
theorem semiNumericalRadius_pow_le {A T : H →L[ℂ] H} (hA : 0 ≤ A) (hT : A.IsSemiBounded T)
    (n : ℕ) :
    A.semiNumericalRadius (T ^ n) ≤ A.semiNumericalRadius T ^ n := by
  rw [semiNumericalRadius_eq_numericalRadius_semiInduced hA (T ^ n) (hT.pow n),
    semiInduced_pow hA hT n (hT.pow n),
    semiNumericalRadius_eq_numericalRadius_semiInduced hA T hT]
  exact numericalRadius_pow_le (A.semiInduced hA T hT) n

/-- **Real-power semi-Hilbertian Hölder--McCarthy inequality** via `EnergySpace A`: for `0 ≤ A`,
an `A^{1/2}`-bounded `A`-positive operator `B` on a complex Hilbert space `H`, real exponent
`1 ≤ r`, and an `A`-unit vector `x`, `(re (A.deformedInner x (B x))) ^ r` is bounded above by
`re ⟪energyEmbedding A x, ((A.semiInduced hA B hB) ^ r) (energyEmbedding A x)⟫_ℂ`. -/
theorem re_deformedInner_rpow_le_semiInduced {A B : H →L[ℂ] H} (hA : 0 ≤ A)
    (hB : A.IsSemiBounded B) (hpos : A.IsSemiPositive B) {r : ℝ} (hr : 1 ≤ r) {x : H}
    (hx : A.deformedNorm x = 1) :
    (RCLike.re (A.deformedInner x (B x))) ^ r ≤
      RCLike.re ⟪energyEmbedding A x, ((A.semiInduced hA B hB) ^ r) (energyEmbedding A x)⟫_ℂ := by
  have hP : 0 ≤ A.semiInduced hA B hB := (nonneg_semiInduced_iff hA hB).mpr hpos
  have hu : ‖energyEmbedding A x‖ = 1 := (norm_energyEmbedding_eq_deformedNorm hA x).trans hx
  have hhm := re_inner_rpow_le hP hr hu
  rwa [inner_semiInduced_energyEmbedding hA B hB x x, ← deformedInner_apply] at hhm

end ComplexSemiHilbert

/-- Lower `A`-numerical radius bound `(1 / 2) * A.deformedOpSeminorm T ≤ A.semiNumericalRadius T`
for `0 ≤ A` and `A^{1/2}`-bounded `T` on a complex Hilbert space `H` (eq. `(IN-1)`). -/
theorem half_deformedOpSeminorm_le_semiNumericalRadius {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A T : H →L[ℂ] H} (hA : 0 ≤ A)
    (hT : A.IsSemiBounded T) :
    (1 / 2) * A.deformedOpSeminorm T ≤ A.semiNumericalRadius T :=
  ContinuousLinearMap.half_deformedOpSeminorm_le_semiNumericalRadius hA hT

/-- Upper `A`-numerical radius bound `A.semiNumericalRadius T ≤ A.deformedOpSeminorm T` for `0 ≤ A`
and `A^{1/2}`-bounded `T` on an inner product space `H` (eq. `(IN-1)`). -/
theorem semiNumericalRadius_le_deformedOpSeminorm {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {A T : H →L[𝕜] H} (hA : 0 ≤ A)
    (hT : A.IsSemiBounded T) :
    A.semiNumericalRadius T ≤ A.deformedOpSeminorm T :=
  ContinuousLinearMap.semiNumericalRadius_le_deformedOpSeminorm hA hT

/-- Counterexample refuting the printed coefficient `2` in Remark 2.5 (`MOHD-2.tex:340-346`): on
`EuclideanSpace ℂ (Fin 2)` with `A = 1` and `a = b = e = EuclideanSpace.single 0 1`, the left-hand
side equals `1` while the right-hand side with coefficient `2` equals `3 / 4`. -/
theorem exists_counterexample_remark25_coeff_two :
    ∃ (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (a b e : EuclideanSpace ℂ (Fin 2)),
      0 ≤ A ∧ A ≠ 0 ∧ A.deformedNorm e = 1 ∧
        ¬ (‖A.deformedInner a e * A.deformedInner e b‖ ^ 2 ≤
          (1 / 4) * (A.deformedNorm a ^ 2 * A.deformedNorm b ^ 2 +
            2 * A.deformedNorm a * A.deformedNorm b * ‖A.deformedInner a b‖)) := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_inner : ⟪e₀, e₀⟫_ℂ = 1 := by simp [e₀]
  have hA : (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≤ 1 := by
    rw [nonneg_iff_isPositive, isPositive_iff]
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · simp
    · simpa using (RCLike.ofReal_nonneg (K := ℂ)).mpr (sq_nonneg ‖x‖)
  have hAne : (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≠ 0 := fun h ↦ by
    have h0 : (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) e₀ 0 = 0 := by
      simp [h]
    simp [e₀] at h0
  refine ⟨1, e₀, e₀, e₀, hA, hAne, ?_, ?_⟩
  · rw [deformedNorm_one, he₀_norm]
  · rw [deformedInner_apply, one_apply_eq_self, he₀_inner, deformedNorm_one, he₀_norm]
    norm_num

end Papers.arxiv_2507_05398
