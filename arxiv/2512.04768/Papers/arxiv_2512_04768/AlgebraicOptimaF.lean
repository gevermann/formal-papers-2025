module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Aahmed, Partha Pratim Roy,
   "Bohr-Rogosinski Inequalities for bounded analytic functions", arXiv:2512.04768,
   https://arxiv.org/abs/2512.04768. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04768.AlgebraicOptimaBase

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Optima for Theorem F

This module formalizes the real-variable polynomial root existence and uniqueness theorems, sharp
rational brackets, quotient-extrema proofs, Cauchy–Schwarz majorant inequalities, and sharpness
witnesses for Theorem F(i) and Theorem F(ii) with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_04768.ismagilovPolyOne`,
  `Papers.arxiv_2512_04768.existsUnique_root_ismagilovPolyOne_Ioo`,
  `Papers.arxiv_2512_04768.ismagilovRootOne`,
  `Papers.arxiv_2512_04768.ismagilovLambdaOne`,
  `Papers.arxiv_2512_04768.ismagilovOneMajorant`,
  `Papers.arxiv_2512_04768.ismagilovOneCSMajorant`: Theorem F(i) at $r = 1/3$
  ($a \approx 0.567284$, $\lambda_1 \approx 18.609549$).
- `Papers.arxiv_2512_04768.ismagilovPolyTwo`,
  `Papers.arxiv_2512_04768.existsUnique_root_ismagilovPolyTwo_Ioo`,
  `Papers.arxiv_2512_04768.ismagilovRootTwo`,
  `Papers.arxiv_2512_04768.ismagilovLambdaTwo`,
  `Papers.arxiv_2512_04768.ismagilovTwoMajorant`,
  `Papers.arxiv_2512_04768.ismagilovTwoMajorant_rounded_gt_one`,
  `Papers.arxiv_2512_04768.ismagilovTwoCSMajorant`: Theorem F(ii) at $r = 1/3$
  ($a \approx 0.537869$, $\lambda_2 \approx 16.461781$).

## Source correspondence

In `Paper-10-Ahamed-Roy-04-12-2025.tex` (`arXiv:2512.04768v1`):

- Section 1.2: Theorem F(i)–(ii) polynomials, roots, sharp weights,
  $[0, 1/3]$ and $[1/3, 1]$ majorants, and sharpness.

## Formalization Notes

In `Paper-10-Ahamed-Roy-04-12-2025.tex` (`arXiv:2512.04768v1`):

1. In `\label{th-1.10}` part (ii), the printed value `16.4618..` rounds the exact optimum
   $\lambda_2 \approx 16.46178098$ up to four decimal places; using `16.4618` yields a value
   strictly greater than $1$ at `ismagilovRootTwo` (`ismagilovTwoMajorant_rounded_gt_one`).
-/

public section

open Set

namespace Papers.arxiv_2512_04768

/-! ### Shared Positivity and Cauchy–Schwarz Helpers -/

private lemma factor_nonneg {k a : ℝ} {m : ℕ} (hk : 0 ≤ k) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    0 ≤ k * (3 - a) * (1 + a) ^ m * (3 + a) := by
  have h1 : 0 ≤ 3 - a := by linarith
  have h2 : 0 ≤ 1 + a := by linarith
  have h3 : 0 ≤ 3 + a := by linarith
  positivity

private lemma sqrt_one_sub_sq_div_sqrt_eight_le {a : ℝ} (ha : a ∈ Icc (0 : ℝ) (1 / 3)) :
    Real.sqrt (1 - a ^ 2) / Real.sqrt 8 ≤ (17 / 48 : ℝ) * (1 - a ^ 2 / 2) := by
  rw [div_eq_mul_one_div, mul_comm (17 / 48 : ℝ)]
  exact mul_le_mul (sqrt_one_sub_sq_le ha.1 (ha.2.trans (by norm_num))) inv_sqrt_eight_le
    (by positivity) (by nlinarith [ha.1, ha.2])

private lemma sq_quot_pos {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    0 < (9 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2) ^ 2 := by
  have h1 : 0 < 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
  have h9 : 0 < 9 - a ^ 2 := by nlinarith [ha.1, ha.2]
  positivity

/-! ### Theorem F Part (i) -/

/-- The quintic defining polynomial for Theorem F(i) at $r = 1/3$. -/
def ismagilovPolyOne (t : ℝ) : ℝ :=
  -405 + 473 * t + 402 * t ^ 2 + 38 * t ^ 3 + 3 * t ^ 4 + t ^ 5

/-- Evaluation formula for `ismagilovPolyOne`. -/
@[simp]
theorem ismagilovPolyOne_apply (t : ℝ) :
    ismagilovPolyOne t = -405 + 473 * t + 402 * t ^ 2 + 38 * t ^ 3 + 3 * t ^ 4 + t ^ 5 := by
  rfl

private theorem strictMonoOn_ismagilovPolyOne : StrictMonoOn ismagilovPolyOne (Icc 0 1) := by
  intro x hx y _ hxy
  have h2 := pow_lt_pow_left₀ hxy hx.1 (by decide : 2 ≠ 0)
  have h3 := pow_lt_pow_left₀ hxy hx.1 (by decide : 3 ≠ 0)
  have h4 := pow_lt_pow_left₀ hxy hx.1 (by decide : 4 ≠ 0)
  have h5 := pow_lt_pow_left₀ hxy hx.1 (by decide : 5 ≠ 0)
  simp only [ismagilovPolyOne_apply]
  linarith

private theorem ismagilovPolyOne_root_spec :
    (∃! t : ℝ, t ∈ Ioo 0 1 ∧ ismagilovPolyOne t = 0) ∧
      ∀ t : ℝ, t ∈ Ioo 0 1 → ismagilovPolyOne t = 0 → 0.567283 < t ∧ t < 0.567285 :=
  existsUnique_and_bounds_of_strictMonoOn
    (by unfold ismagilovPolyOne; fun_prop) strictMonoOn_ismagilovPolyOne
    le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ismagilovPolyOne_apply]) (by norm_num [ismagilovPolyOne_apply])
    (fun _ ht ↦ absurd ht.1 ht.2.not_ge)

/-- Existence and uniqueness of the root of `ismagilovPolyOne` in `(0, 1)`. -/
theorem existsUnique_root_ismagilovPolyOne_Ioo :
    ∃! t : ℝ, t ∈ Ioo 0 1 ∧ ismagilovPolyOne t = 0 :=
  ismagilovPolyOne_root_spec.1

/-- The unique root $a \in (0, 1)$ of `ismagilovPolyOne`. -/
noncomputable def ismagilovRootOne : ℝ :=
  Classical.choose existsUnique_root_ismagilovPolyOne_Ioo.exists

/-- Membership `ismagilovRootOne ∈ Ioo 0 1`. -/
theorem ismagilovRootOne_mem : ismagilovRootOne ∈ Ioo 0 1 :=
  (Classical.choose_spec existsUnique_root_ismagilovPolyOne_Ioo.exists).1

/-- Root property `ismagilovPolyOne ismagilovRootOne = 0`. -/
theorem ismagilovPolyOne_ismagilovRootOne : ismagilovPolyOne ismagilovRootOne = 0 :=
  (Classical.choose_spec existsUnique_root_ismagilovPolyOne_Ioo.exists).2

/-- Rational bracket `0.567283 < ismagilovRootOne < 0.567285`. -/
theorem ismagilovRootOne_bounds :
    0.567283 < ismagilovRootOne ∧ ismagilovRootOne < 0.567285 :=
  ismagilovPolyOne_root_spec.2 ismagilovRootOne ismagilovRootOne_mem
    ismagilovPolyOne_ismagilovRootOne

/-- The sharp quadratic area weight $\lambda_1 \approx 18.609549$ in Theorem F(i). -/
noncomputable def ismagilovLambdaOne : ℝ :=
  let a := ismagilovRootOne
  4 * (486 - 261 * a - 324 * a ^ 2 + 2 * a ^ 3 + 30 * a ^ 4 + 3 * a ^ 5) /
    (81 * (1 + a) ^ 3 * (3 - 5 * a))

private noncomputable def numF1 (a : ℝ) : ℝ :=
  2 * (3 - a) ^ 2 * (3 + a) ^ 2 * (a ^ 2 + 12 * a + 19)

private noncomputable def denF1 (a : ℝ) : ℝ :=
  81 * (1 - a) * (1 + a) ^ 4

private noncomputable def dNumF1 (a : ℝ) : ℝ :=
  12 * a ^ 5 + 120 * a ^ 4 + 8 * a ^ 3 - 1296 * a ^ 2 - 1044 * a + 1944

private noncomputable def dDenF1 (a : ℝ) : ℝ :=
  -405 * a ^ 4 - 972 * a ^ 3 - 486 * a ^ 2 + 324 * a + 243

private lemma hasDerivAt_numF1 (a : ℝ) : HasDerivAt numF1 (dNumF1 a) a := by
  have h : numF1 = fun t ↦ 3078 + 1944 * t + (-522) * t ^ 2 + (-432) * t ^ 3 +
      2 * t ^ 4 + 24 * t ^ 5 + 2 * t ^ 6 + 0 * t ^ 7 + 0 * t ^ 8 + 0 * t ^ 9 +
      0 * t ^ 10 + 0 * t ^ 11 + 0 * t ^ 12 := by
    funext t; unfold numF1; ring
  rw [h]
  refine (hasDerivAt_poly12 3078 1944 (-522) (-432) 2 24 2 0 0 0 0 0 0 a).congr_deriv ?_
  unfold dNumF1; ring

private lemma hasDerivAt_denF1 (a : ℝ) : HasDerivAt denF1 (dDenF1 a) a := by
  have h : denF1 = fun t ↦ 81 + 243 * t + 162 * t ^ 2 + (-162) * t ^ 3 +
      (-243) * t ^ 4 + (-81) * t ^ 5 + 0 * t ^ 6 + 0 * t ^ 7 + 0 * t ^ 8 +
      0 * t ^ 9 + 0 * t ^ 10 + 0 * t ^ 11 + 0 * t ^ 12 := by
    funext t; unfold denF1; ring
  rw [h]
  refine (hasDerivAt_poly12 81 243 162 (-162) (-243) (-81) 0 0 0 0 0 0 0 a).congr_deriv ?_
  unfold dDenF1; ring

private theorem ismagilovOne_pkg :
    (18.6095 < ismagilovLambdaOne ∧ ismagilovLambdaOne < 18.6096) ∧
      (∀ a ∈ Ico 0 1, 0 ≤ 1 - (a + (1 - a ^ 2) / (3 - a) + 16 * (1 - a ^ 2) ^ 2 /
        (9 - a ^ 2) ^ 2) - ismagilovLambdaOne * (9 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2) ^ 2) ∧
      (1 - (ismagilovRootOne + (1 - ismagilovRootOne ^ 2) / (3 - ismagilovRootOne) +
        16 * (1 - ismagilovRootOne ^ 2) ^ 2 / (9 - ismagilovRootOne ^ 2) ^ 2) -
        ismagilovLambdaOne *
          (9 * (1 - ismagilovRootOne ^ 2) ^ 2 / (9 - ismagilovRootOne ^ 2) ^ 2) ^ 2 = 0) := by
  have hr := ismagilovRootOne_mem
  have hrb := ismagilovRootOne_bounds
  have hid : ∀ a, dNumF1 a * denF1 a - numF1 a * dDenF1 a =
      162 * (3 - a) * (1 + a) ^ 3 * (3 + a) * ismagilovPolyOne a := fun a ↦ by
    unfold dNumF1 dDenF1 numF1 denF1 ismagilovPolyOne; ring
  have hres := quotient_optima hr (lo := 0.567283) (hi := 0.567285) (mid := 0.567284)
    (L := 18.6095) (U := 18.6096)
    (P := fun a ↦ 1 - (a + (1 - a ^ 2) / (3 - a) + 16 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2))
    (R := fun a ↦ (9 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2) ^ 2)
    (N := numF1) (D := denF1) (dN := dNumF1) (dD := dDenF1)
    (by norm_num) hrb.1 hrb.2 (by norm_num) (by norm_num)
    (fun a ha ↦ by
      have h1 : 0 < 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
      have h9 : 0 < 9 - a ^ 2 := by nlinarith [ha.1, ha.2]
      positivity)
    (fun a ha ↦ by
      unfold denF1
      have h1 : 0 < 1 - a := by linarith [ha.2]
      have h2 : 0 < 1 + a := by linarith [ha.1]
      positivity)
    (fun a ha ↦ by
      have h3a : 3 - a ≠ 0 := by linarith [ha.2]
      have h9a : 9 - a ^ 2 ≠ 0 := by nlinarith [ha.1, ha.2]
      have hR : (9 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2) ^ 2 ≠ 0 := by
        have h1 : 0 < 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
        have h9 : 0 < 9 - a ^ 2 := by nlinarith [ha.1, ha.2]
        positivity
      have hD : denF1 a ≠ 0 := by
        unfold denF1
        have h1 : 0 < 1 - a := by linarith [ha.2]
        have h2 : 0 < 1 + a := by linarith [ha.1]
        positivity
      rw [div_eq_div_iff hR hD]
      unfold numF1 denF1
      field_simp [h3a, h9a]
      ring)
    (by unfold numF1; fun_prop) (by unfold denF1; fun_prop)
    (fun a _ ↦ hasDerivAt_numF1 a) (fun a _ ↦ hasDerivAt_denF1 a)
    (fun a ha ↦ by
      have hneg : ismagilovPolyOne a < 0 := ismagilovPolyOne_ismagilovRootOne ▸
        strictMonoOn_ismagilovPolyOne ⟨ha.1.le, (ha.2.trans hr.2).le⟩ ⟨hr.1.le, hr.2.le⟩ ha.2
      have hfac := factor_nonneg (m := 3) (by norm_num : (0 : ℝ) ≤ 162) ha.1.le
        (ha.2.trans hr.2).le
      rw [hid]; nlinarith)
    (fun a ha ↦ by
      have hpos : 0 < ismagilovPolyOne a := ismagilovPolyOne_ismagilovRootOne ▸
        strictMonoOn_ismagilovPolyOne ⟨hr.1.le, hr.2.le⟩ ⟨(hr.1.trans ha.1).le, ha.2.le⟩ ha.1
      have hfac := factor_nonneg (m := 3) (by norm_num : (0 : ℝ) ≤ 162)
        (hr.1.trans ha.1).le ha.2.le
      rw [hid]; nlinarith)
    (fun a ha ↦ by
      have hpu : ismagilovPolyOne a ≤ 0 := (ismagilovPolyOne_ismagilovRootOne ▸
        strictMonoOn_ismagilovPolyOne ⟨by linarith [ha.1], (ha.2.trans hr.2).le⟩
          ⟨hr.1.le, hr.2.le⟩ ha.2).le
      have hpl : -(1 / 500 : ℝ) ≤ ismagilovPolyOne a := by
        have h1 : ismagilovPolyOne 0.567283 ≤ ismagilovPolyOne a :=
          (strictMonoOn_ismagilovPolyOne (by norm_num)
            ⟨by linarith [ha.1], by linarith [ha.2, hrb.2]⟩ ha.1).le
        have h2 : -(1 / 500 : ℝ) ≤ ismagilovPolyOne 0.567283 := by
          norm_num [ismagilovPolyOne_apply]
        linarith
      have hden : 0 < denF1 a ^ 2 := by
        unfold denF1
        have h1 : 0 < 1 - a := by linarith [ha.2, hr.2]
        have h2 : 0 < 1 + a := by linarith [ha.1]
        positivity
      have hfac_nn := factor_nonneg (m := 3) (by norm_num : (0 : ℝ) ≤ 162)
        (by linarith [ha.1]) (ha.2.trans hr.2).le
      have hfac_ub : 162 * (3 - a) * (1 + a) ^ 3 * (3 + a) ≤ 16000 := by
        have h3a_ub : 3 - a ≤ 3 := by linarith [ha.1]
        have h1a_nn : 0 ≤ 1 + a := by linarith [ha.1]
        have h1a_ub : 1 + a ≤ 2 := by linarith [ha.2, hr.2]
        have h1a2 : (1 + a) ^ 2 ≤ 4 := by nlinarith
        have h1a3 : (1 + a) ^ 3 ≤ 8 := by nlinarith
        have h3p_ub : 3 + a ≤ 4 := by linarith [ha.2, hr.2]
        nlinarith [pow_nonneg h1a_nn 3]
      have hden_lb : (1600 : ℝ) ≤ denF1 a ^ 2 := by
        unfold denF1
        have : (0.43 : ℝ) ≤ 1 - a := by linarith [ha.2, hrb.2]
        have : (1.56 : ℝ) ≤ 1 + a := by linarith [ha.1]
        have : (2.4 : ℝ) ≤ (1 + a) ^ 2 := by nlinarith
        have : (5.7 : ℝ) ≤ (1 + a) ^ 4 := by nlinarith
        have : (40 : ℝ) ≤ 81 * (1 - a) * (1 + a) ^ 4 := by nlinarith
        nlinarith
      rw [hid, le_div_iff₀ hden]
      nlinarith)
    (by norm_num [numF1, denF1]) (by norm_num [numF1, denF1])
  have heq : ismagilovLambdaOne = numF1 ismagilovRootOne / denF1 ismagilovRootOne := by
    have hd1 : 81 * (1 + ismagilovRootOne) ^ 3 * (3 - 5 * ismagilovRootOne) ≠ 0 := by
      have : 3 - 5 * ismagilovRootOne > 0 := by linarith [hrb.2]
      have : 1 + ismagilovRootOne > 0 := by linarith [hr.1]
      positivity
    have hd2 : denF1 ismagilovRootOne ≠ 0 := by
      unfold denF1
      have h1 : 0 < 1 - ismagilovRootOne := by linarith [hr.2]
      have h2 : 0 < 1 + ismagilovRootOne := by linarith [hr.1]
      positivity
    unfold ismagilovLambdaOne
    dsimp only
    rw [div_eq_div_iff hd1 hd2]
    unfold numF1 denF1
    have hpoly := ismagilovPolyOne_ismagilovRootOne
    simp only [ismagilovPolyOne_apply] at hpoly
    linear_combination
      (81 * (1 + ismagilovRootOne) ^ 3 *
        (2 * (3 - ismagilovRootOne) * (3 + ismagilovRootOne))) * hpoly
  rwa [← heq] at hres

/-- Sharp rational bracket `18.6095 < ismagilovLambdaOne < 18.6096`. -/
theorem ismagilovLambdaOne_bounds :
    18.6095 < ismagilovLambdaOne ∧ ismagilovLambdaOne < 18.6096 :=
  ismagilovOne_pkg.1

/-- The Theorem F(i) algebraic majorant at $r = 1/3$ for $a \in [1/3, 1]$. -/
noncomputable def ismagilovOneMajorant (lam a : ℝ) : ℝ :=
  a + (1 - a ^ 2) / (3 - a) + 16 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2 +
    lam * (9 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2) ^ 2

/-- Evaluation formula for `ismagilovOneMajorant`. -/
@[simp]
theorem ismagilovOneMajorant_apply (lam a : ℝ) :
    ismagilovOneMajorant lam a =
      a + (1 - a ^ 2) / (3 - a) + 16 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2 +
        lam * (9 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2) ^ 2 := by
  rfl

/-- Theorem F(i) majorant bound `ismagilovOneMajorant ismagilovLambdaOne a ≤ 1` for
`a ∈ [1/3, 1]`. -/
theorem ismagilovOneMajorant_le_one {a : ℝ} (ha : a ∈ Icc (1 / 3) 1) :
    ismagilovOneMajorant ismagilovLambdaOne a ≤ 1 := by
  rcases eq_or_lt_of_le ha.2 with rfl | ha1
  · simp [ismagilovOneMajorant_apply]
  · have h := ismagilovOne_pkg.2.1 a ⟨by linarith [ha.1], ha1⟩
    rw [ismagilovOneMajorant_apply]; linarith

/-- Equality holds in Theorem F(i) at `a = ismagilovRootOne`. -/
theorem ismagilovOneMajorant_ismagilovRootOne_eq_one :
    ismagilovOneMajorant ismagilovLambdaOne ismagilovRootOne = 1 := by
  have h := ismagilovOne_pkg.2.2
  rw [ismagilovOneMajorant_apply]; linarith

/-- Sharpness of `ismagilovLambdaOne`: any `lam > ismagilovLambdaOne` violates the bound at
`ismagilovRootOne`. -/
theorem ismagilovOneMajorant_sharp {lam : ℝ} (hlam : ismagilovLambdaOne < lam) :
    1 < ismagilovOneMajorant lam ismagilovRootOne := by
  have hR := sq_quot_pos ismagilovRootOne_mem
  have heq := ismagilovOneMajorant_ismagilovRootOne_eq_one
  simp only [ismagilovOneMajorant_apply] at heq ⊢
  nlinarith [mul_pos (sub_pos.mpr hlam) hR]

/-- The Cauchy–Schwarz branch majorant for Theorem F(i) on `a ∈ [0, 1/3]`. -/
noncomputable def ismagilovOneCSMajorant (lam a : ℝ) : ℝ :=
  a + Real.sqrt (1 - a ^ 2) / Real.sqrt 8 + 16 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2 +
    lam * (9 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2) ^ 2

/-- Evaluation formula for `ismagilovOneCSMajorant`. -/
@[simp]
theorem ismagilovOneCSMajorant_apply (lam a : ℝ) :
    ismagilovOneCSMajorant lam a =
      a + Real.sqrt (1 - a ^ 2) / Real.sqrt 8 + 16 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2 +
        lam * (9 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2) ^ 2 := by
  rfl

/-- Cauchy–Schwarz branch of Theorem F(i): `ismagilovOneCSMajorant ismagilovLambdaOne a ≤ 1` for
`a ∈ [0, 1/3]`. -/
theorem ismagilovOneCSMajorant_le_one {a : ℝ} (ha : a ∈ Icc 0 (1 / 3)) :
    ismagilovOneCSMajorant ismagilovLambdaOne a ≤ 1 := by
  have hsqrt := sqrt_one_sub_sq_div_sqrt_eight_le ha
  have hlam : ismagilovLambdaOne ≤ 19 := ismagilovLambdaOne_bounds.2.le.trans (by norm_num)
  have hS_nn : 0 ≤ (9 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2) ^ 2 := sq_nonneg _
  have h9a : 9 - a ^ 2 ≠ 0 := by nlinarith [ha.1, ha.2]
  let x : ℝ := 3 * a
  let w : ℝ := 1 - 3 * a
  have hx : 0 ≤ x := by dsimp [x]; linarith [ha.1]
  have hw : 0 ≤ w := by dsimp [w]; linarith [ha.2]
  have hden : 0 < 96 * (9 - a ^ 2) ^ 4 := by
    have : 9 - a ^ 2 > 0 := by nlinarith [ha.1, ha.2]
    positivity
  have hpoly : 0 ≤ (1 - (a + (17 / 48 : ℝ) * (1 - a ^ 2 / 2) +
      16 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2 +
      19 * (9 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2) ^ 2)) * (96 * (9 - a ^ 2) ^ 4) := by
    have hid : (1 - (a + (17 / 48 : ℝ) * (1 - a ^ 2 / 2) +
        16 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2 +
        19 * (9 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2) ^ 2)) * (96 * (9 - a ^ 2) ^ 4) =
        (7949294478 * w ^ 10 + 67095489132 * x * w ^ 9 + 251378147439 * x ^ 2 * w ^ 8 +
          550115128152 * x ^ 3 * w ^ 7 + 778094481672 * x ^ 4 * w ^ 6 +
          742504695840 * x ^ 5 * w ^ 5 + 483396054768 * x ^ 6 * w ^ 4 +
          211468008960 * x ^ 7 * w ^ 3 + 59205003264 * x ^ 8 * w ^ 2 +
          9486434304 * x ^ 9 * w + 646774784 * x ^ 10) / 59049 := by
      dsimp only [x, w]; field_simp [h9a]; ring
    rw [hid]; positivity
  rw [ismagilovOneCSMajorant_apply]
  nlinarith [mul_le_mul_of_nonneg_right hlam hS_nn]

/-! ### Theorem F Part (ii) -/

/-- The quartic defining polynomial for Theorem F(ii) at $r = 1/3$. -/
def ismagilovPolyTwo (t : ℝ) : ℝ :=
  -513 + 910 * t + 80 * t ^ 2 + 2 * t ^ 3 + t ^ 4

/-- Evaluation formula for `ismagilovPolyTwo`. -/
@[simp]
theorem ismagilovPolyTwo_apply (t : ℝ) :
    ismagilovPolyTwo t = -513 + 910 * t + 80 * t ^ 2 + 2 * t ^ 3 + t ^ 4 := by
  rfl

private theorem strictMonoOn_ismagilovPolyTwo : StrictMonoOn ismagilovPolyTwo (Icc 0 1) := by
  intro x hx y _ hxy
  have h2 := pow_lt_pow_left₀ hxy hx.1 (by decide : 2 ≠ 0)
  have h3 := pow_lt_pow_left₀ hxy hx.1 (by decide : 3 ≠ 0)
  have h4 := pow_lt_pow_left₀ hxy hx.1 (by decide : 4 ≠ 0)
  simp only [ismagilovPolyTwo_apply]
  linarith

private theorem ismagilovPolyTwo_root_spec :
    (∃! t : ℝ, t ∈ Ioo 0 1 ∧ ismagilovPolyTwo t = 0) ∧
      ∀ t : ℝ, t ∈ Ioo 0 1 → ismagilovPolyTwo t = 0 → 0.537868 < t ∧ t < 0.537870 :=
  existsUnique_and_bounds_of_strictMonoOn
    (by unfold ismagilovPolyTwo; fun_prop) strictMonoOn_ismagilovPolyTwo
    le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ismagilovPolyTwo_apply]) (by norm_num [ismagilovPolyTwo_apply])
    (fun _ ht ↦ absurd ht.1 ht.2.not_ge)

/-- Existence and uniqueness of the root of `ismagilovPolyTwo` in `(0, 1)`. -/
theorem existsUnique_root_ismagilovPolyTwo_Ioo :
    ∃! t : ℝ, t ∈ Ioo 0 1 ∧ ismagilovPolyTwo t = 0 :=
  ismagilovPolyTwo_root_spec.1

/-- The unique root $a \in (0, 1)$ of `ismagilovPolyTwo`. -/
noncomputable def ismagilovRootTwo : ℝ :=
  Classical.choose existsUnique_root_ismagilovPolyTwo_Ioo.exists

/-- Membership `ismagilovRootTwo ∈ Ioo 0 1`. -/
theorem ismagilovRootTwo_mem : ismagilovRootTwo ∈ Ioo 0 1 :=
  (Classical.choose_spec existsUnique_root_ismagilovPolyTwo_Ioo.exists).1

/-- Root property `ismagilovPolyTwo ismagilovRootTwo = 0`. -/
theorem ismagilovPolyTwo_ismagilovRootTwo : ismagilovPolyTwo ismagilovRootTwo = 0 :=
  (Classical.choose_spec existsUnique_root_ismagilovPolyTwo_Ioo.exists).2

/-- Rational bracket `0.537868 < ismagilovRootTwo < 0.537870`. -/
theorem ismagilovRootTwo_bounds :
    0.537868 < ismagilovRootTwo ∧ ismagilovRootTwo < 0.537870 :=
  ismagilovPolyTwo_root_spec.2 ismagilovRootTwo ismagilovRootTwo_mem
    ismagilovPolyTwo_ismagilovRootTwo

/-- The sharp quadratic area weight $\lambda_2 \approx 16.461781$ in Theorem F(ii). -/
noncomputable def ismagilovLambdaTwo : ℝ :=
  let a := ismagilovRootTwo
  (-81 + 1044 * a + 54 * a ^ 2 - 116 * a ^ 3 - 5 * a ^ 4) / (162 * (a + 1) ^ 2 * (2 * a - 1))

private noncomputable def numF2 (a : ℝ) : ℝ :=
  (3 - a) ^ 2 * (3 + a) ^ 2 * (a + 29)

private noncomputable def denF2 (a : ℝ) : ℝ :=
  81 * (1 - a) * (1 + a) ^ 3

private noncomputable def dNumF2 (a : ℝ) : ℝ :=
  5 * a ^ 4 + 116 * a ^ 3 - 54 * a ^ 2 - 1044 * a + 81

private noncomputable def dDenF2 (a : ℝ) : ℝ :=
  -324 * a ^ 3 - 486 * a ^ 2 + 162

private lemma hasDerivAt_numF2 (a : ℝ) : HasDerivAt numF2 (dNumF2 a) a := by
  have h : numF2 = fun t ↦ 2349 + 81 * t + (-522) * t ^ 2 + (-18) * t ^ 3 +
      29 * t ^ 4 + 1 * t ^ 5 + 0 * t ^ 6 + 0 * t ^ 7 + 0 * t ^ 8 + 0 * t ^ 9 +
      0 * t ^ 10 + 0 * t ^ 11 + 0 * t ^ 12 := by
    funext t; unfold numF2; ring
  rw [h]
  refine (hasDerivAt_poly12 2349 81 (-522) (-18) 29 1 0 0 0 0 0 0 0 a).congr_deriv ?_
  unfold dNumF2; ring

private lemma hasDerivAt_denF2 (a : ℝ) : HasDerivAt denF2 (dDenF2 a) a := by
  have h : denF2 = fun t ↦ 81 + 162 * t + 0 * t ^ 2 + (-162) * t ^ 3 +
      (-81) * t ^ 4 + 0 * t ^ 5 + 0 * t ^ 6 + 0 * t ^ 7 + 0 * t ^ 8 +
      0 * t ^ 9 + 0 * t ^ 10 + 0 * t ^ 11 + 0 * t ^ 12 := by
    funext t; unfold denF2; ring
  rw [h]
  refine (hasDerivAt_poly12 81 162 0 (-162) (-81) 0 0 0 0 0 0 0 0 a).congr_deriv ?_
  unfold dDenF2; ring

private theorem ismagilovTwo_pkg :
    (16.4617 < ismagilovLambdaTwo ∧ ismagilovLambdaTwo < 16.4618) ∧
      (∀ a ∈ Ico 0 1, 0 ≤ 1 - (((1 + 3 * a) / (3 + a)) ^ 2 + (1 - a ^ 2) / (3 - a) +
        16 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2) -
        ismagilovLambdaTwo * (9 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2) ^ 2) ∧
      (1 - (((1 + 3 * ismagilovRootTwo) / (3 + ismagilovRootTwo)) ^ 2 +
        (1 - ismagilovRootTwo ^ 2) / (3 - ismagilovRootTwo) +
        16 * (1 - ismagilovRootTwo ^ 2) ^ 2 / (9 - ismagilovRootTwo ^ 2) ^ 2) -
        ismagilovLambdaTwo *
          (9 * (1 - ismagilovRootTwo ^ 2) ^ 2 / (9 - ismagilovRootTwo ^ 2) ^ 2) ^ 2 = 0) := by
  have hr := ismagilovRootTwo_mem
  have hrb := ismagilovRootTwo_bounds
  have hid : ∀ a, dNumF2 a * denF2 a - numF2 a * dDenF2 a =
      81 * (3 - a) * (1 + a) ^ 2 * (3 + a) * ismagilovPolyTwo a := fun a ↦ by
    unfold dNumF2 dDenF2 numF2 denF2 ismagilovPolyTwo; ring
  have hres := quotient_optima hr (lo := 0.537868) (hi := 0.537870) (mid := 0.537869)
    (L := 16.4617) (U := 16.4618)
    (P := fun a ↦ 1 - (((1 + 3 * a) / (3 + a)) ^ 2 + (1 - a ^ 2) / (3 - a) +
      16 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2))
    (R := fun a ↦ (9 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2) ^ 2)
    (N := numF2) (D := denF2) (dN := dNumF2) (dD := dDenF2)
    (by norm_num) hrb.1 hrb.2 (by norm_num) (by norm_num)
    (fun a ha ↦ by
      have h1 : 0 < 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
      have h9 : 0 < 9 - a ^ 2 := by nlinarith [ha.1, ha.2]
      positivity)
    (fun a ha ↦ by
      unfold denF2
      have h1 : 0 < 1 - a := by linarith [ha.2]
      have h2 : 0 < 1 + a := by linarith [ha.1]
      positivity)
    (fun a ha ↦ by
      have h3a : 3 - a ≠ 0 := by linarith [ha.2]
      have h3p : 3 + a ≠ 0 := by linarith [ha.1]
      have h9a : 9 - a ^ 2 ≠ 0 := by nlinarith [ha.1, ha.2]
      have hR : (9 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2) ^ 2 ≠ 0 := by
        have h1 : 0 < 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
        have h9 : 0 < 9 - a ^ 2 := by nlinarith [ha.1, ha.2]
        positivity
      have hD : denF2 a ≠ 0 := by
        unfold denF2
        have h1 : 0 < 1 - a := by linarith [ha.2]
        have h2 : 0 < 1 + a := by linarith [ha.1]
        positivity
      rw [div_eq_div_iff hR hD]
      unfold numF2 denF2
      field_simp [h3a, h3p, h9a]
      ring)
    (by unfold numF2; fun_prop) (by unfold denF2; fun_prop)
    (fun a _ ↦ hasDerivAt_numF2 a) (fun a _ ↦ hasDerivAt_denF2 a)
    (fun a ha ↦ by
      have hneg : ismagilovPolyTwo a < 0 := ismagilovPolyTwo_ismagilovRootTwo ▸
        strictMonoOn_ismagilovPolyTwo ⟨ha.1.le, (ha.2.trans hr.2).le⟩ ⟨hr.1.le, hr.2.le⟩ ha.2
      have hfac := factor_nonneg (m := 2) (by norm_num : (0 : ℝ) ≤ 81) ha.1.le
        (ha.2.trans hr.2).le
      rw [hid]; nlinarith)
    (fun a ha ↦ by
      have hpos : 0 < ismagilovPolyTwo a := ismagilovPolyTwo_ismagilovRootTwo ▸
        strictMonoOn_ismagilovPolyTwo ⟨hr.1.le, hr.2.le⟩ ⟨(hr.1.trans ha.1).le, ha.2.le⟩ ha.1
      have hfac := factor_nonneg (m := 2) (by norm_num : (0 : ℝ) ≤ 81)
        (hr.1.trans ha.1).le ha.2.le
      rw [hid]; nlinarith)
    (fun a ha ↦ by
      have hpu : ismagilovPolyTwo a ≤ 0 := (ismagilovPolyTwo_ismagilovRootTwo ▸
        strictMonoOn_ismagilovPolyTwo ⟨by linarith [ha.1], (ha.2.trans hr.2).le⟩
          ⟨hr.1.le, hr.2.le⟩ ha.2).le
      have hpl : -(1 / 500 : ℝ) ≤ ismagilovPolyTwo a := by
        have h1 : ismagilovPolyTwo 0.537868 ≤ ismagilovPolyTwo a :=
          (strictMonoOn_ismagilovPolyTwo (by norm_num)
            ⟨by linarith [ha.1], by linarith [ha.2, hrb.2]⟩ ha.1).le
        have h2 : -(1 / 500 : ℝ) ≤ ismagilovPolyTwo 0.537868 := by
          norm_num [ismagilovPolyTwo_apply]
        linarith
      have hden : 0 < denF2 a ^ 2 := by
        unfold denF2
        have h1 : 0 < 1 - a := by linarith [ha.2, hr.2]
        have h2 : 0 < 1 + a := by linarith [ha.1]
        positivity
      have hfac_nn := factor_nonneg (m := 2) (by norm_num : (0 : ℝ) ≤ 81)
        (by linarith [ha.1]) (ha.2.trans hr.2).le
      have hfac_ub : 81 * (3 - a) * (1 + a) ^ 2 * (3 + a) ≤ 4000 := by
        have h3a_ub : 3 - a ≤ 3 := by linarith [ha.1]
        have h1a_nn : 0 ≤ 1 + a := by linarith [ha.1]
        have h1a_ub : 1 + a ≤ 2 := by linarith [ha.2, hr.2]
        have h1a2 : (1 + a) ^ 2 ≤ 4 := by nlinarith
        have h3p_ub : 3 + a ≤ 4 := by linarith [ha.2, hr.2]
        nlinarith [sq_nonneg (1 + a)]
      have hden_lb : (10000 : ℝ) ≤ denF2 a ^ 2 := by
        unfold denF2
        have : (0.46 : ℝ) ≤ 1 - a := by linarith [ha.2, hrb.2]
        have : (1.53 : ℝ) ≤ 1 + a := by linarith [ha.1]
        have : (2.34 : ℝ) ≤ (1 + a) ^ 2 := by nlinarith
        have : (3.58 : ℝ) ≤ (1 + a) ^ 3 := by nlinarith
        have : (100 : ℝ) ≤ 81 * (1 - a) * (1 + a) ^ 3 := by nlinarith
        nlinarith
      rw [hid, le_div_iff₀ hden]
      nlinarith)
    (by norm_num [numF2, denF2]) (by norm_num [numF2, denF2])
  have heq : ismagilovLambdaTwo = numF2 ismagilovRootTwo / denF2 ismagilovRootTwo := by
    have hd1 : 162 * (ismagilovRootTwo + 1) ^ 2 * (2 * ismagilovRootTwo - 1) ≠ 0 := by
      have : 2 * ismagilovRootTwo - 1 > 0 := by linarith [hrb.1]
      have : ismagilovRootTwo + 1 > 0 := by linarith [hr.1]
      positivity
    have hd2 : denF2 ismagilovRootTwo ≠ 0 := by
      unfold denF2
      have h1 : 0 < 1 - ismagilovRootTwo := by linarith [hr.2]
      have h2 : 0 < 1 + ismagilovRootTwo := by linarith [hr.1]
      positivity
    unfold ismagilovLambdaTwo
    dsimp only
    rw [div_eq_div_iff hd1 hd2]
    unfold numF2 denF2
    have hpoly := ismagilovPolyTwo_ismagilovRootTwo
    simp only [ismagilovPolyTwo_apply] at hpoly
    linear_combination
      -(81 * (1 + ismagilovRootTwo) ^ 2 *
        ((3 - ismagilovRootTwo) * (3 + ismagilovRootTwo))) * hpoly
  rwa [← heq] at hres

/-- Sharp rational bracket `16.4617 < ismagilovLambdaTwo < 16.4618`. -/
theorem ismagilovLambdaTwo_bounds :
    16.4617 < ismagilovLambdaTwo ∧ ismagilovLambdaTwo < 16.4618 :=
  ismagilovTwo_pkg.1

/-- The Theorem F(ii) algebraic majorant at $r = 1/3$ for $a \in [1/3, 1]$. -/
noncomputable def ismagilovTwoMajorant (lam a : ℝ) : ℝ :=
  ((1 + 3 * a) / (3 + a)) ^ 2 + (1 - a ^ 2) / (3 - a) +
    16 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2 + lam * (9 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2) ^ 2

/-- Evaluation formula for `ismagilovTwoMajorant`. -/
@[simp]
theorem ismagilovTwoMajorant_apply (lam a : ℝ) :
    ismagilovTwoMajorant lam a =
      ((1 + 3 * a) / (3 + a)) ^ 2 + (1 - a ^ 2) / (3 - a) +
        16 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2 +
        lam * (9 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2) ^ 2 := by
  rfl

/-- Theorem F(ii) majorant bound `ismagilovTwoMajorant ismagilovLambdaTwo a ≤ 1` for
`a ∈ [1/3, 1]`. -/
theorem ismagilovTwoMajorant_le_one {a : ℝ} (ha : a ∈ Icc (1 / 3) 1) :
    ismagilovTwoMajorant ismagilovLambdaTwo a ≤ 1 := by
  rcases eq_or_lt_of_le ha.2 with rfl | ha1
  · simp [ismagilovTwoMajorant_apply]; norm_num
  · have h := ismagilovTwo_pkg.2.1 a ⟨by linarith [ha.1], ha1⟩
    rw [ismagilovTwoMajorant_apply]; linarith

/-- Equality holds in Theorem F(ii) at `a = ismagilovRootTwo`. -/
theorem ismagilovTwoMajorant_ismagilovRootTwo_eq_one :
    ismagilovTwoMajorant ismagilovLambdaTwo ismagilovRootTwo = 1 := by
  have h := ismagilovTwo_pkg.2.2
  rw [ismagilovTwoMajorant_apply]; linarith

/-- Sharpness of `ismagilovLambdaTwo`: any `lam > ismagilovLambdaTwo` violates the bound at
`ismagilovRootTwo`. -/
theorem ismagilovTwoMajorant_sharp {lam : ℝ} (hlam : ismagilovLambdaTwo < lam) :
    1 < ismagilovTwoMajorant lam ismagilovRootTwo := by
  have hR := sq_quot_pos ismagilovRootTwo_mem
  have heq := ismagilovTwoMajorant_ismagilovRootTwo_eq_one
  simp only [ismagilovTwoMajorant_apply] at heq ⊢
  nlinarith [mul_pos (sub_pos.mpr hlam) hR]

/-- The 4-decimal rounded display `16.4618` exceeds `ismagilovLambdaTwo` and pushes the
Theorem F(ii) majorant strictly above `1` at `ismagilovRootTwo`. -/
theorem ismagilovTwoMajorant_rounded_gt_one :
    1 < ismagilovTwoMajorant (164618 / 10000) ismagilovRootTwo :=
  ismagilovTwoMajorant_sharp (by linarith [ismagilovLambdaTwo_bounds.2])

/-- The Cauchy–Schwarz branch majorant for Theorem F(ii) on `a ∈ [0, 1/3]`. -/
noncomputable def ismagilovTwoCSMajorant (lam a : ℝ) : ℝ :=
  ((1 + 3 * a) / (3 + a)) ^ 2 + Real.sqrt (1 - a ^ 2) / Real.sqrt 8 +
    16 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2 + lam * (9 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2) ^ 2

/-- Evaluation formula for `ismagilovTwoCSMajorant`. -/
@[simp]
theorem ismagilovTwoCSMajorant_apply (lam a : ℝ) :
    ismagilovTwoCSMajorant lam a =
      ((1 + 3 * a) / (3 + a)) ^ 2 + Real.sqrt (1 - a ^ 2) / Real.sqrt 8 +
        16 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2 +
        lam * (9 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2) ^ 2 := by
  rfl

/-- Cauchy–Schwarz branch of Theorem F(ii): `ismagilovTwoCSMajorant ismagilovLambdaTwo a ≤ 1` for
`a ∈ [0, 1/3]`. -/
theorem ismagilovTwoCSMajorant_le_one {a : ℝ} (ha : a ∈ Icc 0 (1 / 3)) :
    ismagilovTwoCSMajorant ismagilovLambdaTwo a ≤ 1 := by
  have hsqrt := sqrt_one_sub_sq_div_sqrt_eight_le ha
  have hlam : ismagilovLambdaTwo ≤ 17 := ismagilovLambdaTwo_bounds.2.le.trans (by norm_num)
  have hS_nn : 0 ≤ (9 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2) ^ 2 := sq_nonneg _
  have h3a : 3 + a ≠ 0 := by linarith [ha.1]
  have h9a : 9 - a ^ 2 ≠ 0 := by nlinarith [ha.1, ha.2]
  let x : ℝ := 3 * a
  let w : ℝ := 1 - 3 * a
  have hx : 0 ≤ x := by dsimp [x]; linarith [ha.1]
  have hw : 0 ≤ w := by dsimp [w]; linarith [ha.2]
  have hden : 0 < 96 * (3 + a) ^ 2 * (9 - a ^ 2) ^ 4 := by
    have : 3 + a > 0 := by linarith [ha.1]
    have : 9 - a ^ 2 > 0 := by nlinarith [ha.1, ha.2]
    positivity
  have hpoly : 0 ≤ (1 - (((1 + 3 * a) / (3 + a)) ^ 2 + (17 / 48 : ℝ) * (1 - a ^ 2 / 2) +
      16 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2 +
      17 * (9 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2) ^ 2)) *
      (96 * (3 + a) ^ 2 * (9 - a ^ 2) ^ 4) := by
    have hid : (1 - (((1 + 3 * a) / (3 + a)) ^ 2 + (17 / 48 : ℝ) * (1 - a ^ 2 / 2) +
        16 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2 +
        17 * (9 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2) ^ 2)) *
        (96 * (3 + a) ^ 2 * (9 - a ^ 2) ^ 4) =
        (383546284110 * w ^ 12 + 4092710045796 * x * w ^ 11 +
          19787558871303 * x ^ 2 * w ^ 10 + 57276697881492 * x ^ 3 * w ^ 9 +
          110454246069444 * x ^ 4 * w ^ 8 + 149340597892128 * x ^ 5 * w ^ 7 +
          144958511275920 * x ^ 6 * w ^ 6 + 101574639731520 * x ^ 7 * w ^ 5 +
          50834655884736 * x ^ 8 * w ^ 4 + 17626751096832 * x ^ 9 * w ^ 3 +
          3980683026432 * x ^ 10 * w ^ 2 + 515441295360 * x ^ 11 * w +
          27636531200 * x ^ 12) / 531441 := by
      dsimp only [x, w]; field_simp [h3a, h9a]; ring
    rw [hid]; positivity
  rw [ismagilovTwoCSMajorant_apply]
  nlinarith [mul_le_mul_of_nonneg_right hlam hS_nn]

end Papers.arxiv_2512_04768
