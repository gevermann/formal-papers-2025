module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Halina Wiśniewska, "Weierstrass functions
   and a generalization of the additive-multiplicative Weierstrass inequality",
   arXiv:2512.04650 (v1), https://arxiv.org/abs/2512.04650. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2512_04650.Criteria

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Classical Trigonometric and Inverse-Trigonometric Weierstrass Examples

Concrete trigonometric and inverse-trigonometric examples of Weierstrass and non-Weierstrass
submultiplicative functions on `(0, 1]`, formalizing Section 3 of Halina Wiśniewska,
*"Weierstrass functions and a generalization of the additive-multiplicative Weierstrass
inequality"* (`arXiv:2512.04650v1`).

## Main declarations

* `Papers.arxiv_2512_04650.fourDivPiMulArctan`,
  `Papers.arxiv_2512_04650.fourDivPiMulArctan_def`,
  `Papers.arxiv_2512_04650.fourDivPiMulArctan_apply`,
  `Papers.arxiv_2512_04650.isSubmultiplicativeOn_fourDivPiMulArctan`,
  `Papers.arxiv_2512_04650.strictMonoOn_weierstrassDerivOp_fourDivPiMulArctan`,
  `Papers.arxiv_2512_04650.isLeftWeierstrass_fourDivPiMulArctan`,
  `Papers.arxiv_2512_04650.strict_isLeftWeierstrass_fourDivPiMulArctan`,
  `Papers.arxiv_2512_04650.isWeierstrassFun_fourDivPiMulArctan`,
  `Papers.arxiv_2512_04650.arctan_tan_mul_tan_ineq`,
  `Papers.arxiv_2512_04650.arctan_prod_tan_ineq`,
  `Papers.arxiv_2512_04650.fourDivPiMulArctanEquiv`,
  `Papers.arxiv_2512_04650.fourDivPiMulArctanEquiv_coe`,
  `Papers.arxiv_2512_04650.fourDivPiMulArctanEquiv_coe_apply`,
  `Papers.arxiv_2512_04650.fourDivPiMulArctanEquiv_symm_coe`,
  `Papers.arxiv_2512_04650.fourDivPiMulArctanEquiv_ne_refl`,
  `Papers.arxiv_2512_04650.weierstrass_equiv_ineq_fourDivPiMulArctan`,
  `Papers.arxiv_2512_04650.weierstrass_equiv_prod_ineq_fourDivPiMulArctan`:
  submultiplicativity, left-Weierstrass, strict left-Weierstrass, and Weierstrass properties of
  `x ↦ (4 / π) * arctan x` on `(0, 1]`, the resulting binary and `n`-ary tangent-arctangent
  inequalities, and the non-identity equivalence `(0, 1] ≃ (0, 1]` instantiating Theorem 1.
* `Papers.arxiv_2512_04650.sinMulDivSin`, `Papers.arxiv_2512_04650.sinMulDivSin_def`,
  `Papers.arxiv_2512_04650.sinMulDivSin_apply`,
  `Papers.arxiv_2512_04650.sqrtTwoMulSinPiDivFour`,
  `Papers.arxiv_2512_04650.sqrtTwoMulSinPiDivFour_def`,
  `Papers.arxiv_2512_04650.sqrtTwoMulSinPiDivFour_apply`,
  `Papers.arxiv_2512_04650.sqrtTwoMulSinPiDivFour_eq_sinMulDivSin`,
  `Papers.arxiv_2512_04650.isSubmultiplicativeOn_sinMulDivSin`,
  `Papers.arxiv_2512_04650.strictMonoOn_weierstrassDerivOp_sinMulDivSin`,
  `Papers.arxiv_2512_04650.isLeftWeierstrass_sinMulDivSin`,
  `Papers.arxiv_2512_04650.isWeierstrassFun_sinMulDivSin`,
  `Papers.arxiv_2512_04650.isSubmultiplicativeOn_sqrtTwoMulSinPiDivFour`,
  `Papers.arxiv_2512_04650.isLeftWeierstrass_sqrtTwoMulSinPiDivFour`,
  `Papers.arxiv_2512_04650.strict_isLeftWeierstrass_sqrtTwoMulSinPiDivFour`,
  `Papers.arxiv_2512_04650.isWeierstrassFun_sqrtTwoMulSinPiDivFour`,
  `Papers.arxiv_2512_04650.sin_arcsin_mul_arcsin_repaired_ineq`,
  `Papers.arxiv_2512_04650.sin_arcsin_prod_repaired_ineq`,
  `Papers.arxiv_2512_04650.sqrtTwoMulSinPiDivFourEquiv`,
  `Papers.arxiv_2512_04650.sqrtTwoMulSinPiDivFourEquiv_coe`,
  `Papers.arxiv_2512_04650.sqrtTwoMulSinPiDivFourEquiv_coe_apply`,
  `Papers.arxiv_2512_04650.sqrtTwoMulSinPiDivFourEquiv_symm_coe`,
  `Papers.arxiv_2512_04650.sqrtTwoMulSinPiDivFourEquiv_ne_refl`,
  `Papers.arxiv_2512_04650.weierstrass_equiv_ineq_sqrtTwoMulSinPiDivFour`,
  `Papers.arxiv_2512_04650.weierstrass_equiv_prod_ineq_sqrtTwoMulSinPiDivFour`,
  `Papers.arxiv_2512_04650.not_isSubmultiplicativeOn_sin_pi_div_four_mul`,
  `Papers.arxiv_2512_04650.not_isWeierstrassFun_sin_pi_div_four_mul`,
  `Papers.arxiv_2512_04650.not_sin_arcsin_mul_arcsin_unnormalized_ineq`:
  submultiplicativity and Weierstrass property of `x ↦ sin (a * x) / sin a` for `a ∈ (0, π / 4]`,
  the normalized specialization `x ↦ √2 * sin (π / 4 * x)`, its strict left-Weierstrass property,
  the repaired `sin`-`arcsin` binary and `n`-ary inequalities, the non-identity equivalence
  `(0, 1] ≃ (0, 1]` instantiating Theorem 1 in binary and `n`-ary form, and
  disproofs of the unnormalized `sin (π / 4 * x)` formulation.
* `Papers.arxiv_2512_04650.cosDivCosOne`, `Papers.arxiv_2512_04650.cosDivCosOne_def`,
  `Papers.arxiv_2512_04650.cosDivCosOne_apply`,
  `Papers.arxiv_2512_04650.isSubmultiplicativeOn_cosDivCosOne`,
  `Papers.arxiv_2512_04650.strictAntiOn_weierstrassDerivOp_cosDivCosOne`,
  `Papers.arxiv_2512_04650.isRightWeierstrass_cosDivCosOne`,
  `Papers.arxiv_2512_04650.strict_isRightWeierstrass_cosDivCosOne`,
  `Papers.arxiv_2512_04650.not_isLeftWeierstrass_cosDivCosOne`,
  `Papers.arxiv_2512_04650.not_isWeierstrassFun_cosDivCosOne`:
  submultiplicativity, right-Weierstrass property, and strict right-Weierstrass inequality of
  `x ↦ cos x / cos 1` on `(0, 1]`, together with the negative answer to `(Q3)` showing it is
  neither left-Weierstrass nor a Weierstrass function.

## Source correspondence

* `WeierstrassaInequality.tex` (Section 3, `arXiv:2512.04650v1`):
  * Example 1 and Theorem 1 witness:
    `Papers.arxiv_2512_04650.fourDivPiMulArctan`,
    `Papers.arxiv_2512_04650.isSubmultiplicativeOn_fourDivPiMulArctan`,
    `Papers.arxiv_2512_04650.strictMonoOn_weierstrassDerivOp_fourDivPiMulArctan`,
    `Papers.arxiv_2512_04650.isLeftWeierstrass_fourDivPiMulArctan`,
    `Papers.arxiv_2512_04650.strict_isLeftWeierstrass_fourDivPiMulArctan`,
    `Papers.arxiv_2512_04650.isWeierstrassFun_fourDivPiMulArctan`,
    `Papers.arxiv_2512_04650.arctan_tan_mul_tan_ineq`,
    `Papers.arxiv_2512_04650.arctan_prod_tan_ineq`,
    `Papers.arxiv_2512_04650.fourDivPiMulArctanEquiv`,
    `Papers.arxiv_2512_04650.weierstrass_equiv_ineq_fourDivPiMulArctan`,
    `Papers.arxiv_2512_04650.weierstrass_equiv_prod_ineq_fourDivPiMulArctan`.
  * Example 2 (`\label{prz2}`, repaired): `Papers.arxiv_2512_04650.sinMulDivSin`,
    `Papers.arxiv_2512_04650.sqrtTwoMulSinPiDivFour`,
    `Papers.arxiv_2512_04650.isSubmultiplicativeOn_sinMulDivSin`,
    `Papers.arxiv_2512_04650.strictMonoOn_weierstrassDerivOp_sinMulDivSin`,
    `Papers.arxiv_2512_04650.isLeftWeierstrass_sinMulDivSin`,
    `Papers.arxiv_2512_04650.isWeierstrassFun_sinMulDivSin`,
    `Papers.arxiv_2512_04650.isSubmultiplicativeOn_sqrtTwoMulSinPiDivFour`,
    `Papers.arxiv_2512_04650.isLeftWeierstrass_sqrtTwoMulSinPiDivFour`,
    `Papers.arxiv_2512_04650.strict_isLeftWeierstrass_sqrtTwoMulSinPiDivFour`,
    `Papers.arxiv_2512_04650.isWeierstrassFun_sqrtTwoMulSinPiDivFour`,
    `Papers.arxiv_2512_04650.sin_arcsin_mul_arcsin_repaired_ineq`,
    `Papers.arxiv_2512_04650.sin_arcsin_prod_repaired_ineq`,
    `Papers.arxiv_2512_04650.sqrtTwoMulSinPiDivFourEquiv`,
    `Papers.arxiv_2512_04650.weierstrass_equiv_ineq_sqrtTwoMulSinPiDivFour`,
    `Papers.arxiv_2512_04650.weierstrass_equiv_prod_ineq_sqrtTwoMulSinPiDivFour`.
  * Example 3 and negative answer to `(Q3)`:
    `Papers.arxiv_2512_04650.cosDivCosOne`,
    `Papers.arxiv_2512_04650.isSubmultiplicativeOn_cosDivCosOne`,
    `Papers.arxiv_2512_04650.strictAntiOn_weierstrassDerivOp_cosDivCosOne`,
    `Papers.arxiv_2512_04650.isRightWeierstrass_cosDivCosOne`,
    `Papers.arxiv_2512_04650.strict_isRightWeierstrass_cosDivCosOne`,
    `Papers.arxiv_2512_04650.not_isLeftWeierstrass_cosDivCosOne`,
    `Papers.arxiv_2512_04650.not_isWeierstrassFun_cosDivCosOne`.

## Formalization notes

* In `arXiv:2512.04650v1` Example 2, the unnormalized function
  `x ↦ sin (π / 4 * x)` does not satisfy `f 1 = 1` (since `sin (π / 4) = √2 / 2 ≠ 1`), is not
  submultiplicative on `(0, 1]` (since `sin (π / 4) > (sin (π / 4))^2`), and its stated
  inverse inequality fails at `x = y = 1` (`1 ≤ sin π = 0`). The repaired statement uses the
  normalized function `x ↦ √2 * sin (π / 4 * x)` (matching `x ↦ sin (a * x) / sin a` at
  `a = π / 4`), with inverse `x ↦ (4 / π) * arcsin (x / √2)`.
* See `Papers/arxiv_2512_04650/README.md` (`## Formalization Notes`) for details and
  counterexamples.
-/

public section

namespace Papers.arxiv_2512_04650

section ArctanExample

/-- Normalized arctangent example `x ↦ (4 / π) * arctan x`. -/
@[expose] noncomputable def fourDivPiMulArctan (x : ℝ) : ℝ :=
  (4 / Real.pi) * Real.arctan x

/-- Definitional equality for `Papers.arxiv_2512_04650.fourDivPiMulArctan`. -/
theorem fourDivPiMulArctan_def :
    fourDivPiMulArctan = fun x ↦ (4 / Real.pi) * Real.arctan x :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2512_04650.fourDivPiMulArctan`. -/
@[simp, grind =]
theorem fourDivPiMulArctan_apply (x : ℝ) :
    fourDivPiMulArctan x = (4 / Real.pi) * Real.arctan x :=
  rfl

private lemma fourDivPiMulArctan_pos {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    0 < fourDivPiMulArctan x := by
  rw [fourDivPiMulArctan_apply]
  exact mul_pos (div_pos (by norm_num) Real.pi_pos) (Real.arctan_pos.mpr hx.1)

private lemma fourDivPiMulArctan_one : fourDivPiMulArctan 1 = 1 := by
  rw [fourDivPiMulArctan_apply, Real.arctan_one]
  field_simp [Real.pi_ne_zero]

private lemma hasDerivAt_fourDivPiMulArctan (x : ℝ) :
    HasDerivAt fourDivPiMulArctan ((4 / Real.pi) * (1 / (1 + x ^ 2))) x := by
  simpa only [fourDivPiMulArctan_def] using (Real.hasDerivAt_arctan x).const_mul (4 / Real.pi)

/-- The function `x ↦ (4 / π) * arctan x` is submultiplicative on `(0, 1]`. -/
theorem isSubmultiplicativeOn_fourDivPiMulArctan :
    IsSubmultiplicativeOn fourDivPiMulArctan (Set.Ioc (0 : ℝ) 1) := by
  let f' : ℝ → ℝ := fun x ↦ (4 / Real.pi) * (1 / (1 + x ^ 2))
  let k : ℝ → ℝ := fun x ↦ x / ((1 + x ^ 2) * Real.arctan x)
  have hk_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt k (((1 - x ^ 2) * Real.arctan x - x) /
        ((1 + x ^ 2) * Real.arctan x) ^ 2) x := by
    intro x hx
    have h1px2 : 0 < 1 + x ^ 2 := by positivity
    have harctan_pos : 0 < Real.arctan x := Real.arctan_pos.mpr hx.1
    have hden_pos : 0 < (1 + x ^ 2) * Real.arctan x := mul_pos h1px2 harctan_pos
    have hsq : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
      have hfun : (fun t : ℝ ↦ 1 + t ^ 2) = fun t ↦ 1 + t * t := by ext t; ring
      rw [hfun]
      exact ((hasDerivAt_const x (1 : ℝ)).fun_add
        ((hasDerivAt_id' x).fun_mul (hasDerivAt_id' x))).congr_deriv (by ring)
    have hden : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) * Real.arctan t)
        (2 * x * Real.arctan x + 1) x := by
      refine (hsq.fun_mul (Real.hasDerivAt_arctan x)).congr_deriv ?_
      field_simp [h1px2.ne']
    exact ((hasDerivAt_id' x).fun_div hden hden_pos.ne').congr_deriv (by ring)
  have hk_anti : AntitoneOn k (Set.Ioo (0 : ℝ) 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo 0 1)
      (f' := fun x ↦ ((1 - x ^ 2) * Real.arctan x - x) / ((1 + x ^ 2) * Real.arctan x) ^ 2)
      (fun x hx ↦ (hk_deriv x hx).continuousAt.continuousWithinAt) ?_ ?_
    · intro x hx
      rw [interior_Ioo] at hx
      exact (hk_deriv x hx).hasDerivWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      have hsq_nonneg : 0 ≤ x ^ 2 * Real.arctan x :=
        mul_nonneg (sq_nonneg x) (Real.arctan_nonneg.mpr hx.1.le)
      have hnum : (1 - x ^ 2) * Real.arctan x - x ≤ 0 := by
        linarith [Real.arctan_le_self hx.1.le]
      exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg _)
  have hanti : AntitoneOn (fun x ↦ x * f' x / fourDivPiMulArctan x)
      (interior (Set.Ioc (0 : ℝ) 1)) := by
    rw [interior_Ioc]
    intro x hx y hy hxy
    have hxy_le := hk_anti hx hy hxy
    have h_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t * f' t / fourDivPiMulArctan t = k t := by
      intro t ht
      simp only [f', fourDivPiMulArctan_apply, k]
      field_simp [Real.pi_ne_zero]
    dsimp only
    rw [h_eq x hx, h_eq y hy]
    exact hxy_le
  exact isSubmultiplicativeOn_of_antitoneOn_mul_div isWeierstrassInterval_Ioc_zero_one
    (fun _ hx ↦ fourDivPiMulArctan_pos hx) fourDivPiMulArctan_one
    (fun x _ ↦ (hasDerivAt_fourDivPiMulArctan x).continuousAt.continuousWithinAt)
    (fun x _ ↦ hasDerivAt_fourDivPiMulArctan x) hanti

/-- The differential operator `weierstrassDerivOp fourDivPiMulArctan (Set.Ioc 0 1)` is strictly
increasing on `(0, 1]`. -/
theorem strictMonoOn_weierstrassDerivOp_fourDivPiMulArctan :
    StrictMonoOn (weierstrassDerivOp fourDivPiMulArctan (Set.Ioc (0 : ℝ) 1))
      (Set.Ioc (0 : ℝ) 1) := by
  let h : ℝ → ℝ := fun x ↦ (4 / Real.pi) * (x / (1 + x ^ 2))
  have hh_deriv : ∀ x : ℝ,
      HasDerivAt h ((4 / Real.pi) * ((1 - x ^ 2) / (1 + x ^ 2) ^ 2)) x := by
    intro x
    have h1px2 : 0 < 1 + x ^ 2 := by positivity
    have hsq : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
      have hfun : (fun t : ℝ ↦ 1 + t ^ 2) = fun t ↦ 1 + t * t := by ext t; ring
      rw [hfun]
      exact ((hasDerivAt_const x (1 : ℝ)).fun_add
        ((hasDerivAt_id' x).fun_mul (hasDerivAt_id' x))).congr_deriv (by ring)
    exact (((hasDerivAt_id' x).fun_div hsq h1px2.ne').congr_deriv (by ring)).const_mul
      (4 / Real.pi)
  have hh_mono : StrictMonoOn h (Set.Ioc (0 : ℝ) 1) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioc 0 1)
      (fun x _ ↦ (hh_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hh_deriv x).hasDerivWithinAt) ?_
    intro x hx
    rw [interior_Ioc] at hx
    have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    exact mul_pos (div_pos (by norm_num) Real.pi_pos) (div_pos h1mx2 (by positivity))
  have hop_eq : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      weierstrassDerivOp fourDivPiMulArctan (Set.Ioc (0 : ℝ) 1) x = h x := by
    intro x hx
    rw [weierstrassDerivOp_eq_mul_of_hasDerivWithinAt
      (hasDerivAt_fourDivPiMulArctan x).hasDerivWithinAt (uniqueDiffOn_Ioc (0 : ℝ) 1 x hx)]
    simp only [h]
    ring
  intro x hx y hy hxy
  rw [hop_eq x hx, hop_eq y hy]
  exact hh_mono hx hy hxy

/-- The function `x ↦ (4 / π) * arctan x` is left-Weierstrass on `(0, 1]`. -/
theorem isLeftWeierstrass_fourDivPiMulArctan :
    IsLeftWeierstrass fourDivPiMulArctan (Set.Ioc (0 : ℝ) 1) := by
  refine isLeftWeierstrass_of_monotoneOn_weierstrassDerivOp isWeierstrassInterval_Ioc_zero_one
    (fun _ hx ↦ fourDivPiMulArctan_pos hx) fourDivPiMulArctan_one ?_
    (strictMonoOn_weierstrassDerivOp_fourDivPiMulArctan.monotoneOn.mono interior_subset)
  exact (contDiff_const.mul (Real.contDiff_arctan (n := 1))).contDiffOn.congr
    fun _ _ ↦ fourDivPiMulArctan_apply _

/-- Strict left-Weierstrass inequality for `x ↦ (4 / π) * arctan x` on `(0, 1]`:
`fourDivPiMulArctan x + fourDivPiMulArctan y - 1 < fourDivPiMulArctan (x * y)` for
`x, y ∈ (0, 1]` with `x ≠ 1` and `y ≠ 1`. -/
theorem strict_isLeftWeierstrass_fourDivPiMulArctan :
    ∀ x ∈ Set.Ioc (0 : ℝ) 1, x ≠ 1 → ∀ y ∈ Set.Ioc (0 : ℝ) 1, y ≠ 1 →
      fourDivPiMulArctan x + fourDivPiMulArctan y - 1 < fourDivPiMulArctan (x * y) :=
  strict_isLeftWeierstrass_of_strictMonoOn_weierstrassDerivOp
    isWeierstrassInterval_Ioc_zero_one fourDivPiMulArctan_one
    ((contDiff_const.mul (Real.contDiff_arctan (n := 1))).contDiffOn.congr
      fun _ _ ↦ fourDivPiMulArctan_apply _)
    (strictMonoOn_weierstrassDerivOp_fourDivPiMulArctan.mono interior_subset)

/-- The function `x ↦ (4 / π) * arctan x` is a Weierstrass function on `(0, 1]`. -/
theorem isWeierstrassFun_fourDivPiMulArctan :
    IsWeierstrassFun fourDivPiMulArctan (Set.Ioc (0 : ℝ) 1) :=
  (isWeierstrassFun_iff_isLeftWeierstrass_and_isSubmultiplicativeOn _ _).mpr
    ⟨isLeftWeierstrass_fourDivPiMulArctan, isSubmultiplicativeOn_fourDivPiMulArctan⟩

private lemma tan_pi_div_four_mul_mapsTo :
    Set.MapsTo (fun x ↦ Real.tan (Real.pi / 4 * x)) (Set.Ioc (0 : ℝ) 1) (Set.Ioc (0 : ℝ) 1) := by
  intro x hx
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlt : -(Real.pi / 2) < Real.pi / 4 * x := by nlinarith [hx.1]
  have hle : Real.pi / 4 * x ≤ Real.pi / 4 := by nlinarith [hx.2]
  have hlt2 : Real.pi / 4 * x < Real.pi / 2 := by linarith
  have hpos_sin : 0 < Real.sin (Real.pi / 4 * x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos (by positivity) hx.1) (by linarith)
  have hpos_cos : 0 < Real.cos (Real.pi / 4 * x) :=
    Real.cos_pos_of_mem_Ioo ⟨hlt, hlt2⟩
  refine ⟨?_, ?_⟩
  · dsimp only
    rw [Real.tan_eq_sin_div_cos]
    exact div_pos hpos_sin hpos_cos
  · have hmono := Real.strictMonoOn_tan.monotoneOn
      (⟨hlt, hlt2⟩ : Real.pi / 4 * x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
      (⟨by linarith, by linarith⟩ : Real.pi / 4 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) hle
    simpa [Real.tan_pi_div_four] using hmono

private lemma tan_pi_div_four_mul_rightInvOn :
    Set.RightInvOn (fun x ↦ Real.tan (Real.pi / 4 * x)) fourDivPiMulArctan
      (Set.Ioc (0 : ℝ) 1) := by
  intro x hx
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlt : -(Real.pi / 2) < Real.pi / 4 * x := by nlinarith [hx.1]
  have hlt2 : Real.pi / 4 * x < Real.pi / 2 := by nlinarith [hx.2]
  rw [fourDivPiMulArctan_apply, Real.arctan_tan hlt hlt2]
  field_simp [Real.pi_ne_zero]

/-- Binary inverse Weierstrass inequality for `x ↦ (4 / π) * arctan x`: for `x, y ∈ (0, 1]`,
`x + y - 1 ≤ (4 / π) * arctan (tan (π / 4 * x) * tan (π / 4 * y)) ≤ x * y`. -/
theorem arctan_tan_mul_tan_ineq {x y : ℝ}
    (hx : x ∈ Set.Ioc (0 : ℝ) 1) (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    x + y - 1 ≤ (4 / Real.pi) * Real.arctan (Real.tan (Real.pi / 4 * x) *
        Real.tan (Real.pi / 4 * y)) ∧
      (4 / Real.pi) * Real.arctan (Real.tan (Real.pi / 4 * x) *
        Real.tan (Real.pi / 4 * y)) ≤ x * y :=
  weierstrass_inv_ineq isWeierstrassFun_fourDivPiMulArctan tan_pi_div_four_mul_mapsTo
    tan_pi_div_four_mul_rightInvOn hx hy

/-- `n`-ary inverse Weierstrass inequality (`2 ≤ n`) for `x ↦ (4 / π) * arctan x`: for
`x : Fin n → ℝ` with `x i ∈ (0, 1]`,
`∑ i, x i - (n - 1) ≤ (4 / π) * arctan (∏ i, tan (π / 4 * x i)) ≤ ∏ i, x i`. -/
theorem arctan_prod_tan_ineq {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ)
    (hx : ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1) :
    ∑ i, x i - ((n : ℝ) - 1) ≤
        (4 / Real.pi) * Real.arctan (∏ i, Real.tan (Real.pi / 4 * x i)) ∧
      (4 / Real.pi) * Real.arctan (∏ i, Real.tan (Real.pi / 4 * x i)) ≤ ∏ i, x i :=
  weierstrass_inv_prod_ineq isWeierstrassInterval_Ioc_zero_one isWeierstrassFun_fourDivPiMulArctan
    tan_pi_div_four_mul_mapsTo tan_pi_div_four_mul_rightInvOn hn x hx

private lemma fourDivPiMulArctan_mapsTo :
    Set.MapsTo fourDivPiMulArctan (Set.Ioc (0 : ℝ) 1) (Set.Ioc (0 : ℝ) 1) := by
  intro x hx
  refine ⟨fourDivPiMulArctan_pos hx, ?_⟩
  rw [fourDivPiMulArctan_apply]
  have hmono : Real.arctan x ≤ Real.arctan 1 := Real.arctan_mono hx.2
  rw [Real.arctan_one] at hmono
  calc
    (4 / Real.pi) * Real.arctan x ≤ (4 / Real.pi) * (Real.pi / 4) :=
      mul_le_mul_of_nonneg_left hmono (div_nonneg (by norm_num) Real.pi_pos.le)
    _ = 1 := by field_simp [Real.pi_ne_zero]

/-- Order-preserving equivalence `(0, 1] ≃ (0, 1]` given by `x ↦ (4 / π) * arctan x` and its
inverse `y ↦ tan (π / 4 * y)`, providing a non-identity witness for Theorem 1.
-/
noncomputable def fourDivPiMulArctanEquiv : Set.Ioc (0 : ℝ) 1 ≃ Set.Ioc (0 : ℝ) 1 where
  toFun x := ⟨fourDivPiMulArctan x.1, fourDivPiMulArctan_mapsTo x.2⟩
  invFun y := ⟨Real.tan (Real.pi / 4 * y.1), tan_pi_div_four_mul_mapsTo y.2⟩
  left_inv x := by
    ext
    dsimp only
    rw [fourDivPiMulArctan_apply]
    have harg : Real.pi / 4 * ((4 / Real.pi) * Real.arctan x.1) = Real.arctan x.1 := by
      field_simp [Real.pi_ne_zero]
    rw [harg, Real.tan_arctan]
  right_inv y := by
    ext
    exact tan_pi_div_four_mul_rightInvOn y.2

private lemma fourDivPiMulArctanEquiv_coe_aux (x : Set.Ioc (0 : ℝ) 1) :
    (fourDivPiMulArctanEquiv x : ℝ) = fourDivPiMulArctan x.1 :=
  rfl

private lemma fourDivPiMulArctanEquiv_symm_coe_aux (y : Set.Ioc (0 : ℝ) 1) :
    (fourDivPiMulArctanEquiv.symm y : ℝ) = Real.tan (Real.pi / 4 * y.1) :=
  rfl

/-- Coercion formula for `Papers.arxiv_2512_04650.fourDivPiMulArctanEquiv`. -/
theorem fourDivPiMulArctanEquiv_coe (x : Set.Ioc (0 : ℝ) 1) :
    (fourDivPiMulArctanEquiv x : ℝ) = fourDivPiMulArctan x.1 :=
  fourDivPiMulArctanEquiv_coe_aux x

/-- Simplified coercion formula for `Papers.arxiv_2512_04650.fourDivPiMulArctanEquiv`. -/
@[simp]
theorem fourDivPiMulArctanEquiv_coe_apply (x : Set.Ioc (0 : ℝ) 1) :
    (fourDivPiMulArctanEquiv x : ℝ) = (4 / Real.pi) * Real.arctan x.1 :=
  fourDivPiMulArctanEquiv_coe_aux x

/-- Coercion formula for the inverse of `Papers.arxiv_2512_04650.fourDivPiMulArctanEquiv`. -/
@[simp]
theorem fourDivPiMulArctanEquiv_symm_coe (y : Set.Ioc (0 : ℝ) 1) :
    (fourDivPiMulArctanEquiv.symm y : ℝ) = Real.tan (Real.pi / 4 * y.1) :=
  fourDivPiMulArctanEquiv_symm_coe_aux y

/-- `Papers.arxiv_2512_04650.fourDivPiMulArctanEquiv` is not the identity equivalence on
`(0, 1]`. -/
theorem fourDivPiMulArctanEquiv_ne_refl :
    fourDivPiMulArctanEquiv ≠ Equiv.refl (Set.Ioc (0 : ℝ) 1) := by
  intro h
  have hsymm : fourDivPiMulArctanEquiv.symm = Equiv.refl (Set.Ioc (0 : ℝ) 1) := by
    rw [h, Equiv.refl_symm]
  have hy : (2 / 3 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hval := congrArg
    (fun e : Set.Ioc (0 : ℝ) 1 ≃ Set.Ioc (0 : ℝ) 1 ↦ (e ⟨2 / 3, hy⟩ : ℝ)) hsymm
  dsimp only [Equiv.refl_apply] at hval
  rw [fourDivPiMulArctanEquiv_symm_coe] at hval
  have harg : Real.pi / 4 * (2 / 3 : ℝ) = Real.pi / 6 := by ring
  rw [harg, Real.tan_pi_div_six] at hval
  have hsq : (1 / Real.sqrt 3) ^ 2 = (2 / 3 : ℝ) ^ 2 := by rw [hval]
  have h3 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  linarith

/-- Binary generalized Weierstrass inequality instantiated on `(0, 1]` with
the non-identity equivalence `Papers.arxiv_2512_04650.fourDivPiMulArctanEquiv`. -/
theorem weierstrass_equiv_ineq_fourDivPiMulArctan (x y : Set.Ioc (0 : ℝ) 1) :
    (x : ℝ) + (y : ℝ) - 1 ≤
        (fourDivPiMulArctanEquiv ⟨(fourDivPiMulArctanEquiv.symm x : ℝ) *
          (fourDivPiMulArctanEquiv.symm y : ℝ),
          isWeierstrassInterval_Ioc_zero_one.mul_mem (fourDivPiMulArctanEquiv.symm x).2
            (fourDivPiMulArctanEquiv.symm y).2⟩ : ℝ) ∧
      (fourDivPiMulArctanEquiv ⟨(fourDivPiMulArctanEquiv.symm x : ℝ) *
        (fourDivPiMulArctanEquiv.symm y : ℝ),
        isWeierstrassInterval_Ioc_zero_one.mul_mem (fourDivPiMulArctanEquiv.symm x).2
          (fourDivPiMulArctanEquiv.symm y).2⟩ : ℝ) ≤ (x : ℝ) * (y : ℝ) :=
  weierstrass_equiv_ineq isWeierstrassInterval_Ioc_zero_one
    isWeierstrassFun_fourDivPiMulArctan fourDivPiMulArctanEquiv
    fourDivPiMulArctanEquiv_coe x y

/-- `n`-ary generalized Weierstrass inequality (`2 ≤ n`) instantiated on
`(0, 1]` with `Papers.arxiv_2512_04650.fourDivPiMulArctanEquiv`. -/
theorem weierstrass_equiv_prod_ineq_fourDivPiMulArctan {n : ℕ} (hn : 2 ≤ n)
    (x : Fin n → Set.Ioc (0 : ℝ) 1) :
    ∑ i, (x i : ℝ) - ((n : ℝ) - 1) ≤
        (fourDivPiMulArctanEquiv ⟨∏ i, (fourDivPiMulArctanEquiv.symm (x i) : ℝ),
          isWeierstrassInterval_Ioc_zero_one.prod_fin_mem fun i ↦
            (fourDivPiMulArctanEquiv.symm (x i)).2⟩ : ℝ) ∧
      (fourDivPiMulArctanEquiv ⟨∏ i, (fourDivPiMulArctanEquiv.symm (x i) : ℝ),
        isWeierstrassInterval_Ioc_zero_one.prod_fin_mem fun i ↦
          (fourDivPiMulArctanEquiv.symm (x i)).2⟩ : ℝ) ≤ ∏ i, (x i : ℝ) :=
  weierstrass_equiv_prod_ineq isWeierstrassInterval_Ioc_zero_one
    isWeierstrassFun_fourDivPiMulArctan fourDivPiMulArctanEquiv
    fourDivPiMulArctanEquiv_coe hn x

end ArctanExample

section SinExample

/-- Normalized sine example family `x ↦ sin (a * x) / sin a`. -/
@[expose] noncomputable def sinMulDivSin (a x : ℝ) : ℝ :=
  Real.sin (a * x) / Real.sin a

/-- Definitional equality for `Papers.arxiv_2512_04650.sinMulDivSin`. -/
theorem sinMulDivSin_def (a : ℝ) :
    sinMulDivSin a = fun x ↦ Real.sin (a * x) / Real.sin a :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2512_04650.sinMulDivSin`. -/
@[simp, grind =]
theorem sinMulDivSin_apply (a x : ℝ) :
    sinMulDivSin a x = Real.sin (a * x) / Real.sin a :=
  rfl

/-- Repaired normalized sine example `x ↦ √2 * sin (π / 4 * x)`. -/
@[expose] noncomputable def sqrtTwoMulSinPiDivFour (x : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sin (Real.pi / 4 * x)

/-- Definitional equality for `Papers.arxiv_2512_04650.sqrtTwoMulSinPiDivFour`. -/
theorem sqrtTwoMulSinPiDivFour_def :
    sqrtTwoMulSinPiDivFour = fun x ↦ Real.sqrt 2 * Real.sin (Real.pi / 4 * x) :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2512_04650.sqrtTwoMulSinPiDivFour`. -/
@[simp, grind =]
theorem sqrtTwoMulSinPiDivFour_apply (x : ℝ) :
    sqrtTwoMulSinPiDivFour x = Real.sqrt 2 * Real.sin (Real.pi / 4 * x) :=
  rfl

/-- Equivalence between `sqrtTwoMulSinPiDivFour` and `sinMulDivSin (π / 4)`. -/
theorem sqrtTwoMulSinPiDivFour_eq_sinMulDivSin (x : ℝ) :
    sqrtTwoMulSinPiDivFour x = sinMulDivSin (Real.pi / 4) x := by
  rw [sqrtTwoMulSinPiDivFour_apply, sinMulDivSin_apply, Real.sin_pi_div_four]
  have hsqrt : Real.sqrt 2 ≠ 0 := by positivity
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp [hsqrt]
  rw [Real.sq_sqrt (by norm_num)]
  ring

private lemma sin_a_pos {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) (Real.pi / 4)) : 0 < Real.sin a :=
  Real.sin_pos_of_pos_of_lt_pi ha.1 (ha.2.trans_lt (by linarith [Real.pi_pos]))

private lemma sinMulDivSin_pos {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) (Real.pi / 4))
    {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) : 0 < sinMulDivSin a x := by
  rw [sinMulDivSin_apply]
  have hax_pos : 0 < a * x := mul_pos ha.1 hx.1
  have hax_lt : a * x < Real.pi := by
    have h1 : a * x ≤ a := mul_le_of_le_one_right ha.1.le hx.2
    linarith [ha.2, Real.pi_pos]
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi hax_pos hax_lt) (sin_a_pos ha)

private lemma sinMulDivSin_one {a : ℝ} (ha : a ∈ Set.Ioc (0 : ℝ) (Real.pi / 4)) :
    sinMulDivSin a 1 = 1 := by
  rw [sinMulDivSin_apply, mul_one, div_self (sin_a_pos ha).ne']

private lemma hasDerivAt_sinMulDivSin (a x : ℝ) :
    HasDerivAt (sinMulDivSin a) (a * Real.cos (a * x) / Real.sin a) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ a * t) a x := by
    simpa using (hasDerivAt_id x).const_mul a
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (a * t)) (Real.cos (a * x) * a) x :=
    (Real.hasDerivAt_sin (a * x)).comp x hlin
  simpa only [sinMulDivSin_def, mul_comm (Real.cos (a * x)) a] using hsin.div_const (Real.sin a)

/-- For `a ∈ (0, π / 4]`, the function `x ↦ sin (a * x) / sin a` is submultiplicative on
`(0, 1]`. -/
theorem isSubmultiplicativeOn_sinMulDivSin {a : ℝ}
    (ha : a ∈ Set.Ioc (0 : ℝ) (Real.pi / 4)) :
    IsSubmultiplicativeOn (sinMulDivSin a) (Set.Ioc (0 : ℝ) 1) := by
  let f' : ℝ → ℝ := fun x ↦ a * Real.cos (a * x) / Real.sin a
  let k : ℝ → ℝ := fun x ↦ (a * x * Real.cos (a * x)) / Real.sin (a * x)
  have hk_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt k
        ((a / 2 * (Real.sin (2 * (a * x)) - 2 * (a * x))) / (Real.sin (a * x)) ^ 2) x := by
    intro x hx
    have hax_pos : 0 < a * x := mul_pos ha.1 hx.1
    have hax_lt : a * x < Real.pi := by
      have h1 : a * x ≤ a := mul_le_of_le_one_right ha.1.le hx.2.le
      linarith [ha.2, Real.pi_pos]
    have hsin_pos : 0 < Real.sin (a * x) := Real.sin_pos_of_pos_of_lt_pi hax_pos hax_lt
    have hlin : HasDerivAt (fun t : ℝ ↦ a * t) a x := by
      simpa using (hasDerivAt_id x).const_mul a
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (a * t)) (-Real.sin (a * x) * a) x :=
      (Real.hasDerivAt_cos (a * x)).comp x hlin
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (a * t)) (Real.cos (a * x) * a) x :=
      (Real.hasDerivAt_sin (a * x)).comp x hlin
    have hnum : HasDerivAt (fun t : ℝ ↦ a * t * Real.cos (a * t))
        (a * Real.cos (a * x) + a * x * (-Real.sin (a * x) * a)) x :=
      hlin.fun_mul hcos
    refine (hnum.fun_div hsin hsin_pos.ne').congr_deriv ?_
    calc
      ((a * Real.cos (a * x) + a * x * (-Real.sin (a * x) * a)) * Real.sin (a * x) -
          a * x * Real.cos (a * x) * (Real.cos (a * x) * a)) / Real.sin (a * x) ^ 2
        = (a * (Real.sin (a * x) * Real.cos (a * x) -
            a * x * (Real.sin (a * x) ^ 2 + Real.cos (a * x) ^ 2))) / Real.sin (a * x) ^ 2 := by
          ring
      _ = (a * (Real.sin (a * x) * Real.cos (a * x) - a * x)) / Real.sin (a * x) ^ 2 := by
          rw [Real.sin_sq_add_cos_sq, mul_one]
      _ = (a / 2 * (Real.sin (2 * (a * x)) - 2 * (a * x))) / Real.sin (a * x) ^ 2 := by
          rw [Real.sin_two_mul]; ring
  have hk_anti : AntitoneOn k (Set.Ioo (0 : ℝ) 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo 0 1)
      (f' := fun x ↦ (a / 2 * (Real.sin (2 * (a * x)) - 2 * (a * x))) / (Real.sin (a * x)) ^ 2)
      (fun x hx ↦ (hk_deriv x hx).continuousAt.continuousWithinAt) ?_ ?_
    · intro x hx
      rw [interior_Ioo] at hx
      exact (hk_deriv x hx).hasDerivWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      have h2ax_pos : 0 < 2 * (a * x) := mul_pos two_pos (mul_pos ha.1 hx.1)
      have hsin_le : Real.sin (2 * (a * x)) - 2 * (a * x) ≤ 0 :=
        sub_nonpos.mpr (Real.sin_le h2ax_pos.le)
      have hnum : a / 2 * (Real.sin (2 * (a * x)) - 2 * (a * x)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_nonneg ha.1.le zero_le_two) hsin_le
      exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg _)
  have hanti : AntitoneOn (fun x ↦ x * f' x / sinMulDivSin a x)
      (interior (Set.Ioc (0 : ℝ) 1)) := by
    rw [interior_Ioc]
    intro x hx y hy hxy
    have h_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t * f' t / sinMulDivSin a t = k t := by
      intro t ht
      simp only [f', sinMulDivSin_apply, k]
      have hsin_a : Real.sin a ≠ 0 := (sin_a_pos ha).ne'
      field_simp [hsin_a]
    dsimp only
    rw [h_eq x hx, h_eq y hy]
    exact hk_anti hx hy hxy
  exact isSubmultiplicativeOn_of_antitoneOn_mul_div isWeierstrassInterval_Ioc_zero_one
    (fun _ hx ↦ sinMulDivSin_pos ha hx) (sinMulDivSin_one ha)
    (fun x _ ↦ (hasDerivAt_sinMulDivSin a x).continuousAt.continuousWithinAt)
    (fun x _ ↦ hasDerivAt_sinMulDivSin a x) hanti

/-- For `a ∈ (0, π / 4]`, the differential operator
`weierstrassDerivOp (sinMulDivSin a) (Set.Ioc 0 1)` is strictly increasing on `(0, 1]`. -/
theorem strictMonoOn_weierstrassDerivOp_sinMulDivSin {a : ℝ}
    (ha : a ∈ Set.Ioc (0 : ℝ) (Real.pi / 4)) :
    StrictMonoOn (weierstrassDerivOp (sinMulDivSin a) (Set.Ioc (0 : ℝ) 1))
      (Set.Ioc (0 : ℝ) 1) := by
  let h : ℝ → ℝ := fun x ↦ (a * x * Real.cos (a * x)) / Real.sin a
  have hh_deriv : ∀ x : ℝ,
      HasDerivAt h (a * (Real.cos (a * x) - a * x * Real.sin (a * x)) / Real.sin a) x := by
    intro x
    have hlin : HasDerivAt (fun t : ℝ ↦ a * t) a x := by
      simpa using (hasDerivAt_id x).const_mul a
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (a * t)) (-Real.sin (a * x) * a) x :=
      (Real.hasDerivAt_cos (a * x)).comp x hlin
    exact ((hlin.mul hcos).div_const (Real.sin a)).congr_deriv (by ring)
  have hh_mono : StrictMonoOn h (Set.Ioc (0 : ℝ) 1) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioc 0 1)
      (fun x _ ↦ (hh_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hh_deriv x).hasDerivWithinAt) ?_
    intro x hx
    rw [interior_Ioc] at hx
    have hax_pos : 0 < a * x := mul_pos ha.1 hx.1
    have hax_le : a * x ≤ Real.pi / 4 := by
      have h1 : a * x ≤ a := mul_le_of_le_one_right ha.1.le hx.2.le
      exact h1.trans ha.2
    have hcos_pos : 0 < Real.cos (a * x) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hsin_le : Real.sin (a * x) ≤ Real.cos (a * x) := by
      have h1 : Real.sin (a * x) ≤ Real.sin (Real.pi / 4) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos]) hax_le
      have h2 : Real.cos (Real.pi / 4) ≤ Real.cos (a * x) :=
        Real.cos_le_cos_of_nonneg_of_le_pi hax_pos.le (by linarith [Real.pi_pos]) hax_le
      linarith [Real.sin_pi_div_four, Real.cos_pi_div_four]
    have hax_lt_one : a * x < 1 := by linarith [Real.pi_lt_four]
    have hnum_pos : 0 < Real.cos (a * x) - a * x * Real.sin (a * x) := by
      nlinarith [mul_le_mul_of_nonneg_left hsin_le hax_pos.le]
    exact div_pos (mul_pos ha.1 hnum_pos) (sin_a_pos ha)
  have hop_eq : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      weierstrassDerivOp (sinMulDivSin a) (Set.Ioc (0 : ℝ) 1) x = h x := by
    intro x hx
    rw [weierstrassDerivOp_eq_mul_of_hasDerivWithinAt
      (hasDerivAt_sinMulDivSin a x).hasDerivWithinAt (uniqueDiffOn_Ioc (0 : ℝ) 1 x hx)]
    simp only [h]
    ring
  intro x hx y hy hxy
  rw [hop_eq x hx, hop_eq y hy]
  exact hh_mono hx hy hxy

/-- For `a ∈ (0, π / 4]`, the function `x ↦ sin (a * x) / sin a` is left-Weierstrass on
`(0, 1]`. -/
theorem isLeftWeierstrass_sinMulDivSin {a : ℝ}
    (ha : a ∈ Set.Ioc (0 : ℝ) (Real.pi / 4)) :
    IsLeftWeierstrass (sinMulDivSin a) (Set.Ioc (0 : ℝ) 1) := by
  refine isLeftWeierstrass_of_monotoneOn_weierstrassDerivOp isWeierstrassInterval_Ioc_zero_one
    (fun _ hx ↦ sinMulDivSin_pos ha hx) (sinMulDivSin_one ha) ?_
    ((strictMonoOn_weierstrassDerivOp_sinMulDivSin ha).monotoneOn.mono interior_subset)
  exact ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const
    (Real.sin a)).contDiffOn.congr fun _ _ ↦ sinMulDivSin_apply a _

/-- For `a ∈ (0, π / 4]`, the function `x ↦ sin (a * x) / sin a` is a Weierstrass function on
`(0, 1]`. -/
theorem isWeierstrassFun_sinMulDivSin {a : ℝ}
    (ha : a ∈ Set.Ioc (0 : ℝ) (Real.pi / 4)) :
    IsWeierstrassFun (sinMulDivSin a) (Set.Ioc (0 : ℝ) 1) :=
  (isWeierstrassFun_iff_isLeftWeierstrass_and_isSubmultiplicativeOn _ _).mpr
    ⟨isLeftWeierstrass_sinMulDivSin ha, isSubmultiplicativeOn_sinMulDivSin ha⟩

private lemma pi_div_four_mem_Ioc : Real.pi / 4 ∈ Set.Ioc (0 : ℝ) (Real.pi / 4) :=
  ⟨div_pos Real.pi_pos (by norm_num), le_rfl⟩

/-- The normalized sine function `x ↦ √2 * sin (π / 4 * x)` is submultiplicative on `(0, 1]`. -/
theorem isSubmultiplicativeOn_sqrtTwoMulSinPiDivFour :
    IsSubmultiplicativeOn sqrtTwoMulSinPiDivFour (Set.Ioc (0 : ℝ) 1) := by
  rw [isSubmultiplicativeOn_iff]
  intro x hx y hy
  simpa only [sqrtTwoMulSinPiDivFour_eq_sinMulDivSin] using
    (isSubmultiplicativeOn_sinMulDivSin pi_div_four_mem_Ioc) x hx y hy

/-- The normalized sine function `x ↦ √2 * sin (π / 4 * x)` is left-Weierstrass on `(0, 1]`. -/
theorem isLeftWeierstrass_sqrtTwoMulSinPiDivFour :
    IsLeftWeierstrass sqrtTwoMulSinPiDivFour (Set.Ioc (0 : ℝ) 1) := by
  have h := isLeftWeierstrass_sinMulDivSin pi_div_four_mem_Ioc
  rw [isLeftWeierstrass_iff] at h ⊢
  simpa only [sqrtTwoMulSinPiDivFour_eq_sinMulDivSin] using h

/-- Strict left-Weierstrass inequality for `x ↦ √2 * sin (π / 4 * x)` on `(0, 1]`:
`sqrtTwoMulSinPiDivFour x + sqrtTwoMulSinPiDivFour y - 1 < sqrtTwoMulSinPiDivFour (x * y)`
for `x, y ∈ (0, 1]` with `x ≠ 1` and `y ≠ 1`. -/
theorem strict_isLeftWeierstrass_sqrtTwoMulSinPiDivFour :
    ∀ x ∈ Set.Ioc (0 : ℝ) 1, x ≠ 1 → ∀ y ∈ Set.Ioc (0 : ℝ) 1, y ≠ 1 →
      sqrtTwoMulSinPiDivFour x + sqrtTwoMulSinPiDivFour y - 1 <
        sqrtTwoMulSinPiDivFour (x * y) := by
  have h1 : sqrtTwoMulSinPiDivFour 1 = 1 := by
    rw [sqrtTwoMulSinPiDivFour_eq_sinMulDivSin, sinMulDivSin_one pi_div_four_mem_Ioc]
  have hc : ContDiffOn ℝ 1 sqrtTwoMulSinPiDivFour (Set.Ioc (0 : ℝ) 1) :=
    (contDiff_const.mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).contDiffOn.congr
        fun _ _ ↦ sqrtTwoMulSinPiDivFour_apply _
  have hfn : sqrtTwoMulSinPiDivFour = sinMulDivSin (Real.pi / 4) :=
    funext sqrtTwoMulSinPiDivFour_eq_sinMulDivSin
  have hmono : StrictMonoOn
      (weierstrassDerivOp sqrtTwoMulSinPiDivFour (Set.Ioc (0 : ℝ) 1))
      (interior (Set.Ioc (0 : ℝ) 1)) := by
    rw [hfn]
    exact (strictMonoOn_weierstrassDerivOp_sinMulDivSin pi_div_four_mem_Ioc).mono interior_subset
  exact strict_isLeftWeierstrass_of_strictMonoOn_weierstrassDerivOp
    isWeierstrassInterval_Ioc_zero_one h1 hc hmono

/-- The normalized sine function `x ↦ √2 * sin (π / 4 * x)` is a Weierstrass function on
`(0, 1]`. -/
theorem isWeierstrassFun_sqrtTwoMulSinPiDivFour :
    IsWeierstrassFun sqrtTwoMulSinPiDivFour (Set.Ioc (0 : ℝ) 1) :=
  (isWeierstrassFun_iff_isLeftWeierstrass_and_isSubmultiplicativeOn _ _).mpr
    ⟨isLeftWeierstrass_sqrtTwoMulSinPiDivFour, isSubmultiplicativeOn_sqrtTwoMulSinPiDivFour⟩

private lemma arcsin_div_sqrtTwo_mapsTo :
    Set.MapsTo (fun x ↦ (4 / Real.pi) * Real.arcsin (x / Real.sqrt 2))
      (Set.Ioc (0 : ℝ) 1) (Set.Ioc (0 : ℝ) 1) := by
  intro x hx
  have hsqrt : 0 < Real.sqrt 2 := by positivity
  have hdiv_pos : 0 < x / Real.sqrt 2 := div_pos hx.1 hsqrt
  have hsqrt_ge_one : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hdiv_le_one : x / Real.sqrt 2 ≤ 1 :=
    (div_le_one hsqrt).mpr (hx.2.trans hsqrt_ge_one)
  have hdiv_le_sin : x / Real.sqrt 2 ≤ Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [div_le_div_iff₀ hsqrt (by norm_num)]
    nlinarith [hx.2, h2]
  have harcsin_pos : 0 < Real.arcsin (x / Real.sqrt 2) := Real.arcsin_pos.mpr hdiv_pos
  have harcsin_le : Real.arcsin (x / Real.sqrt 2) ≤ Real.pi / 4 := by
    rw [Real.arcsin_le_iff_le_sin ⟨by linarith, hdiv_le_one⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]
    exact hdiv_le_sin
  refine ⟨mul_pos (div_pos (by norm_num) Real.pi_pos) harcsin_pos, ?_⟩
  calc
    (4 / Real.pi) * Real.arcsin (x / Real.sqrt 2) ≤ (4 / Real.pi) * (Real.pi / 4) :=
      mul_le_mul_of_nonneg_left harcsin_le (div_nonneg (by norm_num) Real.pi_pos.le)
    _ = 1 := by field_simp [Real.pi_ne_zero]

private lemma arcsin_div_sqrtTwo_rightInvOn :
    Set.RightInvOn (fun x ↦ (4 / Real.pi) * Real.arcsin (x / Real.sqrt 2))
      sqrtTwoMulSinPiDivFour (Set.Ioc (0 : ℝ) 1) := by
  intro x hx
  have hsqrt : 0 < Real.sqrt 2 := by positivity
  have hsqrt_ge_one : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hdiv_le_one : x / Real.sqrt 2 ≤ 1 := (div_le_one hsqrt).mpr (hx.2.trans hsqrt_ge_one)
  have hdiv_ge_neg_one : (-1 : ℝ) ≤ x / Real.sqrt 2 := by
    linarith [div_pos hx.1 hsqrt]
  rw [sqrtTwoMulSinPiDivFour_apply]
  have harg : Real.pi / 4 * ((4 / Real.pi) * Real.arcsin (x / Real.sqrt 2)) =
      Real.arcsin (x / Real.sqrt 2) := by
    field_simp [Real.pi_ne_zero]
  rw [harg, Real.sin_arcsin hdiv_ge_neg_one hdiv_le_one]
  field_simp [hsqrt.ne']

/-- Repaired binary inverse Weierstrass inequality for `x ↦ √2 * sin (π / 4 * x)`: for
`x, y ∈ (0, 1]`,
`x + y - 1 ≤ √2 * sin (4 / π * arcsin (x / √2) * arcsin (y / √2)) ≤ x * y`. -/
theorem sin_arcsin_mul_arcsin_repaired_ineq {x y : ℝ}
    (hx : x ∈ Set.Ioc (0 : ℝ) 1) (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    x + y - 1 ≤ Real.sqrt 2 * Real.sin (4 / Real.pi *
        Real.arcsin (x / Real.sqrt 2) * Real.arcsin (y / Real.sqrt 2)) ∧
      Real.sqrt 2 * Real.sin (4 / Real.pi *
        Real.arcsin (x / Real.sqrt 2) * Real.arcsin (y / Real.sqrt 2)) ≤ x * y := by
  have h := weierstrass_inv_ineq isWeierstrassFun_sqrtTwoMulSinPiDivFour
    arcsin_div_sqrtTwo_mapsTo arcsin_div_sqrtTwo_rightInvOn hx hy
  have harg : Real.pi / 4 * ((4 / Real.pi * Real.arcsin (x / Real.sqrt 2)) *
      (4 / Real.pi * Real.arcsin (y / Real.sqrt 2))) =
      4 / Real.pi * Real.arcsin (x / Real.sqrt 2) * Real.arcsin (y / Real.sqrt 2) := by
    field_simp [Real.pi_ne_zero]
  simpa only [sqrtTwoMulSinPiDivFour_apply, harg] using h

/-- Repaired `n`-ary inverse Weierstrass inequality (`2 ≤ n`) for `x ↦ √2 * sin (π / 4 * x)`:
for `x : Fin n → ℝ` with `x i ∈ (0, 1]`,
`∑ i, x i - (n - 1) ≤ √2 * sin (π / 4 * ∏ i, (4 / π * arcsin (x i / √2))) ≤ ∏ i, x i`. -/
theorem sin_arcsin_prod_repaired_ineq {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ)
    (hx : ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1) :
    ∑ i, x i - ((n : ℝ) - 1) ≤
        Real.sqrt 2 *
          Real.sin (Real.pi / 4 * ∏ i, (4 / Real.pi * Real.arcsin (x i / Real.sqrt 2))) ∧
      Real.sqrt 2 *
          Real.sin (Real.pi / 4 * ∏ i, (4 / Real.pi * Real.arcsin (x i / Real.sqrt 2))) ≤
        ∏ i, x i := by
  simpa only [sqrtTwoMulSinPiDivFour_apply] using
    weierstrass_inv_prod_ineq isWeierstrassInterval_Ioc_zero_one
      isWeierstrassFun_sqrtTwoMulSinPiDivFour arcsin_div_sqrtTwo_mapsTo
      arcsin_div_sqrtTwo_rightInvOn hn x hx

private lemma sqrtTwoMulSinPiDivFour_mapsTo :
    Set.MapsTo sqrtTwoMulSinPiDivFour (Set.Ioc (0 : ℝ) 1) (Set.Ioc (0 : ℝ) 1) := by
  intro x hx
  refine ⟨isLeftWeierstrass_sqrtTwoMulSinPiDivFour.pos hx, ?_⟩
  rw [sqrtTwoMulSinPiDivFour_apply]
  have hle : Real.pi / 4 * x ≤ Real.pi / 4 :=
    mul_le_of_le_one_right (by positivity) hx.2
  have hsin : Real.sin (Real.pi / 4 * x) ≤ Real.sin (Real.pi / 4) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [hx.1, Real.pi_pos])
      (by linarith [Real.pi_pos]) hle
  rw [Real.sin_pi_div_four] at hsin
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

/-- Order-preserving equivalence `(0, 1] ≃ (0, 1]` given by `x ↦ √2 * sin (π / 4 * x)` and its
inverse `y ↦ (4 / π) * arcsin (y / √2)`, instantiating Theorem 1 on the
repaired Example 2. -/
noncomputable def sqrtTwoMulSinPiDivFourEquiv : Set.Ioc (0 : ℝ) 1 ≃ Set.Ioc (0 : ℝ) 1 where
  toFun x := ⟨sqrtTwoMulSinPiDivFour x.1, sqrtTwoMulSinPiDivFour_mapsTo x.2⟩
  invFun y := ⟨(4 / Real.pi) * Real.arcsin (y.1 / Real.sqrt 2), arcsin_div_sqrtTwo_mapsTo y.2⟩
  left_inv x := by
    ext
    dsimp only
    rw [sqrtTwoMulSinPiDivFour_apply]
    have hsqrt : Real.sqrt 2 ≠ 0 := by positivity
    have hdiv : Real.sqrt 2 * Real.sin (Real.pi / 4 * x.1) / Real.sqrt 2 =
        Real.sin (Real.pi / 4 * x.1) := by
      field_simp [hsqrt]
    have hlo : -(Real.pi / 2) ≤ Real.pi / 4 * x.1 := by nlinarith [x.2.1, Real.pi_pos]
    have hhi : Real.pi / 4 * x.1 ≤ Real.pi / 2 := by nlinarith [x.2.2, Real.pi_pos]
    rw [hdiv, Real.arcsin_sin hlo hhi]
    field_simp [Real.pi_ne_zero]
  right_inv y := by
    ext
    exact arcsin_div_sqrtTwo_rightInvOn y.2

private lemma sqrtTwoMulSinPiDivFourEquiv_coe_aux (x : Set.Ioc (0 : ℝ) 1) :
    (sqrtTwoMulSinPiDivFourEquiv x : ℝ) = sqrtTwoMulSinPiDivFour x.1 :=
  rfl

private lemma sqrtTwoMulSinPiDivFourEquiv_symm_coe_aux (y : Set.Ioc (0 : ℝ) 1) :
    (sqrtTwoMulSinPiDivFourEquiv.symm y : ℝ) =
      (4 / Real.pi) * Real.arcsin (y.1 / Real.sqrt 2) :=
  rfl

/-- Coercion formula for `Papers.arxiv_2512_04650.sqrtTwoMulSinPiDivFourEquiv`. -/
theorem sqrtTwoMulSinPiDivFourEquiv_coe (x : Set.Ioc (0 : ℝ) 1) :
    (sqrtTwoMulSinPiDivFourEquiv x : ℝ) = sqrtTwoMulSinPiDivFour x.1 :=
  sqrtTwoMulSinPiDivFourEquiv_coe_aux x

/-- Simplified coercion formula for `Papers.arxiv_2512_04650.sqrtTwoMulSinPiDivFourEquiv`.
-/
@[simp]
theorem sqrtTwoMulSinPiDivFourEquiv_coe_apply (x : Set.Ioc (0 : ℝ) 1) :
    (sqrtTwoMulSinPiDivFourEquiv x : ℝ) = Real.sqrt 2 * Real.sin (Real.pi / 4 * x.1) :=
  sqrtTwoMulSinPiDivFourEquiv_coe_aux x

/-- Coercion formula for the inverse of
`Papers.arxiv_2512_04650.sqrtTwoMulSinPiDivFourEquiv`. -/
@[simp]
theorem sqrtTwoMulSinPiDivFourEquiv_symm_coe (y : Set.Ioc (0 : ℝ) 1) :
    (sqrtTwoMulSinPiDivFourEquiv.symm y : ℝ) =
      (4 / Real.pi) * Real.arcsin (y.1 / Real.sqrt 2) :=
  sqrtTwoMulSinPiDivFourEquiv_symm_coe_aux y

/-- `Papers.arxiv_2512_04650.sqrtTwoMulSinPiDivFourEquiv` is not the identity equivalence on
`(0, 1]`. -/
theorem sqrtTwoMulSinPiDivFourEquiv_ne_refl :
    sqrtTwoMulSinPiDivFourEquiv ≠ Equiv.refl (Set.Ioc (0 : ℝ) 1) := by
  intro h
  have hsymm : sqrtTwoMulSinPiDivFourEquiv.symm = Equiv.refl (Set.Ioc (0 : ℝ) 1) := by
    rw [h, Equiv.refl_symm]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hy : (Real.sqrt 2 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by positivity, by nlinarith⟩
  have hval := congrArg
    (fun e : Set.Ioc (0 : ℝ) 1 ≃ Set.Ioc (0 : ℝ) 1 ↦ (e ⟨Real.sqrt 2 / 2, hy⟩ : ℝ)) hsymm
  dsimp only [Equiv.refl_apply] at hval
  rw [sqrtTwoMulSinPiDivFourEquiv_symm_coe] at hval
  have hsqrt : Real.sqrt 2 ≠ 0 := by positivity
  have hdiv : Real.sqrt 2 / 2 / Real.sqrt 2 = 1 / 2 := by
    field_simp [hsqrt]
  have harcsin : Real.arcsin (1 / 2) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [hdiv, harcsin] at hval
  have hlhs : 4 / Real.pi * (Real.pi / 6) = 2 / 3 := by
    field_simp [Real.pi_ne_zero]
    ring
  rw [hlhs] at hval
  nlinarith

/-- Binary generalized Weierstrass inequality instantiated on `(0, 1]` with
the non-identity equivalence `Papers.arxiv_2512_04650.sqrtTwoMulSinPiDivFourEquiv`. -/
theorem weierstrass_equiv_ineq_sqrtTwoMulSinPiDivFour (x y : Set.Ioc (0 : ℝ) 1) :
    (x : ℝ) + (y : ℝ) - 1 ≤
        (sqrtTwoMulSinPiDivFourEquiv ⟨(sqrtTwoMulSinPiDivFourEquiv.symm x : ℝ) *
          (sqrtTwoMulSinPiDivFourEquiv.symm y : ℝ),
          isWeierstrassInterval_Ioc_zero_one.mul_mem (sqrtTwoMulSinPiDivFourEquiv.symm x).2
            (sqrtTwoMulSinPiDivFourEquiv.symm y).2⟩ : ℝ) ∧
      (sqrtTwoMulSinPiDivFourEquiv ⟨(sqrtTwoMulSinPiDivFourEquiv.symm x : ℝ) *
        (sqrtTwoMulSinPiDivFourEquiv.symm y : ℝ),
        isWeierstrassInterval_Ioc_zero_one.mul_mem (sqrtTwoMulSinPiDivFourEquiv.symm x).2
          (sqrtTwoMulSinPiDivFourEquiv.symm y).2⟩ : ℝ) ≤ (x : ℝ) * (y : ℝ) :=
  weierstrass_equiv_ineq isWeierstrassInterval_Ioc_zero_one
    isWeierstrassFun_sqrtTwoMulSinPiDivFour sqrtTwoMulSinPiDivFourEquiv
    sqrtTwoMulSinPiDivFourEquiv_coe x y

/-- `n`-ary generalized Weierstrass inequality (`2 ≤ n`) instantiated on
`(0, 1]` with `Papers.arxiv_2512_04650.sqrtTwoMulSinPiDivFourEquiv`. -/
theorem weierstrass_equiv_prod_ineq_sqrtTwoMulSinPiDivFour {n : ℕ} (hn : 2 ≤ n)
    (x : Fin n → Set.Ioc (0 : ℝ) 1) :
    ∑ i, (x i : ℝ) - ((n : ℝ) - 1) ≤
        (sqrtTwoMulSinPiDivFourEquiv ⟨∏ i, (sqrtTwoMulSinPiDivFourEquiv.symm (x i) : ℝ),
          isWeierstrassInterval_Ioc_zero_one.prod_fin_mem fun i ↦
            (sqrtTwoMulSinPiDivFourEquiv.symm (x i)).2⟩ : ℝ) ∧
      (sqrtTwoMulSinPiDivFourEquiv ⟨∏ i, (sqrtTwoMulSinPiDivFourEquiv.symm (x i) : ℝ),
        isWeierstrassInterval_Ioc_zero_one.prod_fin_mem fun i ↦
          (sqrtTwoMulSinPiDivFourEquiv.symm (x i)).2⟩ : ℝ) ≤ ∏ i, (x i : ℝ) :=
  weierstrass_equiv_prod_ineq isWeierstrassInterval_Ioc_zero_one
    isWeierstrassFun_sqrtTwoMulSinPiDivFour sqrtTwoMulSinPiDivFourEquiv
    sqrtTwoMulSinPiDivFourEquiv_coe hn x

/-- Counterexample showing the unnormalized function `x ↦ sin (π / 4 * x)` is not
submultiplicative on `(0, 1]`. -/
theorem not_isSubmultiplicativeOn_sin_pi_div_four_mul :
    ¬ IsSubmultiplicativeOn (fun x ↦ Real.sin (Real.pi / 4 * x)) (Set.Ioc (0 : ℝ) 1) := by
  intro hsub
  have h1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have hineq := hsub 1 h1 1 h1
  dsimp only at hineq
  simp only [mul_one, Real.sin_pi_div_four] at hineq
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hlt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  nlinarith

/-- Counterexample showing the unnormalized function `x ↦ sin (π / 4 * x)` is not a
Weierstrass function on `(0, 1]`. -/
theorem not_isWeierstrassFun_sin_pi_div_four_mul :
    ¬ IsWeierstrassFun (fun x ↦ Real.sin (Real.pi / 4 * x)) (Set.Ioc (0 : ℝ) 1) :=
  fun hw ↦ not_isSubmultiplicativeOn_sin_pi_div_four_mul hw.isSubmultiplicativeOn

/-- Counterexample showing the unnormalized `sin`-`arcsin` inequality fails at `x = y = 1`. -/
theorem not_sin_arcsin_mul_arcsin_unnormalized_ineq :
    ¬ (∀ x ∈ Set.Ioc (0 : ℝ) 1, ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      x + y - 1 ≤ Real.sin (4 / Real.pi * Real.arcsin x * Real.arcsin y) ∧
        Real.sin (4 / Real.pi * Real.arcsin x * Real.arcsin y) ≤ x * y) := by
  intro h
  have h1 := (h 1 ⟨zero_lt_one, le_rfl⟩ 1 ⟨zero_lt_one, le_rfl⟩).1
  have harg : 4 / Real.pi * Real.arcsin 1 * Real.arcsin 1 = Real.pi := by
    rw [Real.arcsin_one]
    field_simp [Real.pi_ne_zero]
    norm_num
  rw [harg, Real.sin_pi] at h1
  linarith

end SinExample

section CosExample

/-- Normalized cosine example `x ↦ cos x / cos 1`. -/
@[expose] noncomputable def cosDivCosOne (x : ℝ) : ℝ :=
  Real.cos x / Real.cos 1

/-- Definitional equality for `Papers.arxiv_2512_04650.cosDivCosOne`. -/
theorem cosDivCosOne_def :
    cosDivCosOne = fun x ↦ Real.cos x / Real.cos 1 :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2512_04650.cosDivCosOne`. -/
@[simp, grind =]
theorem cosDivCosOne_apply (x : ℝ) :
    cosDivCosOne x = Real.cos x / Real.cos 1 :=
  rfl

private lemma one_lt_pi_div_two : (1 : ℝ) < Real.pi / 2 := by
  linarith [Real.pi_gt_three]

private lemma cos_one_pos : 0 < Real.cos 1 :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], one_lt_pi_div_two⟩

private lemma cosDivCosOne_pos {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    0 < cosDivCosOne x := by
  rw [cosDivCosOne_apply]
  have hx_mem : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hx.1, Real.pi_pos], hx.2.trans_lt one_lt_pi_div_two⟩
  exact div_pos (Real.cos_pos_of_mem_Ioo hx_mem) cos_one_pos

private lemma cosDivCosOne_one : cosDivCosOne 1 = 1 := by
  rw [cosDivCosOne_apply, div_self cos_one_pos.ne']

private lemma hasDerivAt_cosDivCosOne (x : ℝ) :
    HasDerivAt cosDivCosOne (-Real.sin x / Real.cos 1) x := by
  simpa only [cosDivCosOne_def] using (Real.hasDerivAt_cos x).div_const (Real.cos 1)

/-- The function `x ↦ cos x / cos 1` is submultiplicative on `(0, 1]`. -/
theorem isSubmultiplicativeOn_cosDivCosOne :
    IsSubmultiplicativeOn cosDivCosOne (Set.Ioc (0 : ℝ) 1) := by
  let f' : ℝ → ℝ := fun x ↦ -Real.sin x / Real.cos 1
  have hanti : AntitoneOn (fun x ↦ x * f' x / cosDivCosOne x)
      (interior (Set.Ioc (0 : ℝ) 1)) := by
    rw [interior_Ioc]
    intro x hx y hy hxy
    have h_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        t * f' t / cosDivCosOne t = -(t * Real.tan t) := by
      intro t ht
      simp only [f', cosDivCosOne_apply, Real.tan_eq_sin_div_cos]
      have hcost : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [ht.1, Real.pi_pos], ht.2.trans one_lt_pi_div_two⟩
      field_simp [cos_one_pos.ne', hcost.ne']
    dsimp only
    rw [h_eq x hx, h_eq y hy, neg_le_neg_iff]
    have htan_x_nonneg : 0 ≤ Real.tan x := by
      rw [Real.tan_eq_sin_div_cos]
      have hsx : 0 < Real.sin x :=
        Real.sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans (by linarith [one_lt_pi_div_two]))
      have hcx : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hx.1, Real.pi_pos], hx.2.trans one_lt_pi_div_two⟩
      exact (div_pos hsx hcx).le
    have htan_le : Real.tan x ≤ Real.tan y := Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [hx.1, Real.pi_pos], hx.2.trans one_lt_pi_div_two⟩
      ⟨by linarith [hy.1, Real.pi_pos], hy.2.trans one_lt_pi_div_two⟩ hxy
    exact mul_le_mul hxy htan_le htan_x_nonneg hy.1.le
  exact isSubmultiplicativeOn_of_antitoneOn_mul_div isWeierstrassInterval_Ioc_zero_one
    (fun _ hx ↦ cosDivCosOne_pos hx) cosDivCosOne_one
    (fun x _ ↦ (hasDerivAt_cosDivCosOne x).continuousAt.continuousWithinAt)
    (fun x _ ↦ hasDerivAt_cosDivCosOne x) hanti

/-- The differential operator `weierstrassDerivOp cosDivCosOne (Set.Ioc 0 1)` is strictly
decreasing on `(0, 1]`. -/
theorem strictAntiOn_weierstrassDerivOp_cosDivCosOne :
    StrictAntiOn (weierstrassDerivOp cosDivCosOne (Set.Ioc (0 : ℝ) 1))
      (Set.Ioc (0 : ℝ) 1) := by
  have hop_eq : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      weierstrassDerivOp cosDivCosOne (Set.Ioc (0 : ℝ) 1) x = -(x * Real.sin x / Real.cos 1) := by
    intro x hx
    rw [weierstrassDerivOp_eq_mul_of_hasDerivWithinAt
      (hasDerivAt_cosDivCosOne x).hasDerivWithinAt (uniqueDiffOn_Ioc (0 : ℝ) 1 x hx)]
    ring
  intro x hx y hy hxy
  rw [hop_eq x hx, hop_eq y hy, neg_lt_neg_iff]
  have hsin_x_pos : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, one_lt_pi_div_two])
  have hsin_lt : Real.sin x < Real.sin y := Real.strictMonoOn_sin
    ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, one_lt_pi_div_two]⟩
    ⟨by linarith [hy.1, Real.pi_pos], by linarith [hy.2, one_lt_pi_div_two]⟩ hxy
  exact div_lt_div_of_pos_right
    (mul_lt_mul' hxy.le hsin_lt hsin_x_pos.le hy.1) cos_one_pos

/-- The function `x ↦ cos x / cos 1` is right-Weierstrass on `(0, 1]`. -/
theorem isRightWeierstrass_cosDivCosOne :
    IsRightWeierstrass cosDivCosOne (Set.Ioc (0 : ℝ) 1) := by
  refine isRightWeierstrass_of_antitoneOn_weierstrassDerivOp isWeierstrassInterval_Ioc_zero_one
    (fun _ hx ↦ cosDivCosOne_pos hx) cosDivCosOne_one ?_
    (strictAntiOn_weierstrassDerivOp_cosDivCosOne.antitoneOn.mono interior_subset)
  exact ((Real.contDiff_cos.div_const (Real.cos 1)).contDiffOn).congr
    fun _ _ ↦ cosDivCosOne_apply _

/-- Strict right-Weierstrass inequality for `x ↦ cos x / cos 1` on `(0, 1]`:
`cosDivCosOne (x * y) < cosDivCosOne x + cosDivCosOne y - 1` for `x, y ∈ (0, 1]` with `x ≠ 1`
and `y ≠ 1`. -/
theorem strict_isRightWeierstrass_cosDivCosOne :
    ∀ x ∈ Set.Ioc (0 : ℝ) 1, x ≠ 1 → ∀ y ∈ Set.Ioc (0 : ℝ) 1, y ≠ 1 →
      cosDivCosOne (x * y) < cosDivCosOne x + cosDivCosOne y - 1 :=
  strict_isRightWeierstrass_of_strictAntiOn_weierstrassDerivOp
    isWeierstrassInterval_Ioc_zero_one cosDivCosOne_one
    (((Real.contDiff_cos.div_const (Real.cos 1)).contDiffOn).congr
      fun _ _ ↦ cosDivCosOne_apply _)
    (strictAntiOn_weierstrassDerivOp_cosDivCosOne.mono interior_subset)

/-- The function `x ↦ cos x / cos 1` is not left-Weierstrass on `(0, 1]`. -/
theorem not_isLeftWeierstrass_cosDivCosOne :
    ¬ IsLeftWeierstrass cosDivCosOne (Set.Ioc (0 : ℝ) 1) := by
  intro hleft
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hne : (1 / 2 : ℝ) ≠ 1 := by norm_num
  have hlt := strict_isRightWeierstrass_cosDivCosOne (1 / 2) hhalf hne (1 / 2) hhalf hne
  have hle := hleft.ineq hhalf hhalf
  linarith

/-- Negative answer to `(Q3)`: `x ↦ cos x / cos 1` is submultiplicative on `(0, 1]`, yet is not
a Weierstrass function on `(0, 1]`. -/
theorem not_isWeierstrassFun_cosDivCosOne :
    ¬ IsWeierstrassFun cosDivCosOne (Set.Ioc (0 : ℝ) 1) :=
  fun hw ↦ not_isLeftWeierstrass_cosDivCosOne hw.isLeftWeierstrass

end CosExample

end Papers.arxiv_2512_04650
