module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henry Jiang, "The Axial Electric Potential
   and Length of a Torus Knot", arXiv:2503.01104, https://arxiv.org/abs/2503.01104v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2503_01104.ComplexLengthContour

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.Sqrt

/-!
# Ellipse Approximation and Error Bounds for the Torus-Knot Length Integral

Formalizes Section 5.4 (with Section 5.1 orientation and Section 5.4 erratum witnesses) of
Henry Jiang, *"The Axial Electric Potential and Length of a Torus Knot"* (`arXiv:2503.01104v1`)
under standard Lean axioms.

## Main declarations

* `lengthQuartic_cut_expand`, `branch_linear_coeff_eq`, `branch_const_coeff_eq`, `ellipseA`,
  `ellipseB`, `lengthQuartic_cut_factor`, `lengthCutCofactor`: exact algebraic expansion along the
  vertical cut and cofactor positivity (`ten_lt_ellipseA`, `lengthCutCofactor_re_pos`).
* `ellipseAntideriv`, `hasDerivAt_ellipseAntideriv`, `integral_ellipse_cut_of_lt`,
  `integral_ellipse_cut_eq`: smooth real antiderivative and closed-form evaluation of the ellipse
  cut integral `∫ x in (-n)..n, √(a * (n^2 - x^2)) / (m + i x)^2`.
* `ellipseApproxCutIntegral`, `ellipseApproxLength`, `norm_lengthCutIntegral_sub_ellipseApprox_le`,
  `abs_torusKnotLength_sub_ellipseApproxLength_le`,
  `abs_torusKnotLength_sub_ellipseApproxLength_lt_of_le`: rigorous error bounds for the length
  approximation.
* `length_line630_orientation_erratum`, `lengthCut_line670_xsq_erratum`,
  `lengthCut_line676_linear_erratum`, `line682PaperExpr_deriv_ne`,
  `line682PaperExpr_re_branch_jump`, `line682PaperExpr_no_limit_zero`,
  `line682PaperExpr_not_continuousAt_zero`, `line682PaperExpr_endpoint_ne`: witnesses for the
  Section 5.1 orientation and Section 5.4 algebraic/branch-jump errata.

## Source correspondence

Corresponds to `Axial_Electric_Potential_And_Length.tex`
(Section 5.1 orientation remark and Section 5.4).

## Formalization Notes

* Section 5.1 specifies clockwise orientation starting from `-1`
  (`length_line630_orientation_erratum`).
* Section 5.4 omits `-6 m^2` from `x^2` (`lengthCut_line670_xsq_erratum`), flips the sign on the
  linear root identity (`lengthCut_line676_linear_erratum`), and displays a complex antiderivative
  whose logarithmic term has a flipped sign and whose principal-log ratio jumps across `x = 0`
  (`line682PaperExpr_deriv_ne`, `line682PaperExpr_re_branch_jump`,
  `line682PaperExpr_no_limit_zero`, `line682PaperExpr_not_continuousAt_zero`,
  `line682PaperExpr_endpoint_ne`).
-/

public section
noncomputable section
namespace Papers.arxiv_2503_01104

open Filter MeasureTheory Real Set Function Topology

/-! ### Part 1: Quartic Expansion Along the Vertical Cut and Root Identities -/

/-- Exact polynomial expansion of `lengthQuartic k (m + i x)` in powers of `x`. -/
theorem lengthQuartic_cut_expand (k m x : ℝ) :
    lengthQuartic k ((m : ℂ) + (x : ℂ) * Complex.I) =
      x ^ 4 + x ^ 3 * (-4 * Complex.I * m - 8 * Complex.I) +
        x ^ 2 * (-6 * m ^ 2 - 24 * m - 4 * k ^ 2 - 18) +
        x * (4 * Complex.I * m ^ 3 + 24 * Complex.I * m ^ 2 +
          8 * Complex.I * m * k ^ 2 + 36 * Complex.I * m + 8 * Complex.I) +
        (m ^ 4 + 8 * m ^ 3 + 4 * m ^ 2 * k ^ 2 + 18 * m ^ 2 + 8 * m + 1) := by
  rw [lengthQuartic_def]; ring_nf
  simp only [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four]; ring

private lemma lengthQuartic_cut_re_im {k : ℝ} (hk : 0 < k) :
    branchN k ^ 4 + branchN k ^ 2 * (-6 * branchM k ^ 2 - 24 * branchM k - 4 * k ^ 2 - 18) +
        (branchM k ^ 4 + 8 * branchM k ^ 3 + 4 * branchM k ^ 2 * k ^ 2 +
          18 * branchM k ^ 2 + 8 * branchM k + 1) = 0 ∧
      branchN k ^ 3 * (-4 * branchM k - 8) + branchN k * (4 * branchM k ^ 3 +
        24 * branchM k ^ 2 + 8 * branchM k * k ^ 2 + 36 * branchM k + 8) = 0 := by
  set m := branchM k; set n := branchN k
  have hroot : lengthQuartic k ((m : ℂ) + (n : ℂ) * Complex.I) = 0 := by
    simpa [m, n, branchInnerRoot_def] using (branchInnerRoot_isRoot hk).1
  rw [show lengthQuartic k ((m : ℂ) + (n : ℂ) * Complex.I) =
      ((n ^ 4 + n ^ 2 * (-6 * m ^ 2 - 24 * m - 4 * k ^ 2 - 18) + (m ^ 4 + 8 * m ^ 3 +
        4 * m ^ 2 * k ^ 2 + 18 * m ^ 2 + 8 * m + 1) : ℝ) : ℂ) +
      ((n ^ 3 * (-4 * m - 8) + n * (4 * m ^ 3 + 24 * m ^ 2 + 8 * m * k ^ 2 + 36 * m + 8) :
        ℝ) : ℂ) * Complex.I by rw [lengthQuartic_cut_expand k m n]; push_cast; ring] at hroot
  exact ⟨by simpa only [Complex.add_re, Complex.mul_I_re, Complex.ofReal_re, Complex.ofReal_im,
      neg_zero, add_zero, Complex.zero_re] using congrArg Complex.re hroot,
    by simpa only [Complex.add_im, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_add, Complex.zero_im] using congrArg Complex.im hroot⟩

theorem branch_linear_coeff_eq {k : ℝ} (hk : 0 < k) :
    4 * branchM k ^ 3 + 24 * branchM k ^ 2 + 8 * branchM k * k ^ 2 +
      36 * branchM k + 8 = branchN k ^ 2 * (4 * branchM k + 8) :=
  mul_left_cancel₀ (branchN_pos hk).ne' (by linear_combination (lengthQuartic_cut_re_im hk).2)

theorem branch_linear_coeff_complex_eq {k : ℝ} (hk : 0 < k) :
    4 * Complex.I * branchM k ^ 3 + 24 * Complex.I * branchM k ^ 2 +
      8 * Complex.I * branchM k * k ^ 2 + 36 * Complex.I * branchM k + 8 * Complex.I =
      branchN k ^ 2 * (4 * Complex.I * branchM k + 8 * Complex.I) := by
  have h := congrArg (fun r : ℝ ↦ (r : ℂ) * Complex.I) (branch_linear_coeff_eq hk)
  push_cast at h; linear_combination h

theorem branch_const_coeff_eq {k : ℝ} (hk : 0 < k) :
    branchM k ^ 4 + 8 * branchM k ^ 3 + 4 * branchM k ^ 2 * k ^ 2 +
      18 * branchM k ^ 2 + 8 * branchM k + 1 =
      branchN k ^ 2 * (6 * branchM k ^ 2 + 24 * branchM k + 4 * k ^ 2 + 18 - branchN k ^ 2) := by
  linarith [(lengthQuartic_cut_re_im hk).1]

/-- Quadratic coefficient `a(k)` of the ellipse approximation along the branch cut. -/
def ellipseA (k : ℝ) : ℝ :=
  6 * branchM k ^ 2 + 24 * branchM k + 4 * k ^ 2 + 18 - branchN k ^ 2
theorem ellipseA_def (k : ℝ) :
    ellipseA k = 6 * branchM k ^ 2 + 24 * branchM k + 4 * k ^ 2 + 18 - branchN k ^ 2 := (rfl)

/-- Constant coefficient `b(k) = a(k) * n(k)^2` of the ellipse approximation. -/
def ellipseB (k : ℝ) : ℝ := ellipseA k * branchN k ^ 2
theorem ellipseB_def (k : ℝ) : ellipseB k = ellipseA k * branchN k ^ 2 := (rfl)

theorem ten_lt_ellipseA {k : ℝ} (hk : 0 < k) : 10 < ellipseA k := by
  rw [ellipseA_def]; have := neg_three_tenths_lt_branchM hk
  have := branchN_pos hk; have := branchN_lt hk
  nlinarith [sq_nonneg (branchM k), sq_pos_of_pos hk]
theorem ellipseA_pos {k : ℝ} (hk : 0 < k) : 0 < ellipseA k :=
  lt_trans (by norm_num) (ten_lt_ellipseA hk)
theorem ellipseB_pos {k : ℝ} (hk : 0 < k) : 0 < ellipseB k :=
  ellipseB_def k ▸ mul_pos (ellipseA_pos hk) (sq_pos_of_pos (branchN_pos hk))

/-- Exact polynomial factorization of `lengthQuartic k (m + i x)` along the cut. -/
theorem lengthQuartic_cut_factor {k : ℝ} (hk : 0 < k) (x : ℝ) :
    lengthQuartic k ((branchM k : ℂ) + (x : ℂ) * Complex.I) =
      ((branchN k ^ 2 - x ^ 2 : ℝ) : ℂ) *
        ((ellipseA k : ℂ) + (4 * branchM k + 8) * x * Complex.I - x ^ 2) := by
  have h1 := branch_linear_coeff_complex_eq hk
  have h0 : ((branchM k : ℂ) ^ 4 + 8 * branchM k ^ 3 + 4 * branchM k ^ 2 * k ^ 2 +
      18 * branchM k ^ 2 + 8 * branchM k + 1) = (branchN k : ℂ) ^ 2 * (ellipseA k : ℂ) := by
    rw [ellipseA_def]; exact_mod_cast branch_const_coeff_eq hk
  rw [lengthQuartic_cut_expand k (branchM k) x]; push_cast; rw [h1, h0, ellipseA_def]
  push_cast; ring

/-- The holomorphic cofactor multiplying `√(n(k)^2 - y^2)` in `lengthCutRightFn k y`. -/
def lengthCutCofactor (k y : ℝ) : ℂ :=
  Complex.sqrt (1 - ((branchM k : ℂ) + y * Complex.I) / branchOuterRoot k) *
    Complex.sqrt (1 - ((branchM k : ℂ) + y * Complex.I) / star (branchOuterRoot k)) *
    ((‖branchOuterRoot k‖ : ℝ) : ℂ)
theorem lengthCutCofactor_def (k y : ℝ) :
    lengthCutCofactor k y =
      Complex.sqrt (1 - ((branchM k : ℂ) + y * Complex.I) / branchOuterRoot k) *
        Complex.sqrt (1 - ((branchM k : ℂ) + y * Complex.I) / star (branchOuterRoot k)) *
        ((‖branchOuterRoot k‖ : ℝ) : ℂ) := (rfl)

theorem lengthCutRightFn_eq_cofactor_mul_sqrt (k y : ℝ) :
    lengthCutRightFn k y = lengthCutCofactor k y * (Real.sqrt (branchN k ^ 2 - y ^ 2) : ℂ) := by
  rw [lengthCutRightFn_def, lengthCutCofactor_def]

private lemma branchOuterRoot_ne_zero' (k : ℝ) : branchOuterRoot k ≠ 0 := by
  rw [branchOuterRoot_def]; exact inv_ne_zero fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith [branchM_neg k]

theorem lengthCutCofactor_sq {k : ℝ} (hk : 0 < k) (y : ℝ) :
    lengthCutCofactor k y ^ 2 =
      (ellipseA k : ℂ) + (4 * branchM k + 8) * y * Complex.I - y ^ 2 := by
  have hz₂ := branchOuterRoot_ne_zero' k; have hz₂s := star_ne_zero.mpr hz₂
  let Q : ℝ → ℂ := fun t ↦ (((branchM k : ℂ) + t * Complex.I) - branchOuterRoot k) *
    (((branchM k : ℂ) + t * Complex.I) - star (branchOuterRoot k)) -
    ((ellipseA k : ℂ) + (4 * branchM k + 8) * t * Complex.I - t ^ 2)
  have hQ_mul (t : ℝ) : ((branchN k ^ 2 - t ^ 2 : ℝ) : ℂ) * Q t = 0 := by
    have hfac := lengthQuartic_factor hk ((branchM k : ℂ) + (t : ℂ) * Complex.I)
    have hinner : ((branchM k : ℂ) + t * Complex.I - branchInnerRoot k) *
        ((branchM k : ℂ) + t * Complex.I - star (branchInnerRoot k)) =
        ((branchN k ^ 2 - t ^ 2 : ℝ) : ℂ) := by
      simp [branchInnerRoot_def]; ring_nf; simp [Complex.I_sq]
    rw [lengthQuartic_cut_factor hk t, mul_assoc, hinner] at hfac
    dsimp [Q]; simp only [Complex.star_def] at hfac ⊢; linear_combination hfac.symm
  have hQ0 : Q 0 = 0 := (mul_eq_zero.mp (hQ_mul 0)).resolve_left <|
    by simpa using Complex.ofReal_ne_zero.mpr (sq_pos_of_pos (branchN_pos hk)).ne'
  have hQ2 : Q (2 * branchN k) = 0 := (mul_eq_zero.mp (hQ_mul (2 * branchN k))).resolve_left <|
    by exact_mod_cast (show branchN k ^ 2 - (2 * branchN k) ^ 2 ≠ 0 by
      nlinarith [branchN_pos hk])
  have hQy : Q y = 0 := (mul_eq_zero.mp (by
    have hlin : (2 * (branchN k : ℂ)) * Q y =
        (2 * (branchN k : ℂ) - y) * Q 0 + y * Q (2 * branchN k) := by
      dsimp [Q]; push_cast; ring_nf; simp only [Complex.I_sq]; ring
    rwa [hQ0, hQ2, mul_zero, mul_zero, add_zero] at hlin)).resolve_left
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (branchN_pos hk).ne'))
  have hsq : lengthCutCofactor k y ^ 2 = (((branchM k : ℂ) + y * Complex.I) -
      branchOuterRoot k) * (((branchM k : ℂ) + y * Complex.I) - star (branchOuterRoot k)) := by
    have hn : ((‖branchOuterRoot k‖ : ℝ) : ℂ) ^ 2 =
        branchOuterRoot k * star (branchOuterRoot k) := by
      rw [← Complex.ofReal_pow, Complex.sq_norm]; exact (Complex.mul_conj _).symm
    rw [lengthCutCofactor_def, mul_pow, mul_pow, Complex.sq_sqrt, Complex.sq_sqrt, hn]
    field_simp [hz₂, hz₂s]; ring
  rw [hsq]; dsimp [Q] at hQy; simp only [Complex.star_def] at hQy ⊢; linear_combination hQy

private lemma sqrt_star_eq_star_sqrt {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    Complex.sqrt (star z) = star (Complex.sqrt z) := by
  symm; refine (sq_eq_sq_iff_eq_or_eq_neg.mp
    (by rw [← star_pow, Complex.sq_sqrt, Complex.sq_sqrt])).resolve_right fun h2 ↦ ?_
  have hre := (Complex.sqrt_re_pos_iff z).mpr hz; have := Complex.sqrt_re_nonneg (star z)
  have : (Complex.sqrt z).re = -(Complex.sqrt (star z)).re := by
    simpa [Complex.star_def] using congrArg Complex.re h2
  linarith

theorem lengthCutCofactor_zero {k : ℝ} (hk : 0 < k) :
    lengthCutCofactor k 0 = (Real.sqrt (ellipseA k) : ℂ) := by
  have hsq : lengthCutCofactor k 0 ^ 2 = ((Real.sqrt (ellipseA k) : ℝ) : ℂ) ^ 2 := by
    rw [lengthCutCofactor_sq hk 0]; norm_num
    rw [← Complex.ofReal_pow, Real.sq_sqrt (ellipseA_pos hk).le]
  have hm_norm : ‖(branchM k : ℂ)‖ < ‖branchOuterRoot k‖ :=
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (branchM_neg k)]
        linarith [neg_three_tenths_lt_branchM hk] :
      ‖(branchM k : ℂ)‖ < 1).trans (one_lt_norm_branchOuterRoot hk)
  have hslit := one_sub_div_branchOuterRoot_mem_slitPlane hm_norm
  have hre_pos : 0 < (lengthCutCofactor k 0).re := by
    rw [lengthCutCofactor_def]; simp only [Complex.ofReal_zero, zero_mul, add_zero]
    rw [show 1 - (branchM k : ℂ) / star (branchOuterRoot k) =
        star (1 - (branchM k : ℂ) / branchOuterRoot k) by simp [star_div₀],
      sqrt_star_eq_star_sqrt hslit, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    refine mul_pos (Complex.normSq_pos.mpr fun h0 ↦ ?_)
      (norm_pos_iff.mpr (branchOuterRoot_ne_zero' k))
    have hpos := (Complex.sqrt_re_pos_iff (1 - (branchM k : ℂ) / branchOuterRoot k)).mpr hslit
    simp [h0] at hpos
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_right fun h ↦ by
    have : (lengthCutCofactor k 0).re ≤ 0 := by rw [h]; simp [Real.sqrt_nonneg]
    linarith

theorem lengthCutCofactor_re_pos {k : ℝ} (hk : 0 < k) {y : ℝ} (hy : |y| ≤ branchN k) :
    0 < (lengthCutCofactor k y).re := by
  have uIcc_abs (t : ℝ) (ht : t ∈ Set.uIcc 0 y) : |t| ≤ branchN k := by
    rcases Set.mem_uIcc.mp ht with ⟨_, _⟩ | ⟨_, _⟩ <;> rw [abs_le] <;>
      constructor <;> linarith [abs_le.mp hy, branchN_pos hk]
  have hslit (t : ℝ) (ht : |t| ≤ branchN k) :
      1 - ((branchM k : ℂ) + t * Complex.I) / branchOuterRoot k ∈ Complex.slitPlane ∧
        1 - ((branchM k : ℂ) + t * Complex.I) / star (branchOuterRoot k) ∈ Complex.slitPlane := by
    have hmem : (branchM k : ℂ) + t * Complex.I ∈ Metric.ball (0 : ℂ) 1 :=
      lengthCut_subset_ball_one hk (mem_lengthCut_iff.mpr ⟨by simp,
        by simpa using (abs_le.mp ht).1, by simpa using (abs_le.mp ht).2⟩)
    have hnorm := lt_trans (by simpa [Metric.mem_ball, dist_zero_right] using hmem)
      (one_lt_norm_branchOuterRoot hk)
    exact ⟨one_sub_div_branchOuterRoot_mem_slitPlane hnorm,
      one_sub_div_star_branchOuterRoot_mem_slitPlane hnorm⟩
  have hcont : ContinuousOn (fun t : ℝ ↦ (lengthCutCofactor k t).re) (Set.uIcc 0 y) := by
    have hline : Continuous fun t : ℝ ↦ (branchM k : ℂ) + t * Complex.I := by fun_prop
    exact Complex.continuous_re.comp_continuousOn <|
      (((Complex.continuousOn_sqrt.comp (continuousOn_const.sub (hline.div_const _).continuousOn)
          fun t ht ↦ (hslit t (uIcc_abs t ht)).1).mul
        (Complex.continuousOn_sqrt.comp (continuousOn_const.sub (hline.div_const _).continuousOn)
          fun t ht ↦ (hslit t (uIcc_abs t ht)).2)).mul continuousOn_const).congr
        fun t _ ↦ (lengthCutCofactor_def k t).symm
  have h0_pos : 0 < (lengthCutCofactor k 0).re := by
    rw [lengthCutCofactor_zero hk]; simpa using Real.sqrt_pos.mpr (ellipseA_pos hk)
  by_contra hle; push Not at hle
  obtain ⟨t, ht, htre⟩ := intermediate_value_uIcc hcont (Set.mem_uIcc.mpr (.inr ⟨hle, h0_pos.le⟩))
  have hsq_re : (lengthCutCofactor k t ^ 2).re = -((lengthCutCofactor k t).im ^ 2) := by
    rw [pow_two, Complex.mul_re, show (lengthCutCofactor k t).re = 0 from htre]; ring
  rw [lengthCutCofactor_sq hk t] at hsq_re
  have hre_eq : ellipseA k - t ^ 2 = -((lengthCutCofactor k t).im ^ 2) := by
    simpa [← Complex.ofReal_pow, Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im] using hsq_re
  have := ten_lt_ellipseA hk; have := branchN_pos hk; have := branchN_lt hk
  have ht2 : t ^ 2 ≤ branchN k ^ 2 := by nlinarith [abs_le.mp (uIcc_abs t ht)]
  nlinarith [sq_nonneg (lengthCutCofactor k t).im]

/-! ### Part 2: Smooth Real Antiderivative and Exact Ellipse Cut Integral -/

/-- Exact smooth real antiderivative for `x ↦ √(b - a x^2) / (m + i x)^2` on `a x^2 < b`. -/
def ellipseAntideriv (a b m x : ℝ) : ℂ :=
  (Real.sqrt (b - a * x ^ 2) : ℂ) / ((x : ℂ) - m * Complex.I) +
    Real.sqrt a * Real.arcsin (Real.sqrt a * x / Real.sqrt b) +
    (a * m / Real.sqrt (a * m ^ 2 + b)) *
      Real.arctan (x * Real.sqrt (a * m ^ 2 + b) / (-m * Real.sqrt (b - a * x ^ 2))) +
    Complex.I * ((a * m / (2 * Real.sqrt (a * m ^ 2 + b))) *
      Real.log ((Real.sqrt (a * m ^ 2 + b) - Real.sqrt (b - a * x ^ 2)) /
        (Real.sqrt (a * m ^ 2 + b) + Real.sqrt (b - a * x ^ 2))))
theorem ellipseAntideriv_def (a b m x : ℝ) :
    ellipseAntideriv a b m x =
      (Real.sqrt (b - a * x ^ 2) : ℂ) / ((x : ℂ) - m * Complex.I) +
        Real.sqrt a * Real.arcsin (Real.sqrt a * x / Real.sqrt b) +
        (a * m / Real.sqrt (a * m ^ 2 + b)) *
          Real.arctan (x * Real.sqrt (a * m ^ 2 + b) / (-m * Real.sqrt (b - a * x ^ 2))) +
        Complex.I * ((a * m / (2 * Real.sqrt (a * m ^ 2 + b))) *
          Real.log ((Real.sqrt (a * m ^ 2 + b) - Real.sqrt (b - a * x ^ 2)) /
            (Real.sqrt (a * m ^ 2 + b) + Real.sqrt (b - a * x ^ 2)))) := (rfl)

theorem hasDerivAt_ellipseAntideriv {a b m x : ℝ} (ha : 0 < a) (hm : m < 0) (hx : a * x ^ 2 < b) :
    HasDerivAt (ellipseAntideriv a b m)
      ((Real.sqrt (b - a * x ^ 2) : ℂ) / ((m : ℂ) + x * Complex.I) ^ 2) x := by
  set R : ℝ → ℝ := fun t ↦ Real.sqrt (b - a * t ^ 2); set D : ℝ := Real.sqrt (a * m ^ 2 + b)
  have hb_pos : 0 < b := lt_of_le_of_lt (mul_nonneg ha.le (sq_nonneg x)) hx
  have hR_sq : R x ^ 2 = b - a * x ^ 2 := Real.sq_sqrt (by linarith)
  have hb_eq : b = R x ^ 2 + a * x ^ 2 := by linarith [hR_sq]
  have hR_pos : 0 < R x := Real.sqrt_pos.mpr (by linarith)
  have hD_sq : D ^ 2 = a * m ^ 2 + b := Real.sq_sqrt (by positivity)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (by positivity)
  have hxm_pos : 0 < x ^ 2 + m ^ 2 := by nlinarith [sq_pos_of_neg hm]
  have hR_lt_D : R x < D := by
    rw [← Real.sqrt_sq hR_pos.le, ← Real.sqrt_sq hD_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by rw [hR_sq, hD_sq]; nlinarith [sq_pos_of_neg hm])
  have hR_deriv : HasDerivAt R (-a * x / R x) x :=
    (((hasDerivAt_const x b).fun_sub ((hasDerivAt_pow 2 x).const_mul a)).sqrt
      (by linarith)).congr_deriv (by simp only [Nat.cast_ofNat]; norm_num; ring)
  have hden_ne : (x : ℂ) - m * Complex.I ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.im h0; simp at this; linarith
  have hd1 : HasDerivAt (fun t : ℝ ↦ (R t : ℂ) / ((t : ℂ) - m * Complex.I))
      (((R x : ℂ) / ((m : ℂ) + x * Complex.I) ^ 2) -
        (a * x : ℂ) / ((R x : ℂ) * ((x : ℂ) - m * Complex.I))) x := by
    refine (hR_deriv.ofReal_comp.div (by simpa using
      (Complex.ofRealCLM.hasDerivAt (x := x)).sub_const ((m : ℂ) * Complex.I))
      hden_ne).congr_deriv ?_
    have hm_sq : ((m : ℂ) + x * Complex.I) ^ 2 = -(((x : ℂ) - m * Complex.I) ^ 2) := by
      ring_nf; simp only [Complex.I_sq]; ring
    have hRsqℂ : (R x : ℂ) ^ 2 = (b : ℂ) - (a : ℂ) * (x : ℂ) ^ 2 := by exact_mod_cast hR_sq
    rw [hm_sq]; push_cast; field_simp [hden_ne, Complex.ofReal_ne_zero.mpr hR_pos.ne']
    rw [hRsqℂ]; ring
  have hd2 : HasDerivAt (fun t : ℝ ↦ Real.sqrt a * Real.arcsin (Real.sqrt a * t / Real.sqrt b))
      (a / R x) x := by
    have hu_lt : |Real.sqrt a * x / Real.sqrt b| < 1 := by
      rw [abs_div, abs_mul, abs_of_pos (Real.sqrt_pos.mpr ha),
        abs_of_pos (Real.sqrt_pos.mpr hb_pos), div_lt_one (Real.sqrt_pos.mpr hb_pos),
        ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt a * |x|),
        ← Real.sqrt_sq (Real.sqrt_nonneg b)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _)
        (by rw [mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hb_pos.le, sq_abs]; exact hx)
    refine (((Real.hasDerivAt_arcsin (abs_lt.mp hu_lt).1.ne' (abs_lt.mp hu_lt).2.ne).comp x
      (by simpa [div_eq_mul_inv] using
        ((hasDerivAt_id x).const_mul (Real.sqrt a)).div_const (Real.sqrt b))).const_mul
        (Real.sqrt a)).congr_deriv ?_
    have hsqrt_rel : Real.sqrt (1 - (Real.sqrt a * x / Real.sqrt b) ^ 2) = R x / Real.sqrt b := by
      symm; rw [div_eq_iff (Real.sqrt_pos.mpr hb_pos).ne',
        ← Real.sqrt_mul (by nlinarith [(abs_lt.mp hu_lt).1, (abs_lt.mp hu_lt).2]),
        sub_mul, one_mul, div_pow, mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hb_pos.le]
      exact congrArg Real.sqrt (by field_simp [hb_pos.ne'])
    rw [hsqrt_rel]; field_simp [(Real.sqrt_pos.mpr hb_pos).ne', hR_pos.ne']; rw [Real.sq_sqrt ha.le]
  have hd3 : HasDerivAt (fun t : ℝ ↦ (a * m / D) * Real.arctan (t * D / (-m * R t)))
      (-(a * m ^ 2) / (R x * (x ^ 2 + m ^ 2))) x := by
    let v : ℝ → ℝ := fun t ↦ t * D / (-m * R t)
    have hv := ((hasDerivAt_id x).mul_const D |>.div (hR_deriv.const_mul (-m))
      (mul_pos (neg_pos.mpr hm) hR_pos).ne').congr_deriv (show _ = D * b / (-m * R x ^ 3) by
        field_simp [(mul_pos (neg_pos.mpr hm) hR_pos).ne', hR_pos.ne', hm.ne]
        rw [hb_eq, id_eq]; ring)
    refine (((Real.hasDerivAt_arctan (v x)).comp x hv).const_mul (a * m / D)).congr_deriv ?_
    have hv_sq : 1 + v x ^ 2 = b * (x ^ 2 + m ^ 2) / (m ^ 2 * R x ^ 2) := by
      dsimp [v]; field_simp [hm.ne, hR_pos.ne']; rw [hD_sq, hb_eq]; ring
    rw [hv_sq]; field_simp [hb_pos.ne', hD_pos.ne', hm.ne, hR_pos.ne', hxm_pos.ne']
  have hd4 : HasDerivAt (fun t : ℝ ↦ (a * m / (2 * D)) * Real.log ((D - R t) / (D + R t)))
      (a * m * x / (R x * (x ^ 2 + m ^ 2))) x := by
    have hsub_pos := sub_pos.mpr hR_lt_D; have hadd_pos := add_pos hD_pos hR_pos
    have hq := (((hasDerivAt_const x D).fun_sub hR_deriv).div
      ((hasDerivAt_const x D).fun_add hR_deriv) hadd_pos.ne').congr_deriv
      (show _ = 2 * D * a * x / (R x * (D + R x) ^ 2) by
        field_simp [hR_pos.ne', hadd_pos.ne']; ring)
    refine (((Real.hasDerivAt_log (div_pos hsub_pos hadd_pos).ne').comp x hq).const_mul
      (a * m / (2 * D))).congr_deriv ?_
    have hdiff : D ^ 2 - R x ^ 2 = a * (x ^ 2 + m ^ 2) := by linarith [hD_sq, hR_sq]
    rw [inv_div]; field_simp [hD_pos.ne', hR_pos.ne', hadd_pos.ne', hxm_pos.ne']
    linear_combination -m * x * hdiff
  refine ((((hd1.add hd2.ofReal_comp).add hd3.ofReal_comp).add
    (hd4.ofReal_comp.const_mul Complex.I)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      simp [ellipseAntideriv_def, R, D, add_assoc])).congr_deriv ?_
  have hxm_c : ((x : ℂ) ^ 2 + (m : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hxm_pos.ne'
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hR_pos.ne', hden_ne, hxm_c]
  ring_nf; simp only [Complex.I_sq]; ring

/-- Closed-form real evaluation of the ellipse cut integral when `a * n ^ 2 < b`. -/
theorem integral_ellipse_cut_of_lt {a b m n : ℝ} (ha : 0 < a) (hm : m < 0) (hn : 0 < n)
    (hb : a * n ^ 2 < b) :
    ∫ x in (-n)..n, (Real.sqrt (b - a * x ^ 2) : ℂ) / ((m : ℂ) + x * Complex.I) ^ 2 =
      ((2 * n * Real.sqrt (b - a * n ^ 2) / (m ^ 2 + n ^ 2) +
        2 * Real.sqrt a * Real.arcsin (Real.sqrt a * n / Real.sqrt b) +
        2 * (a * m / Real.sqrt (a * m ^ 2 + b)) *
          Real.arctan (n * Real.sqrt (a * m ^ 2 + b) / (-m * Real.sqrt (b - a * n ^ 2))) : ℝ) :
        ℂ) := by
  have hderiv : ∀ x ∈ Set.uIcc (-n) n, HasDerivAt (ellipseAntideriv a b m)
      ((Real.sqrt (b - a * x ^ 2) : ℂ) / ((m : ℂ) + x * Complex.I) ^ 2) x := fun x hx ↦ by
    rw [Set.uIcc_of_le (by linarith)] at hx
    exact hasDerivAt_ellipseAntideriv ha hm
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by nlinarith [hx.1, hx.2]) ha.le) hb)
  have hcont : ContinuousOn
      (fun x : ℝ ↦ (Real.sqrt (b - a * x ^ 2) : ℂ) / ((m : ℂ) + x * Complex.I) ^ 2)
      (Set.uIcc (-n) n) :=
    (Complex.continuous_ofReal.comp (Continuous.sqrt (by fun_prop))).continuousOn.div
      (by fun_prop) fun x _ h0 ↦ by
        have := congrArg Complex.re (sq_eq_zero_iff.mp h0); simp at this; linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp only [ellipseAntideriv_def, neg_sq]
  have h1 : ((n : ℂ) - m * Complex.I) ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.im h0; simp at this; linarith
  have h2 : (-(n : ℂ) - m * Complex.I) ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.im h0; simp at this; linarith
  have hmn : ((m : ℂ) ^ 2 + (n : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (show m ^ 2 + n ^ 2 ≠ 0 by positivity)
  rw [show Real.sqrt a * (-n) / Real.sqrt b = -(Real.sqrt a * n / Real.sqrt b) by ring,
    Real.arcsin_neg,
    show -n * Real.sqrt (a * m ^ 2 + b) / (-m * Real.sqrt (b - a * n ^ 2)) =
      -(n * Real.sqrt (a * m ^ 2 + b) / (-m * Real.sqrt (b - a * n ^ 2))) by ring,
    Real.arctan_neg]
  push_cast; field_simp [h1, h2, hmn]; ring_nf; simp only [Complex.I_sq]; ring

/-- Exact closed-form evaluation of the ellipse cut integral. -/
theorem integral_ellipse_cut_eq {a m n : ℝ} (ha : 0 < a) (hm : m < 0) (hn : 0 < n) :
    ∫ x in (-n)..n, (Real.sqrt (a * (n ^ 2 - x ^ 2)) : ℂ) / ((m : ℂ) + x * Complex.I) ^ 2 =
      ((Real.pi * Real.sqrt a * (1 + m / Real.sqrt (m ^ 2 + n ^ 2)) : ℝ) : ℂ) := by
  let F : ℝ → ℝ → ℂ := fun ε x ↦
    (Real.sqrt (a * n ^ 2 + ε - a * x ^ 2) : ℂ) / ((m : ℂ) + x * Complex.I) ^ 2
  let f : ℝ → ℂ := fun x ↦ (Real.sqrt (a * (n ^ 2 - x ^ 2)) : ℂ) / ((m : ℂ) + x * Complex.I) ^ 2
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  have hdom : Tendsto (fun ε : ℝ ↦ ∫ x in Set.Ioc (-n) n, F ε x)
      (𝓝[>] 0) (𝓝 (∫ x in Set.Ioc (-n) n, f x)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Set.Ioc (-n) n)) (fun _ ↦ Real.sqrt (a * n ^ 2 + 1) / m ^ 2) ?_ ?_
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    · refine Eventually.mono hIoo fun ε _ ↦ ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      exact (Complex.continuous_ofReal.comp (Continuous.sqrt
        (by fun_prop : Continuous fun x : ℝ ↦ a * n ^ 2 + ε - a * x ^ 2))).continuousOn.div
        (by fun_prop) fun x _ h0 ↦ by
          have := congrArg Complex.re (sq_eq_zero_iff.mp h0); simp at this; linarith
    · refine Eventually.mono hIoo fun ε hε ↦ ae_restrict_of_forall_mem measurableSet_Ioc
        fun x _ ↦ ?_
      have hden : ‖((m : ℂ) + x * Complex.I) ^ 2‖ = m ^ 2 + x ^ 2 := by
        rw [norm_pow, Complex.sq_norm, Complex.normSq_apply]; simp [sq]
      rw [norm_div, hden, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact div_le_div₀ (Real.sqrt_nonneg _)
        (Real.sqrt_le_sqrt (by linarith [hε.2, mul_nonneg ha.le (sq_nonneg x)]))
        (sq_pos_of_neg hm) (by linarith [sq_nonneg x])
    · refine ae_of_all _ fun x ↦ ?_
      have hlim : Real.sqrt (a * n ^ 2 - a * x ^ 2) = Real.sqrt (a * (n ^ 2 - x ^ 2)) := by
        ring_nf
      simpa [F, f, hlim] using (((Complex.continuous_ofReal.comp (Continuous.sqrt
        (by fun_prop : Continuous fun ε : ℝ ↦ a * n ^ 2 + ε - a * x ^ 2))).div_const
        (((m : ℂ) + x * Complex.I) ^ 2)).tendsto 0).mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hLHS : Tendsto (fun ε : ℝ ↦ ∫ x in (-n)..n, F ε x) (𝓝[>] 0) (𝓝 (∫ x in (-n)..n, f x)) := by
    simpa [intervalIntegral.integral_of_le (by linarith : -n ≤ n)] using hdom
  have hT1 : Tendsto (fun ε : ℝ ↦ 2 * n * Real.sqrt ε / (m ^ 2 + n ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((by fun_prop : Continuous fun ε : ℝ ↦
      2 * n * Real.sqrt ε / (m ^ 2 + n ^ 2)).tendsto 0).mono_left nhdsWithin_le_nhds
  have hT2 : Tendsto
      (fun ε : ℝ ↦ 2 * Real.sqrt a * Real.arcsin (Real.sqrt a * n / Real.sqrt (a * n ^ 2 + ε)))
      (𝓝[>] 0) (𝓝 (Real.pi * Real.sqrt a)) := by
    have harcsin_val : 2 * Real.sqrt a * Real.arcsin (Real.sqrt a * n / Real.sqrt (a * n ^ 2)) =
        Real.pi * Real.sqrt a := by
      rw [Real.sqrt_mul ha.le, Real.sqrt_sq hn.le,
        div_self (mul_pos (Real.sqrt_pos.mpr ha) hn).ne', Real.arcsin_one]; ring
    have hc : ContinuousAt (fun ε : ℝ ↦
        2 * Real.sqrt a * Real.arcsin (Real.sqrt a * n / Real.sqrt (a * n ^ 2 + ε))) 0 :=
      ContinuousAt.mul continuousAt_const (Real.continuous_arcsin.continuousAt.comp
        (ContinuousAt.div continuousAt_const (ContinuousAt.sqrt (by fun_prop))
          (Real.sqrt_pos.mpr (by positivity)).ne'))
    simpa [harcsin_val] using (hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
  have hD_pos : 0 < Real.sqrt (a * m ^ 2 + a * n ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hD_tend : Tendsto (fun ε : ℝ ↦ Real.sqrt (a * m ^ 2 + (a * n ^ 2 + ε))) (𝓝[>] 0)
      (𝓝 (Real.sqrt (a * m ^ 2 + a * n ^ 2))) := by
    simpa using ((Continuous.sqrt
      (by fun_prop : Continuous fun ε : ℝ ↦ a * m ^ 2 + (a * n ^ 2 + ε))).tendsto 0).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hden_tend : Tendsto (fun ε : ℝ ↦ -m * Real.sqrt ε) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using ((tendsto_const_nhds (x := -m)).mul
        (Real.continuous_sqrt.tendsto 0)).mono_left nhdsWithin_le_nhds)
      (Eventually.mono eventually_mem_nhdsWithin fun ε (hε : 0 < ε) ↦
        mul_pos (neg_pos.mpr hm) (Real.sqrt_pos.mpr hε))
  have hT3 : Tendsto
      (fun ε : ℝ ↦ 2 * (a * m / Real.sqrt (a * m ^ 2 + (a * n ^ 2 + ε))) *
        Real.arctan (n * Real.sqrt (a * m ^ 2 + (a * n ^ 2 + ε)) / (-m * Real.sqrt ε)))
      (𝓝[>] 0) (𝓝 (Real.pi * Real.sqrt a * (m / Real.sqrt (m ^ 2 + n ^ 2)))) := by
    have hatan_arg := Filter.Tendsto.pos_mul_atTop (mul_pos hn hD_pos)
      (tendsto_const_nhds.mul hD_tend) (tendsto_inv_nhdsGT_zero.comp hden_tend)
    have hmul := ((tendsto_const_nhds (x := (2 : ℝ))).mul
      ((tendsto_const_nhds (x := a * m)).div hD_tend hD_pos.ne')).mul
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds |>.comp hatan_arg)
    have hval : 2 * (a * m / Real.sqrt (a * m ^ 2 + a * n ^ 2)) * (Real.pi / 2) =
        Real.pi * Real.sqrt a * (m / Real.sqrt (m ^ 2 + n ^ 2)) := by
      rw [show a * m ^ 2 + a * n ^ 2 = a * (m ^ 2 + n ^ 2) by ring, Real.sqrt_mul ha.le]
      field_simp [(Real.sqrt_pos.mpr ha).ne',
        (Real.sqrt_pos.mpr (by positivity : 0 < m ^ 2 + n ^ 2)).ne']
      rw [Real.sq_sqrt ha.le]; ring
    rw [hval] at hmul; exact hmul.congr fun ε ↦ by simp [div_eq_mul_inv]
  have hRHS_lim : Tendsto (fun ε : ℝ ↦ ∫ x in (-n)..n, F ε x) (𝓝[>] 0)
      (𝓝 ((Real.pi * Real.sqrt a * (1 + m / Real.sqrt (m ^ 2 + n ^ 2)) : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _ |>.comp (by
      simpa [zero_add, mul_add] using (hT1.add hT2).add hT3)).congr'
      (Eventually.mono hIoo fun ε hε ↦ by
        have h := integral_ellipse_cut_of_lt (b := a * n ^ 2 + ε) ha hm hn (by linarith [hε.1])
        rw [show a * n ^ 2 + ε - a * n ^ 2 = ε by ring] at h
        simpa [neg_mul] using h.symm)
  exact tendsto_nhds_unique hLHS hRHS_lim

/-! ### Part 3: Rigorous Error Bound for `torusKnotLength` -/

/-- Closed-form ellipse approximation to the branch-cut integral `lengthCutIntegral k`. -/
def ellipseApproxCutIntegral (k : ℝ) : ℝ :=
  Real.pi * Real.sqrt (ellipseA k) *
    (1 + branchM k / Real.sqrt (branchM k ^ 2 + branchN k ^ 2))
theorem ellipseApproxCutIntegral_def (k : ℝ) :
    ellipseApproxCutIntegral k =
      Real.pi * Real.sqrt (ellipseA k) *
        (1 + branchM k / Real.sqrt (branchM k ^ 2 + branchN k ^ 2)) := (rfl)

/-- Closed-form ellipse approximation to `torusKnotLength p q`. -/
def ellipseApproxLength (p : ℝ) (q : ℤ) : ℝ :=
  4 * Real.pi * p + p * ellipseApproxCutIntegral (|(q : ℝ)| / p)
theorem ellipseApproxLength_def (p : ℝ) (q : ℤ) :
    ellipseApproxLength p q =
      4 * Real.pi * p + p * ellipseApproxCutIntegral (|(q : ℝ)| / p) := (rfl)

theorem norm_lengthCutCofactor_sub_sqrt_le {k : ℝ} (hk : 0 < k) {y : ℝ}
    (hy : |y| ≤ branchN k) :
    ‖lengthCutCofactor k y - (Real.sqrt (ellipseA k) : ℂ)‖ ≤
      (4 * branchM k + 8 + branchN k) * |y| / Real.sqrt (ellipseA k) := by
  set rA := Real.sqrt (ellipseA k); have hrA_pos : 0 < rA := Real.sqrt_pos.mpr (ellipseA_pos hk)
  have hnorm_ge : rA ≤ ‖lengthCutCofactor k y + (rA : ℂ)‖ :=
    (by simpa using (lengthCutCofactor_re_pos hk hy).le :
      rA ≤ (lengthCutCofactor k y + (rA : ℂ)).re).trans
      (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
  have hdiff_sq :
      (lengthCutCofactor k y - (rA : ℂ)) * (lengthCutCofactor k y + (rA : ℂ)) =
        (4 * (branchM k : ℂ) + 8) * y * Complex.I - y ^ 2 := by
    have hrA_sq : (rA : ℂ) ^ 2 = (ellipseA k : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (ellipseA_pos hk).le]
    linear_combination lengthCutCofactor_sq hk y - hrA_sq
  have hm48 : 0 < 4 * branchM k + 8 := by linarith [neg_three_tenths_lt_branchM hk]
  have hy_sq : |y| ^ 2 ≤ branchN k * |y| := by nlinarith [abs_nonneg y]
  have hnorm_rhs : ‖(4 * (branchM k : ℂ) + 8) * y * Complex.I - y ^ 2‖ ≤
      (4 * branchM k + 8 + branchN k) * |y| := by
    have h1 : ‖(4 * (branchM k : ℂ) + 8) * y * Complex.I‖ = (4 * branchM k + 8) * |y| := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        show (4 * (branchM k : ℂ) + 8) = ((4 * branchM k + 8 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm48]
    exact (norm_sub_le _ _).trans (by
      rw [h1, norm_pow, Complex.norm_real, Real.norm_eq_abs]; linarith)
  refine (le_div_iff₀ hrA_pos).mpr ?_
  calc ‖lengthCutCofactor k y - (rA : ℂ)‖ * rA
      ≤ ‖lengthCutCofactor k y - (rA : ℂ)‖ * ‖lengthCutCofactor k y + (rA : ℂ)‖ :=
        mul_le_mul_of_nonneg_left hnorm_ge (norm_nonneg _)
    _ = ‖(4 * (branchM k : ℂ) + 8) * y * Complex.I - y ^ 2‖ := by rw [← norm_mul, hdiff_sq]
    _ ≤ (4 * branchM k + 8 + branchN k) * |y| := hnorm_rhs

theorem integral_abs_mul_sqrt_sub_sq {n : ℝ} (hn : 0 ≤ n) :
    ∫ y in (-n)..n, |y| * Real.sqrt (n ^ 2 - y ^ 2) = (2 / 3) * n ^ 3 := by
  have hi (a b : ℝ) :
      IntervalIntegrable (fun y : ℝ ↦ |y| * Real.sqrt (n ^ 2 - y ^ 2)) volume a b :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have hpos_eq : (∫ y in (0 : ℝ)..n, |y| * Real.sqrt (n ^ 2 - y ^ 2)) =
      ∫ y in (0 : ℝ)..n, y * Real.sqrt (n ^ 2 - y ^ 2) :=
    intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy ↦ by
      rw [Set.uIoc_of_le hn] at hy; rw [abs_of_pos hy.1])
  have hneg_eq : (∫ y in (-n)..0, |y| * Real.sqrt (n ^ 2 - y ^ 2)) =
      ∫ y in (0 : ℝ)..n, y * Real.sqrt (n ^ 2 - y ^ 2) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := -n) (b := 0)
      (fun y : ℝ ↦ |y| * Real.sqrt (n ^ 2 - y ^ 2))
    simp only [neg_zero, neg_neg, abs_neg, neg_sq] at hcomp; rw [hcomp, hpos_eq]
  let F : ℝ → ℝ := fun y ↦ -(1 / 3 : ℝ) * (n ^ 2 - y ^ 2) ^ (3 / 2 : ℝ)
  have hF_deriv : ∀ y ∈ Set.Ioo 0 n, HasDerivAt F (y * Real.sqrt (n ^ 2 - y ^ 2)) y := fun y hy ↦
    ((((hasDerivAt_const y (n ^ 2)).fun_sub (hasDerivAt_pow 2 y)).rpow_const (p := (3 / 2 : ℝ))
      (Or.inl (by nlinarith [hy.1, hy.2] : n ^ 2 - y ^ 2 ≠ 0))).const_mul
        (-(1 / 3 : ℝ))).congr_deriv
      (by simp only [Nat.cast_ofNat]
          rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]; norm_num; ring)
  have hftc : (∫ y in (0 : ℝ)..n, y * Real.sqrt (n ^ 2 - y ^ 2)) = (1 / 3 : ℝ) * n ^ 3 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hn (f := F) (continuousOn_const.mul
      ((Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr (by norm_num)).continuousOn))
      hF_deriv ((Continuous.continuousOn (by fun_prop)).intervalIntegrable)]
    simp only [F, sub_self, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), mul_zero,
      zero_sub, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    rw [← Real.rpow_natCast n 2, ← Real.rpow_mul hn, Nat.cast_ofNat,
      show (2 : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-n) 0) (hi 0 n),
    hneg_eq, hpos_eq, hftc]; ring

theorem norm_lengthCutIntegral_sub_ellipseApprox_le {k : ℝ} (hk : 0 < k) :
    ‖lengthCutIntegral k - (ellipseApproxCutIntegral k : ℂ)‖ ≤
      (2 / 3) * ((4 * branchM k + 8 + branchN k) / Real.sqrt (ellipseA k)) *
        (branchN k ^ 3 / branchM k ^ 2) := by
  set m := branchM k; set n := branchN k; set rA := Real.sqrt (ellipseA k)
  have hm_neg := branchM_neg k; have hn_pos := branchN_pos hk
  have hrA_pos : 0 < rA := Real.sqrt_pos.mpr (ellipseA_pos hk)
  have hden_ne (y : ℝ) : (m : ℂ) + y * Complex.I ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; simp at this; linarith
  have happrox_eq : ((ellipseApproxCutIntegral k : ℝ) : ℂ) =
      ∫ y in (-n)..n, ((rA : ℂ) * (Real.sqrt (n ^ 2 - y ^ 2) : ℂ)) /
        ((m : ℂ) + y * Complex.I) ^ 2 := by
    rw [ellipseApproxCutIntegral_def, ← integral_ellipse_cut_eq (ellipseA_pos hk) hm_neg hn_pos]
    exact intervalIntegral.integral_congr_ae (ae_of_all _ fun y _ ↦ by
      rw [Real.sqrt_mul (ellipseA_pos hk).le, Complex.ofReal_mul])
  have hcof_cont : ContinuousOn (lengthCutCofactor k) (Set.Icc (-n) n) := by
    have hline : Continuous fun y : ℝ ↦ (m : ℂ) + y * Complex.I := by fun_prop
    have hmem : ∀ y ∈ Set.Icc (-n) n, ‖(m : ℂ) + y * Complex.I‖ < ‖branchOuterRoot k‖ :=
      fun y hy ↦ lt_trans (by simpa [Metric.mem_ball, dist_zero_right] using
        lengthCut_subset_ball_one hk (mem_lengthCut_iff.mpr
          ⟨by simp [m], by simpa using hy.1, by simpa using hy.2⟩))
        (one_lt_norm_branchOuterRoot hk)
    exact (((Complex.continuousOn_sqrt.comp
        (continuousOn_const.sub (hline.div_const _).continuousOn)
        fun y hy ↦ one_sub_div_branchOuterRoot_mem_slitPlane (hmem y hy)).mul
      (Complex.continuousOn_sqrt.comp (continuousOn_const.sub (hline.div_const _).continuousOn)
        fun y hy ↦ one_sub_div_star_branchOuterRoot_mem_slitPlane (hmem y hy))).mul
      continuousOn_const).congr fun y _ ↦ (lengthCutCofactor_def k y).symm
  have h1_int : IntervalIntegrable (fun y : ℝ ↦
      lengthCutRightFn k y / ((m : ℂ) + y * Complex.I) ^ 2) volume (-n) n :=
    (((hcof_cont.mul (Complex.continuous_ofReal.comp
      (Continuous.sqrt (by fun_prop : Continuous fun y : ℝ ↦ n ^ 2 - y ^ 2))).continuousOn).div
      (by fun_prop) fun y _ h0 ↦ pow_ne_zero 2 (hden_ne y) h0).congr fun y _ ↦ by
        dsimp [n]; rw [lengthCutRightFn_eq_cofactor_mul_sqrt]).intervalIntegrable_of_Icc
      (by linarith)
  have h2_int : IntervalIntegrable (fun y : ℝ ↦
      ((rA : ℂ) * (Real.sqrt (n ^ 2 - y ^ 2) : ℂ)) / ((m : ℂ) + y * Complex.I) ^ 2)
      volume (-n) n :=
    ((Continuous.continuousOn (by fun_prop)).div (by fun_prop) fun y _ h0 ↦
      pow_ne_zero 2 (hden_ne y) h0).intervalIntegrable_of_Icc (by linarith)
  rw [lengthCutIntegral_def, happrox_eq, ← intervalIntegral.integral_sub h1_int h2_int]
  rw [show (∫ y in (-n)..n, lengthCutRightFn k y / ((m : ℂ) + y * Complex.I) ^ 2 -
        ((rA : ℂ) * (Real.sqrt (n ^ 2 - y ^ 2) : ℂ)) / ((m : ℂ) + y * Complex.I) ^ 2) =
      ∫ y in (-n)..n, ((lengthCutCofactor k y - (rA : ℂ)) * (Real.sqrt (n ^ 2 - y ^ 2) : ℂ)) /
        ((m : ℂ) + y * Complex.I) ^ 2 from intervalIntegral.integral_congr fun y _ ↦ by
      dsimp [n]; rw [lengthCutRightFn_eq_cofactor_mul_sqrt]; ring]
  set C : ℝ := (4 * m + 8 + n) / rA / m ^ 2
  have hnorm_int : IntervalIntegrable (fun y : ℝ ↦
      ‖((lengthCutCofactor k y - (rA : ℂ)) * (Real.sqrt (n ^ 2 - y ^ 2) : ℂ)) /
        ((m : ℂ) + y * Complex.I) ^ 2‖) volume (-n) n :=
    ((h1_int.sub h2_int).congr fun y _ ↦ by
      dsimp [n]; rw [lengthCutRightFn_eq_cofactor_mul_sqrt]; ring).norm
  have hmono : (∫ y in (-n)..n, ‖((lengthCutCofactor k y - (rA : ℂ)) *
        (Real.sqrt (n ^ 2 - y ^ 2) : ℂ)) / ((m : ℂ) + y * Complex.I) ^ 2‖) ≤
      ∫ y in (-n)..n, C * (|y| * Real.sqrt (n ^ 2 - y ^ 2)) := by
    refine intervalIntegral.integral_mono_on (by linarith) hnorm_int
      ((Continuous.continuousOn (by fun_prop)).intervalIntegrable) fun y hy ↦ ?_
    have hden : ‖((m : ℂ) + y * Complex.I) ^ 2‖ = m ^ 2 + y ^ 2 := by
      rw [norm_pow, Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    rw [norm_div, norm_mul, hden, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hm48 : 0 ≤ 4 * m + 8 + n := by linarith [neg_three_tenths_lt_branchM hk, hn_pos]
    calc ‖lengthCutCofactor k y - (rA : ℂ)‖ * Real.sqrt (n ^ 2 - y ^ 2) / (m ^ 2 + y ^ 2)
        ≤ ((4 * m + 8 + n) * |y| / rA) * Real.sqrt (n ^ 2 - y ^ 2) / m ^ 2 :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_right (norm_lengthCutCofactor_sub_sqrt_le hk (abs_le.mpr hy))
              (Real.sqrt_nonneg _)) (sq_pos_of_neg hm_neg) (by linarith [sq_nonneg y])
      _ = C * (|y| * Real.sqrt (n ^ 2 - y ^ 2)) := by dsimp [C]; ring
  exact (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans (hmono.trans_eq (by
    rw [intervalIntegral.integral_const_mul, integral_abs_mul_sqrt_sub_sq hn_pos.le]
    dsimp [C]; ring))

theorem abs_torusKnotLength_sub_ellipseApproxLength_le {p : ℝ} (hp : 0 < p) {q : ℤ}
    (hq : q ≠ 0) :
    |torusKnotLength p q - ellipseApproxLength p q| ≤
      p * ((2 / 3) * ((4 * branchM (|(q : ℝ)| / p) + 8 + branchN (|(q : ℝ)| / p)) /
        Real.sqrt (ellipseA (|(q : ℝ)| / p))) *
        (branchN (|(q : ℝ)| / p) ^ 3 / branchM (|(q : ℝ)| / p) ^ 2)) := by
  set k : ℝ := |(q : ℝ)| / p
  have hk : 0 < k := div_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hq)) hp
  rw [torusKnotLength_eq_contour_formula_re_abs hp hq, ellipseApproxLength_def,
    show (4 * Real.pi * p + p * (lengthCutIntegral k).re) -
      (4 * Real.pi * p + p * ellipseApproxCutIntegral k) =
      p * (lengthCutIntegral k - (ellipseApproxCutIntegral k : ℂ)).re by simp; ring,
    abs_mul, abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    (norm_lengthCutIntegral_sub_ellipseApprox_le hk)) hp.le

theorem branchM_lt_neg_one_fifth_of_le_one {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1) :
    branchM k < -(1 / 5 : ℝ) := by
  have hk2 : k ^ 2 ≤ 1 := by nlinarith
  have hsqrt : Real.sqrt (lengthBranchRadicand k) < k ^ 2 + 87 / 25 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ k ^ 2 + 87 / 25)]
    exact Real.sqrt_lt_sqrt (lengthBranchRadicand_pos k).le
      (by rw [lengthBranchRadicand_def]; nlinarith)
  have hu : lengthRootU k < 9 / 5 := by
    have hu2 : lengthRootU k ^ 2 < (9 / 5 : ℝ) ^ 2 := by rw [lengthRootU_sq]; linarith
    nlinarith [lengthRootU_nonneg k]
  rw [branchM_def]; linarith

theorem abs_torusKnotLength_sub_ellipseApproxLength_lt_of_le {p : ℝ} {q : ℤ} (hq : q ≠ 0)
    (hqp : |(q : ℝ)| ≤ p) :
    |torusKnotLength p q - ellipseApproxLength p q| < (3 / 20 : ℝ) * p := by
  have hq_pos : 0 < |(q : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hq)
  have hp : 0 < p := lt_of_lt_of_le hq_pos hqp
  set k : ℝ := |(q : ℝ)| / p; have hk_pos : 0 < k := div_pos hq_pos hp
  have hm_neg := branchM_neg k
  have hm_fifth := branchM_lt_neg_one_fifth_of_le_one hk_pos.le ((div_le_one hp).mpr hqp)
  have hm_sq : (1 / 25 : ℝ) < branchM k ^ 2 := by nlinarith
  have hn_pos := branchN_pos hk_pos; have hn_lt := branchN_lt hk_pos
  have hrA_gt : (31 / 10 : ℝ) < Real.sqrt (ellipseA k) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 31 / 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [ten_lt_ellipseA hk_pos])
  have hdiv1 :
      (4 * branchM k + 8 + branchN k) / Real.sqrt (ellipseA k) < (163 / 20) / (31 / 10) :=
    (div_lt_div_of_pos_right (by linarith : 4 * branchM k + 8 + branchN k < 163 / 20)
      (Real.sqrt_pos.mpr (ellipseA_pos hk_pos))).trans_le
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hrA_gt.le)
  have hdiv2 : branchN k ^ 3 / branchM k ^ 2 < ((3 / 20 : ℝ) ^ 3) / (1 / 25 : ℝ) :=
    (div_lt_div_of_pos_right (pow_lt_pow_left₀ hn_lt hn_pos.le (by norm_num))
      (sq_pos_of_neg hm_neg)).trans_le
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm_sq.le)
  have hprod : (2 / 3) * ((4 * branchM k + 8 + branchN k) / Real.sqrt (ellipseA k)) *
        (branchN k ^ 3 / branchM k ^ 2) <
      (2 / 3) * ((163 / 20) / (31 / 10)) * (((3 / 20 : ℝ) ^ 3) / (1 / 25 : ℝ)) :=
    mul_lt_mul' (mul_lt_mul_of_pos_left hdiv1 (by norm_num)).le hdiv2
      (div_nonneg (pow_nonneg hn_pos.le 3) (sq_nonneg _)) (by norm_num)
  simpa [mul_comm p (3 / 20 : ℝ)] using
    (abs_torusKnotLength_sub_ellipseApproxLength_le hp hq).trans_lt
      (mul_lt_mul_of_pos_left (hprod.trans (by norm_num : _ < (3 / 20 : ℝ))) hp)

/-! ### Part 4: Section 5.1 Orientation and Section 5.4 Source Discrepancy Witnesses -/

/-- Section 5.1 erratum witness: traversing the unit circle clockwise starting from `-1`
(`w(u) = circleMap 0 1 (π - u)`) negates `torusKnotLength 1 1` rather than equaling it. -/
theorem length_line630_orientation_erratum :
    ((1 / 2 : ℝ) : ℂ) * ∫ u in (0 : ℝ)..2 * Real.pi,
        deriv (fun t : ℝ ↦ circleMap 0 1 (Real.pi - t)) u •
          (lengthBranchFn 1 (circleMap 0 1 (Real.pi - u)) /
            (Complex.I * circleMap 0 1 (Real.pi - u) ^ 2)) =
        -((torusKnotLength 1 1 : ℝ) : ℂ) ∧
      ((1 / 2 : ℝ) : ℂ) * ∫ u in (0 : ℝ)..2 * Real.pi,
        deriv (fun t : ℝ ↦ circleMap 0 1 (Real.pi - t)) u •
          (lengthBranchFn 1 (circleMap 0 1 (Real.pi - u)) /
            (Complex.I * circleMap 0 1 (Real.pi - u) ^ 2)) ≠
        ((torusKnotLength 1 1 : ℝ) : ℂ) := by
  have hderiv (u : ℝ) : deriv (fun t : ℝ ↦ circleMap 0 1 (Real.pi - t)) u =
      -Complex.I * circleMap 0 1 (Real.pi - u) := by
    simpa [circleMap, mul_comm] using
      ((((hasDerivAt_const u Real.pi).sub
        (hasDerivAt_id u)).ofReal_comp.mul_const Complex.I).cexp).deriv
  have hcongr :
      (∫ u in (0 : ℝ)..2 * Real.pi, deriv (fun t : ℝ ↦ circleMap 0 1 (Real.pi - t)) u •
        (lengthBranchFn 1 (circleMap 0 1 (Real.pi - u)) /
          (Complex.I * circleMap 0 1 (Real.pi - u) ^ 2))) =
      ∫ u in (0 : ℝ)..2 * Real.pi,
        ((-2 * Real.sqrt (1 ^ 2 + (2 + Real.cos (Real.pi - u)) ^ 2) : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [hderiv u, smul_eq_mul, circleMap_zero, Complex.ofReal_one, one_mul,
      lengthBranchFn_exp_mul_I one_pos (Real.pi - u)]
    have hexp := Complex.exp_ne_zero (((Real.pi - u : ℝ) : ℂ) * Complex.I)
    push_cast; field_simp [Complex.I_ne_zero, hexp]
  have hcos_shift :
      (∫ u in (0 : ℝ)..2 * Real.pi, Real.sqrt (1 ^ 2 + (2 + Real.cos (Real.pi - u)) ^ 2)) =
        torusKnotLength 1 1 := by
    rw [torusKnotLength_eq_integral_sqrt]
    have hper : Function.Periodic (fun u : ℝ ↦ Real.sqrt (1 + (2 + Real.cos u) ^ 2))
        (2 * Real.pi) := fun u ↦ by simp [Real.cos_add_two_pi]
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun u : ℝ ↦ Real.sqrt (1 + (2 + Real.cos u) ^ 2)) Real.pi (a := 0) (b := 2 * Real.pi)
    have hper_eq := hper.intervalIntegral_add_eq 0 Real.pi
    simp only [zero_add, add_comm Real.pi (2 * Real.pi)] at hcomp hper_eq
    rw [← hper_eq] at hcomp; simp only [one_pow, one_mul]; rw [← hcomp]
    exact intervalIntegral.integral_congr fun u _ ↦ by rw [Real.cos_pi_sub, Real.cos_add_pi]
  have hval : ((1 / 2 : ℝ) : ℂ) * ∫ u in (0 : ℝ)..2 * Real.pi,
      deriv (fun t : ℝ ↦ circleMap 0 1 (Real.pi - t)) u •
        (lengthBranchFn 1 (circleMap 0 1 (Real.pi - u)) /
          (Complex.I * circleMap 0 1 (Real.pi - u) ^ 2)) =
      -((torusKnotLength 1 1 : ℝ) : ℂ) := by
    rw [hcongr, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul, hcos_shift]
    push_cast; ring
  refine ⟨hval, fun hne ↦ ?_⟩
  rw [hval] at hne
  have h0 : torusKnotLength 1 1 = 0 := Complex.ofReal_eq_zero.mp (by linear_combination -hne / 2)
  have hpos : 0 < torusKnotLength 1 1 := by
    rw [torusKnotLength_eq_integral_sqrt]
    exact intervalIntegral.integral_pos Real.two_pi_pos (Continuous.continuousOn (by fun_prop))
      (fun _ _ ↦ Real.sqrt_nonneg _)
      ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩, Real.sqrt_pos.mpr (by positivity)⟩
  linarith

/-- Section 5.4 erratum witness: line 671 omits `-6 * m ^ 2` from the `x ^ 2` coefficient. -/
theorem lengthCut_line670_xsq_erratum :
    (1 : ℂ) ^ 4 + 1 ^ 3 * (-4 * Complex.I * branchM 1 - 8 * Complex.I) +
        1 ^ 2 * (-24 * branchM 1 - 4 * (1 : ℝ) ^ 2 - 18) +
        1 * (4 * Complex.I * branchM 1 ^ 3 + 24 * Complex.I * branchM 1 ^ 2 +
          8 * Complex.I * branchM 1 * 1 ^ 2 + 36 * Complex.I * branchM 1 + 8 * Complex.I) +
        (branchM 1 ^ 4 + 8 * branchM 1 ^ 3 + 4 * branchM 1 ^ 2 * 1 ^ 2 +
          18 * branchM 1 ^ 2 + 8 * branchM 1 + 1) ≠
      lengthQuartic 1 ((branchM 1 : ℂ) + (1 : ℂ) * Complex.I) := by
  have hexp := lengthQuartic_cut_expand 1 (branchM 1) 1
  simp only [Complex.ofReal_one] at hexp; rw [hexp]; intro heq
  simp only [Complex.ofReal_one] at heq
  have hm := Complex.ofReal_eq_zero.mp (sq_eq_zero_iff.mp (by linear_combination heq / 6 :
    (branchM 1 : ℂ) ^ 2 = 0))
  linarith [branchM_neg 1]

/-- Section 5.4 erratum witness: line 676 flips the sign on the linear-coefficient identity. -/
theorem lengthCut_line676_linear_erratum :
    4 * Complex.I * branchM 1 ^ 3 + 24 * Complex.I * branchM 1 ^ 2 +
        8 * Complex.I * branchM 1 * (1 : ℝ) ^ 2 + 36 * Complex.I * branchM 1 + 8 * Complex.I ≠
      branchN 1 ^ 2 * (-4 * Complex.I * branchM 1 - 8 * Complex.I) := by
  rw [branch_linear_coeff_complex_eq zero_lt_one]; intro heq
  have h1 : (branchN 1 : ℂ) ^ 2 * (4 * Complex.I * branchM 1 + 8 * Complex.I) =
      ((branchN 1 ^ 2 * (4 * branchM 1 + 8) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h2 : (branchN 1 : ℂ) ^ 2 * (-4 * Complex.I * branchM 1 - 8 * Complex.I) =
      ((-(branchN 1 ^ 2 * (4 * branchM 1 + 8)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h1, h2] at heq
  have him : branchN 1 ^ 2 * (4 * branchM 1 + 8) = -(branchN 1 ^ 2 * (4 * branchM 1 + 8)) := by
    simpa only [Complex.mul_I_im, Complex.ofReal_re] using congrArg Complex.im heq
  nlinarith [sq_pos_of_pos (branchN_pos zero_lt_one), neg_three_tenths_lt_branchM zero_lt_one]

/-- Literal antiderivative formula displayed on line 682 of the paper. -/
def line682PaperExpr (a b m x : ℝ) : ℂ :=
  (Complex.I * a * m / Real.sqrt (a * m ^ 2 + b)) *
      Complex.log
        ((m * (Real.sqrt (b - a * x ^ 2) - Real.sqrt b) -
            x * Complex.sqrt ((-(a * m ^ 2) - b : ℝ) : ℂ) - x * Real.sqrt b * Complex.I) /
          (m * (Real.sqrt (b - a * x ^ 2) - Real.sqrt b) +
            x * Complex.sqrt ((-(a * m ^ 2) - b : ℝ) : ℂ) - x * Real.sqrt b * Complex.I)) +
    Real.sqrt a * Real.arcsin (Real.sqrt a * x / Real.sqrt b) +
    (Real.sqrt (b - a * x ^ 2) : ℂ) / ((x : ℂ) - Complex.I * m)
theorem line682PaperExpr_def (a b m x : ℝ) :
    line682PaperExpr a b m x =
      (Complex.I * a * m / Real.sqrt (a * m ^ 2 + b)) *
          Complex.log
            ((m * (Real.sqrt (b - a * x ^ 2) - Real.sqrt b) -
                x * Complex.sqrt ((-(a * m ^ 2) - b : ℝ) : ℂ) - x * Real.sqrt b * Complex.I) /
              (m * (Real.sqrt (b - a * x ^ 2) - Real.sqrt b) +
                x * Complex.sqrt ((-(a * m ^ 2) - b : ℝ) : ℂ) - x * Real.sqrt b * Complex.I)) +
        Real.sqrt a * Real.arcsin (Real.sqrt a * x / Real.sqrt b) +
        (Real.sqrt (b - a * x ^ 2) : ℂ) / ((x : ℂ) - Complex.I * m) := (rfl)

private lemma sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
private lemma two_lt_sqrt_five : 2 < Real.sqrt 5 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
private lemma sqrt_three_lt_two : Real.sqrt 3 < 2 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma complex_sqrt_neg_five : Complex.sqrt (-5 : ℂ) = (Real.sqrt 5 : ℂ) * Complex.I := by
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [Complex.sq_sqrt, mul_pow, ← Complex.ofReal_pow,
    Real.sq_sqrt (by norm_num), Complex.I_sq]; norm_num)).resolve_right fun h ↦ ?_
  have him := Complex.sqrt_im_nonneg (by simp : 0 ≤ (-5 : ℂ).im)
  simp [h] at him; linarith [two_lt_sqrt_five]

private def line682Z (x : ℝ) : ℂ :=
  (((2 - Real.sqrt (4 - x ^ 2) : ℝ) : ℂ) - ((Real.sqrt 5 + 2) * x : ℝ) * Complex.I) /
    (((2 - Real.sqrt (4 - x ^ 2) : ℝ) : ℂ) + ((Real.sqrt 5 - 2) * x : ℝ) * Complex.I)

private lemma line682PaperExpr_spec_eq (x : ℝ) :
    line682PaperExpr 1 4 (-1) x =
      (-Complex.I / Real.sqrt 5) * Complex.log (line682Z x) + (Real.arcsin (x / 2) : ℂ) +
        (Real.sqrt (4 - x ^ 2) : ℂ) / ((x : ℂ) + Complex.I) := by
  rw [line682PaperExpr_def, line682Z,
    show ((-(1 * (-1 : ℝ) ^ 2) - 4 : ℝ) : ℂ) = (-5 : ℂ) by norm_num, complex_sqrt_neg_five,
    show Real.sqrt (1 * (-1 : ℝ) ^ 2 + 4) = Real.sqrt 5 by ring_nf, sqrt_four, Real.sqrt_one]
  push_cast; simp only [one_mul, mul_neg, mul_one, neg_mul]; ring_nf

private lemma line682Z1_props :
    let N1 : ℂ := ((2 - Real.sqrt 3 : ℝ) : ℂ) - ((Real.sqrt 5 + 2 : ℝ) : ℂ) * Complex.I
    let D1 : ℂ := ((2 - Real.sqrt 3 : ℝ) : ℂ) + ((Real.sqrt 5 - 2 : ℝ) : ℂ) * Complex.I
    N1 ≠ 0 ∧ D1 ≠ 0 ∧ (N1 / D1).re < 0 ∧ (N1 / D1).im < 0 := by
  intro N1 D1
  have hN1 : N1 ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.im h0; simp [N1] at this; linarith [two_lt_sqrt_five]
  have hns : 0 < Complex.normSq D1 := Complex.normSq_pos.mpr fun h0 ↦ by
    have := congrArg Complex.re h0; simp [D1] at this; linarith [sqrt_three_lt_two]
  have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have : 6 < 4 * Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  refine ⟨hN1, Complex.normSq_pos.mp hns, ?_, ?_⟩
  · rw [Complex.div_re, ← add_div]; refine div_neg_of_neg_of_pos ?_ hns
    simp [N1, D1]; nlinarith
  · rw [Complex.div_im, ← sub_div]; refine div_neg_of_neg_of_pos ?_ hns
    simp [N1, D1]; nlinarith [two_lt_sqrt_five, sqrt_three_lt_two]

theorem line682PaperExpr_deriv_ne :
    deriv (line682PaperExpr 1 4 (-1)) 1 ≠
      (Real.sqrt (4 - 1 ^ 2) : ℂ) / ((-1 : ℂ) + 1 * Complex.I) ^ 2 := by
  let u : ℝ → ℝ := fun x ↦ 2 - Real.sqrt (4 - x ^ 2)
  let N : ℝ → ℂ := fun x ↦ (u x : ℂ) - ((Real.sqrt 5 + 2) * x : ℝ) * Complex.I
  let D : ℝ → ℂ := fun x ↦ (u x : ℂ) + ((Real.sqrt 5 - 2) * x : ℝ) * Complex.I
  have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hu_deriv : HasDerivAt u (1 / Real.sqrt 3) 1 :=
    ((hasDerivAt_const (1 : ℝ) 2).fun_sub (((hasDerivAt_const (1 : ℝ) 4).fun_sub
      (hasDerivAt_pow 2 1)).sqrt (by norm_num))).congr_deriv
      (by simp only [Nat.cast_ofNat]; norm_num; ring)
  let N1' : ℂ := (1 / Real.sqrt 3 : ℂ) - (Real.sqrt 5 + 2 : ℂ) * Complex.I
  let D1' : ℂ := (1 / Real.sqrt 3 : ℂ) + (Real.sqrt 5 - 2 : ℂ) * Complex.I
  have hN_deriv : HasDerivAt N N1' 1 := (hu_deriv.ofReal_comp.fun_sub
    (((hasDerivAt_id (1 : ℝ)).const_mul (Real.sqrt 5 + 2)).ofReal_comp.mul_const Complex.I)
    ).congr_deriv (by simp [N1'])
  have hD_deriv : HasDerivAt D D1' 1 := (hu_deriv.ofReal_comp.fun_add
    (((hasDerivAt_id (1 : ℝ)).const_mul (Real.sqrt 5 - 2)).ofReal_comp.mul_const Complex.I)
    ).congr_deriv (by simp [D1'])
  obtain ⟨hN1_ne, hD1_ne, _, hZ1_im⟩ := line682Z1_props
  have hN1_eq : N 1 = ((2 - Real.sqrt 3 : ℝ) : ℂ) - ((Real.sqrt 5 + 2 : ℝ) : ℂ) * Complex.I := by
    simp [N, u]; norm_num
  have hD1_eq : D 1 = ((2 - Real.sqrt 3 : ℝ) : ℂ) + ((Real.sqrt 5 - 2 : ℝ) : ℂ) * Complex.I := by
    simp [D, u]; norm_num
  have hZ1_slit : (N / D) 1 ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (.inr (by
    change (N 1 / D 1).im ≠ 0; rw [hN1_eq, hD1_eq]; exact hZ1_im.ne))
  have hT1 := ((Complex.hasDerivAt_log hZ1_slit).comp 1
    (hN_deriv.div hD_deriv (by rw [hD1_eq]; exact hD1_ne))).const_mul (-Complex.I / Real.sqrt 5)
  have hT2 :
      HasDerivAt (fun x : ℝ ↦ (Real.arcsin (x / 2) : ℂ)) ((1 / Real.sqrt 3 : ℝ) : ℂ) 1 := by
    have hlin : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).div_const (2 : ℝ)
    have hval : 1 / Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) * (1 / 2) = 1 / Real.sqrt 3 := by
      rw [show (1 - (1 / 2 : ℝ) ^ 2) = 3 / 4 by norm_num, Real.sqrt_div (by norm_num), sqrt_four]
      field_simp [h3_pos.ne']
    exact (((Real.hasDerivAt_arcsin (x := 1 / 2) (by norm_num) (by norm_num)).comp 1
      hlin).congr_deriv hval).ofReal_comp
  have hT3 : HasDerivAt (fun x : ℝ ↦ (Real.sqrt (4 - x ^ 2) : ℂ) / ((x : ℂ) + Complex.I))
      (((-1 / Real.sqrt 3 : ℂ) * (1 + Complex.I) - Real.sqrt 3) / (1 + Complex.I) ^ 2) 1 := by
    have hden_d : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + Complex.I) 1 1 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := 1)).add_const Complex.I
    have hnum_d := (((hasDerivAt_const (1 : ℝ) 4).fun_sub (hasDerivAt_pow 2 1)).sqrt
      (by norm_num)).ofReal_comp.congr_deriv
      (by simp only [Nat.cast_ofNat]; norm_num; ring : _ = (-1 / Real.sqrt 3 : ℂ))
    exact (hnum_d.div hden_d (by intro h0; have := congrArg Complex.im h0; simp at this)
      ).congr_deriv (by norm_num)
  have htot : HasDerivAt (line682PaperExpr 1 4 (-1))
      ((-Complex.I / Real.sqrt 5) * (((N / D) 1)⁻¹ * ((N1' * D 1 - N 1 * D1') / D 1 ^ 2)) +
        ((1 / Real.sqrt 3 : ℝ) : ℂ) +
        ((-1 / Real.sqrt 3 : ℂ) * (1 + Complex.I) - Real.sqrt 3) / (1 + Complex.I) ^ 2) 1 :=
    ((hT1.add hT2).add hT3).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
      dsimp; rw [line682PaperExpr_spec_eq, line682Z])
  rw [htot.deriv]
  have hN1_ne' : N 1 ≠ 0 := by rw [hN1_eq]; exact hN1_ne
  have hD1_ne' : D 1 ≠ 0 := by rw [hD1_eq]; exact hD1_ne
  have hre_T1 : 0 < ((-Complex.I / Real.sqrt 5) *
      (((N / D) 1)⁻¹ * ((N1' * D 1 - N 1 * D1') / D 1 ^ 2))).re := by
    change 0 < ((-Complex.I / Real.sqrt 5) * ((N 1 / D 1)⁻¹ * _)).re
    rw [show (N 1 / D 1)⁻¹ * ((N1' * D 1 - N 1 * D1') / D 1 ^ 2) = N1' / N 1 - D1' / D 1 by
        field_simp [hN1_ne', hD1_ne'],
      show ((-Complex.I / (Real.sqrt 5 : ℂ)) * (N1' / N 1 - D1' / D 1)).re =
        (N1' / N 1 - D1' / D 1).im / Real.sqrt 5 by
        rw [div_mul_eq_mul_div, Complex.div_ofReal_re]; simp [Complex.mul_re]]
    refine div_pos ?_ (Real.sqrt_pos.mpr (by norm_num))
    have hdiff_du : 0 < 1 / Real.sqrt 3 - (2 - Real.sqrt 3) := by
      have h53 : 5 / 3 < Real.sqrt 3 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 3)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have h12 : 1 / 2 * Real.sqrt 3 < 1 := by linarith [sqrt_three_lt_two]
      linarith [(lt_div_iff₀ h3_pos).mpr h12, sqrt_three_lt_two]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hN1_im : (N1' / N 1).im =
        (Real.sqrt 5 + 2) * (1 / Real.sqrt 3 - (2 - Real.sqrt 3)) / Complex.normSq (N 1) := by
      rw [Complex.div_im, ← sub_div, hN1_eq]; simp [N1']
      congr 1; field_simp [h3_pos.ne']; ring_nf; rw [hsq3]; ring
    have hD1_im : (D1' / D 1).im =
        -((Real.sqrt 5 - 2) * (1 / Real.sqrt 3 - (2 - Real.sqrt 3))) / Complex.normSq (D 1) := by
      rw [Complex.div_im, ← sub_div, hD1_eq]; simp [D1']
      congr 1; field_simp [h3_pos.ne']; ring_nf; rw [hsq3]; ring
    rw [Complex.sub_im, hN1_im, hD1_im]
    have h1 := div_pos (mul_pos (by positivity : 0 < Real.sqrt 5 + 2) hdiff_du)
      (Complex.normSq_pos.mpr hN1_ne')
    have h2 := div_pos (mul_pos (by linarith [two_lt_sqrt_five] : 0 < Real.sqrt 5 - 2) hdiff_du)
      (Complex.normSq_pos.mpr hD1_ne')
    linarith [show -((Real.sqrt 5 - 2) * (1 / Real.sqrt 3 - (2 - Real.sqrt 3))) /
      Complex.normSq (D 1) = -((Real.sqrt 5 - 2) * (1 / Real.sqrt 3 - (2 - Real.sqrt 3)) /
      Complex.normSq (D 1)) by ring]
  have hre_T23 : 0 < (((1 / Real.sqrt 3 : ℝ) : ℂ) +
      ((-1 / Real.sqrt 3 : ℂ) * (1 + Complex.I) - Real.sqrt 3) / (1 + Complex.I) ^ 2).re := by
    have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [show ((1 : ℂ) + Complex.I) ^ 2 = 2 * Complex.I by ring_nf; simp [Complex.I_sq],
      show ((-1 / Real.sqrt 3 : ℂ) * (1 + Complex.I) - Real.sqrt 3) / (2 * Complex.I) =
        ((-1 / (2 * Real.sqrt 3) : ℝ) : ℂ) +
          (((1 / (2 * Real.sqrt 3) + Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) by
        push_cast; field_simp [Complex.I_ne_zero]; ring_nf; simp [Complex.I_sq, hsq3]; ring]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
      add_zero]
    rw [show 1 / Real.sqrt 3 + -1 / (2 * Real.sqrt 3) = 1 / (2 * Real.sqrt 3) by ring]; positivity
  have hre_rhs : ((Real.sqrt (4 - 1 ^ 2) : ℂ) / ((-1 : ℂ) + 1 * Complex.I) ^ 2).re = 0 := by
    rw [show ((-1 : ℂ) + 1 * Complex.I) ^ 2 = -2 * Complex.I by
        ring_nf; simp [Complex.I_sq]; ring,
      div_eq_mul_inv, show (-2 * Complex.I)⁻¹ = (1 / 2 : ℂ) * Complex.I by
        field_simp [Complex.I_ne_zero]; ring_nf; simp [Complex.I_sq]]
    simp
  intro heq; have hre_lhs := congrArg Complex.re heq; rw [hre_rhs] at hre_lhs
  rw [Complex.add_re, Complex.add_re] at hre_lhs; rw [Complex.add_re] at hre_T23; linarith

/-- Left- and right-hand limits at `0` of `(line682PaperExpr 1 4 (-1) x).re`, witnessing the
`-2 * π / √5` principal-branch jump across `x = 0` without evaluating at `0`. -/
theorem line682PaperExpr_re_branch_jump :
    Tendsto (fun x : ℝ ↦ (line682PaperExpr 1 4 (-1) x).re) (𝓝[<] 0)
        (𝓝 (Real.pi / Real.sqrt 5)) ∧
      Tendsto (fun x : ℝ ↦ (line682PaperExpr 1 4 (-1) x).re) (𝓝[>] 0)
        (𝓝 (-Real.pi / Real.sqrt 5)) := by
  let q : ℝ → ℂ := fun x ↦
    (((x / (2 + Real.sqrt (4 - x ^ 2)) : ℝ) : ℂ) - ((Real.sqrt 5 + 2 : ℝ) : ℂ) * Complex.I) /
      (((x / (2 + Real.sqrt (4 - x ^ 2)) : ℝ) : ℂ) + ((Real.sqrt 5 - 2 : ℝ) : ℂ) * Complex.I)
  have hsqrt_at : ContinuousAt (fun x : ℝ ↦ Real.sqrt (4 - x ^ 2)) 0 :=
    (Continuous.sqrt (by fun_prop : Continuous fun x : ℝ ↦ 4 - x ^ 2)).continuousAt
  have hrat_at : ContinuousAt (fun x : ℝ ↦ x / (2 + Real.sqrt (4 - x ^ 2))) 0 :=
    continuousAt_id.div (continuousAt_const.add hsqrt_at) (by norm_num; positivity)
  have hden_ne : ((Real.sqrt 5 - 2 : ℝ) : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith [two_lt_sqrt_five])) Complex.I_ne_zero
  have hq_cont : ContinuousAt q 0 :=
    ((Complex.continuous_ofReal.continuousAt.comp hrat_at).sub continuousAt_const).div
      ((Complex.continuous_ofReal.continuousAt.comp hrat_at).add continuousAt_const)
      (by simpa using hden_ne)
  have hq0 : q 0 = (-(((Real.sqrt 5 + 2) / (Real.sqrt 5 - 2) : ℝ) : ℂ)) := by
    simp only [q, zero_div, Complex.ofReal_zero, zero_sub, zero_add]
    push_cast; field_simp [Complex.I_ne_zero, show (Real.sqrt 5 : ℂ) - 2 ≠ 0 by
      exact_mod_cast (by linarith [two_lt_sqrt_five] : Real.sqrt 5 - 2 ≠ 0)]
  have hlim_pos : 0 < (Real.sqrt 5 + 2) / (Real.sqrt 5 - 2) :=
    div_pos (by linarith [two_lt_sqrt_five]) (by linarith [two_lt_sqrt_five])
  have hnorm_q0 : ‖q 0‖ = (Real.sqrt 5 + 2) / (Real.sqrt 5 - 2) := by
    rw [hq0, norm_neg, Complex.norm_real, Real.norm_of_nonneg hlim_pos.le]
  have hq_re_div : (q 0).re / ‖q 0‖ = -1 := by
    rw [hnorm_q0, hq0, Complex.neg_re, Complex.ofReal_re, neg_div, div_self hlim_pos.ne']
  have harccos_lim :
      Tendsto (fun x : ℝ ↦ Real.arccos ((q x).re / ‖q x‖)) (𝓝 0) (𝓝 Real.pi) := by
    have hc : ContinuousAt (fun x : ℝ ↦ Real.arccos ((q x).re / ‖q x‖)) 0 :=
      Real.continuous_arccos.continuousAt.comp ((Complex.continuous_re.continuousAt.comp
        hq_cont).div (continuous_norm.continuousAt.comp hq_cont)
        (by rw [hnorm_q0]; exact hlim_pos.ne'))
    simpa [hq_re_div] using hc.tendsto
  let tail : ℝ → ℝ := fun x ↦
    Real.arcsin (x / 2) + ((Real.sqrt (4 - x ^ 2) : ℂ) / ((x : ℂ) + Complex.I)).re
  have htail_lim : Tendsto tail (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt tail 0 :=
      (Real.continuous_arcsin.continuousAt.comp (continuousAt_id.div_const 2)).add
        (Complex.continuous_re.continuousAt.comp ((Complex.continuous_ofReal.continuousAt.comp
          hsqrt_at).div (Complex.continuous_ofReal.continuousAt.add continuousAt_const)
          (by simp [Complex.I_ne_zero])))
    simpa [tail, sqrt_four, div_eq_mul_inv] using hc.tendsto
  have hq_im_eq (x : ℝ) :
      (q x).im = (-2 * Real.sqrt 5 * (x / (2 + Real.sqrt (4 - x ^ 2)))) /
        Complex.normSq (((x / (2 + Real.sqrt (4 - x ^ 2)) : ℝ) : ℂ) +
          ((Real.sqrt 5 - 2 : ℝ) : ℂ) * Complex.I) := by
    set u : ℝ := x / (2 + Real.sqrt (4 - x ^ 2))
    change ((((u : ℂ) - ((Real.sqrt 5 + 2 : ℝ) : ℂ) * Complex.I) /
        ((u : ℂ) + ((Real.sqrt 5 - 2 : ℝ) : ℂ) * Complex.I)).im) =
      (-2 * Real.sqrt 5 * u) /
        Complex.normSq ((u : ℂ) + ((Real.sqrt 5 - 2 : ℝ) : ℂ) * Complex.I)
    rw [Complex.div_im, ← sub_div]; congr 1; simp; ring
  have hq_ns_pos (x : ℝ) :
      0 < Complex.normSq (((x / (2 + Real.sqrt (4 - x ^ 2)) : ℝ) : ℂ) +
        ((Real.sqrt 5 - 2 : ℝ) : ℂ) * Complex.I) := by
    set u : ℝ := x / (2 + Real.sqrt (4 - x ^ 2))
    exact Complex.normSq_pos.mpr fun h0 ↦ by
      have := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
        zero_add, Complex.zero_im] at this
      linarith [two_lt_sqrt_five]
  have hZq_of_ne {x : ℝ} (hx0 : x ≠ 0) (hx4 : x ^ 2 ≤ 4) : line682Z x = q x := by
    have hden_pos : 0 < 2 + Real.sqrt (4 - x ^ 2) := by positivity
    have hZ_eq : (2 - Real.sqrt (4 - x ^ 2) : ℝ) = x ^ 2 / (2 + Real.sqrt (4 - x ^ 2)) := by
      rw [eq_div_iff hden_pos.ne']
      nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 4 - x ^ 2)]
    dsimp [line682Z, q]; rw [hZ_eq]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hx0]
  have hre_formula {x : ℝ} (hx0 : x ≠ 0) (hx4 : x ^ 2 ≤ 4) :
      (line682PaperExpr 1 4 (-1) x).re = (1 / Real.sqrt 5) * (q x).arg + tail x := by
    rw [line682PaperExpr_spec_eq, hZq_of_ne hx0 hx4, Complex.add_re, Complex.add_re,
      Complex.ofReal_re, show -Complex.I / (Real.sqrt 5 : ℂ) =
        ((-1 / Real.sqrt 5 : ℝ) : ℂ) * Complex.I by push_cast; ring, mul_assoc,
      show (((-1 / Real.sqrt 5 : ℝ) : ℂ) * (Complex.I * Complex.log (q x))).re =
        (1 / Real.sqrt 5) * (Complex.log (q x)).im by
          simp [Complex.mul_re, Complex.I_re, Complex.I_im]; ring, Complex.log_im]
    dsimp [tail]; ring
  have hleft_ev : (fun x : ℝ ↦ (line682PaperExpr 1 4 (-1) x).re) =ᶠ[𝓝[<] 0]
      fun x ↦ (1 / Real.sqrt 5) * Real.arccos ((q x).re / ‖q x‖) + tail x := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)] with x hx
    have hq_im_pos : 0 < (q x).im := by
      rw [hq_im_eq]; refine div_pos ?_ (hq_ns_pos x)
      have hden_pos : 0 < 2 + Real.sqrt (4 - x ^ 2) := by positivity
      exact mul_pos_of_neg_of_neg (by linarith [two_lt_sqrt_five])
        (div_neg_of_neg_of_pos hx.2 hden_pos)
    rw [hre_formula hx.2.ne (by nlinarith [hx.1, hx.2]), Complex.arg_of_im_pos hq_im_pos]
  have hright_ev : (fun x : ℝ ↦ (line682PaperExpr 1 4 (-1) x).re) =ᶠ[𝓝[>] 0]
      fun x ↦ (1 / Real.sqrt 5) * (-Real.arccos ((q x).re / ‖q x‖)) + tail x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    have hq_im_neg : (q x).im < 0 := by
      rw [hq_im_eq]; refine div_neg_of_neg_of_pos ?_ (hq_ns_pos x)
      have hden_pos : 0 < 2 + Real.sqrt (4 - x ^ 2) := by positivity
      exact mul_neg_of_neg_of_pos (by linarith [two_lt_sqrt_five])
        (div_pos hx.1 hden_pos)
    rw [hre_formula hx.1.ne' (by nlinarith [hx.1, hx.2]), Complex.arg_of_im_neg hq_im_neg]
  refine ⟨?_, ?_⟩
  · have hlim := ((tendsto_const_nhds (x := 1 / Real.sqrt 5)).mul
      (harccos_lim.mono_left (nhdsWithin_le_nhds : 𝓝[<] (0 : ℝ) ≤ 𝓝 0))).add
      (htail_lim.mono_left (nhdsWithin_le_nhds : 𝓝[<] (0 : ℝ) ≤ 𝓝 0))
    rw [mul_comm (1 / Real.sqrt 5) Real.pi, ← div_eq_mul_one_div, add_zero] at hlim
    exact hlim.congr' hleft_ev.symm
  · have hlim := ((tendsto_const_nhds (x := 1 / Real.sqrt 5)).mul
      (harccos_lim.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).neg).add
      (htail_lim.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
    rw [mul_neg, mul_comm (1 / Real.sqrt 5) Real.pi, ← div_eq_mul_one_div, ← neg_div,
      add_zero] at hlim
    exact hlim.congr' hright_ev.symm

/-- `line682PaperExpr 1 4 (-1)` has no punctured limit at `0` due to the real-part jump. -/
theorem line682PaperExpr_no_limit_zero :
    ¬ ∃ c : ℂ, Tendsto (line682PaperExpr 1 4 (-1)) (𝓝[≠] 0) (𝓝 c) := by
  rintro ⟨c, hc⟩
  obtain ⟨hleft, hright⟩ := line682PaperExpr_re_branch_jump
  have hc_re : Tendsto (fun x : ℝ ↦ (line682PaperExpr 1 4 (-1) x).re) (𝓝[≠] 0) (𝓝 c.re) :=
    Complex.continuous_re.continuousAt.tendsto.comp hc
  have hl := tendsto_nhds_unique hleft (hc_re.mono_left (nhdsWithin_mono _ fun _ hx ↦ ne_of_lt hx))
  have hr := tendsto_nhds_unique hright (hc_re.mono_left (nhdsWithin_mono _ fun _ hx ↦ ne_of_gt hx))
  have hpi : (0 : ℝ) < Real.pi / Real.sqrt 5 :=
    div_pos Real.pi_pos (by linarith [two_lt_sqrt_five])
  rw [neg_div] at hr; linarith

theorem line682PaperExpr_not_continuousAt_zero :
    ¬ ContinuousAt (line682PaperExpr 1 4 (-1)) 0 :=
  fun hcont ↦ line682PaperExpr_no_limit_zero ⟨_, hcont.tendsto.mono_left nhdsWithin_le_nhds⟩

theorem line682PaperExpr_endpoint_ne :
    line682PaperExpr 1 4 (-1) 1 - line682PaperExpr 1 4 (-1) (-1) ≠
      ∫ x in (-1 : ℝ)..1, (Real.sqrt (4 - x ^ 2) : ℂ) / ((-1 : ℂ) + x * Complex.I) ^ 2 := by
  have hRHS := integral_ellipse_cut_of_lt (a := 1) (b := 4) (m := -1) (n := 1)
    one_pos (by norm_num) one_pos (by norm_num)
  obtain ⟨hN1_ne, hD1_ne, hZ1_re, hZ1_im⟩ := line682Z1_props
  have hZm1 : line682Z (-1) = star (line682Z 1) := by
    rw [line682Z, line682Z, Complex.star_def]
    simp only [map_div₀, map_sub, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, neg_sq]
    push_cast; ring
  have hZ1_eq : line682Z 1 =
      (((2 - Real.sqrt 3 : ℝ) : ℂ) - ((Real.sqrt 5 + 2 : ℝ) : ℂ) * Complex.I) /
        (((2 - Real.sqrt 3 : ℝ) : ℂ) + ((Real.sqrt 5 - 2 : ℝ) : ℂ) * Complex.I) := by
    simp [line682Z]; norm_num
  have hlog_diff : Complex.log (line682Z 1) - Complex.log (star (line682Z 1)) =
      (2 * (line682Z 1).arg : ℝ) * Complex.I := by
    rw [show Complex.log (star (line682Z 1)) = star (Complex.log (line682Z 1)) by
      simpa [Complex.star_def] using Complex.log_conj (line682Z 1)
        ((Complex.arg_neg_iff.mpr (hZ1_eq ▸ hZ1_im)).trans_le Real.pi_pos.le).ne]
    apply Complex.ext <;> simp [Complex.log_im]; ring
  have hLHS_re : (line682PaperExpr 1 4 (-1) 1 - line682PaperExpr 1 4 (-1) (-1)).re =
      Real.sqrt 3 + 2 * Real.arcsin (1 / 2) + (2 / Real.sqrt 5) * (line682Z 1).arg := by
    have hlog1 : ((-Complex.I / (Real.sqrt 5 : ℂ)) *
        (Complex.log (line682Z 1) - Complex.log (star (line682Z 1)))).re =
        (2 / Real.sqrt 5) * (line682Z 1).arg := by
      rw [hlog_diff, show (-Complex.I / (Real.sqrt 5 : ℂ)) *
          ((2 * (line682Z 1).arg : ℝ) * Complex.I) =
          ((2 / Real.sqrt 5 * (line682Z 1).arg : ℝ) : ℂ) * (-Complex.I ^ 2) by push_cast; ring,
        Complex.I_sq]; simp
    have hterm3 : ((Real.sqrt 3 : ℂ) / ((1 : ℂ) + Complex.I) -
        (Real.sqrt 3 : ℂ) / ((-1 : ℂ) + Complex.I)).re = Real.sqrt 3 := by
      have h10 : (1 : ℂ) + Complex.I ≠ 0 := fun h ↦ by
        have := congrArg Complex.re h; simp at this
      have h20 : (-1 : ℂ) + Complex.I ≠ 0 := fun h ↦ by
        have := congrArg Complex.re h; simp at this
      have hfrac : (1 : ℂ) / (1 + Complex.I) - (1 : ℂ) / (-1 + Complex.I) = 1 := by
        field_simp [h10, h20]; linear_combination -Complex.I_sq
      rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_sub, ← one_div, ← one_div, hfrac]; simp
    rw [line682PaperExpr_spec_eq 1, line682PaperExpr_spec_eq (-1), hZm1]
    simp only [Complex.ofReal_one, Complex.ofReal_neg, neg_sq,
      show (4 - (1 : ℝ) ^ 2) = 3 by norm_num,
      show Real.arcsin ((-1 : ℝ) / 2) = -Real.arcsin (1 / 2) by
        rw [show (-1 : ℝ) / 2 = -(1 / 2) by ring, Real.arcsin_neg]]
    have hrearr :
        ((-Complex.I / (Real.sqrt 5 : ℂ)) * Complex.log (line682Z 1) +
            (Real.arcsin (1 / 2) : ℂ) + (Real.sqrt 3 : ℂ) / ((1 : ℂ) + Complex.I)) -
          ((-Complex.I / (Real.sqrt 5 : ℂ)) * Complex.log (star (line682Z 1)) +
            -(Real.arcsin (1 / 2) : ℂ) + (Real.sqrt 3 : ℂ) / ((-1 : ℂ) + Complex.I)) =
          (-Complex.I / (Real.sqrt 5 : ℂ)) *
            (Complex.log (line682Z 1) - Complex.log (star (line682Z 1))) +
            ((2 * Real.arcsin (1 / 2) : ℝ) : ℂ) +
            ((Real.sqrt 3 : ℂ) / ((1 : ℂ) + Complex.I) -
              (Real.sqrt 3 : ℂ) / ((-1 : ℂ) + Complex.I)) := by
      push_cast; ring
    rw [hrearr, Complex.add_re, Complex.add_re, hlog1, Complex.ofReal_re, hterm3]; ring
  have hRHS_re :
      (∫ x in (-1 : ℝ)..1, (Real.sqrt (4 - x ^ 2) : ℂ) / ((-1 : ℂ) + x * Complex.I) ^ 2).re =
        Real.sqrt 3 + 2 * Real.arcsin (1 / 2) -
          (2 / Real.sqrt 5) * Real.arctan (Real.sqrt 5 / Real.sqrt 3) := by
    have hRHS' := congrArg Complex.re hRHS; norm_num [sqrt_four] at hRHS'
    simpa only [one_mul, Complex.ofReal_neg, Complex.ofReal_one] using hRHS'.trans (by ring)
  have harg_lt : (line682Z 1).arg < -Real.pi / 2 := by
    by_contra hle; push Not at hle
    have hZ1_ne : line682Z 1 ≠ 0 := by rw [hZ1_eq]; exact div_ne_zero hN1_ne hD1_ne
    have hcos := Real.cos_nonneg_of_mem_Icc (show (line682Z 1).arg ∈ Set.Icc (-(Real.pi / 2))
      (Real.pi / 2) from ⟨by linarith,
        le_trans (Complex.arg_neg_iff.mpr (hZ1_eq ▸ hZ1_im)).le (by positivity)⟩)
    rw [Complex.cos_arg hZ1_ne] at hcos
    linarith [div_neg_of_neg_of_pos (hZ1_eq ▸ hZ1_re) (norm_pos_iff.mpr hZ1_ne)]
  have h5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hatan_lt := Real.arctan_lt_pi_div_two (Real.sqrt 5 / Real.sqrt 3)
  intro heq; have hre_eq := congrArg Complex.re heq; rw [hLHS_re, hRHS_re] at hre_eq
  nlinarith [div_pos two_pos h5_pos]

end Papers.arxiv_2503_01104

end
