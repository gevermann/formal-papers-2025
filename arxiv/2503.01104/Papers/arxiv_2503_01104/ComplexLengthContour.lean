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

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Papers.arxiv_2503_01104.BranchCutsAndRoots

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Contour.Cycle.Circle
import TauCeti.Analysis.Contour.Cycle.HomologyCauchy
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Contour Deformation for the Torus-Knot Length Integral

Formalizes Section 5.3 and Figure 9 of Henry Jiang, *"The Axial Electric Potential and Length
of a Torus Knot"* (`arXiv:2503.01104v1`) under standard Lean axioms, together with erratum
witnesses for the typographical discrepancies in the final cut-integral identity.

## Main declarations

* `verticalSegment`, `lengthCut`: closed vertical branch cut `[m(k) - i n(k), m(k) + i n(k)]`
  connecting the two inner roots of `lengthQuartic k`.
* `lengthBranchFn`, `differentiableOn_lengthBranchFn`, `lengthBranchFn_zero`,
  `deriv_lengthBranchFn_zero`, `lengthBranchFn_exp_mul_I`: explicit holomorphic branch of
  `√(lengthQuartic k w)` on `Metric.ball 0 ‖branchOuterRoot k‖ \ lengthCut k`, residue `4` at `0`.
* `lengthCutRightFn`, `lengthCutIntegral`, `tendsto_lengthBranchFn_right`,
  `tendsto_lengthBranchFn_left`: boundary limits from both sides of the branch cut.
* `circleIntegral_lengthBranchFn_div_sq`, `torusKnotLength_eq_contour_formula`,
  `torusKnotLength_eq_contour_formula_re`: homology-Cauchy contour deformation reducing
  `torusKnotLength p q` to `4 * π * p + p * (lengthCutIntegral (q / p)).re`.
* `lengthCut_radicand_typo_counterexample`, `length_line663_missing_prefactor_counterexample`:
  erratum witnesses for the Section 5.3 display equation.

## Source correspondence

Corresponds to `Axial_Electric_Potential_And_Length.tex`
(Section 5.3 and Figure 9).

## Formalization Notes

* Section 5.3 drops the prefactor `p / 2` (`length_line663_missing_prefactor_counterexample`) and
  writes `q^2` instead of `4 q^2 (m + i x)^2` inside the square root
  (`lengthCut_radicand_typo_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2503_01104

open Filter MeasureTheory Real Set Function Topology TauCeti.Contour

/-! ### Vertical Branch Cut Segment -/

/-- The closed vertical segment `{w : ℂ | w.re = m ∧ w.im ∈ [a, b]}`. -/
def verticalSegment (m a b : ℝ) : Set ℂ := {w : ℂ | w.re = m ∧ w.im ∈ Set.Icc a b}
theorem verticalSegment_def (m a b : ℝ) :
    verticalSegment m a b = {w : ℂ | w.re = m ∧ w.im ∈ Set.Icc a b} := (rfl)
@[simp] theorem mem_verticalSegment_iff {m a b : ℝ} {w : ℂ} :
    w ∈ verticalSegment m a b ↔ w.re = m ∧ a ≤ w.im ∧ w.im ≤ b := by simp [verticalSegment_def]
theorem isClosed_verticalSegment (m a b : ℝ) : IsClosed (verticalSegment m a b) :=
  (isClosed_singleton.preimage Complex.continuous_re).inter
    (isClosed_Icc.preimage Complex.continuous_im)
/-- The vertical branch cut connecting `star (branchInnerRoot k)` and `branchInnerRoot k`. -/
def lengthCut (k : ℝ) : Set ℂ := verticalSegment (branchM k) (-branchN k) (branchN k)
theorem lengthCut_def (k : ℝ) :
    lengthCut k = verticalSegment (branchM k) (-branchN k) (branchN k) := (rfl)
@[simp] theorem mem_lengthCut_iff {k : ℝ} {w : ℂ} :
    w ∈ lengthCut k ↔ w.re = branchM k ∧ -branchN k ≤ w.im ∧ w.im ≤ branchN k :=
  mem_verticalSegment_iff
theorem isClosed_lengthCut (k : ℝ) : IsClosed (lengthCut k) := isClosed_verticalSegment _ _ _

theorem lengthCut_subset_ball_one {k : ℝ} (hk : 0 < k) :
    lengthCut k ⊆ Metric.ball (0 : ℂ) 1 := fun w hw ↦ by
  rw [mem_lengthCut_iff] at hw
  have := neg_three_tenths_lt_branchM hk; have := branchM_neg k; have := branchN_lt hk
  rw [Metric.mem_ball, dist_zero_right]; nlinarith [norm_nonneg w, show ‖w‖ ^ 2 < 1 by
    rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith [hw.1, hw.2.1, hw.2.2]]
theorem zero_notMem_lengthCut (k : ℝ) : (0 : ℂ) ∉ lengthCut k := fun h0 ↦ by
  rw [mem_lengthCut_iff] at h0; simp only [Complex.zero_re] at h0; linarith [branchM_neg k]
theorem branchInnerRoot_mem_lengthCut {k : ℝ} (hk : 0 < k) : branchInnerRoot k ∈ lengthCut k := by
  rw [mem_lengthCut_iff, branchInnerRoot_re, branchInnerRoot_im]
  exact ⟨rfl, by linarith [branchN_pos hk], le_rfl⟩
theorem star_branchInnerRoot_mem_lengthCut {k : ℝ} (hk : 0 < k) :
    star (branchInnerRoot k) ∈ lengthCut k := by
  rw [mem_lengthCut_iff, Complex.star_def, Complex.conj_re, Complex.conj_im,
    branchInnerRoot_re, branchInnerRoot_im]; exact ⟨rfl, le_rfl, by linarith [branchN_pos hk]⟩

/-! ### Explicit Holomorphic Branch of `√(lengthQuartic k w)` -/

/-- Explicit holomorphic branch of `√(lengthQuartic k w)` on
`Metric.ball 0 ‖branchOuterRoot k‖ \ lengthCut k`, normalized by `lengthBranchFn k 0 = 1`. -/
def lengthBranchFn (k : ℝ) (w : ℂ) : ℂ :=
  Complex.sqrt (1 - w / branchOuterRoot k) * Complex.sqrt (1 - w / star (branchOuterRoot k)) *
    ((‖branchOuterRoot k‖ : ℝ) : ℂ) * (w - branchInnerRoot k) *
    Complex.sqrt ((w - star (branchInnerRoot k)) / (w - branchInnerRoot k))
theorem lengthBranchFn_def (k : ℝ) (w : ℂ) :
    lengthBranchFn k w =
      Complex.sqrt (1 - w / branchOuterRoot k) * Complex.sqrt (1 - w / star (branchOuterRoot k)) *
        ((‖branchOuterRoot k‖ : ℝ) : ℂ) * (w - branchInnerRoot k) *
        Complex.sqrt ((w - star (branchInnerRoot k)) / (w - branchInnerRoot k)) := (rfl)

private lemma branchInnerRoot_ne_zero (k : ℝ) : branchInnerRoot k ≠ 0 := fun h ↦ by
  have := congrArg Complex.re h; simp [branchInnerRoot_re] at this; linarith [branchM_neg k]
private lemma branchOuterRoot_ne_zero (k : ℝ) : branchOuterRoot k ≠ 0 :=
  branchOuterRoot_def k ▸ inv_ne_zero (branchInnerRoot_ne_zero k)
private lemma normSq_branchOuterRoot (k : ℝ) :
    ((‖branchOuterRoot k‖ : ℝ) : ℂ) ^ 2 = branchOuterRoot k * star (branchOuterRoot k) := by
  rw [← Complex.ofReal_pow, Complex.sq_norm]; exact (Complex.mul_conj _).symm

theorem lengthBranchFn_sq {k : ℝ} (hk : 0 < k) {w : ℂ} (hw : w ≠ branchInnerRoot k) :
    lengthBranchFn k w ^ 2 = lengthQuartic k w := by
  have hz₂ := branchOuterRoot_ne_zero k; have hz₂s := star_ne_zero.mpr hz₂
  rw [lengthBranchFn_def, mul_pow, mul_pow, mul_pow, mul_pow, Complex.sq_sqrt, Complex.sq_sqrt,
    Complex.sq_sqrt, normSq_branchOuterRoot, lengthQuartic_factor hk w]
  field_simp [hz₂, hz₂s, sub_ne_zero.mpr hw]; ring

private lemma one_sub_div_slitPlane {w z : ℂ} (hw : ‖w‖ < ‖z‖) : 1 - w / z ∈ Complex.slitPlane := by
  simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one
    (by rw [norm_neg, norm_div]; exact (div_lt_one ((norm_nonneg w).trans_lt hw)).mpr hw)
theorem one_sub_div_branchOuterRoot_mem_slitPlane {k : ℝ} {w : ℂ}
    (hw : ‖w‖ < ‖branchOuterRoot k‖) : 1 - w / branchOuterRoot k ∈ Complex.slitPlane :=
  one_sub_div_slitPlane hw
theorem one_sub_div_star_branchOuterRoot_mem_slitPlane {k : ℝ} {w : ℂ}
    (hw : ‖w‖ < ‖branchOuterRoot k‖) : 1 - w / star (branchOuterRoot k) ∈ Complex.slitPlane :=
  one_sub_div_slitPlane (by simpa [norm_star] using hw)

theorem sub_star_div_sub_branchInnerRoot_mem_slitPlane {k : ℝ} (hk : 0 < k) {w : ℂ}
    (hw : w ∉ lengthCut k) :
    (w - star (branchInnerRoot k)) / (w - branchInnerRoot k) ∈ Complex.slitPlane := by
  have hns := Complex.normSq_pos.mpr
    (sub_ne_zero.mpr fun (h : w = branchInnerRoot k) ↦ hw (h ▸ branchInnerRoot_mem_lengthCut hk))
  rw [Complex.mem_slitPlane_iff]
  by_cases hre : w.re = branchM k
  · left; rw [Complex.div_re, ← add_div, show (w - star (branchInnerRoot k)).re *
      (w - branchInnerRoot k).re + (w - star (branchInnerRoot k)).im *
      (w - branchInnerRoot k).im = w.im ^ 2 - branchN k ^ 2 by simp [hre]; ring]
    rcases not_and_or.mp fun h ↦ hw (mem_lengthCut_iff.mpr ⟨hre, h⟩) with _ | _ <;>
      exact div_pos (sub_pos.mpr (by nlinarith [not_le.mp ‹_›, branchN_pos hk])) hns
  · right; rw [Complex.div_im, ← sub_div, show (w - star (branchInnerRoot k)).im *
      (w - branchInnerRoot k).re - (w - star (branchInnerRoot k)).re *
      (w - branchInnerRoot k).im = 2 * branchN k * (w.re - branchM k) by simp; ring]
    simp [(branchN_pos hk).ne', sub_ne_zero.mpr hre, hns.ne']

theorem differentiableOn_lengthBranchFn {k : ℝ} (hk : 0 < k) :
    DifferentiableOn ℂ (lengthBranchFn k) (Metric.ball 0 ‖branchOuterRoot k‖ \ lengthCut k) := by
  let S := Metric.ball (0 : ℂ) ‖branchOuterRoot k‖ \ lengthCut k
  have hd_out z (hz : ‖branchOuterRoot k‖ ≤ ‖z‖) := Complex.differentiableOn_sqrt.comp
    ((differentiableOn_const 1).fun_sub (differentiableOn_id.div_const _)) fun w (hw : w ∈ S) ↦
      one_sub_div_slitPlane ((by simpa [Metric.mem_ball] using hw.1 :
        ‖w‖ < ‖branchOuterRoot k‖).trans_le hz)
  have hd4 := Complex.differentiableOn_sqrt.comp ((differentiableOn_id.fun_sub
    (differentiableOn_const _)).fun_div (differentiableOn_id.fun_sub (differentiableOn_const _))
    fun w (hw : w ∈ S) h0 ↦ hw.2 ((sub_eq_zero.mp h0 : w = _) ▸
      branchInnerRoot_mem_lengthCut hk)) fun _ (hw : _ ∈ S) ↦
    sub_star_div_sub_branchInnerRoot_mem_slitPlane hk hw.2
  exact ((((hd_out _ le_rfl).fun_mul (hd_out _ (by simp))).mul_const
    ((‖branchOuterRoot k‖ : ℝ) : ℂ)).fun_mul (differentiableOn_id.fun_sub
      (differentiableOn_const (branchInnerRoot k)))).fun_mul hd4 |>.congr fun _ _ ↦ rfl

private lemma sqrt_eq_of_sq_of_re_pos {z w : ℂ} (hsq : w ^ 2 = z) (hre : 0 < w.re) :
    w = Complex.sqrt z :=
  (sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans (Complex.sq_sqrt z).symm)).resolve_right fun h2 ↦ by
    have := Complex.sqrt_re_nonneg z; simp [h2] at hre; linarith
private lemma mul_sqrt_star_div_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    z * Complex.sqrt (star z / z) = (‖z‖ : ℂ) := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hnorm : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz0)
  have hzz : z * star z = (‖z‖ : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Complex.sq_norm]; exact Complex.mul_conj z
  have hsqrt : star z / (‖z‖ : ℂ) = Complex.sqrt (star z / z) :=
    sqrt_eq_of_sq_of_re_pos (by rw [div_pow, ← hzz]; field_simp) <| by
      rw [Complex.div_ofReal_re, Complex.star_def, Complex.conj_re]
      exact div_pos hz (norm_pos_iff.mpr hz0)
  rw [← hsqrt, mul_div_assoc', hzz, sq, mul_div_cancel_left₀ _ hnorm]

theorem lengthBranchFn_zero (k : ℝ) : lengthBranchFn k 0 = 1 := by
  have hmul := mul_sqrt_star_div_of_re_pos
    (by simp [branchInnerRoot_re]; linarith [branchM_neg k] : 0 < (-branchInnerRoot k).re)
  rw [show star (-branchInnerRoot k) / -branchInnerRoot k =
    star (branchInnerRoot k) / branchInnerRoot k by simp [neg_div_neg_eq]] at hmul
  rw [lengthBranchFn_def]; simp only [zero_div, sub_zero, Complex.sqrt_one, one_mul, zero_sub,
    neg_div_neg_eq]
  rw [mul_assoc, hmul, branchOuterRoot_def, norm_inv, norm_neg, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (branchInnerRoot_ne_zero k)), Complex.ofReal_one]

theorem hasDerivAt_lengthBranchFn_zero {k : ℝ} (hk : 0 < k) :
    HasDerivAt (lengthBranchFn k) 4 0 := by
  have h0S : (Metric.ball (0 : ℂ) ‖branchOuterRoot k‖ \ lengthCut k) ∈ 𝓝 (0 : ℂ) :=
    (Metric.isOpen_ball.sdiff (isClosed_lengthCut k)).mem_nhds ⟨Metric.mem_ball_self
      (lt_trans zero_lt_one (one_lt_norm_branchOuterRoot hk)), zero_notMem_lengthCut k⟩
  have hd := ((differentiableOn_lengthBranchFn hk).differentiableAt h0S).hasDerivAt
  have hq : HasDerivAt (lengthQuartic k) 8 0 := by
    simpa [show lengthQuartic k = _ from funext (lengthQuartic_def k),
      show (2 : ℂ) * 4 = 8 by norm_num] using ((hasDerivAt_pow 2 (0 : ℂ)).const_mul
      (4 * (k : ℂ) ^ 2)).fun_add ((by simpa using (((hasDerivAt_pow 2 (0 : ℂ)).fun_add
        ((hasDerivAt_id (0 : ℂ)).const_mul 4)).fun_add (hasDerivAt_const 0 (1 : ℂ))) :
        HasDerivAt (fun w : ℂ ↦ w ^ 2 + 4 * w + 1) 4 0).fun_pow 2)
  have hev : (fun w : ℂ ↦ lengthBranchFn k w ^ 2) =ᶠ[𝓝 0] lengthQuartic k :=
    Eventually.mono h0S fun w hw ↦
      lengthBranchFn_sq hk fun h ↦ hw.2 (h ▸ branchInnerRoot_mem_lengthCut hk)
  have h2d := ((by simpa [lengthBranchFn_zero k] using hd.fun_pow 2 : HasDerivAt
    (fun w : ℂ ↦ lengthBranchFn k w ^ 2) (2 * deriv (lengthBranchFn k) 0) 0).congr_of_eventuallyEq
    hev.symm).unique hq
  rwa [show deriv (lengthBranchFn k) 0 = 4 by linear_combination h2d / 2] at hd
theorem deriv_lengthBranchFn_zero {k : ℝ} (hk : 0 < k) :
    deriv (lengthBranchFn k) 0 = 4 := (hasDerivAt_lengthBranchFn_zero hk).deriv

private lemma lengthBranchFn_one_re_pos {k : ℝ} (hk : 0 < k) : 0 < (lengthBranchFn k 1).re := by
  have hIcc : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (t : ℂ) ∈ Metric.ball (0 : ℂ) ‖branchOuterRoot k‖ \ lengthCut k := fun t ht ↦
    ⟨by simpa [Metric.mem_ball, dist_zero_right, abs_of_nonneg ht.1] using
        ht.2.trans_lt (one_lt_norm_branchOuterRoot hk),
      fun hc ↦ by rw [mem_lengthCut_iff] at hc; simp at hc; linarith [branchM_neg k, ht.1]⟩
  by_contra hle; push Not at hle
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' zero_le_one
    (Complex.continuous_re.comp_continuousOn ((differentiableOn_lengthBranchFn hk).continuousOn.comp
      Complex.continuous_ofReal.continuousOn hIcc)) ⟨by simpa using hle, by
      simp [lengthBranchFn_zero k]⟩
  have hre : (lengthBranchFn k t ^ 2).re = 4 * k ^ 2 * t ^ 2 + (t ^ 2 + 4 * t + 1) ^ 2 := by
    rw [lengthBranchFn_sq hk fun (h : (t : ℂ) = branchInnerRoot k) ↦
      (hIcc t ht).2 (h ▸ branchInnerRoot_mem_lengthCut hk), lengthQuartic_def]; norm_cast
  rw [pow_two, Complex.mul_re, show (lengthBranchFn k t).re = 0 from ht0] at hre
  nlinarith [ht.1, sq_nonneg k, sq_nonneg (lengthBranchFn k t).im]

/-- Explicit formula for `lengthBranchFn k` on the unit circle. -/
theorem lengthBranchFn_exp_mul_I {k : ℝ} (hk : 0 < k) (u : ℝ) :
    lengthBranchFn k (Complex.exp ((u : ℂ) * Complex.I)) = 2 *
      Complex.exp ((u : ℂ) * Complex.I) * (Real.sqrt (k ^ 2 + (2 + Real.cos u) ^ 2) : ℝ) := by
  let d : ℝ → ℂ := fun t ↦
    2 * Complex.exp ((t : ℂ) * Complex.I) * (Real.sqrt (k ^ 2 + (2 + Real.cos t) ^ 2) : ℝ)
  let g : ℝ → ℂ := fun t ↦ lengthBranchFn k (Complex.exp ((t : ℂ) * Complex.I)) / d t
  have hexp (t : ℝ) : Complex.exp ((t : ℂ) * Complex.I) ∈
      Metric.ball (0 : ℂ) ‖branchOuterRoot k‖ \ lengthCut k :=
    ⟨by simpa [Metric.mem_ball, dist_zero_right] using one_lt_norm_branchOuterRoot hk, fun hc ↦
      lt_irrefl 1 (by
        simpa [Metric.mem_ball, dist_zero_right] using lengthCut_subset_ball_one hk hc)⟩
  have hd0 (t : ℝ) : d t ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _))
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
  have hpm (t : ℝ) : g t = 1 ∨ g t = -1 := sq_eq_one_iff.mp <| by
    have hsq := lengthBranchFn_sq hk fun (h : Complex.exp ((t : ℂ) * Complex.I) =
      branchInnerRoot k) ↦ (hexp t).2 (h ▸ branchInnerRoot_mem_lengthCut hk)
    have hd2 : d t ^ 2 = 4 * Complex.exp ((2 * t : ℝ) * Complex.I) *
        ((k ^ 2 + (2 + Real.cos t) ^ 2 : ℝ) : ℂ) := by
      dsimp [d]; rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow,
        Real.sq_sqrt (by positivity), show ((2 : ℕ) : ℂ) * ((t : ℂ) * Complex.I) =
          ((2 * t : ℝ) : ℂ) * Complex.I by push_cast; ring]; norm_num
    rw [div_pow, hsq, lengthQuartic_exp_mul_I, hd2]; exact div_self (hd2 ▸ pow_ne_zero 2 (hd0 t))
  have hg0 : g 0 = 1 := (hpm 0).resolve_right fun h2 ↦ by
    have hre : 0 < (g 0).re := by
      change 0 < (lengthBranchFn k (Complex.exp ((0 : ℂ) * Complex.I)) / d 0).re
      rw [zero_mul, Complex.exp_zero, show d 0 =
        (2 * Real.sqrt (k ^ 2 + (2 + Real.cos 0) ^ 2) : ℝ) by simp [d], Complex.div_ofReal_re]
      exact div_pos (lengthBranchFn_one_re_pos hk) (by positivity)
    linarith [show (g 0).re = -1 by simp [h2]]
  have hc : Continuous (fun t : ℝ ↦ (g t).re) := Complex.continuous_re.comp
    (((differentiableOn_lengthBranchFn hk).continuousOn.comp_continuous (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const)) hexp).div (by fun_prop) hd0)
  exact (div_eq_one_iff_eq (hd0 u)).mp <| (hpm u).resolve_right fun h2 ↦ by
    obtain ⟨t, _, ht⟩ := intermediate_value_uIcc hc.continuousOn
      (by simp [hg0, h2] : (0 : ℝ) ∈ Set.uIcc (g 0).re (g u).re)
    rcases hpm t with h1 | h1 <;> simp [h1] at ht

theorem torusKnotLength_eq_circleIntegral_abs {p : ℝ} (hp : 0 < p) {q : ℤ} (hq : q ≠ 0) :
    ((torusKnotLength p q : ℝ) : ℂ) = ((p / 2 : ℝ) : ℂ) *
      (∮ w in C(0, 1), lengthBranchFn (|(q : ℝ)| / p) w / (Complex.I * w ^ 2)) := by
  set k : ℝ := |(q : ℝ)| / p; have hk : 0 < k := div_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hq)) hp
  have hlen : torusKnotLength p q =
      p * ∫ u in -Real.pi..Real.pi, Real.sqrt (k ^ 2 + (2 + Real.cos u) ^ 2) := by
    rw [torusKnotLength_eq_scaled_Icc_pi hp hq]
    simp_rw [show k ^ 2 = ((q : ℝ) / p) ^ 2 by dsimp [k]; rw [div_pow, sq_abs, div_pow]]
  have hper : Function.Periodic (fun u : ℝ ↦ Real.sqrt (k ^ 2 + (2 + Real.cos u) ^ 2))
      (2 * Real.pi) := fun u ↦ by simp [Real.cos_add_two_pi]
  have hshift := (hper.intervalIntegral_add_eq 0 (-Real.pi)).symm
  simp only [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hshift
  have hcirc : (∮ w in C(0, 1), lengthBranchFn k w / (Complex.I * w ^ 2)) = ((2 *
      ∫ u in (0 : ℝ)..2 * Real.pi, Real.sqrt (k ^ 2 + (2 + Real.cos u) ^ 2) : ℝ) : ℂ) := by
    rw [circleIntegral, show (∫ u in (0 : ℝ)..2 * Real.pi, deriv (circleMap 0 1) u •
          (lengthBranchFn k (circleMap 0 1 u) / (Complex.I * circleMap 0 1 u ^ 2))) =
        ∫ u in (0 : ℝ)..2 * Real.pi, ((2 * Real.sqrt (k ^ 2 + (2 + Real.cos u) ^ 2) : ℝ) : ℂ) from
      intervalIntegral.integral_congr fun u _ ↦ by
        rw [deriv_circleMap, show circleMap 0 1 u = Complex.exp ((u : ℂ) * Complex.I) by
          simp [circleMap_zero], lengthBranchFn_exp_mul_I hk u, smul_eq_mul]
        field_simp [Complex.I_ne_zero, Complex.exp_ne_zero ((u : ℂ) * Complex.I)]; push_cast; ring,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
  rw [hlen, hshift, hcirc]; push_cast; ring

/-- Unit-circle contour integral representation of `torusKnotLength p q` for `0 < p` and `0 < q`.
-/
theorem torusKnotLength_eq_circleIntegral {p : ℝ} (hp : 0 < p) {q : ℤ} (hq : 0 < q) :
    ((torusKnotLength p q : ℝ) : ℂ) = ((p / 2 : ℝ) : ℂ) *
      (∮ w in C(0, 1), lengthBranchFn ((q : ℝ) / p) w / (Complex.I * w ^ 2)) := by
  simpa [abs_of_pos (Int.cast_pos.mpr hq)] using torusKnotLength_eq_circleIntegral_abs hp hq.ne'

/-! ### Boundary Limits and Cut Integral -/

/-- The limiting value of `lengthBranchFn k` from the right side of `lengthCut k`. -/
def lengthCutRightFn (k y : ℝ) : ℂ :=
  Complex.sqrt (1 - ((branchM k : ℂ) + y * Complex.I) / branchOuterRoot k) *
    Complex.sqrt (1 - ((branchM k : ℂ) + y * Complex.I) / star (branchOuterRoot k)) *
    ((‖branchOuterRoot k‖ : ℝ) : ℂ) * (Real.sqrt (branchN k ^ 2 - y ^ 2) : ℂ)
theorem lengthCutRightFn_def (k y : ℝ) :
    lengthCutRightFn k y =
      Complex.sqrt (1 - ((branchM k : ℂ) + y * Complex.I) / branchOuterRoot k) *
        Complex.sqrt (1 - ((branchM k : ℂ) + y * Complex.I) / star (branchOuterRoot k)) *
        ((‖branchOuterRoot k‖ : ℝ) : ℂ) * (Real.sqrt (branchN k ^ 2 - y ^ 2) : ℂ) := (rfl)
/-- The vertical branch-cut integral
`∫ y in (-branchN k)..(branchN k), lengthCutRightFn k y / (branchM k + y * I) ^ 2`. -/
def lengthCutIntegral (k : ℝ) : ℂ :=
  ∫ y in (-branchN k)..(branchN k), lengthCutRightFn k y / ((branchM k : ℂ) + y * Complex.I) ^ 2
theorem lengthCutIntegral_def (k : ℝ) :
    lengthCutIntegral k = ∫ y in (-branchN k)..(branchN k),
      lengthCutRightFn k y / ((branchM k : ℂ) + y * Complex.I) ^ 2 := (rfl)

theorem lengthCutRightFn_sq {k : ℝ} (hk : 0 < k) {y : ℝ} (hy : |y| ≤ branchN k) :
    lengthCutRightFn k y ^ 2 = lengthQuartic k ((branchM k : ℂ) + y * Complex.I) := by
  set w : ℂ := (branchM k : ℂ) + y * Complex.I
  have hz₂ := branchOuterRoot_ne_zero k; have hz₂s := star_ne_zero.mpr hz₂
  have hcut_sq : ((Real.sqrt (branchN k ^ 2 - y ^ 2) : ℝ) : ℂ) ^ 2 =
      (w - branchInnerRoot k) * (w - star (branchInnerRoot k)) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by nlinarith [abs_le.mp hy]),
      show w - branchInnerRoot k = ((y - branchN k : ℝ) : ℂ) * Complex.I by
        simp [w, branchInnerRoot_def]; ring,
      show w - star (branchInnerRoot k) = ((y + branchN k : ℝ) : ℂ) * Complex.I by
        simp [w, branchInnerRoot_def]; ring]
    push_cast; linear_combination -(((y : ℂ) - branchN k) * ((y : ℂ) + branchN k)) * Complex.I_sq
  rw [lengthCutRightFn_def, mul_pow, mul_pow, mul_pow, Complex.sq_sqrt, Complex.sq_sqrt,
    normSq_branchOuterRoot, hcut_sq, lengthQuartic_factor hk w]; field_simp [hz₂, hz₂s]; ring

private lemma one_add_σI_div_sqrt_two_sq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ((1 + (σ : ℂ) * Complex.I) / (Real.sqrt 2 : ℂ)) ^ 2 = (σ : ℂ) * Complex.I := by
  rw [div_pow, show (Real.sqrt 2 : ℂ) ^ 2 = 2 by exact_mod_cast Real.sq_sqrt zero_le_two]
  rcases hσ with rfl | rfl <;> (simp; linear_combination (1 / 2 : ℂ) * Complex.I_sq)
private lemma one_pm_I_div_sqrt_two_mul_re (σ : ℝ) (s : ℂ) :
    (((1 + (σ : ℂ) * Complex.I) / (Real.sqrt 2 : ℂ)) * s).re = (s.re - σ * s.im) / Real.sqrt 2 := by
  rw [div_mul_eq_mul_div, Complex.div_ofReal_re]; simp [Complex.mul_re]
private lemma sqrt_eq_of_σ_im_pos {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {z : ℂ} (hz : 0 < σ * z.im) :
    Complex.sqrt z = ((1 + (σ : ℂ) * Complex.I) / (Real.sqrt 2 : ℂ)) *
      Complex.sqrt (-(σ : ℂ) * Complex.I * z) := by
  set s := Complex.sqrt (-(σ : ℂ) * Complex.I * z)
  have hs_re := (Complex.sqrt_re_pos_iff (-(σ : ℂ) * Complex.I * z)).mpr
    (Complex.mem_slitPlane_iff.mpr (.inl (by simp [mul_assoc, hz])))
  have hs_sq_re : s.re ^ 2 - s.im ^ 2 = σ * z.im := by
    simpa [s, pow_two, Complex.mul_re, mul_assoc] using
      congrArg Complex.re (Complex.sq_sqrt (-(σ : ℂ) * Complex.I * z))
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  symm; refine sqrt_eq_of_sq_of_re_pos (by
    rw [mul_pow, Complex.sq_sqrt, one_add_σI_div_sqrt_two_sq hσ, ← mul_assoc]
    rcases hσ with rfl | rfl <;> simp) ?_
  rw [one_pm_I_div_sqrt_two_mul_re]; refine div_pos ?_ (Real.sqrt_pos.mpr zero_lt_two)
  by_contra hle; push Not at hle
  nlinarith [mul_self_le_mul_self hs_re.le (by linarith : s.re ≤ σ * s.im)]
private lemma sqrt_σI_mul_ofReal_pos {σ r : ℝ} (hσ : σ = 1 ∨ σ = -1) (hr : 0 < r) :
    Complex.sqrt ((σ : ℂ) * Complex.I * (r : ℂ)) =
      ((1 + (σ : ℂ) * Complex.I) / (Real.sqrt 2 : ℂ)) * (Real.sqrt r : ℂ) := by
  symm; refine sqrt_eq_of_sq_of_re_pos ?_ ?_
  · rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt hr.le, one_add_σI_div_sqrt_two_sq hσ]
  · rw [one_pm_I_div_sqrt_two_mul_re]
    simpa using div_pos (Real.sqrt_pos.mpr hr) (Real.sqrt_pos.mpr zero_lt_two)

private lemma tendsto_lengthBranchFn_side {k : ℝ} (hk : 0 < k) {y : ℝ}
    (hy : y ∈ Set.Ioo (-branchN k) (branchN k)) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Tendsto (fun δ : ℝ ↦ lengthBranchFn k (((branchM k + σ * δ : ℝ) : ℂ) + y * Complex.I))
      (𝓝[>] 0) (𝓝 ((σ : ℂ) * lengthCutRightFn k y)) := by
  let w : ℝ → ℂ := fun δ ↦ ((branchM k + σ * δ : ℝ) : ℂ) + y * Complex.I
  set w₀ : ℂ := (branchM k : ℂ) + y * Complex.I
  have hw_tend : Tendsto w (𝓝[>] 0) (𝓝 w₀) := by
    simpa [w, w₀] using ((by fun_prop : Continuous w).tendsto 0).mono_left nhdsWithin_le_nhds
  have hw₀_norm : ‖w₀‖ < ‖branchOuterRoot k‖ := lt_trans (by
    simpa [Metric.mem_ball, dist_zero_right] using lengthCut_subset_ball_one hk
      (mem_lengthCut_iff.mpr ⟨by simp [w₀], by simpa [w₀] using hy.1.le,
        by simpa [w₀] using hy.2.le⟩)) (one_lt_norm_branchOuterRoot hk)
  have hsqrt_out (z : ℂ) (hz : 1 - w₀ / z ∈ Complex.slitPlane) :=
    (Complex.continuousOn_sqrt.continuousAt (Complex.isOpen_slitPlane.mem_nhds hz)).tendsto.comp
      (tendsto_const_nhds.sub (hw_tend.div_const z))
  let Q : ℝ → ℂ := fun δ ↦ (w δ - star (branchInnerRoot k)) / (w δ - branchInnerRoot k)
  set r : ℝ := (branchN k + y) / (branchN k - y)
  have hr_pos : 0 < r := div_pos (by linarith [hy.1]) (by linarith [hy.2])
  have hny : 0 < branchN k - y := by linarith [hy.2]
  have hw₀_sub : w₀ - branchInnerRoot k = ((-(branchN k - y) : ℝ) : ℂ) * Complex.I := by
    simp [w₀, branchInnerRoot_def]; ring
  have hQ_lim : Tendsto Q (𝓝[>] 0) (𝓝 (-(r : ℂ))) := by
    rw [show -(r : ℂ) = (w₀ - star (branchInnerRoot k)) / (w₀ - branchInnerRoot k) by
      have hnyℂ : ((branchN k : ℂ) - y) ≠ 0 := by exact_mod_cast hny.ne'
      rw [hw₀_sub, show w₀ - star (branchInnerRoot k) = ((y + branchN k : ℝ) : ℂ) * Complex.I by
        simp [w₀, branchInnerRoot_def]; ring]
      dsimp [r]; push_cast; field_simp [Complex.I_ne_zero, hnyℂ]; ring]
    exact (hw_tend.sub tendsto_const_nhds).div (hw_tend.sub tendsto_const_nhds) fun h0 ↦ by
      have := congrArg Complex.im h0; simp [w₀] at this; linarith [hy.2]
  have hQ_sqrt : Tendsto (fun δ : ℝ ↦ Complex.sqrt (Q δ)) (𝓝[>] 0)
      (𝓝 ((σ : ℂ) * Complex.I * (Real.sqrt r : ℂ))) := by
    have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hev : (fun δ : ℝ ↦ Complex.sqrt (Q δ)) =ᶠ[𝓝[>] 0] fun δ ↦
        ((1 + (σ : ℂ) * Complex.I) / (Real.sqrt 2 : ℂ)) *
          Complex.sqrt (-(σ : ℂ) * Complex.I * Q δ) :=
      Eventually.mono eventually_mem_nhdsWithin fun δ (hδpos : 0 < δ) ↦
        sqrt_eq_of_σ_im_pos hσ <| by
          have hne : w δ - branchInnerRoot k ≠ 0 := fun h0 ↦ by
            have := congrArg Complex.im h0; simp [w] at this; linarith [hy.2]
          rw [Complex.div_im, ← sub_div, show (w δ - star (branchInnerRoot k)).im *
              (w δ - branchInnerRoot k).re - (w δ - star (branchInnerRoot k)).re *
              (w δ - branchInnerRoot k).im = 2 * branchN k * (σ * δ) by simp [w]; ring,
            mul_div_assoc', show σ * (2 * branchN k * (σ * δ)) =
              2 * branchN k * (σ * σ) * δ by ring, hσ_sq, mul_one]
          exact div_pos (by nlinarith [branchN_pos hk, hδpos]) (Complex.normSq_pos.mpr hne)
    have hslit : (σ : ℂ) * Complex.I * (r : ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (.inr (by rcases hσ with rfl | rfl <;> simp [hr_pos.ne']))
    have hQ_rot : Tendsto (fun δ ↦ -(σ : ℂ) * Complex.I * Q δ) (𝓝[>] 0)
        (𝓝 ((σ : ℂ) * Complex.I * (r : ℂ))) := by
      simpa [neg_mul, mul_neg] using (tendsto_const_nhds (x := -(σ : ℂ) * Complex.I)).mul hQ_lim
    have hmul := (tendsto_const_nhds (x := (1 + (σ : ℂ) * Complex.I) / (Real.sqrt 2 : ℂ))).mul
      ((Complex.continuousOn_sqrt.continuousAt
        (Complex.isOpen_slitPlane.mem_nhds hslit)).tendsto.comp hQ_rot)
    rw [sqrt_σI_mul_ofReal_pos hσ hr_pos, ← mul_assoc, ← sq, one_add_σI_div_sqrt_two_sq hσ] at hmul
    simpa [mul_assoc] using hmul.congr' hev.symm
  have hprod := ((((hsqrt_out _ (one_sub_div_branchOuterRoot_mem_slitPlane hw₀_norm)).mul
    (hsqrt_out _ (one_sub_div_star_branchOuterRoot_mem_slitPlane hw₀_norm))).mul
    (tendsto_const_nhds (x := ((‖branchOuterRoot k‖ : ℝ) : ℂ)))).mul
    (hw_tend.sub (tendsto_const_nhds (x := branchInnerRoot k)))).mul hQ_sqrt
  have htail : (w₀ - branchInnerRoot k) * ((σ : ℂ) * Complex.I * (Real.sqrt r : ℂ)) =
      (σ : ℂ) * (Real.sqrt (branchN k ^ 2 - y ^ 2) : ℂ) := by
    have hsq : (branchN k - y) * Real.sqrt r = Real.sqrt (branchN k ^ 2 - y ^ 2) := by
      rw [← Real.sqrt_sq hny.le, ← Real.sqrt_mul (sq_nonneg _)]; dsimp [r]; congr 1
      field_simp [hny.ne']; ring
    rw [hw₀_sub, ← hsq]; push_cast
    linear_combination -((σ : ℂ) * ((branchN k : ℂ) - y) * (Real.sqrt r : ℂ)) * Complex.I_sq
  rw [mul_assoc _ (w₀ - branchInnerRoot k), htail, mul_left_comm _ (σ : ℂ),
    ← lengthCutRightFn_def] at hprod
  exact hprod.congr fun δ ↦ (lengthBranchFn_def k (w δ)).symm

/-- Right-side boundary limit of `lengthBranchFn k` approaching `lengthCut k`. -/
theorem tendsto_lengthBranchFn_right {k : ℝ} (hk : 0 < k) {y : ℝ}
    (hy : y ∈ Set.Ioo (-branchN k) (branchN k)) :
    Tendsto (fun δ : ℝ ↦ lengthBranchFn k (((branchM k + δ : ℝ) : ℂ) + y * Complex.I))
      (𝓝[>] 0) (𝓝 (lengthCutRightFn k y)) := by
  simpa using tendsto_lengthBranchFn_side hk hy (σ := 1) (.inl rfl)
/-- Left-side boundary limit of `lengthBranchFn k` approaching `lengthCut k`. -/
theorem tendsto_lengthBranchFn_left {k : ℝ} (hk : 0 < k) {y : ℝ}
    (hy : y ∈ Set.Ioo (-branchN k) (branchN k)) :
    Tendsto (fun δ : ℝ ↦ lengthBranchFn k (((branchM k - δ : ℝ) : ℂ) + y * Complex.I))
      (𝓝[>] 0) (𝓝 (-lengthCutRightFn k y)) := by
  simpa [sub_eq_add_neg] using tendsto_lengthBranchFn_side hk hy (σ := -1) (.inr rfl)

/-! ### Contour Deformation and Exact Reduction -/

private noncomputable def rectSW (k δ : ℝ) : ℂ :=
  ((branchM k - δ : ℝ) : ℂ) + (-(branchN k + δ) : ℝ) * Complex.I
private noncomputable def rectNE (k δ : ℝ) : ℂ :=
  ((branchM k + δ : ℝ) : ℂ) + ((branchN k + δ) : ℝ) * Complex.I
private noncomputable def rectCycle (z₁ z₂ : ℂ) : Cycle := FreeAbelianGroup.of
  (PiecewiseC1ClosedCurve.of (Complex.rectBoundary z₁ z₂)
    (Complex.isPiecewiseC1On_rectBoundary z₁ z₂) (by simp))
private lemma mem_rect_iff {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {w : ℂ} :
    w ∈ Complex.Rectangle ((a : ℂ) + (c : ℂ) * Complex.I)
      ((b : ℂ) + (d : ℂ) * Complex.I) ↔ a ≤ w.re ∧ w.re ≤ b ∧ c ≤ w.im ∧ w.im ≤ d := by
  rw [Complex.Rectangle, Complex.mem_reProdIm, Set.uIcc_of_le (by simpa using hab),
    Set.uIcc_of_le (by simpa using hcd)]; simp [Set.mem_Icc, and_assoc]

private lemma norm_lengthBranchFn_le_of_mem_closedBall_one {k : ℝ} (hk : 0 < k) {w : ℂ}
    (hw : w ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖lengthBranchFn k w‖ ≤ Real.sqrt (4 * k ^ 2 + 36) := by
  have hwn : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
  have hwn2 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
  have hb : ‖w ^ 2 + 4 * w + 1‖ ≤ 6 := by
    have h1 := norm_add_le (w ^ 2 + 4 * w) 1; have h2 := norm_add_le (w ^ 2) (4 * w)
    rw [norm_one] at h1; rw [norm_pow, norm_mul, Complex.norm_ofNat] at h2
    nlinarith [norm_nonneg w]
  rw [← Real.sqrt_sq (norm_nonneg _)]; refine Real.sqrt_le_sqrt ?_
  by_cases hwz : w = branchInnerRoot k
  · subst hwz; rw [lengthBranchFn_def, sub_self, mul_zero, zero_mul, norm_zero]
    norm_num; positivity
  · rw [← norm_pow, lengthBranchFn_sq hk hwz, lengthQuartic_def]
    refine (norm_add_le _ _).trans (add_le_add ?_
      (by rw [norm_pow]; nlinarith [norm_nonneg (w ^ 2 + 4 * w + 1)]))
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg k]

private lemma rect_bounds_of_small {k δ : ℝ} (hk : 0 < k) (hδ0 : 0 < δ)
    (hδ1 : δ < min (-branchM k / 2) (1 / 10)) {w : ℂ}
    (hw : w ∈ Complex.Rectangle (rectSW k δ) (rectNE k δ)) :
    w ∈ Metric.ball (0 : ℂ) 1 ∧ -branchM k / 2 < ‖w‖ := by
  have hδm := hδ1.trans_le (min_le_left _ _); have hδ10 := hδ1.trans_le (min_le_right _ _)
  have := neg_three_tenths_lt_branchM hk; have := branchM_neg k
  have := branchN_pos hk; have := branchN_lt hk
  obtain ⟨_, _, _, _⟩ := (mem_rect_iff (by linarith) (by linarith)).mp hw
  refine ⟨?_, lt_of_lt_of_le (by linarith) ((neg_le_abs w.re).trans (Complex.abs_re_le_norm w))⟩
  rw [Metric.mem_ball, dist_zero_right]; nlinarith [norm_nonneg w,
    show ‖w‖ ^ 2 < 1 by rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith]

private lemma lengthBranchFn_div_sq_bound {k δ : ℝ} (hk : 0 < k) (hδ0 : 0 < δ)
    (hδ1 : δ < min (-branchM k / 2) (1 / 10)) {w : ℂ}
    (hw : w ∈ Complex.Rectangle (rectSW k δ) (rectNE k δ)) :
    ‖lengthBranchFn k w / w ^ 2‖ ≤ Real.sqrt (4 * k ^ 2 + 36) / (-branchM k / 2) ^ 2 := by
  have ⟨hball, _⟩ := rect_bounds_of_small hk hδ0 hδ1 hw
  rw [norm_div, norm_pow]; exact div_le_div₀ (Real.sqrt_nonneg _)
    (norm_lengthBranchFn_le_of_mem_closedBall_one hk (Metric.ball_subset_closedBall hball))
    (sq_pos_of_pos (by linarith [branchM_neg k])) (by gcongr; linarith [branchM_neg k])

private lemma differentiableOn_lengthBranchFn_div_sq {k : ℝ} (hk : 0 < k) :
    DifferentiableOn ℂ (fun w ↦ lengthBranchFn k w / w ^ 2)
      ((Metric.ball (0 : ℂ) ‖branchOuterRoot k‖ \ lengthCut k) \ {0}) :=
  ((differentiableOn_lengthBranchFn hk).mono Set.sdiff_subset).fun_div
    (differentiableOn_id.fun_pow 2) fun _ hw h0 ↦ hw.2 (sq_eq_zero_iff.mp h0)

private lemma tendsto_intervalIntegral_shrink_zero {F : ℝ → ℝ → ℂ} (a b : ℝ → ℝ)
    {δ₀ B c : ℝ} (hδ₀ : 0 < δ₀) (hc : 0 < c) (hle : ∀ δ ∈ Set.Ioo 0 δ₀, a δ ≤ b δ)
    (hlen : ∀ δ ∈ Set.Ioo 0 δ₀, b δ - a δ = c * δ)
    (hbound : ∀ δ ∈ Set.Ioo 0 δ₀, ∀ t ∈ Set.Ioc (a δ) (b δ), ‖F δ t‖ ≤ B) :
    Tendsto (fun δ : ℝ ↦ ∫ t in a δ..b δ, F δ t) (𝓝[>] 0) (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero' (Eventually.of_forall fun _ ↦
      norm_nonneg _) (Eventually.mono (Ioo_mem_nhdsGT hδ₀) fun δ hδ ↦
    (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ hbound δ hδ t
      ((Set.uIoc_of_le (hle δ hδ)).symm ▸ ht)).trans_eq (by
        rw [hlen δ hδ, abs_of_pos (mul_pos hc hδ.1)])) <| by
    simpa using ((by fun_prop : Continuous fun δ : ℝ ↦ B * (c * δ)).tendsto 0).mono_left
      nhdsWithin_le_nhds

private lemma tendsto_rect_vert {k : ℝ} (hk : 0 < k) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Tendsto (fun δ : ℝ ↦ ∫ y in -(branchN k + δ)..(branchN k + δ),
        lengthBranchFn k (((branchM k + σ * δ : ℝ) : ℂ) + (y : ℂ) * Complex.I) /
          (((branchM k + σ * δ : ℝ) : ℂ) + (y : ℂ) * Complex.I) ^ 2)
      (𝓝[>] 0) (𝓝 ((σ : ℂ) * lengthCutIntegral k)) := by
  set m := branchM k; set n := branchN k; set δ₀ : ℝ := min (-m / 2) (1 / 10)
  have hδ₀ : 0 < δ₀ := lt_min (by linarith [branchM_neg k]) (by norm_num)
  have hIoo : Set.Ioo 0 δ₀ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ₀
  let g : ℂ → ℂ := fun z ↦ lengthBranchFn k z / z ^ 2
  let w : ℝ → ℝ → ℂ := fun δ y ↦ ((m + σ * δ : ℝ) : ℂ) + (y : ℂ) * Complex.I
  have hmem {δ y : ℝ} (hδ : δ ∈ Set.Ioo 0 δ₀) (hy : y ∈ Set.Icc (-(n + δ)) (n + δ)) :
      w δ y ∈ Complex.Rectangle (rectSW k δ) (rectNE k δ) := by
    rw [rectSW, rectNE, mem_rect_iff (by linarith [hδ.1]) (by linarith [branchN_pos hk, hδ.1])]
    refine ⟨?_, ?_, by simpa [w] using hy.1, by simpa [w] using hy.2⟩ <;>
      rcases hσ with rfl | rfl <;> simp [w] <;> linarith [hδ.1]
  have hcont {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 δ₀) :
      ContinuousOn (fun y : ℝ ↦ g (w δ y)) (Set.Icc (-(n + δ)) (n + δ)) :=
    (differentiableOn_lengthBranchFn_div_sq hk).continuousOn.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      fun y hy ↦ by
        have ⟨hb, hwn⟩ := rect_bounds_of_small hk hδ.1 hδ.2 (hmem hδ hy)
        refine ⟨⟨Metric.ball_subset_ball (one_lt_norm_branchOuterRoot hk).le hb, fun hc ↦ ?_⟩,
          fun h0 ↦ by rw [h0, norm_zero] at hwn; linarith [branchM_neg k]⟩
        rw [mem_lengthCut_iff] at hc
        rcases hσ with rfl | rfl <;> simp [w] at hc <;> linarith [hδ.1]
  have hsplit : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (∫ y in -(n + δ)..(n + δ), g (w δ y)) =
      (∫ y in -(n + δ)..-n, g (w δ y)) + (∫ y in -n..n, g (w δ y)) +
        (∫ y in n..(n + δ), g (w δ y)) := by
    filter_upwards [hIoo] with δ hδ
    have hi (a b : ℝ) (ha : -(n + δ) ≤ a) (hab : a ≤ b) (hb : b ≤ n + δ) :
        IntervalIntegrable (fun y : ℝ ↦ g (w δ y)) volume a b :=
      ((hcont hδ).mono (Set.Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
    have h1 := hi (-(n + δ)) (-n) le_rfl (by linarith [hδ.1])
      (by linarith [branchN_pos hk, hδ.1])
    have h2 := hi (-n) n (by linarith [hδ.1]) (by linarith [branchN_pos hk]) (by linarith [hδ.1])
    rw [intervalIntegral.integral_add_adjacent_intervals h1 h2,
      intervalIntegral.integral_add_adjacent_intervals (h1.trans h2)
        (hi n (n + δ) (by linarith [branchN_pos hk, hδ.1]) (by linarith [hδ.1]) le_rfl)]
  have htail (a b : ℝ → ℝ) (hle : ∀ δ ∈ Set.Ioo 0 δ₀, a δ ≤ b δ)
      (hlen : ∀ δ ∈ Set.Ioo 0 δ₀, b δ - a δ = δ)
      (hm : ∀ δ ∈ Set.Ioo 0 δ₀, ∀ y ∈ Set.Ioc (a δ) (b δ), y ∈ Set.Icc (-(n + δ)) (n + δ)) :=
    tendsto_intervalIntegral_shrink_zero a b hδ₀ one_pos hle (fun δ hδ ↦ by
      rw [one_mul]; exact hlen δ hδ) fun δ hδ y hy ↦
      lengthBranchFn_div_sq_bound hk hδ.1 hδ.2 (hmem hδ (hm δ hδ y hy))
  have hmid : Tendsto (fun δ : ℝ ↦ ∫ y in -n..n, g (w δ y))
      (𝓝[>] 0) (𝓝 ((σ : ℂ) * lengthCutIntegral k)) := by
    have hn_le : -n ≤ n := by linarith [branchN_pos hk]
    have hdom := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Set.Ioc (-n) n))
      (fun _ ↦ Real.sqrt (4 * k ^ 2 + 36) / (-m / 2) ^ 2)
      (Eventually.mono hIoo fun δ hδ ↦ ((hcont hδ).mono fun _ hy ↦
        ⟨by linarith [hy.1, hδ.1], by linarith [hy.2, hδ.1]⟩).aestronglyMeasurable
        measurableSet_Ioc)
      (Eventually.mono hIoo fun δ hδ ↦ ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦
        lengthBranchFn_div_sq_bound hk hδ.1 hδ.2
          (hmem hδ ⟨by linarith [hy.1, hδ.1], by linarith [hy.2, hδ.1]⟩))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (((ae_restrict_iff' measurableSet_Ioc).mpr <| (ae_iff.mpr (by simp) :
          ∀ᵐ y : ℝ ∂volume, y ≠ n).mono fun _ hn h ↦ ⟨h.1, lt_of_le_of_ne h.2 hn⟩).mono
        fun y hy ↦ (tendsto_lengthBranchFn_side hk hy hσ).div (by
          simpa [w] using ((by fun_prop : Continuous fun δ : ℝ ↦ w δ y ^ 2).tendsto 0).mono_left
            nhdsWithin_le_nhds) fun h0 ↦ by
          have := congrArg Complex.re (sq_eq_zero_iff.mp h0)
          simp at this; linarith [branchM_neg k])
    rw [lengthCutIntegral_def, intervalIntegral.integral_of_le hn_le, ← integral_const_mul,
      integral_congr_ae (ae_of_all _ fun _ ↦ mul_div_assoc' _ _ _)]
    exact hdom.congr fun _ ↦ (intervalIntegral.integral_of_le hn_le).symm
  have hsum := ((htail (fun δ ↦ -(n + δ)) (fun _ ↦ -n) (fun _ hδ ↦ by linarith [hδ.1])
      (fun _ _ ↦ by ring) fun _ hδ _ hy ↦ ⟨hy.1.le, by
        linarith [hy.2, branchN_pos hk, hδ.1]⟩).add hmid).add
    (htail (fun _ ↦ n) (fun δ ↦ n + δ) (fun _ hδ ↦ by linarith [hδ.1]) (fun _ _ ↦ by ring)
      fun _ hδ _ hy ↦ ⟨by linarith [hy.1, branchN_pos hk, hδ.1], hy.2⟩)
  rw [zero_add, add_zero] at hsum; exact hsum.congr' (Eventually.mono hsplit fun _ h ↦ h.symm)

/-- Key contour-deformation evaluation reducing the unit-circle integral to the branch-cut
integral plus the residue contribution `8 * π * I`. -/
theorem circleIntegral_lengthBranchFn_div_sq {k : ℝ} (hk : 0 < k) :
    (∮ w in C(0, 1), lengthBranchFn k w / w ^ 2) =
      8 * Real.pi * Complex.I + 2 * Complex.I * lengthCutIntegral k := by
  set m := branchM k; set n := branchN k; set ε := -m / 2
  set U := Metric.ball (0 : ℂ) ‖branchOuterRoot k‖; set K := insert (0 : ℂ) (lengthCut k)
  let g : ℂ → ℂ := fun w ↦ lengthBranchFn k w / w ^ 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith [branchM_neg k]
  have hε_lt : ε < ‖branchOuterRoot k‖ :=
    (by dsimp [ε]; linarith [neg_three_tenths_lt_branchM hk] : ε < 1).trans
      (one_lt_norm_branchOuterRoot hk)
  have hK_cl : IsClosed K :=
    (show K = {0} ∪ lengthCut k from Set.insert_eq _ _) ▸
      isClosed_singleton.union (isClosed_lengthCut k)
  have hg_diff : DifferentiableOn ℂ g (U \ K) := (differentiableOn_lengthBranchFn_div_sq hk).mono
    fun _ hw ↦ ⟨⟨hw.1, fun h ↦ hw.2 (.inr h)⟩, fun h0 ↦ hw.2 (.inl h0)⟩
  have hcl_eps {w : ℂ} (hw : ‖w‖ ≤ ε) : w ∉ lengthCut k := fun hc ↦ by
    rw [mem_lengthCut_iff] at hc; have := (neg_le_abs w.re).trans (Complex.abs_re_le_norm w)
    dsimp [ε, m] at *; linarith [branchM_neg k, hc.1]
  have hcirc {r : ℝ} (hr0 : 0 < r) (hr_lt : r < ‖branchOuterRoot k‖)
      (hcut : ∀ w : ℂ, ‖w‖ = r → w ∉ lengthCut k) :
      Cycle.IsIn (circleCycle 0 r) (U \ K) ∧ Cycle.IsNullHomologous (circleCycle 0 r) U := ⟨by
    rw [Cycle.isIn_iff, Cycle.trace_circleCycle, abs_of_pos hr0]; intro w hw
    rw [Metric.mem_sphere, dist_zero_right] at hw
    exact ⟨by simpa [U, Metric.mem_ball, hw] using hr_lt,
      fun h ↦ h.elim (fun h0 ↦ by simp [h0] at hw; linarith) (hcut w hw)⟩,
    Cycle.isNullHomologous_iff.mpr fun z hz ↦ Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist
      hr0.le (lt_of_lt_of_le hr_lt (by simpa [U, Metric.mem_ball] using hz))⟩
  obtain ⟨hC_in, hC_null⟩ := hcirc zero_lt_one (one_lt_norm_branchOuterRoot hk) fun _ hw hc ↦
    lt_irrefl 1 (by simpa [Metric.mem_ball, hw] using lengthCut_subset_ball_one hk hc)
  obtain ⟨heps_in, heps_null⟩ := hcirc hε_pos hε_lt fun _ hw ↦ hcl_eps hw.le
  have hcirc_eps : (∮ w in C(0, ε), g w) = 8 * Real.pi * Complex.I := by
    have hdiff_cl : DifferentiableOn ℂ (lengthBranchFn k) (Metric.closedBall 0 ε) :=
      (differentiableOn_lengthBranchFn hk).mono fun _ hw ↦
        have hwn : ‖_‖ ≤ ε := by simpa [Metric.mem_closedBall] using hw
        ⟨by simpa [Metric.mem_ball] using hwn.trans_lt hε_lt, hcl_eps hwn⟩
    rw [show (∮ w in C(0, ε), g w) = ∮ w in C(0, ε), (1 / (w - 0) ^ 2) • lengthBranchFn k w from
        circleIntegral.integral_congr hε_pos.le fun _ _ ↦ by simp [g, div_eq_mul_inv, mul_comm],
      hdiff_cl.deriv_eq_smul_circleIntegral hε_pos, deriv_lengthBranchFn_zero hk, smul_eq_mul]; ring
  set δ₀ : ℝ := min (-m / 2) (1 / 10); have hδ₀ : 0 < δ₀ := lt_min hε_pos (by norm_num)
  have hrect_sub {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 δ₀) :
      Complex.Rectangle (rectSW k δ) (rectNE k δ) ⊆ U := fun _ hw ↦
    Metric.ball_subset_ball (one_lt_norm_branchOuterRoot hk).le
      (rect_bounds_of_small hk hδ.1 hδ.2 hw).1
  have h0_out {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 δ₀) :
      (0 : ℂ) ∉ Complex.Rectangle (rectSW k δ) (rectNE k δ) := fun h0 ↦ by
    have h0n := (rect_bounds_of_small hk hδ.1 hδ.2 h0).2; norm_num at h0n; linarith [branchM_neg k]
  have hcut_int {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 δ₀) : lengthCut k ⊆
      Set.Ioo (rectSW k δ).re (rectNE k δ).re ×ℂ Set.Ioo (rectSW k δ).im (rectNE k δ).im :=
    fun _ hw ↦ by
      rw [mem_lengthCut_iff] at hw
      exact ⟨⟨by simp [rectSW]; linarith [hδ.1], by simp [rectNE]; linarith [hδ.1]⟩,
        ⟨by simp [rectSW]; linarith [hδ.1], by simp [rectNE]; linarith [hδ.1]⟩⟩
  have hfr_sub {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 δ₀) :
      frontier (Complex.Rectangle (rectSW k δ) (rectNE k δ)) ⊆ U \ K := fun w hw ↦
    have hm := (Complex.isClosed_rectangle _ _).frontier_subset hw
    ⟨hrect_sub hδ hm, fun h ↦ h.elim (fun h0 ↦ h0_out hδ (h0 ▸ hm)) fun hc ↦
      disjoint_left.1 disjoint_interior_frontier (by
        rw [Complex.interior_rectangle (by simp [rectSW, rectNE]; linarith [hδ.1])
          (by simp [rectSW, rectNE]; linarith [branchN_pos hk, hδ.1])]; exact hcut_int hδ hc) hw⟩
  have heq_small : ∀ δ ∈ Set.Ioo 0 δ₀, (∮ w in C(0, 1), g w) =
      8 * Real.pi * Complex.I + Cycle.integral g (rectCycle (rectSW k δ) (rectNE k δ)) := by
    intro δ hδ
    have hwind : ∀ w ∈ K, Cycle.windingNumber w (circleCycle 0 1) =
        Cycle.windingNumber w (circleCycle 0 ε + rectCycle (rectSW k δ) (rectNE k δ)) := by
      rintro w (rfl | hc)
      · rw [map_add, Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by simp),
          Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by simpa using hε_pos), rectCycle,
          Cycle.windingNumber_of_raw, windingNumber_rectBoundary_eq_zero (h0_out hδ), add_zero]
      · have hwn : ε < ‖w‖ := by
          rw [mem_lengthCut_iff] at hc
          exact lt_of_lt_of_le (by dsimp [ε]; linarith [branchM_neg k])
            ((neg_le_abs w.re).trans (Complex.abs_re_le_norm w))
        rw [map_add, Cycle.windingNumber_circleCycle_eq_one_of_dist_lt
            (lengthCut_subset_ball_one hk hc), Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist
            hε_pos.le (by simpa [dist_zero_right] using hwn), rectCycle,
          Cycle.windingNumber_of_raw, windingNumber_rectBoundary_eq_one (hcut_int hδ hc), zero_add]
    have hcyc := Cycle.integral_eq_of_windingNumber_eq Metric.isOpen_ball hK_cl hg_diff hC_in
      (heps_in.add (by rw [Cycle.isIn_iff, rectCycle, Cycle.trace_of_raw,
        Set.uIcc_of_le (by norm_num), Complex.image_rectBoundary]; exact hfr_sub hδ))
      hC_null (heps_null.add (by rw [rectCycle, Cycle.isNullHomologous_of_raw_iff]; exact
        isNullHomologous_rectBoundary (hrect_sub hδ))) hwind
    rwa [Cycle.integral_circleCycle, map_add, Cycle.integral_circleCycle, hcirc_eps] at hcyc
  have hIoo : Set.Ioo 0 δ₀ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ₀
  have hhoriz (s : ℝ → ℝ) (hs : ∀ δ ∈ Set.Ioo 0 δ₀, -(n + δ) ≤ s δ ∧ s δ ≤ n + δ) :
      Tendsto (fun δ : ℝ ↦ ∫ x in (m - δ)..(m + δ), g ((x : ℂ) + (s δ : ℂ) * Complex.I))
        (𝓝[>] 0) (𝓝 0) :=
    tendsto_intervalIntegral_shrink_zero _ _ hδ₀ two_pos (fun _ hδ ↦ by linarith [hδ.1])
      (fun _ _ ↦ by ring) fun δ hδ x hx ↦ lengthBranchFn_div_sq_bound hk hδ.1 hδ.2 <|
        (mem_rect_iff (by linarith [hδ.1]) (by linarith [branchN_pos hk, hδ.1])).mpr
          ⟨by simpa using hx.1.le, by simpa using hx.2,
            by simpa using (hs δ hδ).1, by simpa using (hs δ hδ).2⟩
  have hrect_eq : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Cycle.integral g (rectCycle (rectSW k δ) (rectNE k δ)) =
      (∫ x in (m - δ)..(m + δ), g ((x : ℂ) + (-(n + δ) : ℝ) * Complex.I)) -
        (∫ x in (m - δ)..(m + δ), g ((x : ℂ) + (n + δ : ℝ) * Complex.I)) +
        Complex.I • (∫ y in -(n + δ)..(n + δ), g (((m + δ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I • (∫ y in -(n + δ)..(n + δ), g (((m - δ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
    filter_upwards [hIoo] with δ hδ; rw [rectCycle, Cycle.integral_of_raw]
    simpa [rectSW, rectNE] using
      Complex.integral_rectBoundary (hg_diff.continuousOn.mono (hfr_sub hδ))
  have hcomb := (((hhoriz (fun δ ↦ -(n + δ)) fun δ hδ ↦ ⟨le_rfl, by
      linarith [branchN_pos hk, hδ.1]⟩).sub (hhoriz (fun δ ↦ n + δ) fun δ hδ ↦ ⟨by
      linarith [branchN_pos hk, hδ.1], le_rfl⟩)).add ((tendsto_const_nhds (x := Complex.I)).smul <|
      by simpa only [g, m, n, Complex.ofReal_one, one_mul] using
        tendsto_rect_vert hk (σ := 1) (.inl rfl))).sub ((tendsto_const_nhds (x := Complex.I)).smul
      <| by simpa only [g, m, n, neg_one_mul, ← sub_eq_add_neg, Complex.ofReal_neg,
        Complex.ofReal_one] using tendsto_rect_vert hk (σ := -1) (.inr rfl))
  rw [show (0 - 0) + Complex.I • lengthCutIntegral k - Complex.I • (-lengthCutIntegral k) =
    2 * Complex.I * lengthCutIntegral k by simp [smul_eq_mul]; ring] at hcomb
  exact tendsto_nhds_unique tendsto_const_nhds ((tendsto_const_nhds.add
    (hcomb.congr' (Eventually.mono hrect_eq fun _ h ↦ h.symm))).congr'
    (Eventually.mono hIoo fun δ hδ ↦ (heq_small δ hδ).symm))

theorem torusKnotLength_eq_contour_formula_abs {p : ℝ} (hp : 0 < p) {q : ℤ} (hq : q ≠ 0) :
    ((torusKnotLength p q : ℝ) : ℂ) =
      4 * Real.pi * p + p * lengthCutIntegral (|(q : ℝ)| / p) := by
  set k : ℝ := |(q : ℝ)| / p
  have hk : 0 < k := div_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hq)) hp
  rw [torusKnotLength_eq_circleIntegral_abs hp hq, show (∮ w in C(0, 1), lengthBranchFn k w /
      (Complex.I * w ^ 2)) = Complex.I⁻¹ * (∮ w in C(0, 1), lengthBranchFn k w / w ^ 2) by
    rw [← circleIntegral.integral_const_mul]
    exact circleIntegral.integral_congr zero_le_one fun _ _ ↦ by field_simp [Complex.I_ne_zero],
    circleIntegral_lengthBranchFn_div_sq hk]; field_simp [Complex.I_ne_zero]; push_cast; ring
/-- Exact contour-deformation formula for `torusKnotLength p q` in `ℂ`. -/
theorem torusKnotLength_eq_contour_formula {p : ℝ} (hp : 0 < p) {q : ℤ} (hq : 0 < q) :
    ((torusKnotLength p q : ℝ) : ℂ) = 4 * Real.pi * p + p * lengthCutIntegral ((q : ℝ) / p) := by
  simpa [abs_of_pos (Int.cast_pos.mpr hq)] using torusKnotLength_eq_contour_formula_abs hp hq.ne'
theorem torusKnotLength_eq_contour_formula_re_abs {p : ℝ} (hp : 0 < p) {q : ℤ} (hq : q ≠ 0) :
    torusKnotLength p q = 4 * Real.pi * p + p * (lengthCutIntegral (|(q : ℝ)| / p)).re := by
  simpa using congrArg Complex.re (torusKnotLength_eq_contour_formula_abs hp hq)
/-- Exact real-valued contour-deformation formula for `torusKnotLength p q`. -/
theorem torusKnotLength_eq_contour_formula_re {p : ℝ} (hp : 0 < p) {q : ℤ} (hq : 0 < q) :
    torusKnotLength p q = 4 * Real.pi * p + p * (lengthCutIntegral ((q : ℝ) / p)).re := by
  simpa [abs_of_pos (Int.cast_pos.mpr hq)] using torusKnotLength_eq_contour_formula_re_abs hp hq.ne'

/-! ### Section 5.3 Source Discrepancy Witnesses -/

/-- Erratum witness: the cut-integral formula drops `4 * w ^ 2` from `q ^ 2` inside the radicand,
yielding `q ^ 2 + p ^ 2 * ((m + x * I) ^ 2 + 4 * (m + x * I) + 1) ^ 2` instead of
`4 * q ^ 2 * (m + x * I) ^ 2 + p ^ 2 * ((m + x * I) ^ 2 + 4 * (m + x * I) + 1) ^ 2`.
At `p = 1`, `q = 1`, `x = 0`, these radicands are unequal. -/
theorem lengthCut_radicand_typo_counterexample :
    (1 : ℂ) ^ 2 + (1 : ℂ) ^ 2 * (((branchM 1 : ℂ) + 0 * Complex.I) ^ 2 +
        4 * ((branchM 1 : ℂ) + 0 * Complex.I) + 1) ^ 2 ≠
      4 * (1 : ℂ) ^ 2 * ((branchM 1 : ℂ) + 0 * Complex.I) ^ 2 + (1 : ℂ) ^ 2 *
        (((branchM 1 : ℂ) + 0 * Complex.I) ^ 2 +
          4 * ((branchM 1 : ℂ) + 0 * Complex.I) + 1) ^ 2 := by
  intro heq
  have hre : (1 : ℝ) = 4 * branchM 1 ^ 2 := by
    simpa [pow_two] using
      congrArg Complex.re (by linear_combination heq : (1 : ℂ) = 4 * (branchM 1 : ℂ) ^ 2)
  have := neg_three_tenths_lt_branchM zero_lt_one; have := branchM_neg 1; nlinarith

/-- Erratum witness: equating `torusKnotLength 1 1` directly to the contour integral without the
`p / 2 = 1 / 2` prefactor gives `8 * π + 2 * lengthCutIntegral 1`, which differs from
`torusKnotLength 1 1 = 4 * π + lengthCutIntegral 1`. -/
theorem length_line663_missing_prefactor_counterexample :
    ((torusKnotLength 1 1 : ℝ) : ℂ) ≠ 8 * Real.pi + 2 * lengthCutIntegral 1 := by
  intro heq
  have hform := torusKnotLength_eq_contour_formula (p := 1) (q := 1) zero_lt_one one_pos
  simp only [Int.cast_one, one_div, inv_one, Complex.ofReal_one, one_mul] at hform
  have hL0 : torusKnotLength 1 1 = 0 :=
    Complex.ofReal_eq_zero.mp (by linear_combination 2 * hform - heq)
  have hL := torusKnotLength_eq_reduced_Icc_pi (1 : ℝ) (q := (1 : ℤ)) one_ne_zero
  norm_num at hL
  have hpos : 0 < ∫ u in -Real.pi..Real.pi, Real.sqrt (1 + (2 + Real.cos u) ^ 2) :=
    intervalIntegral.integral_pos (by linarith [Real.pi_pos])
      (by fun_prop : Continuous fun u : ℝ ↦ Real.sqrt (1 + (2 + Real.cos u) ^ 2)).continuousOn
      (fun _ _ ↦ Real.sqrt_nonneg _)
      ⟨0, by simp [Real.pi_pos.le], Real.sqrt_pos.mpr (by positivity)⟩
  linarith

end Papers.arxiv_2503_01104

end
