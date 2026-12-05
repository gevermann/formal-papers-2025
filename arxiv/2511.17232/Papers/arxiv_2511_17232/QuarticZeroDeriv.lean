module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bing Guo, Wanfeng Qi, "Two kinds of
   parametric piecewise rational interpolation kernels for image magnification",
   arXiv:2511.17232 (v1), https://arxiv.org/abs/2511.17232v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_17232.Defs
public import Papers.arxiv_2511_17232.ClassicalKernels

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Rational Quartic/Linear Kernels with Zero Derivative at $t = 1$ ($S_{4/1}^1$)

Formalization of Section 4 introduction and Section 4.1.1 of `arXiv:2511.17232v1` (lines 734–882):

1. **Initial quartic/linear ansatz and cardinal interpolation (`S41Init`, `S41Interp`)**:
   reduction of the 12-parameter ansatz `S41Init` via cardinal $\mathrm{sinc}$ limits at
   $t = 0, 1, 2$ to the 8-parameter form `S41Interp` (`S41Init_eq_S41Interp`).
2. **Global $C^1(\mathbb{R})$ branches (`S41Branch1`, `S41Branch2`, `branch2Denom`,
   `branch2B11`)**:
   necessary $C^1$ gluing equations splitting into Branch 1 (zero derivative at $t = 1$,
   `S41Branch1`) and Branch 2 (nonzero derivative at $t = 1$, `S41Branch2` with the repaired
   denominator parameter `branch2B11`), general $C^1(\mathbb{R})$ sufficiency and `t = 1`
   derivative formulas for both `S41Branch1` and `S41Branch2`, and equivalence of the auxiliary
   denominator conditions.
3. **Partition of unity classification for Branch 1 (`S41Branch1_partition_branches`)**:
   complete algebraic and singularity-free classification of Branch 1 partition of unity into
   Solution 1 (`S41_1`), Solution 2 (`S41_2`), and the trivial cubic spline case
   $a_{02} = -3, a_{10} = 0$ (`S3 (-3)`).
4. **Verification of $S_{4/1}^1$**:
   strict nonvanishing of denominators, cardinal interpolation, $C^1$ regularity with zero slope
   at $t = 1$, partition of unity, $\int_{\mathbb{R}} S_{4/1}^1 = 1$, approximation-order
   refutation ($\neg \mathrm{HasApproxOrder}\,S_{4/1}^1\,2$) for $-1 < a_{01}$, degeneration of
   `S41_1 (-1)` to `S3` (exact maximal approximation order `3` at $a_{02} = -5/2$, failing `4`),
   and shared rational kernel helpers for `S41_2` and `S41_3` in `QuarticZeroSecond.lean`.

## Main declarations

* `S41Init`, `S41Interp`, `S41Init_eq_S41Interp`
* `S41Branch1`, `branch2Denom`, `branch2B11`, `S41Branch2`, `S41Interp_contDiff_one_branches`,
  `contDiff_one_S41Branch1`, `deriv_S41Branch1_one`, `contDiff_one_S41Branch2`,
  `deriv_S41Branch2_one`, `S41Branch1_denom_ne_zero_iff`, `S41Branch2_denom_poly_eq`,
  `S41Branch2_denom_ne_zero_iff`
* `S41Branch1_pu_algebraic_branches`, `S41Branch1_partition_branches`,
  `S41Branch1_eq_S41_1`, `S41Branch1_spline_eq_S3`
* `not_hasApproxOrder_two_of_moment1`, `s41Family_contDiff_one_and_deriv_one`
* `S41_1`, `hasSincInterp_S41_1`, `contDiff_one_S41_1`, `deriv_S41_1_one`,
  `hasPartitionOfUnity_S41_1`, `integrable_S41_1_and_integral_eq_one`,
  `not_hasApproxOrder_two_S41_1`, `S41_1_neg_one_eq_S3`, `hasApproxOrder_three_S41_1_neg_one`,
  `not_hasApproxOrder_four_S41_1`, `hasApproxOrder_two_S41_1_iff`,
  `hasApproxOrder_three_S41_1_iff`

## Source correspondence

`elsarticle-template-numV20241216.tex` (`arXiv:2511.17232v1`):
* Section 4 intro (lines 734–825): `eqn:4/1 after interpolation`,
  `eqn: derivative 0  4/1 solution`, `eqn: derivative  nonzero  4/1 solution`.
* Section 4.1 intro & 4.1.1 (lines 829–882): `eqn: 1st C1` and $S^1_{4/1}$.

## Formalization Notes

* Line 804 duplicates the `3 a01 b11` term; `S41Branch1_denom_ne_zero_iff` uses the exact
  expansion of `(1 + a01) * (1 + b11) * (1 + 2 * b11)`.
* Lines 812 and 948 omit `+ 3 * a10` in the numerator of `b11` for Branch 2; `branch2B11`
  includes `+ 3 * a10`.
-/

namespace Papers.arxiv_2511_17232

public section

open Filter MeasureTheory Set Topology

/-! ### Private Analytic and Algebraic Helpers -/

private lemma tendsto_radialKernel_left_one {p₀ p₁ : ℝ → ℝ} {L : ℝ}
    (hp₀ : ContinuousAt p₀ 1) (htend : Tendsto (radialKernel p₀ p₁) (𝓝[Iio (1 : ℝ)] 1) (𝓝 L)) :
    p₀ 1 = L := by
  have hlim : Tendsto (radialKernel p₀ p₁) (𝓝[Iio (1 : ℝ)] 1) (𝓝 (p₀ 1)) := by
    refine (hp₀.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    rw [radialKernel_of_abs_lt_one p₀ p₁ (abs_lt.mpr ⟨by linarith [hr.1], hr.2⟩),
      abs_of_nonneg hr.1.le]
  have _ : (𝓝[Iio (1 : ℝ)] (1 : ℝ)).NeBot := nhdsWithin_Iio_neBot le_rfl
  exact tendsto_nhds_unique hlim htend

private lemma tendsto_radialKernel_left_two {p₀ p₁ : ℝ → ℝ} {L : ℝ}
    (hp₁ : ContinuousAt p₁ 2) (htend : Tendsto (radialKernel p₀ p₁) (𝓝[Iio (2 : ℝ)] 2) (𝓝 L)) :
    p₁ 2 = L := by
  have hlim : Tendsto (radialKernel p₀ p₁) (𝓝[Iio (2 : ℝ)] 2) (𝓝 (p₁ 2)) := by
    refine (hp₁.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 : ℝ) < 2)] with r hr
    have hr0 : 0 ≤ r := by linarith [hr.1]
    rw [radialKernel_of_one_le_of_abs_lt_two p₀ p₁
      (by rw [abs_of_nonneg hr0]; exact hr.1.le)
      (by rw [abs_of_nonneg hr0]; exact hr.2), abs_of_nonneg hr0]
  have _ : (𝓝[Iio (2 : ℝ)] (2 : ℝ)).NeBot := nhdsWithin_Iio_neBot le_rfl
  exact tendsto_nhds_unique hlim htend

private lemma radialKernel_deriv_zero_eq_zero {p₀ p₁ : ℝ → ℝ} {d0 : ℝ}
    (hdiff : DifferentiableAt ℝ (radialKernel p₀ p₁) 0)
    (hp₀ : HasDerivAt p₀ d0 0) :
    d0 = 0 := by
  have hR : HasDerivWithinAt (radialKernel p₀ p₁) d0 (Ici 0) 0 := by
    refine hp₀.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), self_mem_nhdsWithin]
      with r hr1 hr0
    rw [radialKernel_of_abs_lt_one p₀ p₁ (abs_lt.mpr ⟨by linarith [mem_Ici.mp hr0], hr1⟩),
      abs_of_nonneg (mem_Ici.mp hr0)]
  have hL : HasDerivWithinAt (radialKernel p₀ p₁) (-d0) (Iic 0) 0 := by
    have hmap : MapsTo (Neg.neg : ℝ → ℝ) (Iic (0 : ℝ)) (Ici (0 : ℝ)) := fun _ hs ↦
      mem_Ici.mpr (neg_nonneg.mpr (mem_Iic.mp hs))
    have hR' : HasDerivWithinAt (radialKernel p₀ p₁) d0 (Ici (0 : ℝ)) (-(0 : ℝ)) := by
      simpa only [neg_zero] using hR
    have hcomp := hR'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt hmap
    simpa [Function.comp_def] using hcomp
  have eR := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt hR
  have eL := (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt hL
  linarith

private lemma radialKernel_deriv_one_eq {p₀ p₁ : ℝ → ℝ} {dL dR : ℝ}
    (hdiff : DifferentiableAt ℝ (radialKernel p₀ p₁) 1)
    (h01 : p₀ 1 = p₁ 1) (hp₀ : HasDerivAt p₀ dL 1) (hp₁ : HasDerivAt p₁ dR 1) :
    dL = dR := by
  have hL : HasDerivWithinAt (radialKernel p₀ p₁) dL (Iic 1) 1 := by
    refine hp₀.hasDerivWithinAt.congr_of_eventuallyEq ?_
      (radialKernel_eq_inner_of_Icc h01 zero_le_one le_rfl)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin]
      with r hr0 hr1
    exact radialKernel_eq_inner_of_Icc h01 (mem_Ioi.mp hr0).le (mem_Iic.mp hr1)
  have hR : HasDerivWithinAt (radialKernel p₀ p₁) dR (Ici 1) 1 := by
    refine hp₁.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      self_mem_nhdsWithin] with r hr2 hr1
    have hr0 : 0 ≤ r := by linarith [mem_Ici.mp hr1]
    rw [radialKernel_of_one_le_of_abs_lt_two p₀ p₁
      (by rw [abs_of_nonneg hr0]; exact mem_Ici.mp hr1)
      (by rw [abs_of_nonneg hr0]; exact hr2), abs_of_nonneg hr0]
  have eL := (uniqueDiffWithinAt_Iic (1 : ℝ)).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt hL
  have eR := (uniqueDiffWithinAt_Ici (1 : ℝ)).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt hR
  exact eL.symm.trans eR

private lemma radialKernel_deriv_two_eq_zero {p₀ p₁ : ℝ → ℝ} {dL : ℝ}
    (hdiff : DifferentiableAt ℝ (radialKernel p₀ p₁) 2)
    (h12 : p₁ 2 = 0) (hp₁ : HasDerivAt p₁ dL 2) :
    dL = 0 := by
  have hL : HasDerivWithinAt (radialKernel p₀ p₁) dL (Iic 2) 2 := by
    refine hp₁.hasDerivWithinAt.congr_of_eventuallyEq ?_
      (radialKernel_eq_outer_of_Icc h12 (by norm_num) le_rfl)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      self_mem_nhdsWithin] with r hr1 hr2
    exact radialKernel_eq_outer_of_Icc h12 (mem_Ioi.mp hr1).le (mem_Iic.mp hr2)
  have hR : HasDerivWithinAt (radialKernel p₀ p₁) 0 (Ici 2) 2 := by
    refine (hasDerivAt_const (2 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr (fun r hr ↦ ?_) (by simp)
    exact radialKernel_eq_zero_of_two_le p₀ p₁ (le_trans hr (le_abs_self r))
  have eL := (uniqueDiffWithinAt_Iic (2 : ℝ)).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt hL
  have eR := (uniqueDiffWithinAt_Ici (2 : ℝ)).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt hR
  exact eL.symm.trans eR

private lemma hasDerivAt_poly4 (c0 c1 c2 c3 c4 r : ℝ) :
    HasDerivAt (fun x ↦ c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4)
      (c1 + 2 * c2 * r + 3 * c3 * r ^ 2 + 4 * c4 * r ^ 3) r := by
  have h01 := ((hasDerivAt_id' r).const_mul c1).const_add c0
  have h2 := (hasDerivAt_pow 2 r).const_mul c2
  have h3 := (hasDerivAt_pow 3 r).const_mul c3
  have h4 := (hasDerivAt_pow 4 r).const_mul c4
  have htot := (((h01.add h2).add h3).add h4)
  refine htot.congr_deriv ?_
  simp only [Nat.add_one_sub_one]
  ring

private lemma hasDerivAt_poly4_div_linear (c0 c1 c2 c3 c4 b r : ℝ) (hden : 1 + b * r ≠ 0) :
    HasDerivAt (fun x ↦ (c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4) / (1 + b * x))
      (((c1 + 2 * c2 * r + 3 * c3 * r ^ 2 + 4 * c4 * r ^ 3) * (1 + b * r) -
        (c0 + c1 * r + c2 * r ^ 2 + c3 * r ^ 3 + c4 * r ^ 4) * b) / (1 + b * r) ^ 2) r := by
  have hnum := hasDerivAt_poly4 c0 c1 c2 c3 c4 r
  have hd : HasDerivAt (fun x ↦ 1 + b * x) b r := by
    simpa using ((hasDerivAt_id' r).const_mul b).const_add 1
  exact hnum.div hd hden

private lemma one_add_mul_pos_of_neg_one_lt {a r : ℝ} (ha : -1 < a)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : 0 < 1 + a * r := by
  by_cases ha0 : 0 ≤ a <;> nlinarith

/-! ### 1. Initial Quartic/Linear Ansatz and Sinc Interpolation ($S_{4/1}^{\mathrm{init}}$,
$S_{4/1}^{\mathrm{interp}}$) -/

/-- The 12-parameter initial symmetric piecewise quartic/linear rational interpolation kernel
$S_{4/1}(t)$ supported on $[-2, 2]$. -/
noncomputable def S41Init (a00 a01 a02 a03 a04 b01 a10 a11 a12 a13 a14 b11 t : ℝ) : ℝ :=
  radialKernel
    (fun r ↦ (a00 + a01 * r + a02 * r ^ 2 + a03 * r ^ 3 + a04 * r ^ 4) / (1 + b01 * r))
    (fun r ↦ (a10 + a11 * r + a12 * r ^ 2 + a13 * r ^ 3 + a14 * r ^ 4) / (1 + b11 * r)) t

/-- Definitional unfolding of `S41Init`. -/
theorem S41Init_def (a00 a01 a02 a03 a04 b01 a10 a11 a12 a13 a14 b11 t : ℝ) :
    S41Init a00 a01 a02 a03 a04 b01 a10 a11 a12 a13 a14 b11 t =
      radialKernel
        (fun r ↦ (a00 + a01 * r + a02 * r ^ 2 + a03 * r ^ 3 + a04 * r ^ 4) / (1 + b01 * r))
        (fun r ↦ (a10 + a11 * r + a12 * r ^ 2 + a13 * r ^ 3 + a14 * r ^ 4) / (1 + b11 * r))
        t :=
  by rfl

/-- Evenness of `S41Init`. -/
@[simp]
theorem S41Init_neg (a00 a01 a02 a03 a04 b01 a10 a11 a12 a13 a14 b11 t : ℝ) :
    S41Init a00 a01 a02 a03 a04 b01 a10 a11 a12 a13 a14 b11 (-t) =
      S41Init a00 a01 a02 a03 a04 b01 a10 a11 a12 a13 a14 b11 t := by
  simp [S41Init_def]

/-- The 8-parameter piecewise quartic/linear rational kernel obtained after imposing cardinal
$\mathrm{sinc}$ interpolation limits at $t = 0, 1, 2$. -/
noncomputable def S41Interp (a01 a02 a03 b01 a10 a11 a12 b11 t : ℝ) : ℝ :=
  radialKernel
    (fun r ↦ (1 + a01 * r + a02 * r ^ 2 + a03 * r ^ 3 +
      (-1 - a01 - a02 - a03) * r ^ 4) / (1 + b01 * r))
    (fun r ↦ (a10 + a11 * r + a12 * r ^ 2 +
      (-(15 / 8) * a10 - (7 / 4) * a11 - (3 / 2) * a12) * r ^ 3 +
      ((7 / 8) * a10 + (3 / 4) * a11 + (1 / 2) * a12) * r ^ 4) / (1 + b11 * r)) t

/-- Definitional unfolding of `S41Interp`. -/
theorem S41Interp_def (a01 a02 a03 b01 a10 a11 a12 b11 t : ℝ) :
    S41Interp a01 a02 a03 b01 a10 a11 a12 b11 t =
      radialKernel
        (fun r ↦ (1 + a01 * r + a02 * r ^ 2 + a03 * r ^ 3 +
          (-1 - a01 - a02 - a03) * r ^ 4) / (1 + b01 * r))
        (fun r ↦ (a10 + a11 * r + a12 * r ^ 2 +
          (-(15 / 8) * a10 - (7 / 4) * a11 - (3 / 2) * a12) * r ^ 3 +
          ((7 / 8) * a10 + (3 / 4) * a11 + (1 / 2) * a12) * r ^ 4) / (1 + b11 * r)) t :=
  by rfl

/-- Evenness of `S41Interp`. -/
@[simp]
theorem S41Interp_neg (a01 a02 a03 b01 a10 a11 a12 b11 t : ℝ) :
    S41Interp a01 a02 a03 b01 a10 a11 a12 b11 (-t) =
      S41Interp a01 a02 a03 b01 a10 a11 a12 b11 t := by
  simp [S41Interp_def]

/-- Derivation of `S41Interp` from `S41Init`: under nonvanishing denominator values at the
endpoints (`1 + b01 ≠ 0`, `1 + b11 ≠ 0`, `1 + 2 * b11 ≠ 0`), cardinal $\mathrm{sinc}$
interpolation at $t = 0, 1, 2$ uniquely determines `a00`, `a04`, `a13`, `a14` and reduces
`S41Init` to `S41Interp`. -/
theorem S41Init_eq_S41Interp
    {a00 a01 a02 a03 a04 b01 a10 a11 a12 a13 a14 b11 : ℝ}
    (hb01 : 1 + b01 ≠ 0) (hb11 : 1 + b11 ≠ 0) (hb11_2 : 1 + 2 * b11 ≠ 0)
    (h0 : S41Init a00 a01 a02 a03 a04 b01 a10 a11 a12 a13 a14 b11 0 = 1)
    (h1L : Tendsto (S41Init a00 a01 a02 a03 a04 b01 a10 a11 a12 a13 a14 b11)
      (𝓝[Iio (1 : ℝ)] 1) (𝓝 0))
    (h1 : S41Init a00 a01 a02 a03 a04 b01 a10 a11 a12 a13 a14 b11 1 = 0)
    (h2L : Tendsto (S41Init a00 a01 a02 a03 a04 b01 a10 a11 a12 a13 a14 b11)
      (𝓝[Iio (2 : ℝ)] 2) (𝓝 0)) :
    a00 = 1 ∧ a04 = -1 - a01 - a02 - a03 ∧
      a13 = -(15 / 8) * a10 - (7 / 4) * a11 - (3 / 2) * a12 ∧
      a14 = (7 / 8) * a10 + (3 / 4) * a11 + (1 / 2) * a12 ∧
      S41Init a00 a01 a02 a03 a04 b01 a10 a11 a12 a13 a14 b11 =
        S41Interp a01 a02 a03 b01 a10 a11 a12 b11 := by
  let p₀ : ℝ → ℝ :=
    fun r ↦ (a00 + a01 * r + a02 * r ^ 2 + a03 * r ^ 3 + a04 * r ^ 4) / (1 + b01 * r)
  let p₁ : ℝ → ℝ :=
    fun r ↦ (a10 + a11 * r + a12 * r ^ 2 + a13 * r ^ 3 + a14 * r ^ 4) / (1 + b11 * r)
  have hinit : S41Init a00 a01 a02 a03 a04 b01 a10 a11 a12 a13 a14 b11 = radialKernel p₀ p₁ :=
    funext (S41Init_def _ _ _ _ _ _ _ _ _ _ _ _)
  rw [hinit] at h0 h1L h1 h2L
  have ha00 : a00 = 1 := by
    simpa [p₀] using h0
  have hp0c : ContinuousAt p₀ 1 := by
    dsimp [p₀]
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    simpa using hb01
  have hp0_1 : (a00 + a01 + a02 + a03 + a04) / (1 + b01) = 0 := by
    simpa [p₀] using tendsto_radialKernel_left_one hp0c h1L
  have hsum0 : a00 + a01 + a02 + a03 + a04 = 0 := (div_eq_zero_iff.mp hp0_1).resolve_right hb01
  have hp1_1 : (a10 + a11 + a12 + a13 + a14) / (1 + b11) = 0 := by
    simpa [p₁] using h1
  have hsum1 : a10 + a11 + a12 + a13 + a14 = 0 := (div_eq_zero_iff.mp hp1_1).resolve_right hb11
  have hp1c : ContinuousAt p₁ 2 := by
    dsimp [p₁]
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    rw [mul_comm b11 2]
    exact hb11_2
  have hp1_2 : (a10 + 2 * a11 + 4 * a12 + 8 * a13 + 16 * a14) / (1 + 2 * b11) = 0 := by
    have hval := tendsto_radialKernel_left_two hp1c h2L
    dsimp [p₁] at hval
    rw [show a10 + 2 * a11 + 4 * a12 + 8 * a13 + 16 * a14 =
        a10 + a11 * 2 + a12 * 2 ^ 2 + a13 * 2 ^ 3 + a14 * 2 ^ 4 by ring,
      show 1 + 2 * b11 = 1 + b11 * 2 by ring]
    exact hval
  have hsum2 : a10 + 2 * a11 + 4 * a12 + 8 * a13 + 16 * a14 = 0 :=
    (div_eq_zero_iff.mp hp1_2).resolve_right hb11_2
  have ha04 : a04 = -1 - a01 - a02 - a03 := by linarith
  have ha14 : a14 = (7 / 8) * a10 + (3 / 4) * a11 + (1 / 2) * a12 := by linarith
  have ha13 : a13 = -(15 / 8) * a10 - (7 / 4) * a11 - (3 / 2) * a12 := by linarith
  refine ⟨ha00, ha04, ha13, ha14, ?_⟩
  ext t
  rw [S41Init_def, S41Interp_def]
  congr 1
  · ext r; congr 1; rw [ha00, ha04]
  · ext r; congr 1; rw [ha13, ha14]

/-! ### 2. The Two Global $C^1(\mathbb{R})$ Branches -/

/-- Branch 1 of $C^1$-continuous quartic/linear kernels (`S41Branch1`), having zero derivative at
$t = 1$ (equation (834) of the source). -/
noncomputable def S41Branch1 (a01 a02 a10 b11 t : ℝ) : ℝ :=
  radialKernel
    (fun r ↦ (1 - r) ^ 2 * (1 + (2 + a01) * r + (3 + 2 * a01 + a02) * r ^ 2) / (1 + a01 * r))
    (fun r ↦ a10 * (1 - r) ^ 2 * (2 - r) ^ 2 / (4 * (1 + b11 * r))) t

/-- Definitional unfolding of `S41Branch1`. -/
theorem S41Branch1_def (a01 a02 a10 b11 t : ℝ) :
    S41Branch1 a01 a02 a10 b11 t =
      radialKernel
        (fun r ↦ (1 - r) ^ 2 * (1 + (2 + a01) * r +
          (3 + 2 * a01 + a02) * r ^ 2) / (1 + a01 * r))
        (fun r ↦ a10 * (1 - r) ^ 2 * (2 - r) ^ 2 / (4 * (1 + b11 * r))) t :=
  by rfl

/-- Evenness of `S41Branch1`. -/
@[simp]
theorem S41Branch1_neg (a01 a02 a10 b11 t : ℝ) :
    S41Branch1 a01 a02 a10 b11 (-t) = S41Branch1 a01 a02 a10 b11 t := by
  simp [S41Branch1_def]

/-- Value of `S41Branch1` at `0`. -/
@[simp]
theorem S41Branch1_zero (a01 a02 a10 b11 : ℝ) : S41Branch1 a01 a02 a10 b11 0 = 1 := by
  simp [S41Branch1_def]

/-- Value of `S41Branch1` at `1`. -/
@[simp]
theorem S41Branch1_one (a01 a02 a10 b11 : ℝ) : S41Branch1 a01 a02 a10 b11 1 = 0 := by
  simp [S41Branch1_def]

/-- Value of `S41Branch1` at `2`. -/
@[simp]
theorem S41Branch1_two (a01 a02 a10 b11 : ℝ) : S41Branch1 a01 a02 a10 b11 2 = 0 := by
  simp [S41Branch1_def]

/-- Linear denominator factor `4 + 3 * a01 + 2 * a02 + a03` governing the nonzero-derivative
branch `S41Branch2` (whose negation divided by `1 + a01` is the slope at $t = 1$). -/
noncomputable def branch2Denom (a01 a02 a03 : ℝ) : ℝ :=
  4 + 3 * a01 + 2 * a02 + a03

/-- Definitional unfolding of `branch2Denom`. -/
theorem branch2Denom_def (a01 a02 a03 : ℝ) :
    branch2Denom a01 a02 a03 = 4 + 3 * a01 + 2 * a02 + a03 :=
  by rfl

/-- Outer denominator parameter $b_{11}$ for Branch 2 (`S41Branch2`), including the repaired
`+ 3 * a10` numerator term omitted in the source printout. -/
noncomputable def branch2B11 (a01 a02 a03 a10 a11 : ℝ) : ℝ :=
  (-16 - 12 * a01 - 8 * a02 - 4 * a03 + 3 * a10 + 3 * a01 * a10 + a11 + a01 * a11) /
    (4 * branch2Denom a01 a02 a03)

/-- Definitional unfolding of `branch2B11`. -/
theorem branch2B11_def (a01 a02 a03 a10 a11 : ℝ) :
    branch2B11 a01 a02 a03 a10 a11 =
      (-16 - 12 * a01 - 8 * a02 - 4 * a03 + 3 * a10 + 3 * a01 * a10 + a11 + a01 * a11) /
        (4 * branch2Denom a01 a02 a03) :=
  by rfl

/-- Branch 2 of $C^1$-continuous quartic/linear kernels (`S41Branch2`), having generically
nonzero derivative at $t = 1$ (equation (939) with repaired `branch2B11`). -/
noncomputable def S41Branch2 (a01 a02 a03 a10 a11 t : ℝ) : ℝ :=
  radialKernel
    (fun r ↦ (1 - r) * (1 + (1 + a01) * r + (1 + a01 + a02) * r ^ 2 +
      (1 + a01 + a02 + a03) * r ^ 3) / (1 + a01 * r))
    (fun r ↦ (1 - r) * (2 - r) ^ 2 * (a10 + (2 * a10 + a11) * r) /
      (4 * (1 + branch2B11 a01 a02 a03 a10 a11 * r))) t

/-- Definitional unfolding of `S41Branch2`. -/
theorem S41Branch2_def (a01 a02 a03 a10 a11 t : ℝ) :
    S41Branch2 a01 a02 a03 a10 a11 t =
      radialKernel
        (fun r ↦ (1 - r) * (1 + (1 + a01) * r + (1 + a01 + a02) * r ^ 2 +
          (1 + a01 + a02 + a03) * r ^ 3) / (1 + a01 * r))
        (fun r ↦ (1 - r) * (2 - r) ^ 2 * (a10 + (2 * a10 + a11) * r) /
          (4 * (1 + branch2B11 a01 a02 a03 a10 a11 * r))) t :=
  by rfl

/-- Evenness of `S41Branch2`. -/
@[simp]
theorem S41Branch2_neg (a01 a02 a03 a10 a11 t : ℝ) :
    S41Branch2 a01 a02 a03 a10 a11 (-t) = S41Branch2 a01 a02 a03 a10 a11 t := by
  simp [S41Branch2_def]

/-- Value of `S41Branch2` at `0`. -/
@[simp]
theorem S41Branch2_zero (a01 a02 a03 a10 a11 : ℝ) :
    S41Branch2 a01 a02 a03 a10 a11 0 = 1 := by
  simp [S41Branch2_def]

/-- Value of `S41Branch2` at `1`. -/
@[simp]
theorem S41Branch2_one (a01 a02 a03 a10 a11 : ℝ) :
    S41Branch2 a01 a02 a03 a10 a11 1 = 0 := by
  simp [S41Branch2_def]

/-- Value of `S41Branch2` at `2`. -/
@[simp]
theorem S41Branch2_two (a01 a02 a03 a10 a11 : ℝ) :
    S41Branch2 a01 a02 a03 a10 a11 2 = 0 := by
  simp [S41Branch2_def]

/-- Equivalence of the Branch 1 nonvanishing denominator condition (source line 804, with the
duplicated `3 * a01 * b11` term corrected). -/
theorem S41Branch1_denom_ne_zero_iff (a01 b11 : ℝ) :
    (1 + a01) * (1 + b11) * (1 + 2 * b11) ≠ 0 ↔
      1 + a01 + 3 * b11 + 3 * a01 * b11 + 2 * b11 ^ 2 + 2 * a01 * b11 ^ 2 ≠ 0 := by
  have h : (1 + a01) * (1 + b11) * (1 + 2 * b11) =
      1 + a01 + 3 * b11 + 3 * a01 * b11 + 2 * b11 ^ 2 + 2 * a01 * b11 ^ 2 := by
    ring
  rw [h]

/-- Exact numerator identity for the Branch 2 denominator condition (source lines 818–825):
$8 \cdot (4 + 3 a_{01} + 2 a_{02} + a_{03})^2 (1 + b_{11}) (1 + 2 b_{11})$ equals the expanded
23-term polynomial when `branch2Denom a01 a02 a03 ≠ 0`. -/
theorem S41Branch2_denom_poly_eq {a01 a02 a03 a10 a11 : ℝ}
    (hD : branch2Denom a01 a02 a03 ≠ 0) :
    8 * branch2Denom a01 a02 a03 ^ 2 *
        (1 + branch2B11 a01 a02 a03 a10 a11) *
        (1 + 2 * branch2B11 a01 a02 a03 a10 a11) =
      -24 * a10 - 42 * a01 * a10 - 18 * a01 ^ 2 * a10 - 12 * a02 * a10 -
        12 * a01 * a02 * a10 - 6 * a03 * a10 - 6 * a01 * a03 * a10 +
        9 * a10 ^ 2 + 18 * a01 * a10 ^ 2 + 9 * a01 ^ 2 * a10 ^ 2 -
        8 * a11 - 14 * a01 * a11 - 6 * a01 ^ 2 * a11 - 4 * a02 * a11 -
        4 * a01 * a02 * a11 - 2 * a03 * a11 - 2 * a01 * a03 * a11 +
        6 * a10 * a11 + 12 * a01 * a10 * a11 + 6 * a01 ^ 2 * a10 * a11 +
        a11 ^ 2 + 2 * a01 * a11 ^ 2 + a01 ^ 2 * a11 ^ 2 := by
  rw [branch2B11_def, branch2Denom_def]
  rw [branch2Denom_def] at hD
  field_simp [hD]
  ring

/-- Equivalence between nonvanishing of `branch2Denom` and `(1 + a01) * (1 + b11) * (1 + 2 * b11)`
and the polynomial condition in lines 816–825 of the source. -/
theorem S41Branch2_denom_ne_zero_iff (a01 a02 a03 a10 a11 : ℝ) :
    branch2Denom a01 a02 a03 ≠ 0 ∧
      (1 + a01) * (1 + branch2B11 a01 a02 a03 a10 a11) *
        (1 + 2 * branch2B11 a01 a02 a03 a10 a11) ≠ 0 ↔
      branch2Denom a01 a02 a03 ≠ 0 ∧
        -24 * a10 - 42 * a01 * a10 - 18 * a01 ^ 2 * a10 - 12 * a02 * a10 -
          12 * a01 * a02 * a10 - 6 * a03 * a10 - 6 * a01 * a03 * a10 +
          9 * a10 ^ 2 + 18 * a01 * a10 ^ 2 + 9 * a01 ^ 2 * a10 ^ 2 -
          8 * a11 - 14 * a01 * a11 - 6 * a01 ^ 2 * a11 - 4 * a02 * a11 -
          4 * a01 * a02 * a11 - 2 * a03 * a11 - 2 * a01 * a03 * a11 +
          6 * a10 * a11 + 12 * a01 * a10 * a11 + 6 * a01 ^ 2 * a10 * a11 +
          a11 ^ 2 + 2 * a01 * a11 ^ 2 + a01 ^ 2 * a11 ^ 2 ≠ 0 := by
  constructor
  · rintro ⟨hD, hprod⟩
    refine ⟨hD, ?_⟩
    rw [← S41Branch2_denom_poly_eq hD]
    have hb1 : 1 + branch2B11 a01 a02 a03 a10 a11 ≠ 0 := by
      intro h0; apply hprod; rw [h0, mul_zero, zero_mul]
    have hb2 : 1 + 2 * branch2B11 a01 a02 a03 a10 a11 ≠ 0 := by
      intro h0; apply hprod; rw [h0, mul_zero]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hD)) hb1) hb2
  · rintro ⟨hD, hpoly⟩
    refine ⟨hD, ?_⟩
    have hfac : -24 * a10 - 42 * a01 * a10 - 18 * a01 ^ 2 * a10 - 12 * a02 * a10 -
        12 * a01 * a02 * a10 - 6 * a03 * a10 - 6 * a01 * a03 * a10 +
        9 * a10 ^ 2 + 18 * a01 * a10 ^ 2 + 9 * a01 ^ 2 * a10 ^ 2 -
        8 * a11 - 14 * a01 * a11 - 6 * a01 ^ 2 * a11 - 4 * a02 * a11 -
        4 * a01 * a02 * a11 - 2 * a03 * a11 - 2 * a01 * a03 * a11 +
        6 * a10 * a11 + 12 * a01 * a10 * a11 + 6 * a01 ^ 2 * a10 * a11 +
        a11 ^ 2 + 2 * a01 * a11 ^ 2 + a01 ^ 2 * a11 ^ 2 =
        (1 + a01) * (3 * a10 + a11) *
          (-2 * branch2Denom a01 a02 a03 + (1 + a01) * (3 * a10 + a11)) := by
      rw [branch2Denom_def]
      ring
    have ha01 : 1 + a01 ≠ 0 := by
      intro h0; apply hpoly; rw [hfac, h0, zero_mul, zero_mul]
    rw [← S41Branch2_denom_poly_eq hD] at hpoly
    have hb1 : 1 + branch2B11 a01 a02 a03 a10 a11 ≠ 0 := by
      intro h0; apply hpoly; rw [h0, mul_zero, zero_mul]
    have hb2 : 1 + 2 * branch2B11 a01 a02 a03 a10 a11 ≠ 0 := by
      intro h0; apply hpoly; rw [h0, mul_zero]
    exact mul_ne_zero (mul_ne_zero ha01 hb1) hb2

/-- Necessity of the two $C^1$ branches for `S41Interp`: under nonvanishing denominator values
at $t = 1, 2$ (`1 + b01 ≠ 0`, `1 + b11 ≠ 0`, `1 + 2 * b11 ≠ 0`), global $C^1(\mathbb{R})$
continuity forces `b01 = a01`, `1 + a01 ≠ 0`, `11 * a10 + 8 * a11 + 4 * a12 = 0`, and the
gluing relation at $t = 1$, splitting into `S41Branch1` (`4 + 3 * a01 + 2 * a02 + a03 = 0`) and
`S41Branch2` (`4 + 3 * a01 + 2 * a02 + a03 ≠ 0`). -/
theorem S41Interp_contDiff_one_branches
    {a01 a02 a03 b01 a10 a11 a12 b11 : ℝ}
    (hb01 : 1 + b01 ≠ 0) (hb11 : 1 + b11 ≠ 0) (hb11_2 : 1 + 2 * b11 ≠ 0)
    (hc1 : ContDiff ℝ 1 (S41Interp a01 a02 a03 b01 a10 a11 a12 b11)) :
    b01 = a01 ∧ 1 + a01 ≠ 0 ∧ 11 * a10 + 8 * a11 + 4 * a12 = 0 ∧
      (4 + 3 * a01 + 2 * a02 + a03) * (1 + b11) =
        ((1 + a01) / 8) * (17 * a10 + 10 * a11 + 4 * a12) ∧
      ((4 + 3 * a01 + 2 * a02 + a03 = 0 ∧
          a03 = -4 - 3 * a01 - 2 * a02 ∧ a11 = -3 * a10 ∧ a12 = (13 / 4) * a10 ∧
          S41Interp a01 a02 a03 b01 a10 a11 a12 b11 = S41Branch1 a01 a02 a10 b11) ∨
        (4 + 3 * a01 + 2 * a02 + a03 ≠ 0 ∧
          a12 = (-11 * a10 - 8 * a11) / 4 ∧ b11 = branch2B11 a01 a02 a03 a10 a11 ∧
          S41Interp a01 a02 a03 b01 a10 a11 a12 b11 = S41Branch2 a01 a02 a03 a10 a11)) := by
  let a04 : ℝ := -1 - a01 - a02 - a03
  let a13 : ℝ := -(15 / 8) * a10 - (7 / 4) * a11 - (3 / 2) * a12
  let a14 : ℝ := (7 / 8) * a10 + (3 / 4) * a11 + (1 / 2) * a12
  let p₀ : ℝ → ℝ :=
    fun r ↦ (1 + a01 * r + a02 * r ^ 2 + a03 * r ^ 3 + a04 * r ^ 4) / (1 + b01 * r)
  let p₁ : ℝ → ℝ :=
    fun r ↦ (a10 + a11 * r + a12 * r ^ 2 + a13 * r ^ 3 + a14 * r ^ 4) / (1 + b11 * r)
  have hinterp : S41Interp a01 a02 a03 b01 a10 a11 a12 b11 = radialKernel p₀ p₁ :=
    funext (S41Interp_def _ _ _ _ _ _ _ _)
  rw [hinterp] at hc1
  have hdiff := hc1.differentiable one_ne_zero
  have hdp0_0 : HasDerivAt p₀ (a01 - b01) 0 := by
    convert hasDerivAt_poly4_div_linear 1 a01 a02 a03 a04 b01 0 (by norm_num) using 1
    ring
  have hb01_eq : b01 = a01 := by
    have h0 := radialKernel_deriv_zero_eq_zero (hdiff 0) hdp0_0
    linarith
  have ha01 : 1 + a01 ≠ 0 := hb01_eq ▸ hb01
  have h01 : p₀ 1 = p₁ 1 := by
    dsimp [p₀, p₁, a04, a13, a14]
    have hnum0 : 1 + a01 * 1 + a02 * 1 ^ 2 + a03 * 1 ^ 3 +
        (-1 - a01 - a02 - a03) * 1 ^ 4 = 0 := by ring
    have hnum1 : a10 + a11 * 1 + a12 * 1 ^ 2 +
        (-(15 / 8) * a10 - (7 / 4) * a11 - (3 / 2) * a12) * 1 ^ 3 +
        ((7 / 8) * a10 + (3 / 4) * a11 + (1 / 2) * a12) * 1 ^ 4 = 0 := by ring
    rw [hnum0, hnum1, zero_div, zero_div]
  have h12 : p₁ 2 = 0 := by
    dsimp [p₁, a13, a14]
    have hnum2 : a10 + a11 * 2 + a12 * 2 ^ 2 +
        (-(15 / 8) * a10 - (7 / 4) * a11 - (3 / 2) * a12) * 2 ^ 3 +
        ((7 / 8) * a10 + (3 / 4) * a11 + (1 / 2) * a12) * 2 ^ 4 = 0 := by ring
    rw [hnum2, zero_div]
  have hdp0_1 : HasDerivAt p₀ (-(4 + 3 * a01 + 2 * a02 + a03) / (1 + b01)) 1 := by
    convert hasDerivAt_poly4_div_linear 1 a01 a02 a03 a04 b01 1 (by simpa using hb01) using 1
    dsimp [a04]
    field_simp [hb01]
    ring
  have hdp1_1 : HasDerivAt p₁ (-(17 * a10 + 10 * a11 + 4 * a12) / (8 * (1 + b11))) 1 := by
    convert hasDerivAt_poly4_div_linear a10 a11 a12 a13 a14 b11 1 (by simpa using hb11) using 1
    dsimp [a13, a14]
    field_simp [hb11]
    ring
  have hdp1_2 : HasDerivAt p₁ ((11 * a10 + 8 * a11 + 4 * a12) / (2 * (1 + 2 * b11))) 2 := by
    have h2' : 1 + b11 * 2 ≠ 0 := by rw [mul_comm]; exact hb11_2
    convert hasDerivAt_poly4_div_linear a10 a11 a12 a13 a14 b11 2 h2' using 1
    dsimp [a13, a14]
    field_simp [h2', hb11_2]
    ring
  have hcond2 : 11 * a10 + 8 * a11 + 4 * a12 = 0 := by
    have h2 := radialKernel_deriv_two_eq_zero (hdiff 2) h12 hdp1_2
    have hdiv : (11 * a10 + 8 * a11 + 4 * a12) / (2 * (1 + 2 * b11)) = 0 := h2
    exact (div_eq_zero_iff.mp hdiv).resolve_right (mul_ne_zero (by norm_num) hb11_2)
  have hcond1 : (4 + 3 * a01 + 2 * a02 + a03) * (1 + b11) =
      ((1 + a01) / 8) * (17 * a10 + 10 * a11 + 4 * a12) := by
    have heq := radialKernel_deriv_one_eq (hdiff 1) h01 hdp0_1 hdp1_1
    rw [hb01_eq] at heq
    field_simp [ha01, hb11] at heq
    linarith
  refine ⟨hb01_eq, ha01, hcond2, hcond1, ?_⟩
  by_cases hD : 4 + 3 * a01 + 2 * a02 + a03 = 0
  · left
    have ha03 : a03 = -4 - 3 * a01 - 2 * a02 := by linarith
    have hmul : ((1 + a01) / 8) * (17 * a10 + 10 * a11 + 4 * a12) = 0 := by
      rw [← hcond1, hD, zero_mul]
    have h17 : 17 * a10 + 10 * a11 + 4 * a12 = 0 :=
      (mul_eq_zero.mp hmul).resolve_left (div_ne_zero ha01 (by norm_num))
    have ha11 : a11 = -3 * a10 := by linarith
    have ha12 : a12 = (13 / 4) * a10 := by linarith
    refine ⟨hD, ha03, ha11, ha12, ?_⟩
    rw [hinterp]
    ext t
    rw [S41Branch1_def]
    congr 1
    · ext r; dsimp [p₀, a04]; rw [hb01_eq, ha03]; congr 1; ring
    · ext r; dsimp [p₁, a13, a14]; rw [ha11, ha12, ← div_div]; congr 1; ring
  · right
    have ha12 : a12 = (-11 * a10 - 8 * a11) / 4 := by linarith
    have hb11_eq : b11 = branch2B11 a01 a02 a03 a10 a11 := by
      rw [branch2B11_def, branch2Denom_def]
      have hlin : (4 + 3 * a01 + 2 * a02 + a03) * (1 + b11) =
          (1 + a01) * (3 * a10 + a11) / 4 := by
        rw [hcond1, ha12]
        ring
      rw [eq_div_iff (mul_ne_zero (by norm_num) hD)]
      linear_combination 4 * hlin
    refine ⟨hD, ha12, hb11_eq, ?_⟩
    rw [hinterp]
    ext t
    rw [S41Branch2_def]
    congr 1
    · ext r; dsimp [p₀, a04]; rw [hb01_eq]; congr 1; ring
    · ext r; dsimp [p₁, a13, a14]; rw [ha12, hb11_eq, ← div_div]; congr 1; ring

private lemma s41Branch1_contDiff_one_and_deriv_one {a01 a02 a10 b11 : ℝ}
    (hd₀ : ∀ r ∈ Icc (0 : ℝ) 1, 1 + a01 * r ≠ 0)
    (hd₁ : ∀ r ∈ Icc (1 : ℝ) 2, 1 + b11 * r ≠ 0) :
    ContDiff ℝ 1 (S41Branch1 a01 a02 a10 b11) ∧ deriv (S41Branch1 a01 a02 a10 b11) 1 = 0 := by
  let p₀ : ℝ → ℝ :=
    fun r ↦ (1 - r) ^ 2 * (1 + (2 + a01) * r + (3 + 2 * a01 + a02) * r ^ 2) / (1 + a01 * r)
  let p₁ : ℝ → ℝ := fun r ↦ a10 * (1 - r) ^ 2 * (2 - r) ^ 2 / (4 * (1 + b11 * r))
  let d₀ : ℝ → ℝ := fun r ↦ r * (1 - r) * (2 * a02 + (a01 * a02 - 9 * a01 - 4 * a02 - 12) * r +
    (-6 * a01 ^ 2 - 3 * a01 * a02 - 9 * a01) * r ^ 2) / (1 + a01 * r) ^ 2
  let c1₁ : ℝ := -3 * a10
  let c2₁ : ℝ := (13 / 4) * a10
  let c3₁ : ℝ := -(3 / 2) * a10
  let c4₁ : ℝ := (1 / 4) * a10
  let d₁ : ℝ → ℝ := fun r ↦
    ((c1₁ + 2 * c2₁ * r + 3 * c3₁ * r ^ 2 + 4 * c4₁ * r ^ 3) * (1 + b11 * r) -
      (a10 + c1₁ * r + c2₁ * r ^ 2 + c3₁ * r ^ 3 + c4₁ * r ^ 4) * b11) / (1 + b11 * r) ^ 2
  have hp₀ : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt p₀ (d₀ r) r := fun r hr ↦ by
    have hfn : p₀ = fun x ↦ (1 + a01 * x + a02 * x ^ 2 + (-4 - 3 * a01 - 2 * a02) * x ^ 3 +
        (3 + 2 * a01 + a02) * x ^ 4) / (1 + a01 * x) := by
      ext x; dsimp [p₀]; congr 1; ring
    rw [hfn]
    convert hasDerivAt_poly4_div_linear 1 a01 a02 (-4 - 3 * a01 - 2 * a02)
      (3 + 2 * a01 + a02) a01 r (hd₀ r hr) using 1
    dsimp [d₀]; congr 1; ring
  have hp₁ : ∀ r ∈ Icc (1 : ℝ) 2, HasDerivAt p₁ (d₁ r) r := fun r hr ↦ by
    have hfn : p₁ = fun x ↦ (a10 + c1₁ * x + c2₁ * x ^ 2 + c3₁ * x ^ 3 + c4₁ * x ^ 4) /
        (1 + b11 * x) := by
      ext x; dsimp [p₁, c1₁, c2₁, c3₁, c4₁]
      by_cases hb : 1 + b11 * x = 0
      · simp [hb]
      · field_simp [hb]; ring
    rw [hfn]
    exact hasDerivAt_poly4_div_linear a10 c1₁ c2₁ c3₁ c4₁ b11 r (hd₁ r hr)
  have hd0c : ContinuousOn d₀ (Icc 0 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦ pow_ne_zero 2 (hd₀ r hr)
  have hd1c : ContinuousOn d₁ (Icc 1 2) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦ pow_ne_zero 2 (hd₁ r hr)
  have h01 : p₀ 1 = p₁ 1 := by dsimp [p₀, p₁]; ring
  have h12 : p₁ 2 = 0 := by dsimp [p₁]; ring
  have hd0 : d₀ 0 = 0 := by dsimp [d₀]; ring
  have hd1 : d₀ 1 = d₁ 1 := by dsimp [d₀, d₁, c1₁, c2₁, c3₁, c4₁]; ring
  have hd2 : d₁ 2 = 0 := by dsimp [d₁, c1₁, c2₁, c3₁, c4₁]; ring
  rw [show S41Branch1 a01 a02 a10 b11 = radialKernel p₀ p₁ from funext (S41Branch1_def _ _ _ _)]
  refine ⟨contDiff_one_radialKernel hp₀ hp₁ hd0c hd1c h01 h12 hd0 hd1 hd2, ?_⟩
  rw [deriv_radialKernel hp₀ hp₁ h01 h12 hd0 hd1 hd2 1, radialDeriv_one]
  dsimp [d₁, c1₁, c2₁, c3₁, c4₁]; ring

/-- Global $C^1(\mathbb{R})$ sufficiency for `S41Branch1` whenever the denominators `1 + a01 * r`
on $[0, 1]$ and `1 + b11 * r` on $[1, 2]$ never vanish. -/
theorem contDiff_one_S41Branch1 {a01 a02 a10 b11 : ℝ}
    (hd₀ : ∀ r ∈ Icc (0 : ℝ) 1, 1 + a01 * r ≠ 0)
    (hd₁ : ∀ r ∈ Icc (1 : ℝ) 2, 1 + b11 * r ≠ 0) :
    ContDiff ℝ 1 (S41Branch1 a01 a02 a10 b11) :=
  (s41Branch1_contDiff_one_and_deriv_one hd₀ hd₁).1

/-- First derivative of `S41Branch1 a01 a02 a10 b11` at $t = 1$ equals `0` whenever the
denominators never vanish on $[0, 1]$ and $[1, 2]$ (line 844 of the source). -/
theorem deriv_S41Branch1_one {a01 a02 a10 b11 : ℝ}
    (hd₀ : ∀ r ∈ Icc (0 : ℝ) 1, 1 + a01 * r ≠ 0)
    (hd₁ : ∀ r ∈ Icc (1 : ℝ) 2, 1 + b11 * r ≠ 0) :
    deriv (S41Branch1 a01 a02 a10 b11) 1 = 0 :=
  (s41Branch1_contDiff_one_and_deriv_one hd₀ hd₁).2

private lemma s41Branch2_contDiff_one_and_deriv_one {a01 a02 a03 a10 a11 : ℝ}
    (hD : branch2Denom a01 a02 a03 ≠ 0)
    (hd₀ : ∀ r ∈ Icc (0 : ℝ) 1, 1 + a01 * r ≠ 0)
    (hd₁ : ∀ r ∈ Icc (1 : ℝ) 2, 1 + branch2B11 a01 a02 a03 a10 a11 * r ≠ 0) :
    ContDiff ℝ 1 (S41Branch2 a01 a02 a03 a10 a11) ∧
      deriv (S41Branch2 a01 a02 a03 a10 a11) 1 =
        -(4 + 3 * a01 + 2 * a02 + a03) / (1 + a01) := by
  let b11 : ℝ := branch2B11 a01 a02 a03 a10 a11
  let c4₀ : ℝ := -1 - a01 - a02 - a03
  let c2₁ : ℝ := (-11 * a10 - 8 * a11) / 4
  let c3₁ : ℝ := (9 * a10 + 5 * a11) / 4
  let c4₁ : ℝ := (-2 * a10 - a11) / 4
  let p₀ : ℝ → ℝ := fun r ↦ (1 + a01 * r + a02 * r ^ 2 + a03 * r ^ 3 + c4₀ * r ^ 4) /
    (1 + a01 * r)
  let p₁ : ℝ → ℝ := fun r ↦ (a10 + a11 * r + c2₁ * r ^ 2 + c3₁ * r ^ 3 + c4₁ * r ^ 4) /
    (1 + b11 * r)
  let d₀ : ℝ → ℝ := fun r ↦
    ((a01 + 2 * a02 * r + 3 * a03 * r ^ 2 + 4 * c4₀ * r ^ 3) * (1 + a01 * r) -
      (1 + a01 * r + a02 * r ^ 2 + a03 * r ^ 3 + c4₀ * r ^ 4) * a01) / (1 + a01 * r) ^ 2
  let d₁ : ℝ → ℝ := fun r ↦
    ((a11 + 2 * c2₁ * r + 3 * c3₁ * r ^ 2 + 4 * c4₁ * r ^ 3) * (1 + b11 * r) -
      (a10 + a11 * r + c2₁ * r ^ 2 + c3₁ * r ^ 3 + c4₁ * r ^ 4) * b11) / (1 + b11 * r) ^ 2
  have hS41 : S41Branch2 a01 a02 a03 a10 a11 = radialKernel p₀ p₁ := by
    ext t
    rw [S41Branch2_def]
    congr 1
    · ext r; dsimp [p₀, c4₀]; congr 1; ring
    · ext r; dsimp [p₁, c2₁, c3₁, c4₁, b11]
      by_cases hb : 1 + branch2B11 a01 a02 a03 a10 a11 * r = 0
      · simp [hb]
      · field_simp [hb]; ring
  have hp₀ : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt p₀ (d₀ r) r := fun r hr ↦
    hasDerivAt_poly4_div_linear 1 a01 a02 a03 c4₀ a01 r (hd₀ r hr)
  have hp₁ : ∀ r ∈ Icc (1 : ℝ) 2, HasDerivAt p₁ (d₁ r) r := fun r hr ↦
    hasDerivAt_poly4_div_linear a10 a11 c2₁ c3₁ c4₁ b11 r (hd₁ r hr)
  have hd0c : ContinuousOn d₀ (Icc 0 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦ pow_ne_zero 2 (hd₀ r hr)
  have hd1c : ContinuousOn d₁ (Icc 1 2) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦ pow_ne_zero 2 (hd₁ r hr)
  have ha01 : 1 + a01 ≠ 0 := by simpa using hd₀ 1 ⟨zero_le_one, le_rfl⟩
  have hb11 : 1 + b11 ≠ 0 := by simpa using hd₁ 1 ⟨le_rfl, by norm_num⟩
  have h01 : p₀ 1 = p₁ 1 := by dsimp [p₀, p₁, c4₀, c2₁, c3₁, c4₁]; ring
  have h12 : p₁ 2 = 0 := by dsimp [p₁, c2₁, c3₁, c4₁]; ring
  have hd0 : d₀ 0 = 0 := by dsimp [d₀]; ring
  have hrel : 4 * (4 + 3 * a01 + 2 * a02 + a03) * (1 + b11) =
      (1 + a01) * (3 * a10 + a11) := by
    dsimp only [b11]
    rw [branch2B11_def, branch2Denom_def]
    rw [branch2Denom_def] at hD
    field_simp [hD]
    ring
  have hd0_val : d₀ 1 = -(4 + 3 * a01 + 2 * a02 + a03) / (1 + a01) := by
    dsimp [d₀, c4₀]
    field_simp [ha01]
    ring
  have hd1_val : d₁ 1 = -(4 + 3 * a01 + 2 * a02 + a03) / (1 + a01) := by
    dsimp [d₁, c2₁, c3₁, c4₁]
    simp only [one_pow, mul_one]
    rw [div_eq_div_iff (pow_ne_zero 2 hb11) ha01]
    linear_combination ((1 + b11) / 4) * hrel
  have hd1 : d₀ 1 = d₁ 1 := hd0_val.trans hd1_val.symm
  have hd2 : d₁ 2 = 0 := by dsimp [d₁, c2₁, c3₁, c4₁]; ring
  rw [hS41]
  refine ⟨contDiff_one_radialKernel hp₀ hp₁ hd0c hd1c h01 h12 hd0 hd1 hd2, ?_⟩
  rw [deriv_radialKernel hp₀ hp₁ h01 h12 hd0 hd1 hd2 1, radialDeriv_one]
  exact hd1_val

/-- Global $C^1(\mathbb{R})$ sufficiency for `S41Branch2` whenever `branch2Denom ≠ 0` and the
denominators on $[0, 1]$ and $[1, 2]$ never vanish. -/
theorem contDiff_one_S41Branch2 {a01 a02 a03 a10 a11 : ℝ}
    (hD : branch2Denom a01 a02 a03 ≠ 0)
    (hd₀ : ∀ r ∈ Icc (0 : ℝ) 1, 1 + a01 * r ≠ 0)
    (hd₁ : ∀ r ∈ Icc (1 : ℝ) 2, 1 + branch2B11 a01 a02 a03 a10 a11 * r ≠ 0) :
    ContDiff ℝ 1 (S41Branch2 a01 a02 a03 a10 a11) :=
  (s41Branch2_contDiff_one_and_deriv_one hD hd₀ hd₁).1

/-- First derivative of `S41Branch2 a01 a02 a03 a10 a11` at $t = 1$ equals
`-(4 + 3 * a01 + 2 * a02 + a03) / (1 + a01)` (line 949 of the source). -/
theorem deriv_S41Branch2_one {a01 a02 a03 a10 a11 : ℝ}
    (hD : branch2Denom a01 a02 a03 ≠ 0)
    (hd₀ : ∀ r ∈ Icc (0 : ℝ) 1, 1 + a01 * r ≠ 0)
    (hd₁ : ∀ r ∈ Icc (1 : ℝ) 2, 1 + branch2B11 a01 a02 a03 a10 a11 * r ≠ 0) :
    deriv (S41Branch2 a01 a02 a03 a10 a11) 1 =
      -(4 + 3 * a01 + 2 * a02 + a03) / (1 + a01) :=
  (s41Branch2_contDiff_one_and_deriv_one hD hd₀ hd₁).2

/-! ### 3. Partition of Unity Classification for Branch 1 -/

private lemma branch1_pu_identity (a01 a02 a10 b11 t : ℝ) :
    let d1 := 1 + a01 * t
    let d2 := 1 + a01 * (1 - t)
    let d3 := 1 + b11 * (1 + t)
    let d4 := 1 + b11 * (2 - t)
    let n0 := fun r ↦ (1 - r) ^ 2 * (1 + (2 + a01) * r + (3 + 2 * a01 + a02) * r ^ 2)
    let n1 := fun r ↦ a10 * (1 - r) ^ 2 * (2 - r) ^ 2
    n1 (t + 1) * d1 * d2 * d4 + n1 (2 - t) * d1 * d2 * d3 +
        4 * n0 t * d2 * d3 * d4 + 4 * n0 (1 - t) * d1 * d3 * d4 -
        4 * d1 * d2 * d3 * d4 =
      t ^ 2 * (1 - t) ^ 2 *
        ((4 * (3 + a02) * (a01 + 2) * (b11 + 1) * (2 * b11 + 1) +
            a10 * (1 + a01) * (3 * b11 + 2)) +
          (4 * (3 + a02) * (a01 + 2) * b11 ^ 2 +
            a10 * a01 ^ 2 * (3 * b11 + 2)) * t * (1 - t)) := by
  ring

/-- Algebraic 4-branch classification of the Branch 1 partition-of-unity coefficient system
when `a01 + 2 ≠ 0`: Solution 1 (`S41_1`), Solution 2 (`S41_2`), the polynomial spline
(`a02 = -3 ∧ a10 = 0`), or the singular branch (`a02 = -3 ∧ b11 = -2 / 3`). -/
theorem S41Branch1_pu_algebraic_branches {a01 a02 a10 b11 : ℝ}
    (ha2 : a01 + 2 ≠ 0)
    (hA : 4 * (3 + a02) * (a01 + 2) * (b11 + 1) * (2 * b11 + 1) +
      a10 * (1 + a01) * (3 * b11 + 2) = 0)
    (hB : 4 * (3 + a02) * (a01 + 2) * b11 ^ 2 + a10 * a01 ^ 2 * (3 * b11 + 2) = 0) :
    (1 + 2 * a01 ≠ 0 ∧ a10 = -4 * (3 + a02) / (1 + 2 * a01) ∧ b11 = -a01 / (1 + 2 * a01)) ∨
      (1 - a01 ≠ 0 ∧ a10 = -4 * (3 + a02) / (1 - a01) ∧ b11 = a01 / (1 - a01)) ∨
      (a02 = -3 ∧ a10 = 0) ∨ (a02 = -3 ∧ b11 = -2 / 3) := by
  have heq : 4 * (a01 + 2) * (3 + a02) * ((1 + 2 * a01) * b11 + a01) *
      ((1 - a01) * b11 - a01) = 0 := by
    linear_combination (1 + a01) * hB - a01 ^ 2 * hA
  rcases mul_eq_zero.mp heq with hleft | hfac2
  · rcases mul_eq_zero.mp hleft with hleft2 | hfac1
    · have ha02 : a02 = -3 := by
        have h3 : 3 + a02 = 0 :=
          (mul_eq_zero.mp hleft2).resolve_left (mul_ne_zero (by norm_num) ha2)
        linarith
      have hprod : a10 * (3 * b11 + 2) = 0 := by
        rw [ha02] at hA hB
        linear_combination hB - (a01 - 1) * hA
      rcases mul_eq_zero.mp hprod with ha10 | hb3
      · right; right; left; exact ⟨ha02, ha10⟩
      · right; right; right; exact ⟨ha02, by linarith⟩
    · have hden1 : 1 + 2 * a01 ≠ 0 := by
        intro h0
        have ha : a01 = -1 / 2 := by linarith
        rw [h0, zero_mul, zero_add, ha] at hfac1
        norm_num at hfac1
      have hb11 : b11 = -a01 / (1 + 2 * a01) :=
        (eq_div_iff hden1).mpr (by linear_combination hfac1)
      have ha10 : a10 = -4 * (3 + a02) / (1 + 2 * a01) := by
        have hA' : (1 + a01) * (a01 + 2) * ((1 + 2 * a01) * a10 + 4 * (3 + a02)) = 0 := by
          linear_combination (1 + 2 * a01) ^ 2 * hA -
            (16 * a01 ^ 2 * a02 * b11 + 16 * a01 ^ 2 * a02 + 6 * a01 ^ 2 * a10 +
              48 * a01 ^ 2 * b11 + 48 * a01 ^ 2 + 40 * a01 * a02 * b11 + 44 * a01 * a02 +
              9 * a01 * a10 + 120 * a01 * b11 + 132 * a01 + 16 * a02 * b11 + 24 * a02 +
              3 * a10 + 48 * b11 + 72) * hfac1
        have hB' : a01 ^ 2 * (a01 + 2) * ((1 + 2 * a01) * a10 + 4 * (3 + a02)) = 0 := by
          linear_combination (1 + 2 * a01) ^ 2 * hB -
            (6 * a01 ^ 3 * a10 + 8 * a01 ^ 2 * a02 * b11 - 4 * a01 ^ 2 * a02 +
              3 * a01 ^ 2 * a10 + 24 * a01 ^ 2 * b11 - 12 * a01 ^ 2 + 20 * a01 * a02 * b11 -
              8 * a01 * a02 + 60 * a01 * b11 - 24 * a01 + 8 * a02 * b11 + 24 * b11) * hfac1
        have hfac : (a01 + 2) * ((1 + 2 * a01) * a10 + 4 * (3 + a02)) = 0 := by
          linear_combination hB' - (a01 - 1) * hA'
        have hlin : (1 + 2 * a01) * a10 + 4 * (3 + a02) = 0 :=
          (mul_eq_zero.mp hfac).resolve_left ha2
        exact (eq_div_iff hden1).mpr (by linear_combination hlin)
      left; exact ⟨hden1, ha10, hb11⟩
  · have hden2 : 1 - a01 ≠ 0 := by
      intro h0
      have ha : a01 = 1 := by linarith
      rw [h0, zero_mul, zero_sub, ha] at hfac2
      norm_num at hfac2
    have hb11 : b11 = a01 / (1 - a01) :=
      (eq_div_iff hden2).mpr (by linear_combination hfac2)
    have ha10 : a10 = -4 * (3 + a02) / (1 - a01) := by
      have hA' : (1 + a01) * (a01 + 2) * ((1 - a01) * a10 + 4 * (3 + a02)) = 0 := by
        linear_combination (1 - a01) ^ 2 * hA -
          (-8 * a01 ^ 2 * a02 * b11 - 4 * a01 ^ 2 * a02 - 3 * a01 ^ 2 * a10 -
            24 * a01 ^ 2 * b11 - 12 * a01 ^ 2 - 8 * a01 * a02 * b11 + 4 * a01 * a02 -
            24 * a01 * b11 + 12 * a01 + 16 * a02 * b11 + 24 * a02 + 3 * a10 + 48 * b11 + 72) *
            hfac2
      have hB' : a01 ^ 2 * (a01 + 2) * ((1 - a01) * a10 + 4 * (3 + a02)) = 0 := by
        linear_combination (1 - a01) ^ 2 * hB -
          (-3 * a01 ^ 3 * a10 - 4 * a01 ^ 2 * a02 * b11 + 4 * a01 ^ 2 * a02 +
            3 * a01 ^ 2 * a10 - 12 * a01 ^ 2 * b11 + 12 * a01 ^ 2 - 4 * a01 * a02 * b11 +
            8 * a01 * a02 - 12 * a01 * b11 + 24 * a01 + 8 * a02 * b11 + 24 * b11) * hfac2
      have hfac : (a01 + 2) * ((1 - a01) * a10 + 4 * (3 + a02)) = 0 := by
        linear_combination hB' - (a01 - 1) * hA'
      have hlin : (1 - a01) * a10 + 4 * (3 + a02) = 0 :=
        (mul_eq_zero.mp hfac).resolve_left ha2
      exact (eq_div_iff hden2).mpr (by linear_combination hlin)
    right; left; exact ⟨hden2, ha10, hb11⟩

/-- Complete partition-of-unity classification for `S41Branch1`: if the denominators
`1 + a01 * r` on `[0, 1)` and `1 + b11 * r` on `[1, 2)` never vanish and
`HasPartitionOfUnity (S41Branch1 ...)`, then the singular algebraic branch `b11 = -2 / 3` is
excluded at $r = 3/2 \in [1, 2)$, leaving only Solution 1 (`S41_1`), Solution 2 (`S41_2`), or
the trivial cubic spline (`a02 = -3 ∧ a10 = 0`). -/
theorem S41Branch1_partition_branches {a01 a02 a10 b11 : ℝ}
    (ha : ∀ r ∈ Ico (0 : ℝ) 1, 1 + a01 * r ≠ 0)
    (hb : ∀ r ∈ Ico (1 : ℝ) 2, 1 + b11 * r ≠ 0)
    (hpu : HasPartitionOfUnity (S41Branch1 a01 a02 a10 b11)) :
    (1 + 2 * a01 ≠ 0 ∧ a10 = -4 * (3 + a02) / (1 + 2 * a01) ∧ b11 = -a01 / (1 + 2 * a01)) ∨
      (1 - a01 ≠ 0 ∧ a10 = -4 * (3 + a02) / (1 - a01) ∧ b11 = a01 / (1 - a01)) ∨
      (a02 = -3 ∧ a10 = 0) := by
  have ha2 : a01 + 2 ≠ 0 := by
    have hhalf := ha (1 / 2) ⟨by norm_num, by norm_num⟩
    intro h0
    apply hhalf
    linarith
  have hb32 : b11 ≠ -2 / 3 := by
    have h32 := hb (3 / 2) ⟨by norm_num, by norm_num⟩
    intro h0
    apply h32
    linarith
  rw [hasPartitionOfUnity_def] at hpu
  let p₀ : ℝ → ℝ :=
    fun r ↦ (1 - r) ^ 2 * (1 + (2 + a01) * r + (3 + 2 * a01 + a02) * r ^ 2) / (1 + a01 * r)
  let p₁ : ℝ → ℝ := fun r ↦ a10 * (1 - r) ^ 2 * (2 - r) ^ 2 / (4 * (1 + b11 * r))
  have hbr : S41Branch1 a01 a02 a10 b11 = radialKernel p₀ p₁ :=
    funext (S41Branch1_def _ _ _ _)
  let A : ℝ := 4 * (3 + a02) * (a01 + 2) * (b11 + 1) * (2 * b11 + 1) +
    a10 * (1 + a01) * (3 * b11 + 2)
  let B : ℝ := 4 * (3 + a02) * (a01 + 2) * b11 ^ 2 + a10 * a01 ^ 2 * (3 * b11 + 2)
  have hN : ∀ t ∈ Ioo (0 : ℝ) 1,
      t ^ 2 * (1 - t) ^ 2 * (A + B * t * (1 - t)) = 0 := by
    intro t ht
    have hfl : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨ht.1.le, ht.2⟩
    have hs1 := hasSum_int_sub_of_support_two (g := radialKernel p₀ p₁)
      (fun r hr ↦ radialKernel_eq_zero_of_two_le p₀ p₁ hr) t
    rw [hfl, Int.cast_zero, sub_zero] at hs1
    have hsum1 : ∑ m ∈ Finset.Icc (-1 : ℤ) 2, radialKernel p₀ p₁ (t - (m : ℝ)) = 1 := by
      have hput := hpu t
      rw [hbr] at hput
      exact (hput.unique hs1).symm
    have hp01 : p₀ 1 = p₁ 1 := by dsimp [p₀, p₁]; ring
    have hp12 : p₁ 2 = 0 := by dsimp [p₁]; ring
    have hmom := radialKernel_moment_eq hp01 hp12 0 ht.1.le ht.2.le
    simp only [pow_zero, one_mul] at hmom
    rw [hmom] at hsum1
    have hd1 : 1 + a01 * t ≠ 0 := ha t ⟨ht.1.le, ht.2⟩
    have hd2 : 1 + a01 * (1 - t) ≠ 0 := ha (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hd3 : 1 + b11 * (1 + t) ≠ 0 := hb (1 + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hd3' : 1 + b11 * (t + 1) ≠ 0 := by rw [add_comm t 1]; exact hd3
    have hd4 : 1 + b11 * (2 - t) ≠ 0 := hb (2 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [← branch1_pu_identity a01 a02 a10 b11 t]
    dsimp [p₀, p₁] at hsum1
    let D : ℝ := 4 * (1 + a01 * t) * (1 + a01 * (1 - t)) *
      (1 + b11 * (t + 1)) * (1 + b11 * (2 - t))
    have ht1 : a10 * (1 - (t + 1)) ^ 2 * (2 - (t + 1)) ^ 2 /
        (4 * (1 + b11 * (t + 1))) * D =
        a10 * (1 - (t + 1)) ^ 2 * (2 - (t + 1)) ^ 2 *
          (1 + a01 * t) * (1 + a01 * (1 - t)) * (1 + b11 * (2 - t)) := by
      dsimp [D]
      rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero (by norm_num) hd3')]
      ring
    have ht2 : (1 - t) ^ 2 * (1 + (2 + a01) * t + (3 + 2 * a01 + a02) * t ^ 2) /
        (1 + a01 * t) * D =
        4 * ((1 - t) ^ 2 * (1 + (2 + a01) * t + (3 + 2 * a01 + a02) * t ^ 2)) *
          (1 + a01 * (1 - t)) * (1 + b11 * (t + 1)) * (1 + b11 * (2 - t)) := by
      dsimp [D]
      rw [div_mul_eq_mul_div, div_eq_iff hd1]
      ring
    have ht3 : (1 - (1 - t)) ^ 2 * (1 + (2 + a01) * (1 - t) +
        (3 + 2 * a01 + a02) * (1 - t) ^ 2) / (1 + a01 * (1 - t)) * D =
        4 * ((1 - (1 - t)) ^ 2 * (1 + (2 + a01) * (1 - t) +
          (3 + 2 * a01 + a02) * (1 - t) ^ 2)) *
          (1 + a01 * t) * (1 + b11 * (t + 1)) * (1 + b11 * (2 - t)) := by
      dsimp [D]
      rw [div_mul_eq_mul_div, div_eq_iff hd2]
      ring
    have ht4 : a10 * (1 - (2 - t)) ^ 2 * (2 - (2 - t)) ^ 2 /
        (4 * (1 + b11 * (2 - t))) * D =
        a10 * (1 - (2 - t)) ^ 2 * (2 - (2 - t)) ^ 2 *
          (1 + a01 * t) * (1 + a01 * (1 - t)) * (1 + b11 * (t + 1)) := by
      dsimp [D]
      rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero (by norm_num) hd4)]
      ring
    have hmul : (a10 * (1 - (t + 1)) ^ 2 * (2 - (t + 1)) ^ 2 / (4 * (1 + b11 * (t + 1))) +
        (1 - t) ^ 2 * (1 + (2 + a01) * t + (3 + 2 * a01 + a02) * t ^ 2) / (1 + a01 * t) +
        (1 - (1 - t)) ^ 2 * (1 + (2 + a01) * (1 - t) + (3 + 2 * a01 + a02) * (1 - t) ^ 2) /
          (1 + a01 * (1 - t)) +
        a10 * (1 - (2 - t)) ^ 2 * (2 - (2 - t)) ^ 2 / (4 * (1 + b11 * (2 - t)))) * D = 1 * D :=
      congrArg (· * D) hsum1
    rw [add_mul, add_mul, add_mul, ht1, ht2, ht3, ht4, one_mul] at hmul
    linear_combination hmul
  have h12 : A + B / 4 = 0 := by
    have h := hN (1 / 2) ⟨by norm_num, by norm_num⟩
    linarith
  have h13 : A + 2 * B / 9 = 0 := by
    have h := hN (1 / 3) ⟨by norm_num, by norm_num⟩
    linarith
  have hA0 : A = 0 := by linarith
  have hB0 : B = 0 := by linarith
  rcases S41Branch1_pu_algebraic_branches ha2 hA0 hB0 with h1 | h2 | h3 | h4
  · left; exact h1
  · right; left; exact h2
  · right; right; exact h3
  · exfalso; exact hb32 h4.2

/-- The polynomial spline branch `a02 = -3, a10 = 0` of `S41Branch1` reduces to the
cubic interpolation kernel `S3 (-3)` whenever `1 + a01 * r ≠ 0` on `[0, 1)`. -/
theorem S41Branch1_spline_eq_S3 {a01 b11 : ℝ}
    (ha : ∀ r ∈ Ico (0 : ℝ) 1, 1 + a01 * r ≠ 0) :
    S41Branch1 a01 (-3) 0 b11 = S3 (-3) := by
  ext t
  rw [S41Branch1_def, S3_def]
  refine congr_fun (radialKernel_congr (fun r hr ↦ ?_) (fun r _ ↦ by ring)) t
  rw [div_eq_iff (ha r hr)]
  ring

private lemma div_cancel_factor {a b c d : ℝ} (x : ℝ) (hx : x ≠ 0)
    (ha : a = c * x) (hb : b = d * x) : a / b = c / d := by
  rw [ha, hb, mul_div_mul_right c d hx]

private lemma s41_pair_cancel {a01 a02 n1 d1 t : ℝ} (hd : 1 + a01 * t ≠ 0)
    (hn1 : n1 = t ^ 2 * (1 - t) ^ 2 * (3 + a02)) (hd1 : d1 = -(1 + a01 * t)) :
    (1 - t) ^ 2 * (1 + (2 + a01) * t + (3 + 2 * a01 + a02) * t ^ 2) / (1 + a01 * t) +
      n1 / d1 = (1 - t) ^ 2 * (1 + 2 * t) := by
  rw [hn1, hd1, div_neg, ← sub_eq_add_neg, ← sub_div, div_eq_iff hd]
  ring

private lemma s41_moment1_combine_1 {A B C D d1 d2 R : ℝ} (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0)
    (h : (A + C) * d1 + (B + D) * d2 = R) :
    A / d2 + B / d1 + C / d2 + D / d1 = R / (d1 * d2) := by
  rw [add_right_comm (A / d2) (B / d1), ← add_div, add_assoc, ← add_div,
    add_comm ((A + C) / d2), div_add_div _ _ hd1 hd2]
  congr 1; linear_combination h

/-- Refutation of approximation order `2` for a rational radial kernel with denominator
`1 + a01 * r` when `-1 < a01`, from the closed form of its first shift moment. -/
theorem not_hasApproxOrder_two_of_moment1 {a01 C : ℝ} (ha : -1 < a01)
    {p₀ p₁ : ℝ → ℝ} (hp00 : p₀ 0 = 1) (hp01 : p₀ 1 = p₁ 1)
    (hp11 : p₁ 1 = 0) (hp12 : p₁ 2 = 0)
    (hcont : Continuous (radialKernel p₀ p₁))
    (hmom1 : ∀ t : ℝ, 1 + a01 * t ≠ 0 → 1 + a01 * (1 - t) ≠ 0 →
      (t + 1) * p₁ (t + 1) + t * p₀ t + (t - 1) * p₀ (1 - t) + (t - 2) * p₁ (2 - t) =
        -t * (1 - t) * (2 * t - 1) * (a01 + 1 + C * t * (1 - t)) /
          ((1 + a01 * t) * (1 + a01 * (1 - t)))) :
    ¬ HasApproxOrder (radialKernel p₀ p₁) 2 := by
  intro hao
  have hm3 := moment_eq_zero_of_hasApproxOrder (k := 1) le_rfl hcont hp00 hp11 hao
    (t := 1 / 3) ⟨by norm_num, by norm_num⟩
  have hm4 := moment_eq_zero_of_hasApproxOrder (k := 1) le_rfl hcont hp00 hp11 hao
    (t := 1 / 4) ⟨by norm_num, by norm_num⟩
  rw [radialKernel_moment_eq hp01 hp12 1 (by norm_num) (by norm_num)] at hm3 hm4
  simp only [pow_one] at hm3 hm4
  have h3a : 1 + a01 * (1 / 3) ≠ 0 :=
    (one_add_mul_pos_of_neg_one_lt ha (by norm_num) (by norm_num)).ne'
  have h3b : 1 + a01 * (1 - 1 / 3) ≠ 0 :=
    (one_add_mul_pos_of_neg_one_lt ha (by norm_num) (by norm_num)).ne'
  have h4a : 1 + a01 * (1 / 4) ≠ 0 :=
    (one_add_mul_pos_of_neg_one_lt ha (by norm_num) (by norm_num)).ne'
  have h4b : 1 + a01 * (1 - 1 / 4) ≠ 0 :=
    (one_add_mul_pos_of_neg_one_lt ha (by norm_num) (by norm_num)).ne'
  rw [hmom1 (1 / 3) h3a h3b] at hm3
  rw [hmom1 (1 / 4) h4a h4b] at hm4
  have heq3 : a01 + 1 + C * (1 / 3) * (1 - 1 / 3) = 0 := by
    have hnum := (div_eq_zero_iff.mp hm3).resolve_right (mul_ne_zero h3a h3b)
    exact (mul_eq_zero.mp hnum).resolve_left (by norm_num)
  have heq4 : a01 + 1 + C * (1 / 4) * (1 - 1 / 4) = 0 := by
    have hnum := (div_eq_zero_iff.mp hm4).resolve_right (mul_ne_zero h4a h4b)
    exact (mul_eq_zero.mp hnum).resolve_left (by norm_num)
  linarith

private lemma s41Inner_hasDerivAt (a01 a02 r : ℝ) (hden : 1 + a01 * r ≠ 0) :
    HasDerivAt
      (fun x ↦ (1 - x) ^ 2 * (1 + (2 + a01) * x + (3 + 2 * a01 + a02) * x ^ 2) /
        (1 + a01 * x))
      (r * (1 - r) * (2 * a02 + (a01 * a02 - 9 * a01 - 4 * a02 - 12) * r +
        (-6 * a01 ^ 2 - 3 * a01 * a02 - 9 * a01) * r ^ 2) / (1 + a01 * r) ^ 2) r := by
  have hfn : (fun x : ℝ ↦ (1 - x) ^ 2 * (1 + (2 + a01) * x +
      (3 + 2 * a01 + a02) * x ^ 2) / (1 + a01 * x)) =
      fun x ↦ (1 + a01 * x + a02 * x ^ 2 + (-4 - 3 * a01 - 2 * a02) * x ^ 3 +
        (3 + 2 * a01 + a02) * x ^ 4) / (1 + a01 * x) := by
    ext x; congr 1; ring
  rw [hfn]
  convert hasDerivAt_poly4_div_linear 1 a01 a02 (-4 - 3 * a01 - 2 * a02)
    (3 + 2 * a01 + a02) a01 r hden using 1
  congr 1
  ring

private lemma s41Outer_hasDerivAt (a02 c0 c1 r : ℝ) (hden : c0 + c1 * r ≠ 0) :
    HasDerivAt
      (fun x ↦ (2 - x) ^ 2 * (1 - x) ^ 2 * (3 + a02) / (c0 + c1 * x))
      ((a02 + 3) * (r - 2) * (r - 1) *
        (4 * c0 * r - 6 * c0 + 3 * c1 * r ^ 2 - 3 * c1 * r - 2 * c1) /
        (c0 + c1 * r) ^ 2) r := by
  have hnum : HasDerivAt (fun x ↦ (2 - x) ^ 2 * (1 - x) ^ 2 * (3 + a02))
      ((a02 + 3) * (4 * r ^ 3 - 18 * r ^ 2 + 26 * r - 12)) r := by
    have hfn : (fun x : ℝ ↦ (2 - x) ^ 2 * (1 - x) ^ 2 * (3 + a02)) =
        fun x ↦ 4 * (3 + a02) + (-12 * (3 + a02)) * x + 13 * (3 + a02) * x ^ 2 +
          (-6 * (3 + a02)) * x ^ 3 + (3 + a02) * x ^ 4 := by
      ext x; ring
    rw [hfn]
    convert hasDerivAt_poly4 (4 * (3 + a02)) (-12 * (3 + a02)) (13 * (3 + a02))
      (-6 * (3 + a02)) (3 + a02) r using 1
    ring
  have hd : HasDerivAt (fun x ↦ c0 + c1 * x) c1 r := by
    simpa using ((hasDerivAt_id' r).const_mul c1).const_add c0
  convert hnum.div hd hden using 1
  congr 1
  ring

/-- Shared $C^1(\mathbb{R})$ regularity and zero derivative at `t = 1` for Branch 1 rational
kernels of the form `S41_1` and `S41_2` under denominator nonvanishing on $[0, 1]$ and $[1, 2]$. -/
theorem s41Family_contDiff_one_and_deriv_one (a01 a02 c0 c1 : ℝ)
    (hden0 : ∀ r ∈ Icc (0 : ℝ) 1, 1 + a01 * r ≠ 0)
    (hden1 : ∀ r ∈ Icc (1 : ℝ) 2, c0 + c1 * r ≠ 0) :
    ContDiff ℝ 1 (radialKernel
        (fun r ↦ (1 - r) ^ 2 * (1 + (2 + a01) * r + (3 + 2 * a01 + a02) * r ^ 2) /
          (1 + a01 * r))
        (fun r ↦ (2 - r) ^ 2 * (1 - r) ^ 2 * (3 + a02) / (c0 + c1 * r))) ∧
      deriv (radialKernel
        (fun r ↦ (1 - r) ^ 2 * (1 + (2 + a01) * r + (3 + 2 * a01 + a02) * r ^ 2) /
          (1 + a01 * r))
        (fun r ↦ (2 - r) ^ 2 * (1 - r) ^ 2 * (3 + a02) / (c0 + c1 * r))) 1 = 0 := by
  let d₀ : ℝ → ℝ := fun r ↦ r * (1 - r) * (2 * a02 + (a01 * a02 - 9 * a01 - 4 * a02 - 12) * r +
    (-6 * a01 ^ 2 - 3 * a01 * a02 - 9 * a01) * r ^ 2) / (1 + a01 * r) ^ 2
  let d₁ : ℝ → ℝ := fun r ↦ (a02 + 3) * (r - 2) * (r - 1) *
    (4 * c0 * r - 6 * c0 + 3 * c1 * r ^ 2 - 3 * c1 * r - 2 * c1) / (c0 + c1 * r) ^ 2
  have hp₀ : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt
      (fun x ↦ (1 - x) ^ 2 * (1 + (2 + a01) * x + (3 + 2 * a01 + a02) * x ^ 2) /
        (1 + a01 * x)) (d₀ r) r :=
    fun r hr ↦ s41Inner_hasDerivAt a01 a02 r (hden0 r hr)
  have hp₁ : ∀ r ∈ Icc (1 : ℝ) 2, HasDerivAt
      (fun x ↦ (2 - x) ^ 2 * (1 - x) ^ 2 * (3 + a02) / (c0 + c1 * x)) (d₁ r) r :=
    fun r hr ↦ s41Outer_hasDerivAt a02 c0 c1 r (hden1 r hr)
  have hd0c : ContinuousOn d₀ (Icc 0 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦ pow_ne_zero 2 (hden0 r hr)
  have hd1c : ContinuousOn d₁ (Icc 1 2) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦ pow_ne_zero 2 (hden1 r hr)
  have h01 : ((1 : ℝ) - 1) ^ 2 * (1 + (2 + a01) * 1 + (3 + 2 * a01 + a02) * 1 ^ 2) /
      (1 + a01 * 1) = (2 - 1) ^ 2 * (1 - 1) ^ 2 * (3 + a02) / (c0 + c1 * 1) := by ring
  have h12 : ((2 : ℝ) - 2) ^ 2 * (1 - 2) ^ 2 * (3 + a02) / (c0 + c1 * 2) = 0 := by ring
  have hd0 : d₀ 0 = 0 := by dsimp [d₀]; ring
  have hd1 : d₀ 1 = d₁ 1 := by dsimp [d₀, d₁]; ring
  have hd2 : d₁ 2 = 0 := by dsimp [d₁]; ring
  refine ⟨contDiff_one_radialKernel hp₀ hp₁ hd0c hd1c h01 h12 hd0 hd1 hd2, ?_⟩
  rw [deriv_radialKernel hp₀ hp₁ h01 h12 hd0 hd1 hd2 1, radialDeriv_one]
  dsimp [d₁]; ring

/-! ### 4. First Zero-Derivative Quartic/Linear Kernel ($S_{4/1}^1$) -/

/-- The first 2-parameter $C^1$ quartic/linear interpolation kernel $S_{4/1}^1(a_{01}, a_{02}, t)$
with zero derivative at $t = 1$ (equation (862) of the source). -/
noncomputable def S41_1 (a01 a02 t : ℝ) : ℝ :=
  radialKernel
    (fun r ↦ (1 - r) ^ 2 * (1 + (2 + a01) * r + (3 + 2 * a01 + a02) * r ^ 2) / (1 + a01 * r))
    (fun r ↦ (2 - r) ^ 2 * (1 - r) ^ 2 * (3 + a02) / (-1 - 2 * a01 + a01 * r)) t

/-- Definitional unfolding of `S41_1`. -/
theorem S41_1_def (a01 a02 t : ℝ) :
    S41_1 a01 a02 t =
      radialKernel
        (fun r ↦ (1 - r) ^ 2 * (1 + (2 + a01) * r +
          (3 + 2 * a01 + a02) * r ^ 2) / (1 + a01 * r))
        (fun r ↦ (2 - r) ^ 2 * (1 - r) ^ 2 * (3 + a02) / (-1 - 2 * a01 + a01 * r)) t :=
  by rfl

/-- Evenness of `S41_1`. -/
@[simp]
theorem S41_1_neg (a01 a02 t : ℝ) : S41_1 a01 a02 (-t) = S41_1 a01 a02 t := by
  simp [S41_1_def]

/-- Value of `S41_1` at `0`. -/
@[simp]
theorem S41_1_zero (a01 a02 : ℝ) : S41_1 a01 a02 0 = 1 := by
  simp [S41_1_def]

/-- Value of `S41_1` at `1`. -/
@[simp]
theorem S41_1_one (a01 a02 : ℝ) : S41_1 a01 a02 1 = 0 := by
  simp [S41_1_def]

/-- Value of `S41_1` at `2`. -/
@[simp]
theorem S41_1_two (a01 a02 : ℝ) : S41_1 a01 a02 2 = 0 := by
  simp [S41_1_def]

/-- Solution 1 of Branch 1 specializes `S41Branch1` to `S41_1`. -/
theorem S41Branch1_eq_S41_1 {a01 a02 a10 b11 : ℝ} (hden : 1 + 2 * a01 ≠ 0)
    (ha10 : a10 = -4 * (3 + a02) / (1 + 2 * a01)) (hb11 : b11 = -a01 / (1 + 2 * a01)) :
    S41Branch1 a01 a02 a10 b11 = S41_1 a01 a02 := by
  ext t
  rw [S41Branch1_def, S41_1_def]
  congr 1
  ext r
  rw [ha10, hb11]
  refine div_cancel_factor (-4 / (1 + 2 * a01)) (div_ne_zero (by norm_num) hden) (by ring) ?_
  calc 4 * (1 + -a01 / (1 + 2 * a01) * r)
      = 4 * ((1 + 2 * a01) / (1 + 2 * a01) + -a01 * r / (1 + 2 * a01)) := by
          rw [div_self hden, div_mul_eq_mul_div]
    _ = (-1 - 2 * a01 + a01 * r) * (-4 / (1 + 2 * a01)) := by
          rw [← add_div]; ring

/-- Cardinal $\mathrm{sinc}$ interpolation on $\mathbb{Z}$ holds for `S41_1`. -/
theorem hasSincInterp_S41_1 (a01 a02 : ℝ) : HasSincInterp (S41_1 a01 a02) := by
  rw [show S41_1 a01 a02 = _ from funext (S41_1_def a01 a02)]
  exact hasSincInterp_radialKernel (by norm_num) (by ring)

/-- Strict positivity of the inner denominator `1 + a01 * r` on $[0, 1]$ for `-1 < a01`. -/
theorem S41_1_inner_denom_pos {a01 r : ℝ} (ha : -1 < a01) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 < 1 + a01 * r :=
  one_add_mul_pos_of_neg_one_lt ha hr0 hr1

/-- Strict negativity of the outer denominator `-1 - 2 * a01 + a01 * r` on $[1, 2]$ for
`-1 < a01`. -/
theorem S41_1_outer_denom_neg {a01 r : ℝ} (ha : -1 < a01) (hr1 : 1 ≤ r) (hr2 : r ≤ 2) :
    -1 - 2 * a01 + a01 * r < 0 := by
  have h := one_add_mul_pos_of_neg_one_lt ha (by linarith : 0 ≤ 2 - r) (by linarith : 2 - r ≤ 1)
  linarith

/-- Global $C^1(\mathbb{R})$ regularity of `S41_1 a01 a02` for `-1 < a01`. -/
theorem contDiff_one_S41_1 {a01 : ℝ} (ha : -1 < a01) (a02 : ℝ) :
    ContDiff ℝ 1 (S41_1 a01 a02) := by
  rw [show S41_1 a01 a02 = _ from funext (S41_1_def a01 a02)]
  exact (s41Family_contDiff_one_and_deriv_one a01 a02 (-1 - 2 * a01) a01
    (fun r hr ↦ (S41_1_inner_denom_pos ha hr.1 hr.2).ne')
    (fun r hr ↦ (S41_1_outer_denom_neg ha hr.1 hr.2).ne)).1

/-- First derivative of `S41_1 a01 a02` at $t = 1$ equals `0` for `-1 < a01`. -/
theorem deriv_S41_1_one {a01 : ℝ} (ha : -1 < a01) (a02 : ℝ) :
    deriv (S41_1 a01 a02) 1 = 0 := by
  rw [show S41_1 a01 a02 = _ from funext (S41_1_def a01 a02)]
  exact (s41Family_contDiff_one_and_deriv_one a01 a02 (-1 - 2 * a01) a01
    (fun r hr ↦ (S41_1_inner_denom_pos ha hr.1 hr.2).ne')
    (fun r hr ↦ (S41_1_outer_denom_neg ha hr.1 hr.2).ne)).2

/-- `S41_1 a01 a02` satisfies the pointwise partition of unity property for `-1 < a01`. -/
theorem hasPartitionOfUnity_S41_1 {a01 : ℝ} (ha : -1 < a01) (a02 : ℝ) :
    HasPartitionOfUnity (S41_1 a01 a02) := by
  rw [show S41_1 a01 a02 = _ from funext (S41_1_def a01 a02)]
  refine hasPartitionOfUnity_radialKernel (by ring) (by ring) fun t ht ↦ ?_
  have hd1 : 1 + a01 * t ≠ 0 := (S41_1_inner_denom_pos ha ht.1 ht.2).ne'
  have hd2 : 1 + a01 * (1 - t) ≠ 0 :=
    (S41_1_inner_denom_pos ha (by linarith [ht.2]) (by linarith [ht.1])).ne'
  have hA := s41_pair_cancel (a02 := a02) hd1 (n1 := (2 - (2 - t)) ^ 2 *
    (1 - (2 - t)) ^ 2 * (3 + a02)) (d1 := -1 - 2 * a01 + a01 * (2 - t)) (by ring) (by ring)
  have hB := s41_pair_cancel (a02 := a02) hd2 (n1 := (2 - (t + 1)) ^ 2 *
    (1 - (t + 1)) ^ 2 * (3 + a02)) (d1 := -1 - 2 * a01 + a01 * (t + 1)) (by ring) (by ring)
  linear_combination hA + hB

/-- `S41_1 a01 a02` is integrable on $\mathbb{R}$ with $\int_{\mathbb{R}} S_{4/1}^1 = 1$
for `-1 < a01`. -/
theorem integrable_S41_1_and_integral_eq_one {a01 : ℝ} (ha : -1 < a01) (a02 : ℝ) :
    Integrable (S41_1 a01 a02) ∧ ∫ t : ℝ, S41_1 a01 a02 t = 1 :=
  integral_radialKernel_eq_one_of_partition (contDiff_one_S41_1 ha a02).continuous
    (hasPartitionOfUnity_S41_1 ha a02)

/-- For `-1 < a01`, `S41_1 a01 a02` cannot attain approximation order `2`. -/
theorem not_hasApproxOrder_two_S41_1 {a01 : ℝ} (ha : -1 < a01) (a02 : ℝ) :
    ¬ HasApproxOrder (S41_1 a01 a02) 2 := by
  have hcont := (contDiff_one_S41_1 ha a02).continuous
  rw [show S41_1 a01 a02 = _ from funext (S41_1_def a01 a02)] at hcont ⊢
  refine not_hasApproxOrder_two_of_moment1 (C := a01 * (a01 + 2 * a02 + 6)) ha
    (by norm_num) (by ring) (by ring) (by ring) hcont fun t hd1 hd2 ↦ ?_
  have hd3 : -1 - 2 * a01 + a01 * (t + 1) = -(1 + a01 * (1 - t)) := by ring
  have hd4 : -1 - 2 * a01 + a01 * (2 - t) = -(1 + a01 * t) := by ring
  rw [hd3, hd4]
  simp only [div_neg, mul_neg, ← mul_div_assoc, ← neg_div]
  exact s41_moment1_combine_1 hd1 hd2 (by ring)

/-- At $a_{01} = -1$, `S41_1 (-1) a02` degenerates to the cubic interpolation kernel `S3 a02`. -/
theorem S41_1_neg_one_eq_S3 (a02 : ℝ) : S41_1 (-1) a02 = S3 a02 := by
  ext t
  rw [S41_1_def, S3_def]
  refine congr_fun (radialKernel_congr (fun r hr ↦ ?_) (fun r hr ↦ ?_)) t
  · have hne : 1 - r ≠ 0 := by linarith [hr.2]
    have hden : 1 + (-1 : ℝ) * r = 1 - r := by ring
    rw [hden]
    field_simp [hne]
    ring
  · rcases hr.1.eq_or_lt with rfl | hgt
    · norm_num
    · have hne : 1 - r ≠ 0 := by linarith
      have hden : -1 - 2 * (-1 : ℝ) + (-1) * r = 1 - r := by ring
      rw [hden]
      field_simp [hne]

/-- At $a_{01} = -1, a_{02} = -5/2$, `S41_1 (-1) (-5 / 2)` attains approximation order `3`. -/
theorem hasApproxOrder_three_S41_1_neg_one : HasApproxOrder (S41_1 (-1) (-5 / 2)) 3 := by
  rw [S41_1_neg_one_eq_S3]
  exact hasApproxOrder_three_S3

/-- Characterization of approximation order `2` for `S41_1 a01 a02` on `-1 ≤ a01`: it holds
if and only if $a_{01} = -1$ and $a_{02} = -5/2$. -/
theorem hasApproxOrder_two_S41_1_iff {a01 : ℝ} (ha : -1 ≤ a01) (a02 : ℝ) :
    HasApproxOrder (S41_1 a01 a02) 2 ↔ a01 = -1 ∧ a02 = -5 / 2 := by
  rcases ha.eq_or_lt with rfl | hgt
  · rw [S41_1_neg_one_eq_S3, hasApproxOrder_two_S3_iff]
    simp
  · constructor
    · intro hao; exact False.elim (not_hasApproxOrder_two_S41_1 hgt a02 hao)
    · rintro ⟨h, _⟩; linarith

/-- Characterization of approximation order `3` for `S41_1 a01 a02` on `-1 ≤ a01`: it holds
if and only if $a_{01} = -1$ and $a_{02} = -5/2$ (`S3 (-5 / 2)`). -/
theorem hasApproxOrder_three_S41_1_iff {a01 : ℝ} (ha : -1 ≤ a01) (a02 : ℝ) :
    HasApproxOrder (S41_1 a01 a02) 3 ↔ a01 = -1 ∧ a02 = -5 / 2 := by
  rcases ha.eq_or_lt with rfl | hgt
  · rw [S41_1_neg_one_eq_S3, hasApproxOrder_three_S3_iff]
    simp
  · constructor
    · intro hao
      exact False.elim
        (not_hasApproxOrder_two_S41_1 hgt a02 (hasApproxOrder_mono (by norm_num) hao))
    · rintro ⟨h, _⟩; linarith

/-- Across the entire domain `-1 ≤ a01`, `S41_1 a01 a02` never attains approximation order `4`
(`3` is its highest achievable order). -/
theorem not_hasApproxOrder_four_S41_1 {a01 : ℝ} (ha : -1 ≤ a01) (a02 : ℝ) :
    ¬ HasApproxOrder (S41_1 a01 a02) 4 := by
  rcases ha.eq_or_lt with rfl | hgt
  · rw [S41_1_neg_one_eq_S3]
    exact not_hasApproxOrder_four_S3 a02
  · exact fun hao4 ↦
      not_hasApproxOrder_two_S41_1 hgt a02 (hasApproxOrder_mono (by norm_num) hao4)

end

end Papers.arxiv_2511_17232
