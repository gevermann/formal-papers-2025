module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Siebor and Svetlana Tlupova,
   "Localized evaluation and fast summation in the extrapolated regularization method for
   integrals in Stokes flow", arXiv:2507.00156 (v1), https://arxiv.org/abs/2507.00156v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2507_00156.SmoothingFactors

import PaperLib.Analysis.SpecialFunctions.Mehler
import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Three-Parameter Extrapolated Regularization and Near-Far Localization

This module formalizes the three-parameter extrapolated regularization method for nearly singular
Stokes single- and double-layer integrals, proving universal nonsingularity of the extrapolation
system across all signed distances $b \in \mathbb{R}$, quantitative $O(\delta^5) / O(h^5)$ error
cancellation, diagonal-preserving localized third-order and fifth-order on-surface regularized
kernels with $r / \delta > 6$ smoothing cutoffs, IEEE-754 double-precision tail bounds, and exact
near-far discretized sum splitting with far-field reuse and unit-gain treecode perturbation
stability under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_00156.extrapMomentI0`, `Papers.arxiv_2507_00156.extrapMomentI2`,
  `Papers.arxiv_2507_00156.integral_Ioi_erfc`,
  `Papers.arxiv_2507_00156.integral_Ioi_sq_sub_mul_erfc`,
  `Papers.arxiv_2507_00156.extrapMomentI0_pos`, `Papers.arxiv_2507_00156.extrapMomentI2_pos`,
  `Papers.arxiv_2507_00156.hasDerivAt_mul_extrapMomentI0`,
  `Papers.arxiv_2507_00156.hasDerivAt_cube_mul_extrapMomentI2`: error moments $I_0(\lambda)$ and
  $I_2(\lambda)$, improper integrals, strict positivity, and $\delta$-scaling derivatives.
* `Papers.arxiv_2507_00156.defaultExtrapRatios`, `Papers.arxiv_2507_00156.extrapMatrix`,
  `Papers.arxiv_2507_00156.det_extrapMatrix_zero`,
  `Papers.arxiv_2507_00156.det_extrapMatrix_pos`,
  `Papers.arxiv_2507_00156.isUnit_extrapMatrix`, `Papers.arxiv_2507_00156.extrapWeights`,
  `Papers.arxiv_2507_00156.extrapolate3`,
  `Papers.arxiv_2507_00156.extrapolate3_exact_cancellation`,
  `Papers.arxiv_2507_00156.norm_extrapolate3_sub_le`,
  `Papers.arxiv_2507_00156.isBigO_extrapolate3_sub_pow_five`: $3 \times 3$ extrapolation system,
  universal determinant positivity, surface weights $(15/2, -10, 7/2)$, and $O(h^5)$ bounds.
* `Papers.arxiv_2507_00156.cutoffSmoothS1`, `Papers.arxiv_2507_00156.cutoffSmoothS2`,
  `Papers.arxiv_2507_00156.cutoffSmoothS3`, `Papers.arxiv_2507_00156.cutoffRadial1`,
  `Papers.arxiv_2507_00156.cutoffRadial2`, `Papers.arxiv_2507_00156.cutoffRadial3`,
  `Papers.arxiv_2507_00156.locRegStokesletKernel`,
  `Papers.arxiv_2507_00156.locRegStressletKernel`,
  `Papers.arxiv_2507_00156.cutoffSharpSmoothS1`, `Papers.arxiv_2507_00156.cutoffSharpSmoothS2`,
  `Papers.arxiv_2507_00156.cutoffSharpSmoothS3`, `Papers.arxiv_2507_00156.cutoffSharpRadial1`,
  `Papers.arxiv_2507_00156.cutoffSharpRadial2`, `Papers.arxiv_2507_00156.cutoffSharpRadial3`,
  `Papers.arxiv_2507_00156.locSharpRegStokesletKernel`,
  `Papers.arxiv_2507_00156.locSharpRegStressletKernel`,
  `Papers.arxiv_2507_00156.one_sub_smoothS1_div_bounds`,
  `Papers.arxiv_2507_00156.one_sub_smoothS2_div_pow_three_bounds`,
  `Papers.arxiv_2507_00156.one_sub_smoothS3_div_pow_five_bounds`: $r / \delta > 6$ localized
  radial quotients and kernels (standard third-order and fifth-order on-surface) preserving exact
  analytical diagonal limits, near/far kernel coincidence theorems, and unconditional $2^{-53}$
  tail bounds for $t \ge 6$.
* `Papers.arxiv_2507_00156.nearPoints`, `Papers.arxiv_2507_00156.farPoints`,
  `Papers.arxiv_2507_00156.far_add_three_mul_near_card`,
  `Papers.arxiv_2507_00156.locRegSingleLayerSum_eq_near_add_far`,
  `Papers.arxiv_2507_00156.locRegDoubleLayerSum_eq_near_add_far`,
  `Papers.arxiv_2507_00156.extrapolate3_add_far`,
  `Papers.arxiv_2507_00156.norm_extrapolate3_add_far_sub`: near-far quadrature splitting,
  $N + 2 N_{\mathrm{near}}$ evaluation count, far-field reuse, and unit-gain treecode stability.

## Source correspondence

* `\label{extrap_eqn}`, `\label{I2}` — `extrapMomentI0`, `extrapMomentI2`,
  `defaultExtrapRatios`, `extrapMatrix`, `det_extrapMatrix_pos`, `extrapWeights`, `extrapolate3`,
  `extrapolate3_exact_cancellation`, `norm_extrapolate3_sub_le`, `isBigO_extrapolate3_sub_pow_five`.
* `\label{subsec:loc_reg}`, `\label{subsec:eval_surf}` — `cutoffSmoothS1`,
  `cutoffSmoothS2`, `cutoffSmoothS3`, `cutoffRadial1`, `cutoffRadial2`, `cutoffRadial3`,
  `locRegStokesletKernel`, `locRegStressletKernel`, `cutoffSharpSmoothS1`, `cutoffSharpSmoothS2`,
  `cutoffSharpSmoothS3`, `cutoffSharpRadial1`, `cutoffSharpRadial2`, `cutoffSharpRadial3`,
  `locSharpRegStokesletKernel`, `locSharpRegStressletKernel`, `one_sub_smoothS1_div_bounds`,
  `one_sub_smoothS2_div_pow_three_bounds`, `one_sub_smoothS3_div_pow_five_bounds`.
* `\label{subsec:loc_extrap}`, `\label{near_far}` — `nearPoints`, `farPoints`,
  `far_add_three_mul_near_card`, `locRegSingleLayerSum`, `farSingleLayerSum`,
  `locRegDoubleLayerSum`, `nearRegDoubleLayerSum`, `farDoubleLayerSum`,
  `locRegSingleLayerSum_eq_near_add_far`, `locRegDoubleLayerSum_eq_near_add_far`,
  `extrapolate3_add_far`, `norm_extrapolate3_add_far_sub`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_00156

open Asymptotics Filter MeasureTheory Set Topology

/-! ### Section 1: Regularization error moment functions $I_0(\lambda)$ and $I_2(\lambda)$ -/

/-- Zeroth regularization error moment function
$I_0(\lambda) = \frac{e^{-\lambda^2}}{\sqrt{\pi}} - |\lambda| \, \mathrm{erfc}|\lambda|$. -/
def extrapMomentI0 (lam : ℝ) : ℝ :=
  Real.exp (-lam ^ 2) / Real.sqrt Real.pi - |lam| * TauCeti.Real.erfc |lam|

/-- Second regularization error moment function $I_2(\lambda) =
\frac{2}{3} \left(\left(\frac{1}{2} - \lambda^2\right) \frac{e^{-\lambda^2}}{\sqrt{\pi}} +
|\lambda|^3 \, \mathrm{erfc}|\lambda|\right)$. -/
def extrapMomentI2 (lam : ℝ) : ℝ :=
  (2 / 3 : ℝ) * ((1 / 2 - lam ^ 2) * Real.exp (-lam ^ 2) / Real.sqrt Real.pi +
    |lam| ^ 3 * TauCeti.Real.erfc |lam|)

theorem extrapMomentI0_def (lam : ℝ) :
    extrapMomentI0 lam =
      Real.exp (-lam ^ 2) / Real.sqrt Real.pi - |lam| * TauCeti.Real.erfc |lam| := by
  rw [extrapMomentI0]

theorem extrapMomentI2_def (lam : ℝ) :
    extrapMomentI2 lam =
      (2 / 3 : ℝ) * ((1 / 2 - lam ^ 2) * Real.exp (-lam ^ 2) / Real.sqrt Real.pi +
        |lam| ^ 3 * TauCeti.Real.erfc |lam|) := by
  rw [extrapMomentI2]

@[simp, grind =] theorem extrapMomentI0_zero : extrapMomentI0 0 = 1 / Real.sqrt Real.pi := by
  simp [extrapMomentI0_def]

@[simp, grind =] theorem extrapMomentI2_zero : extrapMomentI2 0 = 1 / (3 * Real.sqrt Real.pi) := by
  rw [extrapMomentI2_def]
  simp only [sq (0 : ℝ), mul_zero, sub_zero, neg_zero, Real.exp_zero, abs_zero,
    zero_pow (by decide : 3 ≠ 0), zero_mul, add_zero, mul_one]; ring

@[simp] theorem extrapMomentI0_neg (lam : ℝ) : extrapMomentI0 (-lam) = extrapMomentI0 lam := by
  simp [extrapMomentI0_def]
@[simp] theorem extrapMomentI2_neg (lam : ℝ) : extrapMomentI2 (-lam) = extrapMomentI2 lam := by
  simp [extrapMomentI2_def]
@[simp] theorem extrapMomentI0_abs (lam : ℝ) : extrapMomentI0 |lam| = extrapMomentI0 lam := by
  simp [extrapMomentI0_def]
@[simp] theorem extrapMomentI2_abs (lam : ℝ) : extrapMomentI2 |lam| = extrapMomentI2 lam := by
  simp [extrapMomentI2_def]

private abbrev momentBranch0 (x : ℝ) : ℝ :=
  Real.exp (-x ^ 2) / Real.sqrt Real.pi - x * TauCeti.Real.erfc x

private abbrev momentBranch2 (x : ℝ) : ℝ :=
  (2 / 3 : ℝ) * ((1 / 2 - x ^ 2) * Real.exp (-x ^ 2) / Real.sqrt Real.pi +
    x ^ 3 * TauCeti.Real.erfc x)

private lemma extrapMomentI0_eq_branch_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    extrapMomentI0 x = momentBranch0 x := by rw [extrapMomentI0_def, abs_of_nonneg hx]

private lemma extrapMomentI2_eq_branch_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    extrapMomentI2 x = momentBranch2 x := by rw [extrapMomentI2_def, abs_of_nonneg hx]

private lemma hasDerivAt_exp_neg_sq (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2)) (-2 * r * Real.exp (-r ^ 2)) r := by
  simpa [mul_comm] using ((hasDerivAt_pow 2 r).neg).exp

private lemma tendsto_pow_mul_exp_neg_sq_atTop (k : ℕ) :
    Tendsto (fun r : ℝ ↦ r ^ k * Real.exp (-r ^ 2)) atTop (𝓝 0) := by
  have ho := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg one_pos (k : ℝ)
  have h1 : Tendsto (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  refine (ho.tendsto_zero_of_tendsto h1).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r _; simp [Real.rpow_natCast]

private lemma erfc_le_komatsu_simple {r : ℝ} (hr : 0 < r) :
    TauCeti.Real.erfc r ≤ Real.exp (-r ^ 2) / (Real.sqrt Real.pi * r) := by
  have hsq : r ≤ Real.sqrt (r ^ 2 + 4 / Real.pi) :=
    (Real.sqrt_sq hr.le).symm.trans_le (Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity)))
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hfrac : 2 / (Real.sqrt Real.pi * (r + Real.sqrt (r ^ 2 + 4 / Real.pi))) ≤
      2 / (2 * (Real.sqrt Real.pi * r)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  refine (TauCeti.Real.erfc_le_komatsu hr.le).trans
    ((mul_le_mul_of_nonneg_right hfrac (Real.exp_pos _).le).trans_eq ?_)
  field_simp [hpi.ne', hr.ne']

private lemma erfc_le_two_mul_exp_neg_sq {r : ℝ} (hr : 0 ≤ r) :
    TauCeti.Real.erfc r ≤ 2 * Real.exp (-r ^ 2) := by
  have h1 : 1 ≤ Real.sqrt Real.pi :=
    Real.sqrt_one ▸ Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have hc : (1 : ℝ) < 4 / Real.pi := (one_lt_div Real.pi_pos).mpr Real.pi_lt_four
  have h2 : 1 ≤ Real.sqrt (r ^ 2 + 4 / Real.pi) :=
    Real.sqrt_one ▸ Real.sqrt_le_sqrt (by nlinarith)
  exact (TauCeti.Real.erfc_le_komatsu hr).trans
    (mul_le_mul_of_nonneg_right (div_le_self (by norm_num) (by nlinarith)) (Real.exp_pos _).le)

private lemma tendsto_pow_mul_erfc_atTop (k : ℕ) :
    Tendsto (fun r : ℝ ↦ r ^ k * TauCeti.Real.erfc r) atTop (𝓝 0) := by
  have hbd := (tendsto_pow_mul_exp_neg_sq_atTop k).const_mul 2
  rw [mul_zero] at hbd
  refine squeeze_zero' ?_ ?_ hbd
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    exact mul_nonneg (pow_nonneg hr k) (TauCeti.Real.erfc_pos r).le
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    exact (mul_le_mul_of_nonneg_left (erfc_le_two_mul_exp_neg_sq hr)
      (pow_nonneg hr k)).trans_eq (by ring)

private lemma integrableOn_Ioi_pow_mul_erfc (k : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    IntegrableOn (fun r : ℝ ↦ r ^ k * TauCeti.Real.erfc r) (Ioi a) := by
  have hk : (-1 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg k)
  have hgauss : IntegrableOn (fun r : ℝ ↦ 2 * (r ^ k * Real.exp (-r ^ 2))) (Ioi 0) :=
    ((integrableOn_rpow_mul_exp_neg_mul_sq one_pos hk).congr_fun
      (fun r _ ↦ by simp [Real.rpow_natCast]) measurableSet_Ioi).const_mul 2
  have hsub : IntegrableOn (fun r : ℝ ↦ r ^ k * TauCeti.Real.erfc r) (Ioi 0) := by
    refine hgauss.mono'
      ((continuous_pow k).mul TauCeti.Real.continuous_erfc).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 ≤ r := hr.out.le
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr0 k) (TauCeti.Real.erfc_pos r).le)]
    exact (mul_le_mul_of_nonneg_left (erfc_le_two_mul_exp_neg_sq hr0)
      (pow_nonneg hr0 k)).trans_eq (by ring)
  exact hsub.mono_set (Ioi_subset_Ioi ha)

private lemma hasDerivAt_momentBranch0 (x : ℝ) :
    HasDerivAt momentBranch0 (-TauCeti.Real.erfc x) x :=
  (((hasDerivAt_exp_neg_sq x).div_const (Real.sqrt Real.pi)).fun_sub
    ((hasDerivAt_id' x).mul (TauCeti.Real.hasDerivAt_erfc x))).congr_deriv (by ring)

private lemma hasDerivAt_momentBranch2 (x : ℝ) :
    HasDerivAt momentBranch2 (-2 * x * momentBranch0 x) x := by
  have hp : HasDerivAt (fun t : ℝ ↦ 1 / 2 - t ^ 2) (-2 * x) x :=
    ((hasDerivAt_pow 2 x).const_sub (1 / 2 : ℝ)).congr_deriv (by ring)
  refine ((((hp.mul (hasDerivAt_exp_neg_sq x)).div_const (Real.sqrt Real.pi)).fun_add
    ((hasDerivAt_pow 3 x).mul (TauCeti.Real.hasDerivAt_erfc x))).const_mul
    (2 / 3 : ℝ)).congr_deriv ?_
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp; ring

private lemma tendsto_momentBranch0_atTop : Tendsto momentBranch0 atTop (𝓝 0) := by
  have hc := ((tendsto_pow_mul_exp_neg_sq_atTop 0).div_const (Real.sqrt Real.pi)).sub
    (tendsto_pow_mul_erfc_atTop 1)
  rw [zero_div, sub_zero] at hc
  exact hc.congr fun r ↦ by simp [momentBranch0]

/-- Exact improper integral representation $\int_{|\lambda|}^\infty \mathrm{erfc}(r)\,dr =
I_0(\lambda)$. -/
theorem integral_Ioi_erfc (lam : ℝ) :
    (∫ r in Set.Ioi |lam|, TauCeti.Real.erfc r) = extrapMomentI0 lam := by
  have hderiv (r : ℝ) : HasDerivAt (fun t ↦ -momentBranch0 t) (TauCeti.Real.erfc r) r :=
    (hasDerivAt_momentBranch0 r).neg.congr_deriv (neg_neg _)
  have hint : IntegrableOn TauCeti.Real.erfc (Ioi |lam|) := by
    simpa using integrableOn_Ioi_pow_mul_erfc 0 |lam| (abs_nonneg lam)
  have hlim : Tendsto (fun t ↦ -momentBranch0 t) atTop (𝓝 0) := by
    simpa using tendsto_momentBranch0_atTop.neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ ↦ hderiv r) hint hlim, extrapMomentI0_def]
  simp only [momentBranch0, sq_abs]; ring

/-- Exact improper integral representation
$\int_{|\lambda|}^\infty (r^2 - \lambda^2)\,\mathrm{erfc}(r)\,dr = I_2(\lambda)$. -/
theorem integral_Ioi_sq_sub_mul_erfc (lam : ℝ) :
    (∫ r in Set.Ioi |lam|, (r ^ 2 - lam ^ 2) * TauCeti.Real.erfc r) = extrapMomentI2 lam := by
  let F : ℝ → ℝ := fun r ↦ (r ^ 3 / 3 - lam ^ 2 * r) * TauCeti.Real.erfc r -
    ((r ^ 2 + 1) / 3 - lam ^ 2) * Real.exp (-r ^ 2) / Real.sqrt Real.pi
  have hderiv (r : ℝ) : HasDerivAt F ((r ^ 2 - lam ^ 2) * TauCeti.Real.erfc r) r := by
    have hp1 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3 - lam ^ 2 * t) (r ^ 2 - lam ^ 2) r :=
      (((hasDerivAt_pow 3 r).div_const 3).fun_sub
        ((hasDerivAt_id' r).const_mul (lam ^ 2))).congr_deriv (by ring)
    have hp2 : HasDerivAt (fun t : ℝ ↦ (t ^ 2 + 1) / 3 - lam ^ 2) (2 * r / 3) r :=
      ((((hasDerivAt_pow 2 r).add_const 1).div_const 3).sub_const (lam ^ 2)).congr_deriv (by ring)
    refine ((hp1.mul (TauCeti.Real.hasDerivAt_erfc r)).fun_sub
      ((hp2.mul (hasDerivAt_exp_neg_sq r)).div_const (Real.sqrt Real.pi))).congr_deriv ?_
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp; ring
  have hint : IntegrableOn (fun r : ℝ ↦ (r ^ 2 - lam ^ 2) * TauCeti.Real.erfc r) (Ioi |lam|) :=
    ((integrableOn_Ioi_pow_mul_erfc 2 |lam| (abs_nonneg lam)).sub
      ((integrableOn_Ioi_pow_mul_erfc 0 |lam| (abs_nonneg lam)).const_mul (lam ^ 2))).congr_fun
      (fun r _ ↦ by simp only [Pi.sub_apply, pow_zero]; ring) measurableSet_Ioi
  have hlim : Tendsto F atTop (𝓝 0) := by
    have he1 := (((tendsto_pow_mul_erfc_atTop 3).div_const 3).sub
      ((tendsto_pow_mul_erfc_atTop 1).const_mul (lam ^ 2)))
    have he2 := (((tendsto_pow_mul_exp_neg_sq_atTop 2).div_const 3).add
      ((tendsto_pow_mul_exp_neg_sq_atTop 0).const_mul (1 / 3 - lam ^ 2))).div_const
      (Real.sqrt Real.pi)
    have hc := he1.sub he2
    simp only [zero_div, mul_zero, add_zero, sub_zero] at hc
    exact hc.congr fun r ↦ by simp only [F, pow_zero, pow_one]; ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ ↦ hderiv r) hint hlim, extrapMomentI2_def]
  have h3 : lam ^ 2 * |lam| = |lam| ^ 3 := by rw [← sq_abs]; ring
  simp only [F, sq_abs, h3]; ring

private lemma pos_of_even_strictAntiOn_tendsto {f : ℝ → ℝ} (habs : ∀ x, f |x| = f x)
    (hanti : StrictAntiOn f (Ici 0)) (hlim : Tendsto f atTop (𝓝 0)) (lam : ℝ) : 0 < f lam := by
  rw [← habs lam]
  have hm1 : |lam| + 1 ∈ Ici (0 : ℝ) := mem_Ici.mpr (by positivity)
  have hge : 0 ≤ f (|lam| + 1) := le_of_tendsto hlim <| eventually_atTop.mpr ⟨|lam| + 1,
    fun r hr ↦ hanti.antitoneOn hm1 (mem_Ici.mpr (hm1.out.trans hr)) hr⟩
  exact hge.trans_lt (hanti (mem_Ici.mpr (abs_nonneg lam)) hm1 (lt_add_one |lam|))

/-- Strict positivity $I_0(\lambda) > 0$ for every $\lambda \in \mathbb{R}$. -/
theorem extrapMomentI0_pos (lam : ℝ) : 0 < extrapMomentI0 lam := by
  have hanti : StrictAntiOn extrapMomentI0 (Ici 0) := fun a ha b hb hab ↦ by
    rw [extrapMomentI0_eq_branch_of_nonneg ha, extrapMomentI0_eq_branch_of_nonneg hb]
    exact strictAnti_of_hasDerivAt_neg hasDerivAt_momentBranch0
      (fun x ↦ neg_neg_of_pos (TauCeti.Real.erfc_pos x)) hab
  have hlim : Tendsto extrapMomentI0 atTop (𝓝 0) := tendsto_momentBranch0_atTop.congr' <| by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    exact (extrapMomentI0_eq_branch_of_nonneg hr).symm
  exact pos_of_even_strictAntiOn_tendsto extrapMomentI0_abs hanti hlim lam

/-- Strict positivity $I_2(\lambda) > 0$ for every $\lambda \in \mathbb{R}$. -/
theorem extrapMomentI2_pos (lam : ℝ) : 0 < extrapMomentI2 lam := by
  have hanti : StrictAntiOn extrapMomentI2 (Ici 0) := fun a ha b hb hab ↦ by
    rw [extrapMomentI2_eq_branch_of_nonneg ha, extrapMomentI2_eq_branch_of_nonneg hb]
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0)
      (fun x _ ↦ (hasDerivAt_momentBranch2 x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hasDerivAt_momentBranch2 x).hasDerivWithinAt) (fun x hx ↦ ?_) ha hb hab
    rw [interior_Ici] at hx
    have hm0 : 0 < momentBranch0 x :=
      extrapMomentI0_eq_branch_of_nonneg hx.out.le ▸ extrapMomentI0_pos x
    nlinarith [hx.out]
  have hlim : Tendsto extrapMomentI2 atTop (𝓝 0) := by
    have h1 := (((tendsto_pow_mul_exp_neg_sq_atTop 0).const_mul (1 / 2 : ℝ)).sub
      (tendsto_pow_mul_exp_neg_sq_atTop 2)).div_const (Real.sqrt Real.pi)
    have hc := (h1.add (tendsto_pow_mul_erfc_atTop 3)).const_mul (2 / 3 : ℝ)
    simp only [mul_zero, sub_zero, zero_div, add_zero] at hc
    refine hc.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    rw [extrapMomentI2_eq_branch_of_nonneg hr]; simp only [momentBranch2, pow_zero]; ring
  exact pos_of_even_strictAntiOn_tendsto extrapMomentI2_abs hanti hlim lam

/-- Exact $\delta$-scaling derivative
$\frac{d}{dt}\bigl(t \, I_0(b / t)\bigr)\big|_{t = \delta} = \frac{e^{-(b/\delta)^2}}{\sqrt{\pi}}$
for $\delta > 0$ and arbitrary $b \in \mathbb{R}$. -/
theorem hasDerivAt_mul_extrapMomentI0 (b : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    HasDerivAt (fun t : ℝ ↦ t * extrapMomentI0 (b / t))
      (Real.exp (-(b / δ) ^ 2) / Real.sqrt Real.pi) δ := by
  have hquot : HasDerivAt (fun t : ℝ ↦ |b| / t) (-|b| / δ ^ 2) δ := by
    simpa [div_eq_mul_inv, sq] using ((hasDerivAt_inv hδ.ne').const_mul |b|)
  have hprod : HasDerivAt (fun t : ℝ ↦ t * momentBranch0 (|b| / t))
      (Real.exp (-(b / δ) ^ 2) / Real.sqrt Real.pi) δ := by
    refine ((hasDerivAt_id' δ).mul ((hasDerivAt_momentBranch0 (|b| / δ)).comp δ hquot)).congr_deriv
      ?_
    have hsq : (|b| / δ) ^ 2 = (b / δ) ^ 2 := by rw [div_pow, sq_abs, ← div_pow]
    dsimp only [Function.comp_apply, momentBranch0]; rw [hsq]; field_simp [hδ.ne']; ring
  refine hprod.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hδ] with t ht
  rw [← extrapMomentI0_abs (b / t), abs_div, abs_of_pos ht,
    extrapMomentI0_eq_branch_of_nonneg (div_nonneg (abs_nonneg b) ht.out.le)]

/-- Exact $\delta$-scaling derivative
$\frac{d}{dt}\bigl(t^3 \, I_2(b / t)\bigr)\big|_{t = \delta} =
\delta^2 \frac{e^{-(b/\delta)^2}}{\sqrt{\pi}}$ for $\delta > 0$ and arbitrary $b \in \mathbb{R}$. -/
theorem hasDerivAt_cube_mul_extrapMomentI2 (b : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    HasDerivAt (fun t : ℝ ↦ t ^ 3 * extrapMomentI2 (b / t))
      (δ ^ 2 * Real.exp (-(b / δ) ^ 2) / Real.sqrt Real.pi) δ := by
  have hquot : HasDerivAt (fun t : ℝ ↦ |b| / t) (-|b| / δ ^ 2) δ := by
    simpa [div_eq_mul_inv, sq] using ((hasDerivAt_inv hδ.ne').const_mul |b|)
  have hprod : HasDerivAt (fun t : ℝ ↦ t ^ 3 * momentBranch2 (|b| / t))
      (δ ^ 2 * Real.exp (-(b / δ) ^ 2) / Real.sqrt Real.pi) δ := by
    refine ((hasDerivAt_pow 3 δ).mul
      ((hasDerivAt_momentBranch2 (|b| / δ)).comp δ hquot)).congr_deriv ?_
    have hexp : Real.exp (-(|b| / δ) ^ 2) = Real.exp (-(b / δ) ^ 2) := by
      rw [div_pow, sq_abs, ← div_pow]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    dsimp only [Function.comp_apply, momentBranch2, momentBranch0]
    set er := TauCeti.Real.erfc (|b| / δ)
    rw [hexp]; field_simp [hδ.ne', hpi]; ring
  refine hprod.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hδ] with t ht
  rw [← extrapMomentI2_abs (b / t), abs_div, abs_of_pos ht,
    extrapMomentI2_eq_branch_of_nonneg (div_nonneg (abs_nonneg b) ht.out.le)]

/-- Strict monotonicity of $t \mapsto t \, I_0(b / t)$ on $(0, \infty)$ for all $b \in \mathbb{R}$.
-/
theorem strictMonoOn_mul_extrapMomentI0 (b : ℝ) :
    StrictMonoOn (fun t : ℝ ↦ t * extrapMomentI0 (b / t)) (Set.Ioi 0) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi 0)
    (fun t ht ↦ (hasDerivAt_mul_extrapMomentI0 b ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ by
      rw [interior_Ioi] at ht; exact (hasDerivAt_mul_extrapMomentI0 b ht).hasDerivWithinAt)
    fun _ _ ↦ by positivity

/-! ### Section 2: Three-parameter extrapolation system and universal nonsingularity -/

/-- Default smoothing-to-grid ratios $(\rho_0, \rho_1, \rho_2) = (3, 4, 5)$. -/
def defaultExtrapRatios : Fin 3 → ℝ := ![3, 4, 5]

theorem defaultExtrapRatios_def : defaultExtrapRatios = ![3, 4, 5] := by rw [defaultExtrapRatios]

@[simp, grind =] theorem defaultExtrapRatios_zero : defaultExtrapRatios 0 = 3 := by
  simp [defaultExtrapRatios_def]
@[simp, grind =] theorem defaultExtrapRatios_one : defaultExtrapRatios 1 = 4 := by
  simp [defaultExtrapRatios_def]
@[simp, grind =] theorem defaultExtrapRatios_two : defaultExtrapRatios 2 = 5 := by
  simp [defaultExtrapRatios_def]

/-- Three-parameter extrapolated regularization system matrix with rows
$\bigl(1, \; \rho_m I_0(b / (\rho_m h)), \; \rho_m^3 I_2(b / (\rho_m h))\bigr)$. -/
def extrapMatrix (b h : ℝ) (ρ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun m (j : Fin 3) ↦ match j with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => ρ m * extrapMomentI0 (b / (ρ m * h))
    | ⟨2, _⟩ => (ρ m) ^ 3 * extrapMomentI2 (b / (ρ m * h))

theorem extrapMatrix_def (b h : ℝ) (ρ : Fin 3 → ℝ) :
    extrapMatrix b h ρ = Matrix.of fun m (j : Fin 3) ↦ match j with
      | ⟨0, _⟩ => 1
      | ⟨1, _⟩ => ρ m * extrapMomentI0 (b / (ρ m * h))
      | ⟨2, _⟩ => (ρ m) ^ 3 * extrapMomentI2 (b / (ρ m * h)) := by
  ext m j; rw [extrapMatrix]; rfl

@[simp, grind =] theorem extrapMatrix_apply_zero (b h : ℝ) (ρ : Fin 3 → ℝ) (m : Fin 3) :
    extrapMatrix b h ρ m 0 = 1 := by rw [extrapMatrix_def]; rfl
@[simp, grind =] theorem extrapMatrix_apply_one (b h : ℝ) (ρ : Fin 3 → ℝ) (m : Fin 3) :
    extrapMatrix b h ρ m 1 = ρ m * extrapMomentI0 (b / (ρ m * h)) := by rw [extrapMatrix_def]; rfl
@[simp, grind =] theorem extrapMatrix_apply_two (b h : ℝ) (ρ : Fin 3 → ℝ) (m : Fin 3) :
    extrapMatrix b h ρ m 2 = (ρ m) ^ 3 * extrapMomentI2 (b / (ρ m * h)) := by
  rw [extrapMatrix_def]; rfl

/-- Closed-form on-surface ($b = 0$) determinant of `extrapMatrix`. -/
theorem det_extrapMatrix_zero (h : ℝ) (ρ : Fin 3 → ℝ) :
    (extrapMatrix 0 h ρ).det =
      (1 / (3 * Real.pi)) * (ρ 1 - ρ 0) * (ρ 2 - ρ 0) * (ρ 2 - ρ 1) * (ρ 0 + ρ 1 + ρ 2) := by
  rw [Matrix.det_fin_three]
  simp only [extrapMatrix_apply_zero, extrapMatrix_apply_one, extrapMatrix_apply_two, zero_div,
    extrapMomentI0_zero, extrapMomentI2_zero]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsqrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  field_simp
  linear_combination (-(ρ 0 * ρ 1 ^ 3) + ρ 0 ^ 3 * ρ 1 + ρ 0 * ρ 2 ^ 3 - ρ 1 * ρ 2 ^ 3 -
    ρ 0 ^ 3 * ρ 2 + ρ 1 ^ 3 * ρ 2) * hsq

/-- At the default ratios $(3, 4, 5)$, the on-surface determinant equals $8 / \pi$. -/
theorem det_extrapMatrix_zero_default (h : ℝ) :
    (extrapMatrix 0 h defaultExtrapRatios).det = 8 / Real.pi := by
  rw [det_extrapMatrix_zero]
  simp only [defaultExtrapRatios_zero, defaultExtrapRatios_one, defaultExtrapRatios_two]; ring

/-- **Universal strict positivity of the extrapolation determinant** for all $b \in \mathbb{R}$,
$h > 0$, and $0 < \rho_0 < \rho_1 < \rho_2$. -/
theorem det_extrapMatrix_pos (b : ℝ) {h : ℝ} (hh : 0 < h) {ρ : Fin 3 → ℝ}
    (hρ0 : 0 < ρ 0) (hρ01 : ρ 0 < ρ 1) (hρ12 : ρ 1 < ρ 2) :
    0 < (extrapMatrix b h ρ).det := by
  let δ : Fin 3 → ℝ := fun m ↦ ρ m * h
  have hδ0 : 0 < δ 0 := mul_pos hρ0 hh
  have hδ01 : δ 0 < δ 1 := mul_lt_mul_of_pos_right hρ01 hh
  have hδ12 : δ 1 < δ 2 := mul_lt_mul_of_pos_right hρ12 hh
  have hδ1 : 0 < δ 1 := hδ0.trans hδ01
  let φ : ℝ → ℝ := fun t ↦ t * extrapMomentI0 (b / t)
  let φ' : ℝ → ℝ := fun t ↦ Real.exp (-(b / t) ^ 2) / Real.sqrt Real.pi
  let ψ : ℝ → ℝ := fun t ↦ t ^ 3 * extrapMomentI2 (b / t)
  let ψ' : ℝ → ℝ := fun t ↦ t ^ 2 * Real.exp (-(b / t) ^ 2) / Real.sqrt Real.pi
  have hφ_deriv : ∀ t > 0, HasDerivAt φ (φ' t) t := fun t ht ↦ hasDerivAt_mul_extrapMomentI0 b ht
  have hψ_deriv : ∀ t > 0, HasDerivAt ψ (ψ' t) t := fun t ht ↦
    hasDerivAt_cube_mul_extrapMomentI2 b ht
  obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope φ φ' hδ01
    (fun t ht ↦ (hφ_deriv t (hδ0.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht ↦ hφ_deriv t (hδ0.trans ht.1)) ψ ψ'
    (fun t ht ↦ (hψ_deriv t (hδ0.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht ↦ hψ_deriv t (hδ0.trans ht.1))
  obtain ⟨ξ₂, hξ₂_mem, hξ₂_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope φ φ' hδ12
    (fun t ht ↦ (hφ_deriv t (hδ1.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht ↦ hφ_deriv t (hδ1.trans ht.1)) ψ ψ'
    (fun t ht ↦ (hψ_deriv t (hδ1.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht ↦ hψ_deriv t (hδ1.trans ht.1))
  have hratio₁ : ψ (δ 1) - ψ (δ 0) = ξ₁ ^ 2 * (φ (δ 1) - φ (δ 0)) := by
    have hpos : 0 < φ' ξ₁ := by dsimp [φ']; positivity
    exact mul_right_cancel₀ hpos.ne' (by rw [hξ₁_eq]; dsimp [φ', ψ']; ring)
  have hratio₂ : ψ (δ 2) - ψ (δ 1) = ξ₂ ^ 2 * (φ (δ 2) - φ (δ 1)) := by
    have hpos : 0 < φ' ξ₂ := by dsimp [φ']; positivity
    exact mul_right_cancel₀ hpos.ne' (by rw [hξ₂_eq]; dsimp [φ', ψ']; ring)
  have hdet_scale : h ^ 4 * (extrapMatrix b h ρ).det =
      (φ (δ 1) - φ (δ 0)) * (ψ (δ 2) - ψ (δ 1)) -
        (φ (δ 2) - φ (δ 1)) * (ψ (δ 1) - ψ (δ 0)) := by
    rw [Matrix.det_fin_three]
    simp only [extrapMatrix_apply_zero, extrapMatrix_apply_one, extrapMatrix_apply_two, φ, ψ, δ]
    ring
  rw [hratio₁, hratio₂] at hdet_scale
  have hfact : h ^ 4 * (extrapMatrix b h ρ).det =
      (φ (δ 1) - φ (δ 0)) * (φ (δ 2) - φ (δ 1)) * (ξ₂ ^ 2 - ξ₁ ^ 2) := by linarith
  have hφ01 : 0 < φ (δ 1) - φ (δ 0) :=
    sub_pos.mpr (strictMonoOn_mul_extrapMomentI0 b hδ0 hδ1 hδ01)
  have hφ12 : 0 < φ (δ 2) - φ (δ 1) :=
    sub_pos.mpr (strictMonoOn_mul_extrapMomentI0 b hδ1 (hδ1.trans hδ12) hδ12)
  have hξ_pos : 0 < ξ₁ := hδ0.trans hξ₁_mem.1
  have hξ_lt : ξ₁ < ξ₂ := hξ₁_mem.2.trans hξ₂_mem.1
  have hprod_pos : 0 < h ^ 4 * (extrapMatrix b h ρ).det := by
    rw [hfact]; exact mul_pos (mul_pos hφ01 hφ12) (by nlinarith)
  exact pos_of_mul_pos_right hprod_pos (pow_nonneg hh.le 4)

/-- Universal invertibility of `extrapMatrix b h ρ`. -/
theorem isUnit_extrapMatrix (b : ℝ) {h : ℝ} (hh : 0 < h) {ρ : Fin 3 → ℝ}
    (hρ0 : 0 < ρ 0) (hρ01 : ρ 0 < ρ 1) (hρ12 : ρ 1 < ρ 2) :
    IsUnit (extrapMatrix b h ρ) :=
  (Matrix.isUnit_iff_isUnit_det (extrapMatrix b h ρ)).mpr
    (isUnit_iff_ne_zero.mpr (det_extrapMatrix_pos b hh hρ0 hρ01 hρ12).ne')

/-- Three-parameter extrapolation weight vector given by row $0$ of `(extrapMatrix b h ρ)⁻¹`. -/
def extrapWeights (b h : ℝ) (ρ : Fin 3 → ℝ) : Fin 3 → ℝ := fun m ↦ (extrapMatrix b h ρ)⁻¹ 0 m

theorem extrapWeights_def (b h : ℝ) (ρ : Fin 3 → ℝ) (m : Fin 3) :
    extrapWeights b h ρ m = (extrapMatrix b h ρ)⁻¹ 0 m := by rw [extrapWeights]

/-- Three-parameter linear extrapolation operator in any real module $V$. -/
def extrapolate3 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b h : ℝ) (ρ : Fin 3 → ℝ) (uReg : Fin 3 → V) : V :=
  ∑ m : Fin 3, extrapWeights b h ρ m • uReg m

theorem extrapolate3_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b h : ℝ) (ρ : Fin 3 → ℝ) (uReg : Fin 3 → V) :
    extrapolate3 b h ρ uReg = ∑ m : Fin 3, extrapWeights b h ρ m • uReg m := by rw [extrapolate3]

theorem extrapolate3_add {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b h : ℝ) (ρ : Fin 3 → ℝ) (u₁ u₂ : Fin 3 → V) :
    extrapolate3 b h ρ (fun m ↦ u₁ m + u₂ m) = extrapolate3 b h ρ u₁ + extrapolate3 b h ρ u₂ := by
  simp only [extrapolate3_def, smul_add, Finset.sum_add_distrib]

theorem extrapolate3_sub {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b h : ℝ) (ρ : Fin 3 → ℝ) (u₁ u₂ : Fin 3 → V) :
    extrapolate3 b h ρ (fun m ↦ u₁ m - u₂ m) = extrapolate3 b h ρ u₁ - extrapolate3 b h ρ u₂ := by
  simp only [extrapolate3_def, smul_sub, Finset.sum_sub_distrib]

private lemma inv_mul_extrapMatrix (b : ℝ) {h : ℝ} (hh : 0 < h) {ρ : Fin 3 → ℝ}
    (hρ0 : 0 < ρ 0) (hρ01 : ρ 0 < ρ 1) (hρ12 : ρ 1 < ρ 2) :
    (extrapMatrix b h ρ)⁻¹ * extrapMatrix b h ρ = 1 :=
  Matrix.nonsing_inv_mul (extrapMatrix b h ρ)
    (isUnit_iff_ne_zero.mpr (det_extrapMatrix_pos b hh hρ0 hρ01 hρ12).ne')

/-- Partition-of-unity identity $\sum_{m = 0}^2 w_m = 1$ for `extrapWeights`. -/
theorem sum_extrapWeights_eq_one (b : ℝ) {h : ℝ} (hh : 0 < h) {ρ : Fin 3 → ℝ}
    (hρ0 : 0 < ρ 0) (hρ01 : ρ 0 < ρ 1) (hρ12 : ρ 1 < ρ 2) :
    ∑ m : Fin 3, extrapWeights b h ρ m = 1 := by
  simpa [Matrix.mul_apply, extrapWeights_def] using
    congr_fun (congr_fun (inv_mul_extrapMatrix b hh hρ0 hρ01 hρ12) 0) 0

/-- Exact cancellation of the $\rho_m I_0(b / (\rho_m h))$ error mode by `extrapWeights`. -/
theorem sum_extrapWeights_mul_I0_eq_zero (b : ℝ) {h : ℝ} (hh : 0 < h) {ρ : Fin 3 → ℝ}
    (hρ0 : 0 < ρ 0) (hρ01 : ρ 0 < ρ 1) (hρ12 : ρ 1 < ρ 2) :
    ∑ m : Fin 3, extrapWeights b h ρ m * (ρ m * extrapMomentI0 (b / (ρ m * h))) = 0 := by
  simpa [Matrix.mul_apply, extrapWeights_def] using
    congr_fun (congr_fun (inv_mul_extrapMatrix b hh hρ0 hρ01 hρ12) 0) 1

/-- Exact cancellation of the $\rho_m^3 I_2(b / (\rho_m h))$ error mode by `extrapWeights`. -/
theorem sum_extrapWeights_mul_I2_eq_zero (b : ℝ) {h : ℝ} (hh : 0 < h) {ρ : Fin 3 → ℝ}
    (hρ0 : 0 < ρ 0) (hρ01 : ρ 0 < ρ 1) (hρ12 : ρ 1 < ρ 2) :
    ∑ m : Fin 3, extrapWeights b h ρ m * ((ρ m) ^ 3 * extrapMomentI2 (b / (ρ m * h))) = 0 := by
  simpa [Matrix.mul_apply, extrapWeights_def] using
    congr_fun (congr_fun (inv_mul_extrapMatrix b hh hρ0 hρ01 hρ12) 0) 2

/-- Unique solution of the $3 \times 3$ scalar extrapolation linear system for $(u, c_1, c_2)$. -/
theorem mulVec_extrapMatrix_inv_eq (b : ℝ) {h : ℝ} (hh : 0 < h) {ρ : Fin 3 → ℝ}
    (hρ0 : 0 < ρ 0) (hρ01 : ρ 0 < ρ 1) (hρ12 : ρ 1 < ρ 2) (uExact c₁ c₂ : ℝ) {v : Fin 3 → ℝ}
    (hv : ∀ m : Fin 3, v m = uExact + (ρ m * extrapMomentI0 (b / (ρ m * h))) * c₁ +
      ((ρ m) ^ 3 * extrapMomentI2 (b / (ρ m * h))) * c₂) :
    (extrapMatrix b h ρ)⁻¹.mulVec v = ![uExact, c₁, c₂] := by
  have hv_eq : v = (extrapMatrix b h ρ).mulVec ![uExact, c₁, c₂] := by
    ext m; rw [hv m, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp only [extrapMatrix_apply_zero, extrapMatrix_apply_one, extrapMatrix_apply_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]; ring
  rw [hv_eq, Matrix.mulVec_mulVec, inv_mul_extrapMatrix b hh hρ0 hρ01 hρ12, Matrix.one_mulVec]

/-- Constant vector reproduction under `extrapolate3`. -/
theorem extrapolate3_const {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : ℝ) {h : ℝ} (hh : 0 < h) {ρ : Fin 3 → ℝ}
    (hρ0 : 0 < ρ 0) (hρ01 : ρ 0 < ρ 1) (hρ12 : ρ 1 < ρ 2) (u : V) :
    extrapolate3 b h ρ (fun _ ↦ u) = u := by
  rw [extrapolate3_def, ← Finset.sum_smul, sum_extrapWeights_eq_one b hh hρ0 hρ01 hρ12, one_smul]

/-- **Exact elimination of leading $I_0$ and $I_2$ regularization error modes.** -/
theorem extrapolate3_exact_cancellation {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : ℝ) {h : ℝ} (hh : 0 < h) {ρ : Fin 3 → ℝ}
    (hρ0 : 0 < ρ 0) (hρ01 : ρ 0 < ρ 1) (hρ12 : ρ 1 < ρ 2) (uExact c₁ c₂ : V) {uReg : Fin 3 → V}
    (hu : ∀ m : Fin 3, uReg m = uExact + (ρ m * extrapMomentI0 (b / (ρ m * h))) • c₁ +
      ((ρ m) ^ 3 * extrapMomentI2 (b / (ρ m * h))) • c₂) :
    extrapolate3 b h ρ uReg = uExact := by
  rw [funext hu, extrapolate3_def]
  simp only [smul_add, ← mul_smul, Finset.sum_add_distrib, ← Finset.sum_smul,
    sum_extrapWeights_eq_one b hh hρ0 hρ01 hρ12,
    sum_extrapWeights_mul_I0_eq_zero b hh hρ0 hρ01 hρ12,
    sum_extrapWeights_mul_I2_eq_zero b hh hρ0 hρ01 hρ12, one_smul, zero_smul, add_zero]

private lemma extrapWeights_zero_default_eq (h : ℝ) :
    extrapWeights 0 h defaultExtrapRatios = fun m ↦
      match m with | ⟨0, _⟩ => 15 / 2 | ⟨1, _⟩ => -10 | ⟨2, _⟩ => 7 / 2 := by
  let A := extrapMatrix 0 h defaultExtrapRatios
  let w : Fin 3 → ℝ := fun m ↦
    match m with | ⟨0, _⟩ => 15 / 2 | ⟨1, _⟩ => -10 | ⟨2, _⟩ => 7 / 2
  have hdet : IsUnit A.det := by
    rw [show A = extrapMatrix 0 h defaultExtrapRatios from rfl, det_extrapMatrix_zero_default]
    exact isUnit_iff_ne_zero.mpr (div_ne_zero (by norm_num) Real.pi_pos.ne')
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  have hwA : ∀ j : Fin 3, ∑ m : Fin 3, w m * A m j = (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 j := by
    intro j; rw [Fin.sum_univ_three]
    fin_cases j
    · change w 0 * A 0 0 + w 1 * A 1 0 + w 2 * A 2 0 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0
      simp [A, w]; norm_num
    · change w 0 * A 0 1 + w 1 * A 1 1 + w 2 * A 2 1 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 1
      simp only [A, w, extrapMatrix_apply_one, defaultExtrapRatios_zero, defaultExtrapRatios_one,
        defaultExtrapRatios_two, zero_div, extrapMomentI0_zero]
      rw [Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1)]; ring
    · change w 0 * A 0 2 + w 1 * A 1 2 + w 2 * A 2 2 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 2
      simp only [A, w, extrapMatrix_apply_two, defaultExtrapRatios_zero, defaultExtrapRatios_one,
        defaultExtrapRatios_two, zero_div, extrapMomentI2_zero]
      rw [Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 2)]; ring
  ext n
  have h1 : w n = ∑ m : Fin 3, w m * (A * A⁻¹) m n := by rw [hmul]; simp [Matrix.one_apply]
  have h2 : ∑ m : Fin 3, w m * (A * A⁻¹) m n = A⁻¹ 0 n := by
    simp only [Matrix.mul_apply, Finset.mul_sum]; rw [Finset.sum_comm]
    have hstep : ∀ j : Fin 3, ∑ m : Fin 3, w m * (A m j * A⁻¹ j n) =
        (∑ m : Fin 3, w m * A m j) * A⁻¹ j n := fun j ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hstep, hwA]; simp [Matrix.one_apply]
  rw [extrapWeights_def, ← h2, ← h1]

/-- Explicit first surface extrapolation weight $w_0 = 15 / 2$ at default ratios $(3, 4, 5)$. -/
theorem extrapWeights_zero_default_zero (h : ℝ) :
    extrapWeights 0 h defaultExtrapRatios 0 = 15 / 2 := by rw [extrapWeights_zero_default_eq]

/-- Explicit second surface extrapolation weight $w_1 = -10$ at default ratios $(3, 4, 5)$. -/
theorem extrapWeights_zero_default_one (h : ℝ) :
    extrapWeights 0 h defaultExtrapRatios 1 = -10 := by rw [extrapWeights_zero_default_eq]

/-- Explicit third surface extrapolation weight $w_2 = 7 / 2$ at default ratios $(3, 4, 5)$. -/
theorem extrapWeights_zero_default_two (h : ℝ) :
    extrapWeights 0 h defaultExtrapRatios 2 = 7 / 2 := by rw [extrapWeights_zero_default_eq]

/-- Scale invariance of `extrapMatrix` along $b = \lambda_0 h$. -/
theorem extrapMatrix_mul_scale (lam₀ : ℝ) {h : ℝ} (hh : 0 < h) (ρ : Fin 3 → ℝ) :
    extrapMatrix (lam₀ * h) h ρ = extrapMatrix lam₀ 1 ρ := by
  ext m j; fin_cases j
  · simp
  · simp only [Fin.mk_one, extrapMatrix_apply_one, mul_one, mul_div_mul_right lam₀ (ρ m) hh.ne']
  · simp only [Fin.reduceFinMk, extrapMatrix_apply_two, mul_one,
      mul_div_mul_right lam₀ (ρ m) hh.ne']

/-- Scale invariance of `extrapWeights` along $b = \lambda_0 h$. -/
theorem extrapWeights_mul_scale (lam₀ : ℝ) {h : ℝ} (hh : 0 < h) (ρ : Fin 3 → ℝ) :
    extrapWeights (lam₀ * h) h ρ = extrapWeights lam₀ 1 ρ := by
  ext m; simp only [extrapWeights_def, extrapMatrix_mul_scale lam₀ hh ρ]

/-- **Quantitative $O(\delta^5) / O(h^5)$ extrapolated regularization error bound.** -/
theorem norm_extrapolate3_sub_le {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (b : ℝ) {h : ℝ} (hh : 0 < h) {ρ : Fin 3 → ℝ}
    (hρ0 : 0 < ρ 0) (hρ01 : ρ 0 < ρ 1) (hρ12 : ρ 1 < ρ 2)
    (uExact c₁ c₂ : V) {uReg : Fin 3 → V} {C : ℝ}
    (hrem : ∀ m : Fin 3, ‖uReg m - (uExact + (ρ m * extrapMomentI0 (b / (ρ m * h))) • c₁ +
      ((ρ m) ^ 3 * extrapMomentI2 (b / (ρ m * h))) • c₂)‖ ≤ C * (ρ m * h) ^ 5) :
    ‖extrapolate3 b h ρ uReg - uExact‖ ≤
      C * (∑ m : Fin 3, |extrapWeights b h ρ m| * (ρ m) ^ 5) * h ^ 5 := by
  let uExp : Fin 3 → V := fun m ↦ uExact + (ρ m * extrapMomentI0 (b / (ρ m * h))) • c₁ +
    ((ρ m) ^ 3 * extrapMomentI2 (b / (ρ m * h))) • c₂
  have hexact : extrapolate3 b h ρ uExp = uExact :=
    extrapolate3_exact_cancellation b hh hρ0 hρ01 hρ12 uExact c₁ c₂ fun _ ↦ rfl
  rw [← hexact, ← extrapolate3_sub, extrapolate3_def]
  calc
    ‖∑ m : Fin 3, extrapWeights b h ρ m • (uReg m - uExp m)‖
        ≤ ∑ m : Fin 3, ‖extrapWeights b h ρ m • (uReg m - uExp m)‖ := norm_sum_le _ _
    _ = ∑ m : Fin 3, |extrapWeights b h ρ m| * ‖uReg m - uExp m‖ :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ m : Fin 3, |extrapWeights b h ρ m| * (C * (ρ m * h) ^ 5) :=
        Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hrem m) (abs_nonneg _)
    _ = C * (∑ m : Fin 3, |extrapWeights b h ρ m| * (ρ m) ^ 5) * h ^ 5 := by
        rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Fifth-order $O(h^5)$ asymptotic convergence** as $h \to 0^+$ along $b(h) = \lambda_0 h$. -/
theorem isBigO_extrapolate3_sub_pow_five {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (lam₀ : ℝ) {ρ : Fin 3 → ℝ} (hρ0 : 0 < ρ 0) (hρ01 : ρ 0 < ρ 1) (hρ12 : ρ 1 < ρ 2)
    (uExact c₁ c₂ : ℝ → V) (uReg : ℝ → Fin 3 → V)
    (hrem : ∀ m : Fin 3, (fun h : ℝ ↦ uReg h m - (uExact h +
      (ρ m * extrapMomentI0 ((lam₀ * h) / (ρ m * h))) • c₁ h +
      ((ρ m) ^ 3 * extrapMomentI2 ((lam₀ * h) / (ρ m * h))) • c₂ h)) =O[𝓝[>] 0]
      (fun h : ℝ ↦ h ^ 5)) :
    (fun h : ℝ ↦ extrapolate3 (lam₀ * h) h ρ (uReg h) - uExact h) =O[𝓝[>] 0]
      (fun h : ℝ ↦ h ^ 5) := by
  have hsum := IsBigO.sum (s := Finset.univ) fun m _ ↦
    (hrem m).const_smul_left (extrapWeights lam₀ 1 ρ m)
  refine hsum.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : 0 < h := hh
  have hexact : extrapolate3 (lam₀ * h) h ρ (fun m ↦ uExact h +
      (ρ m * extrapMomentI0 ((lam₀ * h) / (ρ m * h))) • c₁ h +
      ((ρ m) ^ 3 * extrapMomentI2 ((lam₀ * h) / (ρ m * h))) • c₂ h) = uExact h :=
    extrapolate3_exact_cancellation (lam₀ * h) hh0 hρ0 hρ01 hρ12 (uExact h) (c₁ h) (c₂ h)
      fun _ ↦ rfl
  simp only [Finset.sum_apply, Pi.smul_apply]
  rw [← extrapWeights_mul_scale lam₀ hh0 ρ, ← extrapolate3_def, extrapolate3_sub, hexact]

/-! ### Section 3: Near-field kernel cutoff and IEEE-754 double-precision tail bounds -/

/-- Localized first smoothing factor cutting off to $1$ for $t > 6$. -/
def cutoffSmoothS1 (t : ℝ) : ℝ := if 6 < t then 1 else smoothS1 t

/-- Localized second smoothing factor cutting off to $1$ for $t > 6$. -/
def cutoffSmoothS2 (t : ℝ) : ℝ := if 6 < t then 1 else smoothS2 t

/-- Localized third smoothing factor cutting off to $1$ for $t > 6$. -/
def cutoffSmoothS3 (t : ℝ) : ℝ := if 6 < t then 1 else smoothS3 t

private lemma ite_six_lt_of_gt {α : Type*} {t : ℝ} (ht : 6 < t) (a b : α) :
    (if 6 < t then a else b) = a := ite_eq_left_iff.mpr fun h ↦ absurd ht h
private lemma ite_six_lt_of_le {α : Type*} {t : ℝ} (ht : t ≤ 6) (a b : α) :
    (if 6 < t then a else b) = b := ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)

theorem cutoffSmoothS1_def (t : ℝ) : cutoffSmoothS1 t = if 6 < t then 1 else smoothS1 t := by rfl
theorem cutoffSmoothS2_def (t : ℝ) : cutoffSmoothS2 t = if 6 < t then 1 else smoothS2 t := by rfl
theorem cutoffSmoothS3_def (t : ℝ) : cutoffSmoothS3 t = if 6 < t then 1 else smoothS3 t := by rfl

@[simp, grind =] theorem cutoffSmoothS1_zero : cutoffSmoothS1 0 = 0 := by norm_num [cutoffSmoothS1]
@[simp, grind =] theorem cutoffSmoothS2_zero : cutoffSmoothS2 0 = 0 := by norm_num [cutoffSmoothS2]
@[simp, grind =] theorem cutoffSmoothS3_zero : cutoffSmoothS3 0 = 0 := by norm_num [cutoffSmoothS3]

theorem cutoffSmoothS1_of_gt {t : ℝ} (ht : 6 < t) : cutoffSmoothS1 t = 1 := by
  exact ite_six_lt_of_gt ht _ _
theorem cutoffSmoothS2_of_gt {t : ℝ} (ht : 6 < t) : cutoffSmoothS2 t = 1 := by
  exact ite_six_lt_of_gt ht _ _
theorem cutoffSmoothS3_of_gt {t : ℝ} (ht : 6 < t) : cutoffSmoothS3 t = 1 := by
  exact ite_six_lt_of_gt ht _ _

theorem cutoffSmoothS1_of_le {t : ℝ} (ht : t ≤ 6) : cutoffSmoothS1 t = smoothS1 t := by
  exact ite_six_lt_of_le ht _ _
theorem cutoffSmoothS2_of_le {t : ℝ} (ht : t ≤ 6) : cutoffSmoothS2 t = smoothS2 t := by
  exact ite_six_lt_of_le ht _ _
theorem cutoffSmoothS3_of_le {t : ℝ} (ht : t ≤ 6) : cutoffSmoothS3 t = smoothS3 t := by
  exact ite_six_lt_of_le ht _ _

/-- Localized first radial quotient cutting off to $1 / r$ for $r / \delta > 6$. -/
def cutoffRadial1 (δ r : ℝ) : ℝ := if 6 < r / δ then 1 / r else smoothRadial1 δ r
/-- Localized second radial quotient cutting off to $1 / r^3$ for $r / \delta > 6$. -/
def cutoffRadial2 (δ r : ℝ) : ℝ := if 6 < r / δ then 1 / r ^ 3 else smoothRadial2 δ r
/-- Localized third radial quotient cutting off to $1 / r^5$ for $r / \delta > 6$. -/
def cutoffRadial3 (δ r : ℝ) : ℝ := if 6 < r / δ then 1 / r ^ 5 else smoothRadial3 δ r

theorem cutoffRadial1_def (δ r : ℝ) :
    cutoffRadial1 δ r = if 6 < r / δ then 1 / r else smoothRadial1 δ r := by rfl
theorem cutoffRadial2_def (δ r : ℝ) :
    cutoffRadial2 δ r = if 6 < r / δ then 1 / r ^ 3 else smoothRadial2 δ r := by rfl
theorem cutoffRadial3_def (δ r : ℝ) :
    cutoffRadial3 δ r = if 6 < r / δ then 1 / r ^ 5 else smoothRadial3 δ r := by rfl

@[simp, grind =] theorem cutoffRadial1_zero (δ : ℝ) :
    cutoffRadial1 δ 0 = 2 / (δ * Real.sqrt Real.pi) := by norm_num [cutoffRadial1_def]
@[simp, grind =] theorem cutoffRadial2_zero (δ : ℝ) :
    cutoffRadial2 δ 0 = 4 / (3 * δ ^ 3 * Real.sqrt Real.pi) := by norm_num [cutoffRadial2_def]
@[simp, grind =] theorem cutoffRadial3_zero (δ : ℝ) :
    cutoffRadial3 δ 0 = 8 / (15 * δ ^ 5 * Real.sqrt Real.pi) := by norm_num [cutoffRadial3_def]

theorem cutoffRadial1_of_gt {δ r : ℝ} (ht : 6 < r / δ) : cutoffRadial1 δ r = 1 / r := by
  exact ite_six_lt_of_gt ht _ _
theorem cutoffRadial2_of_gt {δ r : ℝ} (ht : 6 < r / δ) : cutoffRadial2 δ r = 1 / r ^ 3 := by
  exact ite_six_lt_of_gt ht _ _
theorem cutoffRadial3_of_gt {δ r : ℝ} (ht : 6 < r / δ) : cutoffRadial3 δ r = 1 / r ^ 5 := by
  exact ite_six_lt_of_gt ht _ _

theorem cutoffRadial1_of_le {δ r : ℝ} (ht : r / δ ≤ 6) : cutoffRadial1 δ r = smoothRadial1 δ r := by
  exact ite_six_lt_of_le ht _ _
theorem cutoffRadial2_of_le {δ r : ℝ} (ht : r / δ ≤ 6) : cutoffRadial2 δ r = smoothRadial2 δ r := by
  exact ite_six_lt_of_le ht _ _
theorem cutoffRadial3_of_le {δ r : ℝ} (ht : r / δ ≤ 6) : cutoffRadial3 δ r = smoothRadial3 δ r := by
  exact ite_six_lt_of_le ht _ _

theorem cutoffRadial1_of_ne {δ r : ℝ} (hr : r ≠ 0) :
    cutoffRadial1 δ r = cutoffSmoothS1 (r / δ) / r := by
  rw [cutoffRadial1_def, cutoffSmoothS1_def, smoothRadial1_of_ne hr]; split_ifs <;> rfl
theorem cutoffRadial2_of_ne {δ r : ℝ} (hr : r ≠ 0) :
    cutoffRadial2 δ r = cutoffSmoothS2 (r / δ) / r ^ 3 := by
  rw [cutoffRadial2_def, cutoffSmoothS2_def, smoothRadial2_of_ne hr]; split_ifs <;> rfl
theorem cutoffRadial3_of_ne {δ r : ℝ} (hr : r ≠ 0) :
    cutoffRadial3 δ r = cutoffSmoothS3 (r / δ) / r ^ 5 := by
  rw [cutoffRadial3_def, cutoffSmoothS3_def, smoothRadial3_of_ne hr]; split_ifs <;> rfl

/-- Localized regularized Stokeslet kernel preserving the analytical diagonal value at $y = x$. -/
def locRegStokesletKernel (δ : ℝ) (y x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) : ℝ :=
  (if i = j then (1 : ℝ) else 0) * cutoffRadial1 δ ‖y - x‖ +
    (y i - x i) * (y j - x j) * cutoffRadial2 δ ‖y - x‖

theorem locRegStokesletKernel_def (δ : ℝ) (y x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    locRegStokesletKernel δ y x i j =
      (if i = j then (1 : ℝ) else 0) * cutoffRadial1 δ ‖y - x‖ +
        (y i - x i) * (y j - x j) * cutoffRadial2 δ ‖y - x‖ := by rfl

/-- Localized regularized split stresslet kernel preserving the analytical diagonal at $y = x$. -/
def locRegStressletKernel (δ : ℝ) (y x n₀ x₀ : EuclideanSpace ℝ (Fin 3)) (b : ℝ)
    (i j k : Fin 3) : ℝ :=
  -6 * stressletAux1 n₀ (x - x₀) b i j k * cutoffRadial2 δ ‖y - x‖ +
    (-6) * (stressletAux2 n₀ (x - x₀) b i j k -
      (‖y - x‖ ^ 2 - b ^ 2) * stressletAux1 n₀ (x - x₀) b i j k) *
      cutoffRadial3 δ ‖y - x‖

theorem locRegStressletKernel_def (δ : ℝ) (y x n₀ x₀ : EuclideanSpace ℝ (Fin 3)) (b : ℝ)
    (i j k : Fin 3) :
    locRegStressletKernel δ y x n₀ x₀ b i j k =
      -6 * stressletAux1 n₀ (x - x₀) b i j k * cutoffRadial2 δ ‖y - x‖ +
        (-6) * (stressletAux2 n₀ (x - x₀) b i j k -
          (‖y - x‖ ^ 2 - b ^ 2) * stressletAux1 n₀ (x - x₀) b i j k) *
          cutoffRadial3 δ ‖y - x‖ := by rfl

/-- Off-diagonal expression for `locRegStokesletKernel` when $y \ne x$. -/
theorem locRegStokesletKernel_of_ne {δ : ℝ} {y x : EuclideanSpace ℝ (Fin 3)} (hyx : y ≠ x)
    (i j : Fin 3) :
    locRegStokesletKernel δ y x i j =
      (if i = j then (1 : ℝ) else 0) / ‖y - x‖ * cutoffSmoothS1 (‖y - x‖ / δ) +
        (y i - x i) * (y j - x j) / ‖y - x‖ ^ 3 * cutoffSmoothS2 (‖y - x‖ / δ) := by
  have hr : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyx)
  rw [locRegStokesletKernel_def, cutoffRadial1_of_ne hr, cutoffRadial2_of_ne hr]; ring

/-- Off-diagonal expression for `locRegStressletKernel` when $y \ne x$. -/
theorem locRegStressletKernel_of_ne {δ : ℝ} {y x : EuclideanSpace ℝ (Fin 3)} (hyx : y ≠ x)
    (n₀ x₀ : EuclideanSpace ℝ (Fin 3)) (b : ℝ) (i j k : Fin 3) :
    locRegStressletKernel δ y x n₀ x₀ b i j k =
      stressletSplit1 y x n₀ x₀ b i j k * cutoffSmoothS2 (‖y - x‖ / δ) +
        stressletSplit2 y x n₀ x₀ b i j k * cutoffSmoothS3 (‖y - x‖ / δ) := by
  have hr : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyx)
  rw [locRegStressletKernel_def, cutoffRadial2_of_ne hr, cutoffRadial3_of_ne hr,
    stressletSplit1_def, stressletSplit2_def]; ring

/-- Exact diagonal value $\frac{2 \delta_{ij}}{\delta \sqrt{\pi}}$ of `locRegStokesletKernel`. -/
@[simp, grind =] theorem locRegStokesletKernel_self (δ : ℝ) (y : EuclideanSpace ℝ (Fin 3))
    (i j : Fin 3) :
    locRegStokesletKernel δ y y i j = if i = j then 2 / (δ * Real.sqrt Real.pi) else 0 := by
  rw [← regStokesletKernel_self δ y i j, locRegStokesletKernel_def, regStokesletKernel_def]; simp

/-- Exact diagonal value of `locRegStressletKernel` at $x = y$. -/
@[grind =] theorem locRegStressletKernel_self (δ : ℝ) (y n₀ x₀ : EuclideanSpace ℝ (Fin 3)) (b : ℝ)
    (i j k : Fin 3) :
    locRegStressletKernel δ y y n₀ x₀ b i j k =
      -8 * stressletAux1 n₀ (y - x₀) b i j k / (δ ^ 3 * Real.sqrt Real.pi) -
        16 * (stressletAux2 n₀ (y - x₀) b i j k +
          b ^ 2 * stressletAux1 n₀ (y - x₀) b i j k) / (5 * δ ^ 5 * Real.sqrt Real.pi) := by
  rw [← regStressletKernel_self δ y n₀ x₀ b i j k, locRegStressletKernel_def,
    regStressletKernel_def]; simp

/-- On-surface target-coincident value `locRegStressletKernel δ x₀ x₀ n₀ x₀ 0 i j k = 0`. -/
@[simp, grind =] theorem locRegStressletKernel_self_zero (δ : ℝ) (n₀ x₀ : EuclideanSpace ℝ (Fin 3))
    (i j k : Fin 3) : locRegStressletKernel δ x₀ x₀ n₀ x₀ 0 i j k = 0 := by
  simp [locRegStressletKernel_def, stressletAux1_def, stressletAux2_def]

/-- Inside $6 \delta$, `locRegStokesletKernel` coincides with `regStokesletKernel` everywhere. -/
theorem locRegStokesletKernel_eq_regStokesletKernel {δ : ℝ} (hδ : 0 < δ)
    {y x : EuclideanSpace ℝ (Fin 3)} (hr : ‖y - x‖ ≤ 6 * δ) (i j : Fin 3) :
    locRegStokesletKernel δ y x i j = regStokesletKernel δ y x i j := by
  have ht : ‖y - x‖ / δ ≤ 6 := (div_le_iff₀ hδ).mpr hr
  rw [locRegStokesletKernel_def, regStokesletKernel_def, cutoffRadial1_of_le ht,
    cutoffRadial2_of_le ht]

/-- Inside $6 \delta$, `locRegStressletKernel` coincides with `regStressletKernel` everywhere. -/
theorem locRegStressletKernel_eq_regStressletKernel {δ : ℝ} (hδ : 0 < δ)
    {y x n₀ x₀ : EuclideanSpace ℝ (Fin 3)} (hr : ‖y - x‖ ≤ 6 * δ) (b : ℝ) (i j k : Fin 3) :
    locRegStressletKernel δ y x n₀ x₀ b i j k = regStressletKernel δ y x n₀ x₀ b i j k := by
  have ht : ‖y - x‖ / δ ≤ 6 := (div_le_iff₀ hδ).mpr hr
  rw [locRegStressletKernel_def, regStressletKernel_def, cutoffRadial2_of_le ht,
    cutoffRadial3_of_le ht]

/-- Beyond $6 \delta$, `locRegStokesletKernel` coincides identically with `stokesletKernel`. -/
theorem locRegStokesletKernel_eq_stokesletKernel {δ : ℝ} (hδ : 0 < δ)
    {y x : EuclideanSpace ℝ (Fin 3)} (hr : 6 * δ < ‖y - x‖) (i j : Fin 3) :
    locRegStokesletKernel δ y x i j = stokesletKernel y x i j := by
  have ht : 6 < ‖y - x‖ / δ := (lt_div_iff₀ hδ).mpr hr
  rw [locRegStokesletKernel_def, stokesletKernel_def, cutoffRadial1_of_gt ht,
    cutoffRadial2_of_gt ht]; ring

/-- Beyond $6 \delta$ along $y = x_0 + b n_0$, `locRegStressletKernel` equals `stressletKernel`. -/
theorem locRegStressletKernel_eq_stressletKernel {δ : ℝ} (hδ : 0 < δ)
    {y x n₀ x₀ : EuclideanSpace ℝ (Fin 3)} {b : ℝ} (hy : y = x₀ + b • n₀)
    (hr : 6 * δ < ‖y - x‖) (i j k : Fin 3) :
    locRegStressletKernel δ y x n₀ x₀ b i j k = stressletKernel y x i j k := by
  have ht : 6 < ‖y - x‖ / δ := (lt_div_iff₀ hδ).mpr hr
  rw [locRegStressletKernel_def, cutoffRadial2_of_gt ht, cutoffRadial3_of_gt ht,
    stressletKernel_eq_add_split hy x i j k, stressletSplit1_def, stressletSplit2_def]; ring

/-- Localized fifth-order on-surface first smoothing factor cutting off to $1$ for $t > 6$. -/
def cutoffSharpSmoothS1 (t : ℝ) : ℝ := if 6 < t then 1 else sharpSmoothS1 t
/-- Localized fifth-order on-surface second smoothing factor cutting off to $1$ for $t > 6$. -/
def cutoffSharpSmoothS2 (t : ℝ) : ℝ := if 6 < t then 1 else sharpSmoothS2 t
/-- Localized fifth-order on-surface third smoothing factor cutting off to $1$ for $t > 6$. -/
def cutoffSharpSmoothS3 (t : ℝ) : ℝ := if 6 < t then 1 else sharpSmoothS3 t

theorem cutoffSharpSmoothS1_def (t : ℝ) :
    cutoffSharpSmoothS1 t = if 6 < t then 1 else sharpSmoothS1 t := by rfl
theorem cutoffSharpSmoothS2_def (t : ℝ) :
    cutoffSharpSmoothS2 t = if 6 < t then 1 else sharpSmoothS2 t := by rfl
theorem cutoffSharpSmoothS3_def (t : ℝ) :
    cutoffSharpSmoothS3 t = if 6 < t then 1 else sharpSmoothS3 t := by rfl

@[simp, grind =] theorem cutoffSharpSmoothS1_zero : cutoffSharpSmoothS1 0 = 0 := by
  norm_num [cutoffSharpSmoothS1_def]
@[simp, grind =] theorem cutoffSharpSmoothS2_zero : cutoffSharpSmoothS2 0 = 0 := by
  norm_num [cutoffSharpSmoothS2_def]
@[simp, grind =] theorem cutoffSharpSmoothS3_zero : cutoffSharpSmoothS3 0 = 0 := by
  norm_num [cutoffSharpSmoothS3_def]

theorem cutoffSharpSmoothS1_of_gt {t : ℝ} (ht : 6 < t) : cutoffSharpSmoothS1 t = 1 := by
  exact ite_six_lt_of_gt ht _ _
theorem cutoffSharpSmoothS2_of_gt {t : ℝ} (ht : 6 < t) : cutoffSharpSmoothS2 t = 1 := by
  exact ite_six_lt_of_gt ht _ _
theorem cutoffSharpSmoothS3_of_gt {t : ℝ} (ht : 6 < t) : cutoffSharpSmoothS3 t = 1 := by
  exact ite_six_lt_of_gt ht _ _

theorem cutoffSharpSmoothS1_of_le {t : ℝ} (ht : t ≤ 6) :
    cutoffSharpSmoothS1 t = sharpSmoothS1 t := by exact ite_six_lt_of_le ht _ _
theorem cutoffSharpSmoothS2_of_le {t : ℝ} (ht : t ≤ 6) :
    cutoffSharpSmoothS2 t = sharpSmoothS2 t := by exact ite_six_lt_of_le ht _ _
theorem cutoffSharpSmoothS3_of_le {t : ℝ} (ht : t ≤ 6) :
    cutoffSharpSmoothS3 t = sharpSmoothS3 t := by exact ite_six_lt_of_le ht _ _

/-- Localized fifth-order first radial quotient cutting off to $1 / r$ for $r / \delta > 6$. -/
def cutoffSharpRadial1 (δ r : ℝ) : ℝ := if 6 < r / δ then 1 / r else sharpRadial1 δ r
/-- Localized fifth-order second radial quotient cutting off to $1 / r^3$ for $r / \delta > 6$. -/
def cutoffSharpRadial2 (δ r : ℝ) : ℝ := if 6 < r / δ then 1 / r ^ 3 else sharpRadial2 δ r
/-- Localized fifth-order third radial quotient cutting off to $1 / r^5$ for $r / \delta > 6$. -/
def cutoffSharpRadial3 (δ r : ℝ) : ℝ := if 6 < r / δ then 1 / r ^ 5 else sharpRadial3 δ r

theorem cutoffSharpRadial1_def (δ r : ℝ) :
    cutoffSharpRadial1 δ r = if 6 < r / δ then 1 / r else sharpRadial1 δ r := by rfl
theorem cutoffSharpRadial2_def (δ r : ℝ) :
    cutoffSharpRadial2 δ r = if 6 < r / δ then 1 / r ^ 3 else sharpRadial2 δ r := by rfl
theorem cutoffSharpRadial3_def (δ r : ℝ) :
    cutoffSharpRadial3 δ r = if 6 < r / δ then 1 / r ^ 5 else sharpRadial3 δ r := by rfl

@[simp, grind =] theorem cutoffSharpRadial1_zero (δ : ℝ) :
    cutoffSharpRadial1 δ 0 = 16 / (3 * δ * Real.sqrt Real.pi) := by
  norm_num [cutoffSharpRadial1_def]
@[simp, grind =] theorem cutoffSharpRadial2_zero (δ : ℝ) :
    cutoffSharpRadial2 δ 0 = 32 / (3 * δ ^ 3 * Real.sqrt Real.pi) := by
  norm_num [cutoffSharpRadial2_def]
@[simp, grind =] theorem cutoffSharpRadial3_zero (δ : ℝ) :
    cutoffSharpRadial3 δ 0 = 64 / (45 * δ ^ 5 * Real.sqrt Real.pi) := by
  norm_num [cutoffSharpRadial3_def]

theorem cutoffSharpRadial1_of_gt {δ r : ℝ} (ht : 6 < r / δ) : cutoffSharpRadial1 δ r = 1 / r := by
  exact ite_six_lt_of_gt ht _ _
theorem cutoffSharpRadial2_of_gt {δ r : ℝ} (ht : 6 < r / δ) :
    cutoffSharpRadial2 δ r = 1 / r ^ 3 := by exact ite_six_lt_of_gt ht _ _
theorem cutoffSharpRadial3_of_gt {δ r : ℝ} (ht : 6 < r / δ) :
    cutoffSharpRadial3 δ r = 1 / r ^ 5 := by exact ite_six_lt_of_gt ht _ _

theorem cutoffSharpRadial1_of_le {δ r : ℝ} (ht : r / δ ≤ 6) :
    cutoffSharpRadial1 δ r = sharpRadial1 δ r := by exact ite_six_lt_of_le ht _ _
theorem cutoffSharpRadial2_of_le {δ r : ℝ} (ht : r / δ ≤ 6) :
    cutoffSharpRadial2 δ r = sharpRadial2 δ r := by exact ite_six_lt_of_le ht _ _
theorem cutoffSharpRadial3_of_le {δ r : ℝ} (ht : r / δ ≤ 6) :
    cutoffSharpRadial3 δ r = sharpRadial3 δ r := by exact ite_six_lt_of_le ht _ _

theorem cutoffSharpRadial1_of_ne {δ r : ℝ} (hr : r ≠ 0) :
    cutoffSharpRadial1 δ r = cutoffSharpSmoothS1 (r / δ) / r := by
  rw [cutoffSharpRadial1_def, cutoffSharpSmoothS1_def, sharpRadial1_of_ne hr]; split_ifs <;> rfl
theorem cutoffSharpRadial2_of_ne {δ r : ℝ} (hr : r ≠ 0) :
    cutoffSharpRadial2 δ r = cutoffSharpSmoothS2 (r / δ) / r ^ 3 := by
  rw [cutoffSharpRadial2_def, cutoffSharpSmoothS2_def, sharpRadial2_of_ne hr]; split_ifs <;> rfl
theorem cutoffSharpRadial3_of_ne {δ r : ℝ} (hr : r ≠ 0) :
    cutoffSharpRadial3 δ r = cutoffSharpSmoothS3 (r / δ) / r ^ 5 := by
  rw [cutoffSharpRadial3_def, cutoffSharpSmoothS3_def, sharpRadial3_of_ne hr]; split_ifs <;> rfl

/-- Localized fifth-order on-surface regularized Stokeslet kernel smooth at $y = x$. -/
def locSharpRegStokesletKernel (δ : ℝ) (y x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) : ℝ :=
  (if i = j then (1 : ℝ) else 0) * cutoffSharpRadial1 δ ‖y - x‖ +
    (y i - x i) * (y j - x j) * cutoffSharpRadial2 δ ‖y - x‖

theorem locSharpRegStokesletKernel_def (δ : ℝ) (y x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    locSharpRegStokesletKernel δ y x i j =
      (if i = j then (1 : ℝ) else 0) * cutoffSharpRadial1 δ ‖y - x‖ +
        (y i - x i) * (y j - x j) * cutoffSharpRadial2 δ ‖y - x‖ := by rfl

/-- Localized fifth-order on-surface regularized split stresslet kernel smooth at $y = x$. -/
def locSharpRegStressletKernel (δ : ℝ) (y x n₀ x₀ : EuclideanSpace ℝ (Fin 3)) (b : ℝ)
    (i j k : Fin 3) : ℝ :=
  -6 * stressletAux1 n₀ (x - x₀) b i j k * cutoffSharpRadial2 δ ‖y - x‖ +
    (-6) * (stressletAux2 n₀ (x - x₀) b i j k -
      (‖y - x‖ ^ 2 - b ^ 2) * stressletAux1 n₀ (x - x₀) b i j k) *
      cutoffSharpRadial3 δ ‖y - x‖

theorem locSharpRegStressletKernel_def (δ : ℝ) (y x n₀ x₀ : EuclideanSpace ℝ (Fin 3)) (b : ℝ)
    (i j k : Fin 3) :
    locSharpRegStressletKernel δ y x n₀ x₀ b i j k =
      -6 * stressletAux1 n₀ (x - x₀) b i j k * cutoffSharpRadial2 δ ‖y - x‖ +
        (-6) * (stressletAux2 n₀ (x - x₀) b i j k -
          (‖y - x‖ ^ 2 - b ^ 2) * stressletAux1 n₀ (x - x₀) b i j k) *
          cutoffSharpRadial3 δ ‖y - x‖ := by rfl

/-- Off-diagonal expression for `locSharpRegStokesletKernel` when $y \ne x$. -/
theorem locSharpRegStokesletKernel_of_ne {δ : ℝ} {y x : EuclideanSpace ℝ (Fin 3)} (hyx : y ≠ x)
    (i j : Fin 3) :
    locSharpRegStokesletKernel δ y x i j =
      (if i = j then (1 : ℝ) else 0) / ‖y - x‖ * cutoffSharpSmoothS1 (‖y - x‖ / δ) +
        (y i - x i) * (y j - x j) / ‖y - x‖ ^ 3 * cutoffSharpSmoothS2 (‖y - x‖ / δ) := by
  have hr : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyx)
  rw [locSharpRegStokesletKernel_def, cutoffSharpRadial1_of_ne hr, cutoffSharpRadial2_of_ne hr]
  ring

/-- Off-diagonal expression for `locSharpRegStressletKernel` when $y \ne x$. -/
theorem locSharpRegStressletKernel_of_ne {δ : ℝ} {y x : EuclideanSpace ℝ (Fin 3)} (hyx : y ≠ x)
    (n₀ x₀ : EuclideanSpace ℝ (Fin 3)) (b : ℝ) (i j k : Fin 3) :
    locSharpRegStressletKernel δ y x n₀ x₀ b i j k =
      stressletSplit1 y x n₀ x₀ b i j k * cutoffSharpSmoothS2 (‖y - x‖ / δ) +
        stressletSplit2 y x n₀ x₀ b i j k * cutoffSharpSmoothS3 (‖y - x‖ / δ) := by
  have hr : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyx)
  rw [locSharpRegStressletKernel_def, cutoffSharpRadial2_of_ne hr, cutoffSharpRadial3_of_ne hr,
    stressletSplit1_def, stressletSplit2_def]; ring

/-- Diagonal value $\frac{16 \delta_{ij}}{3 \delta \sqrt{\pi}}$ of `locSharpRegStokesletKernel`. -/
@[simp, grind =] theorem locSharpRegStokesletKernel_self (δ : ℝ) (y : EuclideanSpace ℝ (Fin 3))
    (i j : Fin 3) :
    locSharpRegStokesletKernel δ y y i j =
      if i = j then 16 / (3 * δ * Real.sqrt Real.pi) else 0 := by
  rw [← sharpRegStokesletKernel_self δ y i j, locSharpRegStokesletKernel_def,
    sharpRegStokesletKernel_def]; simp

/-- Exact diagonal value of `locSharpRegStressletKernel` at $x = y$. -/
@[grind =] theorem locSharpRegStressletKernel_self (δ : ℝ) (y n₀ x₀ : EuclideanSpace ℝ (Fin 3))
    (b : ℝ) (i j k : Fin 3) :
    locSharpRegStressletKernel δ y y n₀ x₀ b i j k =
      -64 * stressletAux1 n₀ (y - x₀) b i j k / (δ ^ 3 * Real.sqrt Real.pi) -
        128 * (stressletAux2 n₀ (y - x₀) b i j k +
          b ^ 2 * stressletAux1 n₀ (y - x₀) b i j k) / (15 * δ ^ 5 * Real.sqrt Real.pi) := by
  rw [← sharpRegStressletKernel_self δ y n₀ x₀ b i j k, locSharpRegStressletKernel_def,
    sharpRegStressletKernel_def]; simp

/-- On-surface target-coincident value `locSharpRegStressletKernel δ x₀ x₀ n₀ x₀ 0 i j k = 0`. -/
@[simp, grind =] theorem locSharpRegStressletKernel_self_zero (δ : ℝ)
    (n₀ x₀ : EuclideanSpace ℝ (Fin 3)) (i j k : Fin 3) :
    locSharpRegStressletKernel δ x₀ x₀ n₀ x₀ 0 i j k = 0 := by
  simp [locSharpRegStressletKernel_def, stressletAux1_def, stressletAux2_def]

/-- Inside $6 \delta$, `locSharpRegStokesletKernel` coincides with `sharpRegStokesletKernel`. -/
theorem locSharpRegStokesletKernel_eq_sharpRegStokesletKernel {δ : ℝ} (hδ : 0 < δ)
    {y x : EuclideanSpace ℝ (Fin 3)} (hr : ‖y - x‖ ≤ 6 * δ) (i j : Fin 3) :
    locSharpRegStokesletKernel δ y x i j = sharpRegStokesletKernel δ y x i j := by
  have ht : ‖y - x‖ / δ ≤ 6 := (div_le_iff₀ hδ).mpr hr
  rw [locSharpRegStokesletKernel_def, sharpRegStokesletKernel_def, cutoffSharpRadial1_of_le ht,
    cutoffSharpRadial2_of_le ht]

/-- Inside $6 \delta$, `locSharpRegStressletKernel` coincides with `sharpRegStressletKernel`. -/
theorem locSharpRegStressletKernel_eq_sharpRegStressletKernel {δ : ℝ} (hδ : 0 < δ)
    {y x n₀ x₀ : EuclideanSpace ℝ (Fin 3)} (hr : ‖y - x‖ ≤ 6 * δ) (b : ℝ) (i j k : Fin 3) :
    locSharpRegStressletKernel δ y x n₀ x₀ b i j k =
      sharpRegStressletKernel δ y x n₀ x₀ b i j k := by
  have ht : ‖y - x‖ / δ ≤ 6 := (div_le_iff₀ hδ).mpr hr
  rw [locSharpRegStressletKernel_def, sharpRegStressletKernel_def, cutoffSharpRadial2_of_le ht,
    cutoffSharpRadial3_of_le ht]

/-- Beyond $6 \delta$, `locSharpRegStokesletKernel` coincides identically with `stokesletKernel`. -/
theorem locSharpRegStokesletKernel_eq_stokesletKernel {δ : ℝ} (hδ : 0 < δ)
    {y x : EuclideanSpace ℝ (Fin 3)} (hr : 6 * δ < ‖y - x‖) (i j : Fin 3) :
    locSharpRegStokesletKernel δ y x i j = stokesletKernel y x i j := by
  have ht : 6 < ‖y - x‖ / δ := (lt_div_iff₀ hδ).mpr hr
  rw [locSharpRegStokesletKernel_def, stokesletKernel_def, cutoffSharpRadial1_of_gt ht,
    cutoffSharpRadial2_of_gt ht]; ring

/-- Far-field identity `locSharpRegStressletKernel = stressletKernel` for $r > 6\delta$. -/
theorem locSharpRegStressletKernel_eq_stressletKernel {δ : ℝ} (hδ : 0 < δ)
    {y x n₀ x₀ : EuclideanSpace ℝ (Fin 3)} {b : ℝ} (hy : y = x₀ + b • n₀)
    (hr : 6 * δ < ‖y - x‖) (i j k : Fin 3) :
    locSharpRegStressletKernel δ y x n₀ x₀ b i j k = stressletKernel y x i j k := by
  have ht : 6 < ‖y - x‖ / δ := (lt_div_iff₀ hδ).mpr hr
  rw [locSharpRegStressletKernel_def, cutoffSharpRadial2_of_gt ht, cutoffSharpRadial3_of_gt ht,
    stressletKernel_eq_add_split hy x i j k, stressletSplit1_def, stressletSplit2_def]; ring

private lemma exp_neg_36_div_12_sqrt_pi_lt_eps {t : ℝ} (ht : 6 ≤ t) :
    Real.exp (-t ^ 2) / (12 * Real.sqrt Real.pi) < (2 : ℝ) ^ (-53 : ℤ) := by
  have hexp6 : (300 : ℝ) < Real.exp 6 := lt_of_lt_of_le
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 6) 8)
  have hexp36 : (300 : ℝ) ^ 6 < Real.exp 36 := by
    have hpow : (Real.exp 6) ^ 6 = Real.exp 36 := by rw [← Real.exp_nat_mul]; norm_num
    exact hpow ▸ pow_lt_pow_left₀ hexp6 (by norm_num) (by decide)
  have hpi : (7 / 4 : ℝ) < Real.sqrt Real.pi := by
    rw [Real.lt_sqrt (by norm_num)]; linarith [Real.pi_gt_d2]
  have hden : (2 : ℝ) ^ (53 : ℕ) < 12 * Real.sqrt Real.pi * Real.exp 36 :=
    lt_trans (by norm_num : (2 : ℝ) ^ (53 : ℕ) < 12 * (7 / 4 : ℝ) * (300 : ℝ) ^ 6)
      (mul_lt_mul'' (by linarith) hexp36 (by norm_num) (by norm_num))
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  refine (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith : -t ^ 2 ≤ -36))
    (by positivity)).trans_lt ?_
  rw [Real.exp_neg 36, inv_eq_one_div, div_div, mul_comm (Real.exp 36)]
  exact (one_div_lt_one_div_of_lt (by positivity) hden).trans_eq (by norm_num)

/-- **Unconditional IEEE-754 double-precision tail bound for $(1 - s_1(t)) / t$.** -/
theorem one_sub_smoothS1_div_bounds {t : ℝ} (ht : 6 ≤ t) :
    0 < (1 - smoothS1 t) / t ∧ (1 - smoothS1 t) / t < (2 : ℝ) ^ (-53 : ℤ) := by
  have ht0 : 0 < t := by linarith
  refine ⟨div_pos (sub_pos.mpr (smoothS1_lt_one t)) ht0, ?_⟩
  rw [show 1 - smoothS1 t = TauCeti.Real.erfc t by rw [smoothS1_def, TauCeti.Real.erfc_def]]
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  refine ((div_le_div_of_nonneg_right (erfc_le_komatsu_simple ht0) ht0.le).trans ?_).trans_lt
    (exp_neg_36_div_12_sqrt_pi_lt_eps ht)
  rw [show (Real.exp (-t ^ 2) / (Real.sqrt Real.pi * t)) / t =
    Real.exp (-t ^ 2) / (t ^ 2 * Real.sqrt Real.pi) by rw [div_div]; ring]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
    (mul_le_mul_of_nonneg_right (by nlinarith) hsqrt_pos.le)

/-- **Unconditional IEEE-754 double-precision tail bound for $(1 - s_2(t)) / t^3$.** -/
theorem one_sub_smoothS2_div_pow_three_bounds {t : ℝ} (ht : 6 ≤ t) :
    0 < (1 - smoothS2 t) / t ^ 3 ∧ (1 - smoothS2 t) / t ^ 3 < (2 : ℝ) ^ (-53 : ℤ) := by
  have ht0 : 0 < t := by linarith
  refine ⟨div_pos (sub_pos.mpr (smoothS2_lt_one t)) (pow_pos ht0 3), ?_⟩
  rw [show 1 - smoothS2 t = TauCeti.Real.erfc t +
      (2 / Real.sqrt Real.pi) * t * Real.exp (-t ^ 2) by
    rw [smoothS2_def, ← sub_add, ← TauCeti.Real.erfc_def]]
  have hkom := erfc_le_komatsu_simple ht0
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hnum : TauCeti.Real.erfc t + (2 / Real.sqrt Real.pi) * t * Real.exp (-t ^ 2) ≤
      (3 * t / Real.sqrt Real.pi) * Real.exp (-t ^ 2) := by
    have heq : Real.exp (-t ^ 2) / (Real.sqrt Real.pi * t) +
        (2 / Real.sqrt Real.pi) * t * Real.exp (-t ^ 2) =
        ((1 + 2 * t ^ 2) / (Real.sqrt Real.pi * t)) * Real.exp (-t ^ 2) := by
      field_simp [hsqrt_pos.ne', ht0.ne']
    have hbd : (1 + 2 * t ^ 2) / (Real.sqrt Real.pi * t) ≤ 3 * t / Real.sqrt Real.pi := by
      rw [div_le_div_iff₀ (by positivity) hsqrt_pos]
      exact (mul_le_mul_of_nonneg_right (by nlinarith : 1 + 2 * t ^ 2 ≤ 3 * t ^ 2)
        hsqrt_pos.le).trans_eq (by ring)
    linarith [mul_le_mul_of_nonneg_right hbd (Real.exp_pos (-t ^ 2)).le]
  refine ((div_le_div_of_nonneg_right hnum (pow_nonneg ht0.le 3)).trans ?_).trans_lt
    (exp_neg_36_div_12_sqrt_pi_lt_eps ht)
  rw [show ((3 * t / Real.sqrt Real.pi) * Real.exp (-t ^ 2)) / t ^ 3 =
    Real.exp (-t ^ 2) / ((t ^ 2 / 3) * Real.sqrt Real.pi) by field_simp [hsqrt_pos.ne', ht0.ne']]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
    (mul_le_mul_of_nonneg_right (by nlinarith) hsqrt_pos.le)

/-- **Unconditional IEEE-754 double-precision tail bound for $(1 - s_3(t)) / t^5$.** -/
theorem one_sub_smoothS3_div_pow_five_bounds {t : ℝ} (ht : 6 ≤ t) :
    0 < (1 - smoothS3 t) / t ^ 5 ∧ (1 - smoothS3 t) / t ^ 5 < (2 : ℝ) ^ (-53 : ℤ) := by
  have ht0 : 0 < t := by linarith
  refine ⟨div_pos (sub_pos.mpr (smoothS3_lt_one t)) (pow_pos ht0 5), ?_⟩
  rw [show 1 - smoothS3 t = TauCeti.Real.erfc t +
      (2 / Real.sqrt Real.pi) * (t + (2 / 3 : ℝ) * t ^ 3) * Real.exp (-t ^ 2) by
    rw [smoothS3_def, ← sub_add, ← TauCeti.Real.erfc_def]]
  have hkom := erfc_le_komatsu_simple ht0
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hnum : TauCeti.Real.erfc t +
      (2 / Real.sqrt Real.pi) * (t + (2 / 3 : ℝ) * t ^ 3) * Real.exp (-t ^ 2) ≤
      (2 * t ^ 3 / Real.sqrt Real.pi) * Real.exp (-t ^ 2) := by
    have heq : Real.exp (-t ^ 2) / (Real.sqrt Real.pi * t) +
        (2 / Real.sqrt Real.pi) * (t + (2 / 3 : ℝ) * t ^ 3) * Real.exp (-t ^ 2) =
        ((3 + 6 * t ^ 2 + 4 * t ^ 4) / (3 * Real.sqrt Real.pi * t)) * Real.exp (-t ^ 2) := by
      field_simp [hsqrt_pos.ne', ht0.ne']; ring
    have hbd : (3 + 6 * t ^ 2 + 4 * t ^ 4) / (3 * Real.sqrt Real.pi * t) ≤
        2 * t ^ 3 / Real.sqrt Real.pi := by
      rw [div_le_div_iff₀ (by positivity) hsqrt_pos]
      have hp : 3 + 6 * t ^ 2 + 4 * t ^ 4 ≤ 6 * t ^ 4 := by
        have hsq : 36 ≤ t ^ 2 := by nlinarith
        nlinarith
      exact (mul_le_mul_of_nonneg_right hp hsqrt_pos.le).trans_eq (by ring)
    linarith [mul_le_mul_of_nonneg_right hbd (Real.exp_pos (-t ^ 2)).le]
  refine ((div_le_div_of_nonneg_right hnum (pow_nonneg ht0.le 5)).trans ?_).trans_lt
    (exp_neg_36_div_12_sqrt_pi_lt_eps ht)
  rw [show ((2 * t ^ 3 / Real.sqrt Real.pi) * Real.exp (-t ^ 2)) / t ^ 5 =
    Real.exp (-t ^ 2) / ((t ^ 2 / 2) * Real.sqrt Real.pi) by field_simp [hsqrt_pos.ne', ht0.ne']]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
    (mul_le_mul_of_nonneg_right (by nlinarith) hsqrt_pos.le)

/-! ### Section 4: Near-far discretized sum splitting and far-field reuse -/

/-- Near-field quadrature point subset $\{x \in Q \mid \|y - x\| \le r_{\mathrm{near}}\}$. -/
def nearPoints (y : EuclideanSpace ℝ (Fin 3)) (rNear : ℝ)
    (Q : Finset (EuclideanSpace ℝ (Fin 3))) : Finset (EuclideanSpace ℝ (Fin 3)) :=
  Q.filter fun x ↦ ‖y - x‖ ≤ rNear

/-- Far-field quadrature point subset $\{x \in Q \mid r_{\mathrm{near}} < \|y - x\|\}$. -/
def farPoints (y : EuclideanSpace ℝ (Fin 3)) (rNear : ℝ)
    (Q : Finset (EuclideanSpace ℝ (Fin 3))) : Finset (EuclideanSpace ℝ (Fin 3)) :=
  Q.filter fun x ↦ rNear < ‖y - x‖

theorem nearPoints_def (y : EuclideanSpace ℝ (Fin 3)) (rNear : ℝ)
    (Q : Finset (EuclideanSpace ℝ (Fin 3))) :
    nearPoints y rNear Q = Q.filter fun x ↦ ‖y - x‖ ≤ rNear := by rw [nearPoints]

theorem farPoints_def (y : EuclideanSpace ℝ (Fin 3)) (rNear : ℝ)
    (Q : Finset (EuclideanSpace ℝ (Fin 3))) :
    farPoints y rNear Q = Q.filter fun x ↦ rNear < ‖y - x‖ := by rw [farPoints]

@[simp, grind =] theorem mem_nearPoints {y x : EuclideanSpace ℝ (Fin 3)} {rNear : ℝ}
    {Q : Finset (EuclideanSpace ℝ (Fin 3))} :
    x ∈ nearPoints y rNear Q ↔ x ∈ Q ∧ ‖y - x‖ ≤ rNear := by rw [nearPoints_def, Finset.mem_filter]
@[simp, grind =] theorem mem_farPoints {y x : EuclideanSpace ℝ (Fin 3)} {rNear : ℝ}
    {Q : Finset (EuclideanSpace ℝ (Fin 3))} :
    x ∈ farPoints y rNear Q ↔ x ∈ Q ∧ rNear < ‖y - x‖ := by rw [farPoints_def, Finset.mem_filter]

/-- Disjointness of `nearPoints` and `farPoints`. -/
theorem disjoint_nearPoints_farPoints (y : EuclideanSpace ℝ (Fin 3)) (rNear : ℝ)
    (Q : Finset (EuclideanSpace ℝ (Fin 3))) :
    Disjoint (nearPoints y rNear Q) (farPoints y rNear Q) :=
  Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
    not_lt_of_ge (mem_nearPoints.mp hx1).2 (mem_farPoints.mp hx2).2

/-- Exact partition $Q = Q_{\mathrm{near}} \cup Q_{\mathrm{far}}$. -/
theorem nearPoints_union_farPoints (y : EuclideanSpace ℝ (Fin 3)) (rNear : ℝ)
    (Q : Finset (EuclideanSpace ℝ (Fin 3))) :
    nearPoints y rNear Q ∪ farPoints y rNear Q = Q := by
  ext x; simp only [Finset.mem_union, mem_nearPoints, mem_farPoints]
  exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦
    (le_or_gt ‖y - x‖ rNear).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩)⟩

/-- Cardinality partition $|Q_{\mathrm{near}}| + |Q_{\mathrm{far}}| = |Q|$. -/
theorem card_nearPoints_add_card_farPoints (y : EuclideanSpace ℝ (Fin 3)) (rNear : ℝ)
    (Q : Finset (EuclideanSpace ℝ (Fin 3))) :
    (nearPoints y rNear Q).card + (farPoints y rNear Q).card = Q.card := by
  rw [← Finset.card_union_of_disjoint (disjoint_nearPoints_farPoints y rNear Q),
    nearPoints_union_farPoints]

/-- Kernel evaluation count identity $|Q_{\mathrm{far}}| + 3 |Q_{\mathrm{near}}| =
|Q| + 2 |Q_{\mathrm{near}}|$ under far-field reuse across three smoothing parameters. -/
theorem far_add_three_mul_near_card (y : EuclideanSpace ℝ (Fin 3)) (rNear : ℝ)
    (Q : Finset (EuclideanSpace ℝ (Fin 3))) :
    (farPoints y rNear Q).card + 3 * (nearPoints y rNear Q).card =
      Q.card + 2 * (nearPoints y rNear Q).card := by
  have h := card_nearPoints_add_card_farPoints y rNear Q; omega

/-- Discretized localized regularized Stokes single-layer sum over $Q$. -/
def locRegSingleLayerSum (δ : ℝ) (Q : Finset (EuclideanSpace ℝ (Fin 3)))
    (w : EuclideanSpace ℝ (Fin 3) → ℝ) (n f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦ (1 / (8 * Real.pi)) * ∑ x ∈ Q, w x *
    ∑ j : Fin 3, locRegStokesletKernel δ y x i j * (f x j - inner ℝ (f x₀) (n x₀) * n x j)

theorem locRegSingleLayerSum_def (δ : ℝ) (Q : Finset (EuclideanSpace ℝ (Fin 3)))
    (w : EuclideanSpace ℝ (Fin 3) → ℝ) (n f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) :
    locRegSingleLayerSum δ Q w n f x₀ y = WithLp.toLp 2 fun i ↦ (1 / (8 * Real.pi)) * ∑ x ∈ Q, w x *
      ∑ j : Fin 3, locRegStokesletKernel δ y x i j * (f x j - inner ℝ (f x₀) (n x₀) * n x j) := by
  rw [locRegSingleLayerSum]

/-- Far-field unregularized discretized Stokes single-layer sum ($\delta$-independent). -/
def farSingleLayerSum (rNear : ℝ) (Q : Finset (EuclideanSpace ℝ (Fin 3)))
    (w : EuclideanSpace ℝ (Fin 3) → ℝ) (n f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦ (1 / (8 * Real.pi)) * ∑ x ∈ farPoints y rNear Q, w x *
    ∑ j : Fin 3, stokesletKernel y x i j * (f x j - inner ℝ (f x₀) (n x₀) * n x j)

theorem farSingleLayerSum_def (rNear : ℝ) (Q : Finset (EuclideanSpace ℝ (Fin 3)))
    (w : EuclideanSpace ℝ (Fin 3) → ℝ) (n f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) :
    farSingleLayerSum rNear Q w n f x₀ y = WithLp.toLp 2 fun i ↦
      (1 / (8 * Real.pi)) * ∑ x ∈ farPoints y rNear Q, w x *
        ∑ j : Fin 3, stokesletKernel y x i j * (f x j - inner ℝ (f x₀) (n x₀) * n x j) := by
  rw [farSingleLayerSum]

/-- Discretized localized regularized Stokes double-layer sum over $Q$ including the jump term. -/
def locRegDoubleLayerSum (δ : ℝ) (Q : Finset (EuclideanSpace ℝ (Fin 3)))
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ : EuclideanSpace ℝ (Fin 3)) (b : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦ (1 / (8 * Real.pi)) * (∑ x ∈ Q, w x * ∑ j : Fin 3, ∑ k : Fin 3,
    locRegStressletKernel δ y x (n x₀) x₀ b i j k * (q x j - q x₀ j) * n x k) +
    domainJumpChi Ω y * q x₀ i

theorem locRegDoubleLayerSum_def (δ : ℝ) (Q : Finset (EuclideanSpace ℝ (Fin 3)))
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ : EuclideanSpace ℝ (Fin 3)) (b : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    locRegDoubleLayerSum δ Q Ω w n q x₀ b y = WithLp.toLp 2 fun i ↦
      (1 / (8 * Real.pi)) * (∑ x ∈ Q, w x * ∑ j : Fin 3, ∑ k : Fin 3,
        locRegStressletKernel δ y x (n x₀) x₀ b i j k * (q x j - q x₀ j) * n x k) +
      domainJumpChi Ω y * q x₀ i := by rw [locRegDoubleLayerSum]

/-- Near-field regularized discretized Stokes double-layer sum over `nearPoints y rNear Q`. -/
def nearRegDoubleLayerSum (δ rNear : ℝ) (Q : Finset (EuclideanSpace ℝ (Fin 3)))
    (w : EuclideanSpace ℝ (Fin 3) → ℝ) (n q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ : EuclideanSpace ℝ (Fin 3)) (b : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦ (1 / (8 * Real.pi)) * ∑ x ∈ nearPoints y rNear Q, w x *
    ∑ j : Fin 3, ∑ k : Fin 3,
      locRegStressletKernel δ y x (n x₀) x₀ b i j k * (q x j - q x₀ j) * n x k

theorem nearRegDoubleLayerSum_def (δ rNear : ℝ) (Q : Finset (EuclideanSpace ℝ (Fin 3)))
    (w : EuclideanSpace ℝ (Fin 3) → ℝ) (n q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ : EuclideanSpace ℝ (Fin 3)) (b : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    nearRegDoubleLayerSum δ rNear Q w n q x₀ b y = WithLp.toLp 2 fun i ↦
      (1 / (8 * Real.pi)) * ∑ x ∈ nearPoints y rNear Q, w x * ∑ j : Fin 3, ∑ k : Fin 3,
        locRegStressletKernel δ y x (n x₀) x₀ b i j k * (q x j - q x₀ j) * n x k := by
  rw [nearRegDoubleLayerSum]

/-- Far-field unregularized discretized Stokes double-layer sum including the jump term. -/
def farDoubleLayerSum (rNear : ℝ) (Q : Finset (EuclideanSpace ℝ (Fin 3)))
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦ (1 / (8 * Real.pi)) * (∑ x ∈ farPoints y rNear Q, w x *
    ∑ j : Fin 3, ∑ k : Fin 3, stressletKernel y x i j k * (q x j - q x₀ j) * n x k) +
    domainJumpChi Ω y * q x₀ i

theorem farDoubleLayerSum_def (rNear : ℝ) (Q : Finset (EuclideanSpace ℝ (Fin 3)))
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) :
    farDoubleLayerSum rNear Q Ω w n q x₀ y = WithLp.toLp 2 fun i ↦
      (1 / (8 * Real.pi)) * (∑ x ∈ farPoints y rNear Q, w x * ∑ j : Fin 3, ∑ k : Fin 3,
        stressletKernel y x i j k * (q x j - q x₀ j) * n x k) +
      domainJumpChi Ω y * q x₀ i := by rw [farDoubleLayerSum]

/-- **Exact near-far splitting of the localized single-layer sum.** -/
theorem locRegSingleLayerSum_eq_near_add_far {δ rNear : ℝ} (hδ : 0 < δ) (hr : 6 * δ ≤ rNear)
    (Q : Finset (EuclideanSpace ℝ (Fin 3))) (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x₀ y : EuclideanSpace ℝ (Fin 3)) :
    locRegSingleLayerSum δ Q w n f x₀ y =
      locRegSingleLayerSum δ (nearPoints y rNear Q) w n f x₀ y +
        farSingleLayerSum rNear Q w n f x₀ y := by
  ext i
  simp only [locRegSingleLayerSum_def, farSingleLayerSum_def, PiLp.add_apply, PiLp.toLp_apply]
  have hfar : ∑ x ∈ farPoints y rNear Q, w x * ∑ j : Fin 3, locRegStokesletKernel δ y x i j *
      (f x j - inner ℝ (f x₀) (n x₀) * n x j) =
      ∑ x ∈ farPoints y rNear Q, w x * ∑ j : Fin 3, stokesletKernel y x i j *
      (f x j - inner ℝ (f x₀) (n x₀) * n x j) :=
    Finset.sum_congr rfl fun x hx ↦ congrArg (w x * ·) <| Finset.sum_congr rfl fun j _ ↦ by
      rw [locRegStokesletKernel_eq_stokesletKernel hδ (hr.trans_lt (mem_farPoints.mp hx).2) i j]
  conv_lhs => rw [← nearPoints_union_farPoints y rNear Q]
  rw [Finset.sum_union (disjoint_nearPoints_farPoints y rNear Q), hfar]; ring

/-- **Exact near-far splitting of the localized double-layer sum.** -/
theorem locRegDoubleLayerSum_eq_near_add_far {δ rNear b : ℝ} (hδ : 0 < δ) (hr : 6 * δ ≤ rNear)
    (Q : Finset (EuclideanSpace ℝ (Fin 3))) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (w : EuclideanSpace ℝ (Fin 3) → ℝ) (n q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {x₀ y : EuclideanSpace ℝ (Fin 3)} (hy : y = x₀ + b • n x₀) :
    locRegDoubleLayerSum δ Q Ω w n q x₀ b y =
      nearRegDoubleLayerSum δ rNear Q w n q x₀ b y + farDoubleLayerSum rNear Q Ω w n q x₀ y := by
  ext i
  simp only [locRegDoubleLayerSum_def, nearRegDoubleLayerSum_def, farDoubleLayerSum_def,
    PiLp.add_apply, PiLp.toLp_apply]
  have hfar : ∑ x ∈ farPoints y rNear Q, w x * ∑ j : Fin 3, ∑ k : Fin 3,
      locRegStressletKernel δ y x (n x₀) x₀ b i j k * (q x j - q x₀ j) * n x k =
      ∑ x ∈ farPoints y rNear Q, w x * ∑ j : Fin 3, ∑ k : Fin 3,
      stressletKernel y x i j k * (q x j - q x₀ j) * n x k :=
    Finset.sum_congr rfl fun x hx ↦ congrArg (w x * ·) <| Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by
        rw [locRegStressletKernel_eq_stressletKernel hδ hy
          (hr.trans_lt (mem_farPoints.mp hx).2) i j k]
  conv_lhs => rw [← nearPoints_union_farPoints y rNear Q]
  rw [Finset.sum_union (disjoint_nearPoints_farPoints y rNear Q), hfar]; ring

/-- **Far-field shift / reuse theorem.** Adding a $\delta$-independent far-field sum `uFar` to each
near-field evaluation equals extrapolating only `uNear` and adding `uFar` once. -/
theorem extrapolate3_add_far {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : ℝ) {h : ℝ} (hh : 0 < h) {ρ : Fin 3 → ℝ}
    (hρ0 : 0 < ρ 0) (hρ01 : ρ 0 < ρ 1) (hρ12 : ρ 1 < ρ 2) (uNear : Fin 3 → V) (uFar : V) :
    extrapolate3 b h ρ (fun m ↦ uNear m + uFar) = extrapolate3 b h ρ uNear + uFar := by
  rw [extrapolate3_add, extrapolate3_const b hh hρ0 hρ01 hρ12 uFar]

/-- **Unit-gain treecode perturbation stability.** Reusing a treecode approximation `uFarApprox`
across all three smoothing parameters perturbs the extrapolated value with gain factor $1$. -/
theorem norm_extrapolate3_add_far_sub {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (b : ℝ) {h : ℝ} (hh : 0 < h) {ρ : Fin 3 → ℝ}
    (hρ0 : 0 < ρ 0) (hρ01 : ρ 0 < ρ 1) (hρ12 : ρ 1 < ρ 2)
    (uNear : Fin 3 → V) (uFarApprox uFar : V) :
    ‖extrapolate3 b h ρ (fun m ↦ uNear m + uFarApprox) -
      extrapolate3 b h ρ (fun m ↦ uNear m + uFar)‖ = ‖uFarApprox - uFar‖ := by
  rw [extrapolate3_add_far b hh hρ0 hρ01 hρ12 uNear uFarApprox,
    extrapolate3_add_far b hh hρ0 hρ01 hρ12 uNear uFar, add_sub_add_left_eq_sub]

private lemma rho_pos_and_le_two {ρ : Fin 3 → ℝ} (hρ0 : 0 < ρ 0) (hρ01 : ρ 0 < ρ 1)
    (hρ12 : ρ 1 < ρ 2) (m : Fin 3) : 0 < ρ m ∧ ρ m ≤ ρ 2 := by
  fin_cases m
  · exact ⟨hρ0, (hρ01.trans hρ12).le⟩
  · exact ⟨hρ0.trans hρ01, hρ12.le⟩
  · exact ⟨(hρ0.trans hρ01).trans hρ12, le_rfl⟩

/-- **Localized extrapolated single-layer evaluation theorem.** -/
theorem extrapolate3_locRegSingleLayerSum_eq_near_add_far (b : ℝ) {h rNear : ℝ} (hh : 0 < h)
    {ρ : Fin 3 → ℝ} (hρ0 : 0 < ρ 0) (hρ01 : ρ 0 < ρ 1) (hρ12 : ρ 1 < ρ 2)
    (hr : 6 * (ρ 2 * h) ≤ rNear) (Q : Finset (EuclideanSpace ℝ (Fin 3)))
    (w : EuclideanSpace ℝ (Fin 3) → ℝ) (n f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) :
    extrapolate3 b h ρ (fun m ↦ locRegSingleLayerSum (ρ m * h) Q w n f x₀ y) =
      extrapolate3 b h ρ
        (fun m ↦ locRegSingleLayerSum (ρ m * h) (nearPoints y rNear Q) w n f x₀ y) +
        farSingleLayerSum rNear Q w n f x₀ y := by
  rw [show (fun m : Fin 3 ↦ locRegSingleLayerSum (ρ m * h) Q w n f x₀ y) =
      fun m ↦ locRegSingleLayerSum (ρ m * h) (nearPoints y rNear Q) w n f x₀ y +
        farSingleLayerSum rNear Q w n f x₀ y from funext fun m ↦ by
    have hρm := rho_pos_and_le_two hρ0 hρ01 hρ12 m
    exact locRegSingleLayerSum_eq_near_add_far (mul_pos hρm.1 hh) (by nlinarith) Q w n f x₀ y]
  exact extrapolate3_add_far b hh hρ0 hρ01 hρ12 _ _

/-- **Localized extrapolated double-layer evaluation theorem.** -/
theorem extrapolate3_locRegDoubleLayerSum_eq_near_add_far (b : ℝ) {h rNear : ℝ} (hh : 0 < h)
    {ρ : Fin 3 → ℝ} (hρ0 : 0 < ρ 0) (hρ01 : ρ 0 < ρ 1) (hρ12 : ρ 1 < ρ 2)
    (hr : 6 * (ρ 2 * h) ≤ rNear) (Q : Finset (EuclideanSpace ℝ (Fin 3)))
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (n q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {x₀ y : EuclideanSpace ℝ (Fin 3)} (hy : y = x₀ + b • n x₀) :
    extrapolate3 b h ρ (fun m ↦ locRegDoubleLayerSum (ρ m * h) Q Ω w n q x₀ b y) =
      extrapolate3 b h ρ
        (fun m ↦ nearRegDoubleLayerSum (ρ m * h) rNear Q w n q x₀ b y) +
        farDoubleLayerSum rNear Q Ω w n q x₀ y := by
  rw [show (fun m : Fin 3 ↦ locRegDoubleLayerSum (ρ m * h) Q Ω w n q x₀ b y) =
      fun m ↦ nearRegDoubleLayerSum (ρ m * h) rNear Q w n q x₀ b y +
        farDoubleLayerSum rNear Q Ω w n q x₀ y from funext fun m ↦ by
    have hρm := rho_pos_and_le_two hρ0 hρ01 hρ12 m
    exact locRegDoubleLayerSum_eq_near_add_far (mul_pos hρm.1 hh) (by nlinarith) Q Ω w n q hy]
  exact extrapolate3_add_far b hh hρ0 hρ01 hρ12 _ _

end Papers.arxiv_2507_00156

end
