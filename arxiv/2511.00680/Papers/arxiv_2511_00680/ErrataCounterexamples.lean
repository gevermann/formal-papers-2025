module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Yuntian Jiang, Chuwen Zhang, Bo Jiang, and Yinyu Ye,
"Accelerating Trust-Region Methods: An Attempt to Balance Global and Local
Efficiency", arXiv:2511.00680, https://arxiv.org/abs/2511.00680. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2511_00680/README.md. -/

public import Papers.arxiv_2511_00680.ExtragradientTR
public import Papers.arxiv_2511_00680.NewtonRegion

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Hessian

/-!
# Source Discrepancy Counterexamples on Genuine Carriers

Compiling Lean 4 counterexamples on genuine `EuclideanSpace ℝ (Fin n)` objectives satisfying all
standing and local assumptions (`HasLipschitzHessian`, `ConvexOn ℝ Set.univ`, `IsSolvable`,
`HasBoundedHessian`, `IsLocalStronglyConvex`) for every entry recorded in
`Papers/arxiv_2511_00680/README.md` (`## Formalization Notes`) from
`main_arxiv.tex` (`arXiv:2511.00680`):

1. `\label{lem.quadratic point}` and
   `\label{lem.quadratic gradient}` in Section 3.3:
   strict inequalities fail whenever `z_i = x^*` (including after one exact Newton step from a
   non-optimal initialization `z₀ ≠ x^*` on `f(x) = (1/2) ‖x‖^2` in `EuclideanSpace ℝ (Fin 2)`).
2. `\label{lem.bracketing points}` and `\label{eq.bisection condition}` in Section 4.2.2:
   the strict inequality `msPsi f σ_+ (y(σ_+)) < η / M` fails at equality `msPsi = η / M` for the
   cubic-Huber objective on `EuclideanSpace ℝ (Fin 1)` with `x₀ = single 0 2` (`D₀ = 2`),
   `M = 1`, `G₀ = 1 / 2 = max_{‖z - x^*‖ ≤ M₀} ‖∇ f z‖`.
3. `\label{lem.growth of Ak}` intermediate step in Appendix C:
   the intermediate inequality `A_k ≥ ∑_{i=0}^{k-1} ‖d_i‖^(-1/2)` fails at `k = 1` on an actual
   execution of `msATRRun` on `f(x) = (1 / 2) ‖x‖^2` in `EuclideanSpace ℝ (Fin 1)` with
   `x₀ = single 0 100`.

## Main declarations

- **Newton strict-inequality counterexamples**:
  `Papers.arxiv_2511_00680.errata_quadratic_point_strict_counterexample`,
  `Papers.arxiv_2511_00680.errata_quadratic_gradient_strict_counterexample`.
- **Cubic-Huber bracketing-endpoint equality counterexample**:
  `Papers.arxiv_2511_00680.huberCubicScalar`,
  `Papers.arxiv_2511_00680.huberCubicObj`,
  `Papers.arxiv_2511_00680.errata_bracketing_points_strict_counterexample`.
- **Appendix C `lem.growth of Ak` intermediate inequality counterexample**:
  `Papers.arxiv_2511_00680.errata_growth_of_Ak_intermediate_counterexample`.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2511.00680`):
  - Section 3.3, `\label{lem.quadratic gradient}`:
    `errata_quadratic_point_strict_counterexample`,
    `errata_quadratic_gradient_strict_counterexample`.
  - Section 4.2.2, `\label{eq.bisection condition}`:
    `errata_bracketing_points_strict_counterexample`.
  - Appendix C, `\label{lem.growth of Ak}` intermediate line:
    `errata_growth_of_Ak_intermediate_counterexample`.

## Formalization Notes

See `Papers/arxiv_2511_00680/README.md` (`## Formalization Notes`).
-/

@[expose] public section

open Filter Optimization Set
open scoped ContDiff Gradient InnerProductSpace Topology

namespace Papers.arxiv_2511_00680

/-! ### Section 1: Strict Inequalities in `lem.quadratic point` and `lem.quadratic gradient` -/

section NewtonStrictCounterexample

private lemma quadFinTwo_grad (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x = x := by
  have hfd : HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (((hasFDerivAt_id x).norm_sq).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v; simp [innerSL_apply_apply]
  exact hfd.gradient

/-- Counterexample to the unconditional strict inequalities in `\label{lem.quadratic point}`: on
the `C^2`, convex, `1`-Lipschitz-Hessian,
`1`-strongly-convex objective `f x = (1 / 2) * ‖x‖ ^ 2` in `EuclideanSpace ℝ (Fin 2)`
(`xStar = 0`, `M = 1`, `ν = 1`), BOTH at `z₀ = 0` (`i = 0`) and at the non-optimal point
`z₀ = single 0 (1 / 10) ∈ \mathcal{LQ}_p` (`i = 1`, since `z₁ = 0`), the strict inequalities
`R_{i+1} < (3 M / (2 ν)) * R_i ^ 2` and `(3 M / (2 ν)) * R_i ^ 2 < R_i` fail. -/
theorem errata_quadratic_point_strict_counterexample :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let z₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 10 : ℝ)
    HasLipschitzHessian f 1 ∧ ConvexOn ℝ Set.univ f ∧ HasBoundedHessian f 1 ∧
      IsLocalStronglyConvex f 0 1 ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ localQuadPointRegion 1 0 1 ∧
      z₀ ∈ localQuadPointRegion 1 0 1 ∧ z₀ ≠ 0 ∧
      ¬ (‖newtonSeq f 0 1 - 0‖ < (3 * 1 / (2 * 1)) * ‖newtonSeq f 0 0 - 0‖ ^ 2) ∧
      ¬ ((3 * 1 / (2 * 1)) * ‖newtonSeq f 0 0 - 0‖ ^ 2 < ‖newtonSeq f 0 0 - 0‖) ∧
      ¬ (‖newtonSeq f z₀ 2 - 0‖ < (3 * 1 / (2 * 1)) * ‖newtonSeq f z₀ 1 - 0‖ ^ 2) ∧
      ¬ ((3 * 1 / (2 * 1)) * ‖newtonSeq f z₀ 1 - 0‖ ^ 2 < ‖newtonSeq f z₀ 1 - 0‖) := by
  intro f z₀
  have hf_cd : ContDiff ℝ 2 f := by simpa [f] using contDiff_const.mul (contDiff_id.norm_sq ℝ)
  have hhess : ∀ x : EuclideanSpace ℝ (Fin 2),
      gradHessian f x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := fun x ↦ by
    have hfd : HasFDerivAt (∇ f) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x := by
      rw [show ∇ f = id from funext quadFinTwo_grad]; exact hasFDerivAt_id x
    exact gradHessian_eq_of_hasFDerivAt hfd
  have hconv : ConvexOn ℝ Set.univ f := by
    refine TauCeti.convexOn_of_hasFDerivAt_gradient (H := gradHessian f) convex_univ isOpen_univ
      (fun x _ ↦ hf_cd.differentiable (by decide) x)
      (fun x _ ↦ hasFDerivAt_gradHessian (differentiableAt_gradient_iff_differentiableAt_fderiv.mpr
        (((hf_cd.fderiv_right (m := 1) (by decide)).differentiable (by decide)) x)))
      fun x _ v ↦ by
        rw [hhess x, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]; positivity
  have hκH : HasBoundedHessian f 1 := by
    refine (hasBoundedHessian_iff f 1).mpr ⟨one_pos, fun x ↦ ?_⟩
    rw [hhess x]; exact ContinuousLinearMap.norm_id_le
  have hw := newtonRegion_finTwo_witness
  have hz₀_next : newtonSeq f z₀ 1 = 0 := by rw [newtonSeq_succ, newtonSeq_zero]; exact hw.2.2.2.2.2
  have h0_next : newtonSeq f 0 1 = 0 := by
    rw [newtonSeq_succ, newtonSeq_zero, newtonNext_of_grad_eq_zero (quadFinTwo_grad 0)]
  have hz₀_2 : newtonSeq f z₀ 2 = 0 := by
    rw [newtonSeq_succ, hz₀_next, newtonNext_of_grad_eq_zero (quadFinTwo_grad 0)]
  refine ⟨hw.1, hconv, hκH, hw.2.1, ?_,
    mem_localQuadPointRegion_of_mem_localQuadGradRegion hw.2.2.2.2.1, hw.2.2.1, ?_, ?_, ?_, ?_⟩
  · rw [mem_localQuadPointRegion_iff, sub_zero, norm_zero]; norm_num
  · rw [h0_next, newtonSeq_zero, sub_self, norm_zero]; norm_num
  · rw [newtonSeq_zero, sub_self, norm_zero]; norm_num
  · rw [hz₀_2, hz₀_next, sub_self, norm_zero]; norm_num
  · rw [hz₀_next, sub_self, norm_zero]; norm_num

/-- Counterexample to the unconditional strict inequalities in `\label{lem.quadratic gradient}`
on the same `EuclideanSpace ℝ (Fin 2)` quadratic
objective (`z₀ = 0` at `i = 0`, and `z₀ = single 0 (1 / 10)` at `i = 1`). -/
theorem errata_quadratic_gradient_strict_counterexample :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let z₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 10 : ℝ)
    HasLipschitzHessian f 1 ∧ ConvexOn ℝ Set.univ f ∧ HasBoundedHessian f 1 ∧
      IsLocalStronglyConvex f 0 1 ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ localQuadGradRegion f 1 0 1 ∧
      z₀ ∈ localQuadGradRegion f 1 0 1 ∧ ∇ f z₀ ≠ 0 ∧
      ¬ (‖∇ f (newtonSeq f 0 1)‖ < (9 * 1 / (2 * 1 ^ 2)) * ‖∇ f (newtonSeq f 0 0)‖ ^ 2) ∧
      ¬ ((9 * 1 / (2 * 1 ^ 2)) * ‖∇ f (newtonSeq f 0 0)‖ ^ 2 < ‖∇ f (newtonSeq f 0 0)‖) ∧
      ¬ (‖∇ f (newtonSeq f z₀ 2)‖ < (9 * 1 / (2 * 1 ^ 2)) * ‖∇ f (newtonSeq f z₀ 1)‖ ^ 2) ∧
      ¬ ((9 * 1 / (2 * 1 ^ 2)) * ‖∇ f (newtonSeq f z₀ 1)‖ ^ 2 < ‖∇ f (newtonSeq f z₀ 1)‖) := by
  intro f z₀
  have hpt := errata_quadratic_point_strict_counterexample
  have hw := newtonRegion_finTwo_witness
  have hz₀_next : newtonSeq f z₀ 1 = 0 := by rw [newtonSeq_succ, newtonSeq_zero]; exact hw.2.2.2.2.2
  have h0_next : newtonSeq f 0 1 = 0 := by
    rw [newtonSeq_succ, newtonSeq_zero, newtonNext_of_grad_eq_zero (quadFinTwo_grad 0)]
  have hz₀_2 : newtonSeq f z₀ 2 = 0 := by
    rw [newtonSeq_succ, hz₀_next, newtonNext_of_grad_eq_zero (quadFinTwo_grad 0)]
  refine ⟨hpt.1, hpt.2.1, hpt.2.2.1, hpt.2.2.2.1, ?_, hw.2.2.2.2.1, hw.2.2.2.1, ?_, ?_, ?_, ?_⟩
  · rw [mem_localQuadGradRegion_iff, sub_zero, quadFinTwo_grad, norm_zero]
    constructor <;> norm_num
  · rw [h0_next, newtonSeq_zero, quadFinTwo_grad 0, norm_zero]; norm_num
  · rw [newtonSeq_zero, quadFinTwo_grad 0, norm_zero]; norm_num
  · rw [hz₀_2, hz₀_next, quadFinTwo_grad 0, norm_zero]; norm_num
  · rw [hz₀_next, quadFinTwo_grad 0, norm_zero]; norm_num

end NewtonStrictCounterexample

/-! ### Section 2: Cubic-Huber Counterexample for `lem.bracketing points` -/

section BracketingCounterexample

/-- Scalar cubic-Huber function on `ℝ`:
`t^2 / 2 - |t|^3 / 6` for `|t| ≤ 1`, and `|t| / 2 - 1 / 6` for `|t| > 1`. -/
noncomputable def huberCubicScalar (t : ℝ) : ℝ :=
  if t ≤ -1 then -t / 2 - 1 / 6
  else if t ≤ 0 then t ^ 2 / 2 + t ^ 3 / 6
  else if t ≤ 1 then t ^ 2 / 2 - t ^ 3 / 6
  else t / 2 - 1 / 6

lemma huberCubicScalar_def (t : ℝ) :
    huberCubicScalar t =
      if t ≤ -1 then -t / 2 - 1 / 6
      else if t ≤ 0 then t ^ 2 / 2 + t ^ 3 / 6
      else if t ≤ 1 then t ^ 2 / 2 - t ^ 3 / 6
      else t / 2 - 1 / 6 := rfl

private noncomputable def huberCubicDeriv (t : ℝ) : ℝ :=
  if t ≤ -1 then -1 / 2
  else if t ≤ 0 then t + t ^ 2 / 2
  else if t ≤ 1 then t - t ^ 2 / 2
  else 1 / 2

private noncomputable def huberCubicSecond (t : ℝ) : ℝ :=
  max 0 (1 - |t|)

private lemma huberCubicDeriv_abs_le (t : ℝ) : |huberCubicDeriv t| ≤ 1 / 2 := by
  dsimp only [huberCubicDeriv]
  split_ifs with h1 h2 h3
  · norm_num
  · rw [abs_le]; constructor <;> nlinarith
  · rw [abs_le]; constructor <;> nlinarith
  · norm_num

private lemma huberCubicSecond_range (t : ℝ) :
    0 ≤ huberCubicSecond t ∧ huberCubicSecond t ≤ 1 := by
  dsimp only [huberCubicSecond]
  exact ⟨le_max_left _ _, max_le (by norm_num) (by linarith [abs_nonneg t])⟩

private lemma huberCubicSecond_lip (s t : ℝ) :
    |huberCubicSecond s - huberCubicSecond t| ≤ |s - t| := by
  dsimp only [huberCubicSecond]
  have hmax : ∀ a b : ℝ, |max (0 : ℝ) a - max (0 : ℝ) b| ≤ |a - b| := fun a b ↦ by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha,
        abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
        abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
      exact abs_nonneg _
  have h1 := hmax (1 - |s|) (1 - |t|)
  have h2 : |(1 - |s|) - (1 - |t|)| = abs (|s| - |t|) := by
    rw [show (1 - |s|) - (1 - |t|) = -(|s| - |t|) by ring, abs_neg]
  exact h1.trans (h2 ▸ abs_abs_sub_abs_le s t)

private lemma hasDerivAt_huberCubicScalar (t : ℝ) :
    HasDerivAt huberCubicScalar (huberCubicDeriv t) t := by
  have h01 : HasDerivWithinAt (fun x : ℝ ↦ x ^ 2 / 2 - x ^ 3 / 6)
      (t - t ^ 2 / 2) (Ici 0) t := by
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 - x ^ 3 / 6) (t - t ^ 2 / 2) t := by
      have h1 := ((hasDerivAt_pow 2 t).div_const 2).sub ((hasDerivAt_pow 3 t).div_const 6)
      refine h1.congr_deriv ?_; push_cast; ring
    exact hd.hasDerivWithinAt
  have hm0 : HasDerivWithinAt (fun x : ℝ ↦ x ^ 2 / 2 + x ^ 3 / 6)
      (t + t ^ 2 / 2) (Iic 0) t := by
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 + x ^ 3 / 6) (t + t ^ 2 / 2) t := by
      have h1 := ((hasDerivAt_pow 2 t).div_const 2).add ((hasDerivAt_pow 3 t).div_const 6)
      refine h1.congr_deriv ?_; push_cast; ring
    exact hd.hasDerivWithinAt
  have hm1_l : HasDerivWithinAt (fun x : ℝ ↦ -x / 2 - 1 / 6) (-1 / 2) (Iic (-1)) t := by
    have hd : HasDerivAt (fun x : ℝ ↦ -x / 2 - 1 / 6) (-1 / 2) t := by
      have h1 := ((hasDerivAt_id t).neg.div_const 2).sub_const (1 / 6 : ℝ)
      refine h1.congr_deriv ?_; ring
    exact hd.hasDerivWithinAt
  have hp1_r : HasDerivWithinAt (fun x : ℝ ↦ x / 2 - 1 / 6) (1 / 2) (Ici 1) t := by
    have hd : HasDerivAt (fun x : ℝ ↦ x / 2 - 1 / 6) (1 / 2) t := by
      have h1 := ((hasDerivAt_id t).div_const 2).sub_const (1 / 6 : ℝ)
      refine h1.congr_deriv ?_; ring
    exact hd.hasDerivWithinAt
  rcases lt_trichotomy t (-1) with hm1 | rfl | hm1
  · have hev : huberCubicScalar =ᶠ[𝓝 t] fun x ↦ -x / 2 - 1 / 6 := by
      filter_upwards [Iio_mem_nhds hm1] with x hx
      simp [huberCubicScalar_def, hx.le]
    rw [show huberCubicDeriv t = -1 / 2 by simp [huberCubicDeriv, hm1.le]]
    exact (hm1_l.hasDerivAt (Iic_mem_nhds hm1)).congr_of_eventuallyEq hev
  · have hL : HasDerivWithinAt huberCubicScalar (-1 / 2) (Iic (-1)) (-1) := by
      refine hm1_l.congr (fun x hx ↦ ?_) (by simp [huberCubicScalar_def])
      simp [huberCubicScalar_def, show x ≤ -1 from hx]
    have hR : HasDerivWithinAt huberCubicScalar (-1 / 2) (Ici (-1)) (-1) := by
      have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 + x ^ 3 / 6) (-1 / 2) (-1) := by
        have h := ((hasDerivAt_pow 2 (-1 : ℝ)).div_const 2).add
          ((hasDerivAt_pow 3 (-1 : ℝ)).div_const 6)
        refine h.congr_deriv ?_; push_cast; ring
      have hev : huberCubicScalar =ᶠ[𝓝[Ici (-1)] (-1)] fun x ↦ x ^ 2 / 2 + x ^ 3 / 6 := by
        filter_upwards [inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0)))
          self_mem_nhdsWithin] with x ⟨hx0, hxm1⟩
        rcases eq_or_lt_of_le (show (-1 : ℝ) ≤ x from hxm1) with rfl | hgt
        · simp [huberCubicScalar_def]; norm_num
        · simp [huberCubicScalar_def, not_le_of_gt hgt, (show x < 0 from hx0).le]
      exact hd.hasDerivWithinAt.congr_of_eventuallyEq hev
        (by simp [huberCubicScalar_def]; norm_num)
    rw [show huberCubicDeriv (-1) = -1 / 2 by simp [huberCubicDeriv]]
    have hu := hL.union hR
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hu
  · rcases lt_trichotomy t 0 with h0 | rfl | h0
    · have hev : huberCubicScalar =ᶠ[𝓝 t] fun x ↦ x ^ 2 / 2 + x ^ 3 / 6 := by
        filter_upwards [Ioo_mem_nhds hm1 h0] with x hx
        simp [huberCubicScalar_def, not_le_of_gt hx.1, hx.2.le]
      rw [show huberCubicDeriv t = t + t ^ 2 / 2 by simp [huberCubicDeriv, not_le_of_gt hm1, h0.le]]
      exact (hm0.hasDerivAt (Iic_mem_nhds h0)).congr_of_eventuallyEq hev
    · have hL : HasDerivWithinAt huberCubicScalar 0 (Iic 0) 0 := by
        have hev : huberCubicScalar =ᶠ[𝓝[Iic 0] 0] fun x ↦ x ^ 2 / 2 + x ^ 3 / 6 := by
          filter_upwards [inter_mem (nhdsWithin_le_nhds
            (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0))) self_mem_nhdsWithin] with x ⟨hxm1, hx0⟩
          simp [huberCubicScalar_def, not_le_of_gt (show (-1 : ℝ) < x from hxm1),
            (show x ≤ 0 from hx0)]
        have h1 : HasDerivWithinAt (fun x : ℝ ↦ x ^ 2 / 2 + x ^ 3 / 6) 0 (Iic 0) 0 := by
          simpa using hm0
        exact h1.congr_of_eventuallyEq hev (by simp [huberCubicScalar_def])
      have hR : HasDerivWithinAt huberCubicScalar 0 (Ici 0) 0 := by
        have hev : huberCubicScalar =ᶠ[𝓝[Ici 0] 0] fun x ↦ x ^ 2 / 2 - x ^ 3 / 6 := by
          filter_upwards [inter_mem (nhdsWithin_le_nhds
            (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))) self_mem_nhdsWithin] with x ⟨hx1, hx0⟩
          rcases eq_or_lt_of_le (show (0 : ℝ) ≤ x from hx0) with rfl | hgt
          · simp [huberCubicScalar_def]
          · simp [huberCubicScalar_def, not_le_of_gt (by linarith : -1 < x), not_le_of_gt hgt,
              (show x < 1 from hx1).le]
        have h1 : HasDerivWithinAt (fun x : ℝ ↦ x ^ 2 / 2 - x ^ 3 / 6) 0 (Ici 0) 0 := by
          simpa using h01
        exact h1.congr_of_eventuallyEq hev (by simp [huberCubicScalar_def])
      rw [show huberCubicDeriv 0 = 0 by simp [huberCubicDeriv]]
      have hu := hL.union hR
      rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hu
    · rcases lt_trichotomy t 1 with h1 | rfl | h1
      · have hev : huberCubicScalar =ᶠ[𝓝 t] fun x ↦ x ^ 2 / 2 - x ^ 3 / 6 := by
          filter_upwards [Ioo_mem_nhds h0 h1] with x hx
          have hxm1 : -1 < x := by linarith [hx.1]
          simp [huberCubicScalar_def, not_le_of_gt hxm1, not_le_of_gt hx.1, hx.2.le]
        rw [show huberCubicDeriv t = t - t ^ 2 / 2 by
          simp [huberCubicDeriv, not_le_of_gt (by linarith : -1 < t), not_le_of_gt h0, h1.le]]
        exact (h01.hasDerivAt (Ici_mem_nhds h0)).congr_of_eventuallyEq hev
      · have hL : HasDerivWithinAt huberCubicScalar (1 / 2) (Iic 1) 1 := by
          have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 - x ^ 3 / 6) (1 / 2) 1 := by
            have h := ((hasDerivAt_pow 2 (1 : ℝ)).div_const 2).sub
              ((hasDerivAt_pow 3 (1 : ℝ)).div_const 6)
            refine h.congr_deriv ?_; push_cast; ring
          have hev : huberCubicScalar =ᶠ[𝓝[Iic 1] 1] fun x ↦ x ^ 2 / 2 - x ^ 3 / 6 := by
            filter_upwards [inter_mem (nhdsWithin_le_nhds
              (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))) self_mem_nhdsWithin] with x ⟨hx0, hx1⟩
            have hx0' : 0 < x := hx0
            have hxm1 : -1 < x := by linarith
            simp [huberCubicScalar_def, not_le_of_gt hxm1, not_le_of_gt hx0',
              (show x ≤ 1 from hx1)]
          exact hd.hasDerivWithinAt.congr_of_eventuallyEq hev
            (by simp [huberCubicScalar_def]; norm_num)
        have hR : HasDerivWithinAt huberCubicScalar (1 / 2) (Ici 1) 1 := by
          refine hp1_r.congr (fun x hx ↦ ?_) (by simp [huberCubicScalar_def]; norm_num)
          rcases eq_or_lt_of_le (show (1 : ℝ) ≤ x from hx) with rfl | hgt
          · simp [huberCubicScalar_def]; norm_num
          · have hx0 : 0 < x := by linarith
            have hxm1 : -1 < x := by linarith
            simp [huberCubicScalar_def, not_le_of_gt hxm1, not_le_of_gt hx0, not_le_of_gt hgt]
        rw [show huberCubicDeriv 1 = 1 / 2 by simp [huberCubicDeriv]; norm_num]
        have hu := hL.union hR
        rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hu
      · have hev : huberCubicScalar =ᶠ[𝓝 t] fun x ↦ x / 2 - 1 / 6 := by
          filter_upwards [Ioi_mem_nhds h1] with x hx
          have hx1 : 1 < x := hx
          have hx0 : 0 < x := by linarith
          have hxm1 : -1 < x := by linarith
          simp [huberCubicScalar_def, not_le_of_gt hxm1, not_le_of_gt hx0, not_le_of_gt hx1]
        rw [show huberCubicDeriv t = 1 / 2 by
          simp [huberCubicDeriv, not_le_of_gt (by linarith : -1 < t),
            not_le_of_gt h0, not_le_of_gt h1]]
        exact (hp1_r.hasDerivAt (Ici_mem_nhds h1)).congr_of_eventuallyEq hev

private lemma hasDerivAt_huberCubicDeriv (t : ℝ) :
    HasDerivAt huberCubicDeriv (huberCubicSecond t) t := by
  have hd_l : HasDerivAt (fun x : ℝ ↦ x + x ^ 2 / 2) (1 + t) t := by
    have h := (hasDerivAt_id t).add ((hasDerivAt_pow 2 t).div_const 2)
    refine h.congr_deriv ?_; push_cast; ring
  have hd_r : HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2) (1 - t) t := by
    have h := (hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)
    refine h.congr_deriv ?_; push_cast; ring
  rcases lt_trichotomy t (-1) with hm1 | rfl | hm1
  · have hev : huberCubicDeriv =ᶠ[𝓝 t] fun _ ↦ (-1 / 2 : ℝ) := by
      filter_upwards [Iio_mem_nhds hm1] with x hx
      simp [huberCubicDeriv, (show x < -1 from hx).le]
    have hs : huberCubicSecond t = 0 := by
      rw [huberCubicSecond, abs_of_neg (by linarith)]; exact max_eq_left (by linarith)
    rw [hs]
    exact (hasDerivAt_const t (-1 / 2 : ℝ)).congr_of_eventuallyEq hev
  · have hL : HasDerivWithinAt huberCubicDeriv 0 (Iic (-1)) (-1) := by
      refine (hasDerivAt_const (-1 : ℝ) (-1 / 2 : ℝ)).hasDerivWithinAt.congr
        (fun x hx ↦ ?_) (by simp [huberCubicDeriv])
      simp [huberCubicDeriv, show x ≤ -1 from hx]
    have hR : HasDerivWithinAt huberCubicDeriv 0 (Ici (-1)) (-1) := by
      have hev : huberCubicDeriv =ᶠ[𝓝[Ici (-1)] (-1)] fun x ↦ x + x ^ 2 / 2 := by
        filter_upwards [inter_mem (nhdsWithin_le_nhds
          (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))) self_mem_nhdsWithin] with x ⟨hx0, hxm1⟩
        rcases eq_or_lt_of_le (show (-1 : ℝ) ≤ x from hxm1) with rfl | hgt
        · simp [huberCubicDeriv]; norm_num
        · simp [huberCubicDeriv, not_le_of_gt hgt, (show x < 0 from hx0).le]
      have h1 : HasDerivWithinAt (fun x : ℝ ↦ x + x ^ 2 / 2) 0 (Ici (-1)) (-1) := by
        simpa using hd_l.hasDerivWithinAt
      exact h1.congr_of_eventuallyEq hev (by simp [huberCubicDeriv]; norm_num)
    have hs : huberCubicSecond (-1) = 0 := by simp [huberCubicSecond]
    rw [hs]
    have hu := hL.union hR
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hu
  · rcases lt_trichotomy t 0 with h0 | rfl | h0
    · have hev : huberCubicDeriv =ᶠ[𝓝 t] fun x ↦ x + x ^ 2 / 2 := by
        filter_upwards [Ioo_mem_nhds hm1 h0] with x hx
        simp [huberCubicDeriv, not_le_of_gt hx.1, hx.2.le]
      have hs : huberCubicSecond t = 1 + t := by
        rw [huberCubicSecond, abs_of_neg h0, sub_neg_eq_add, max_eq_right (by linarith)]
      rw [hs]
      exact hd_l.congr_of_eventuallyEq hev
    · have hL : HasDerivWithinAt huberCubicDeriv 1 (Iic 0) 0 := by
        have hev : huberCubicDeriv =ᶠ[𝓝[Iic 0] 0] fun x ↦ x + x ^ 2 / 2 := by
          filter_upwards [inter_mem (nhdsWithin_le_nhds
            (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0))) self_mem_nhdsWithin] with x ⟨hxm1, hx0⟩
          simp [huberCubicDeriv, not_le_of_gt (show (-1 : ℝ) < x from hxm1),
            (show x ≤ 0 from hx0)]
        have h1 : HasDerivWithinAt (fun x : ℝ ↦ x + x ^ 2 / 2) 1 (Iic 0) 0 := by
          simpa using hd_l.hasDerivWithinAt
        exact h1.congr_of_eventuallyEq hev (by simp [huberCubicDeriv])
      have hR : HasDerivWithinAt huberCubicDeriv 1 (Ici 0) 0 := by
        have hev : huberCubicDeriv =ᶠ[𝓝[Ici 0] 0] fun x ↦ x - x ^ 2 / 2 := by
          filter_upwards [inter_mem (nhdsWithin_le_nhds
            (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))) self_mem_nhdsWithin] with x ⟨hx1, hx0⟩
          rcases eq_or_lt_of_le (show (0 : ℝ) ≤ x from hx0) with rfl | hgt
          · simp [huberCubicDeriv]
          · simp [huberCubicDeriv, not_le_of_gt (by linarith : -1 < x), not_le_of_gt hgt,
              (show x < 1 from hx1).le]
        have h1 : HasDerivWithinAt (fun x : ℝ ↦ x - x ^ 2 / 2) 1 (Ici 0) 0 := by
          simpa using hd_r.hasDerivWithinAt
        exact h1.congr_of_eventuallyEq hev (by simp [huberCubicDeriv])
      have hs : huberCubicSecond 0 = 1 := by simp [huberCubicSecond]
      rw [hs]
      have hu := hL.union hR
      rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hu
    · rcases lt_trichotomy t 1 with h1 | rfl | h1
      · have hev : huberCubicDeriv =ᶠ[𝓝 t] fun x ↦ x - x ^ 2 / 2 := by
          filter_upwards [Ioo_mem_nhds h0 h1] with x hx
          have hxm1 : -1 < x := by linarith [hx.1]
          simp [huberCubicDeriv, not_le_of_gt hxm1, not_le_of_gt hx.1, hx.2.le]
        have hs : huberCubicSecond t = 1 - t := by
          rw [huberCubicSecond, abs_of_pos h0]; exact max_eq_right (by linarith)
        rw [hs]
        exact hd_r.congr_of_eventuallyEq hev
      · have hL : HasDerivWithinAt huberCubicDeriv 0 (Iic 1) 1 := by
          have hev : huberCubicDeriv =ᶠ[𝓝[Iic 1] 1] fun x ↦ x - x ^ 2 / 2 := by
            filter_upwards [inter_mem (nhdsWithin_le_nhds
              (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))) self_mem_nhdsWithin] with x ⟨hx0, hx1⟩
            have hx0' : 0 < x := hx0
            have hxm1 : -1 < x := by linarith
            simp [huberCubicDeriv, not_le_of_gt hxm1, not_le_of_gt hx0',
              (show x ≤ 1 from hx1)]
          have h1' : HasDerivWithinAt (fun x : ℝ ↦ x - x ^ 2 / 2) 0 (Iic 1) 1 := by
            simpa using hd_r.hasDerivWithinAt
          exact h1'.congr_of_eventuallyEq hev (by simp [huberCubicDeriv]; norm_num)
        have hR : HasDerivWithinAt huberCubicDeriv 0 (Ici 1) 1 := by
          refine (hasDerivAt_const (1 : ℝ) (1 / 2 : ℝ)).hasDerivWithinAt.congr
            (fun x hx ↦ ?_) (by simp [huberCubicDeriv]; norm_num)
          rcases eq_or_lt_of_le (show (1 : ℝ) ≤ x from hx) with rfl | hgt
          · simp [huberCubicDeriv]; norm_num
          · have hx0 : 0 < x := by linarith
            have hxm1 : -1 < x := by linarith
            simp [huberCubicDeriv, not_le_of_gt hxm1, not_le_of_gt hx0, not_le_of_gt hgt]
        have hs : huberCubicSecond 1 = 0 := by simp [huberCubicSecond]
        rw [hs]
        have hu := hL.union hR
        rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hu
      · have hev : huberCubicDeriv =ᶠ[𝓝 t] fun _ ↦ (1 / 2 : ℝ) := by
          filter_upwards [Ioi_mem_nhds h1] with x hx
          have hx1 : 1 < x := hx
          have hx0 : 0 < x := by linarith
          have hxm1 : -1 < x := by linarith
          simp [huberCubicDeriv, not_le_of_gt hxm1, not_le_of_gt hx0, not_le_of_gt hx1]
        have hs : huberCubicSecond t = 0 := by
          rw [huberCubicSecond, abs_of_pos h0]; exact max_eq_left (by linarith)
        rw [hs]
        exact (hasDerivAt_const t (1 / 2 : ℝ)).congr_of_eventuallyEq hev

private lemma contDiff_two_huberCubicScalar : ContDiff ℝ 2 huberCubicScalar := by
  have h1 : ContDiff ℝ 1 huberCubicDeriv := by
    rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_huberCubicDeriv t).differentiableAt, by simp, ?_⟩
    rw [show deriv huberCubicDeriv = huberCubicSecond from
      funext fun t ↦ (hasDerivAt_huberCubicDeriv t).deriv]
    exact contDiff_zero.mpr (continuous_const.max (continuous_const.sub continuous_abs))
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_huberCubicScalar t).differentiableAt, by simp, ?_⟩
  rwa [show deriv huberCubicScalar = huberCubicDeriv from
    funext fun t ↦ (hasDerivAt_huberCubicScalar t).deriv]

/-- Lifted cubic-Huber objective on `EuclideanSpace ℝ (Fin 1)`:
`x ↦ huberCubicScalar (x 0)`. -/
noncomputable def huberCubicObj (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  huberCubicScalar ⟪EuclideanSpace.single 0 (1 : ℝ), x⟫_ℝ

lemma huberCubicObj_def (x : EuclideanSpace ℝ (Fin 1)) :
    huberCubicObj x = huberCubicScalar ⟪EuclideanSpace.single 0 (1 : ℝ), x⟫_ℝ := rfl

private noncomputable def huberUnit : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)

private lemma huberUnit_norm : ‖huberUnit‖ = 1 := by simp [huberUnit]

private lemma contDiff_two_huberCubicObj : ContDiff ℝ 2 huberCubicObj :=
  contDiff_two_huberCubicScalar.comp (innerSL ℝ huberUnit).contDiff

private lemma gradient_huberCubicObj (x : EuclideanSpace ℝ (Fin 1)) :
    ∇ huberCubicObj x = huberCubicDeriv ⟪huberUnit, x⟫_ℝ • huberUnit := by
  have hlin : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ ⟪huberUnit, y⟫_ℝ) huberUnit x := by
    rw [hasGradientAt_iff_hasFDerivAt]; exact (innerSL ℝ huberUnit).hasFDerivAt
  have hcomp := (hasDerivAt_huberCubicScalar ⟪huberUnit, x⟫_ℝ).comp_hasGradientAt hlin
  exact hcomp.gradient

private lemma gradHessian_huberCubicObj (x : EuclideanSpace ℝ (Fin 1)) :
    gradHessian huberCubicObj x =
      huberCubicSecond ⟪huberUnit, x⟫_ℝ • ((innerSL ℝ huberUnit).smulRight huberUnit) := by
  have hfun : ∇ huberCubicObj = fun y ↦ huberCubicDeriv ⟪huberUnit, y⟫_ℝ • huberUnit :=
    funext gradient_huberCubicObj
  have hfd : HasFDerivAt (∇ huberCubicObj)
      (huberCubicSecond ⟪huberUnit, x⟫_ℝ • ((innerSL ℝ huberUnit).smulRight huberUnit)) x := by
    rw [hfun]
    have hcomp := (hasDerivAt_huberCubicDeriv ⟪huberUnit, x⟫_ℝ).comp_hasFDerivAt x
      (innerSL ℝ huberUnit).hasFDerivAt
    refine (hcomp.smul_const huberUnit).congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      smul_eq_mul, PiLp.smul_apply]
    ring
  exact gradHessian_eq_of_hasFDerivAt hfd

/-- Counterexample to strict `<` in `\label{lem.bracketing points}` and
`\label{eq.bisection condition}`: for the convex, `C^2`, `1`-Lipschitz-Hessian,
`1`-bounded-Hessian, `1`-locally-strongly-convex cubic-Huber objective `huberCubicObj` on
`EuclideanSpace ℝ (Fin 1)` (with unique minimizer `xStar = 0`, `M = 1`), starting at
`x₀ = 2 • single 0 1` (`D₀ = 2 > 0`) with `G₀ = 1 / 2` (equal to the exact global and ball
maximum `‖∇ f z‖ ≤ 1 / 2` attained at `x₀`), R&B does not early terminate at `θ = 2`,
`epsG = 1 / 100`, yet for every `0 < η < 1`, `σ_+ = msSigmaMax 1 (1 / 2) η` satisfies
`msPsi huberCubicObj σ_+ (msY x₀ x₀ 0 σ_+) = η / 1`, refuting `msPsi < η / 1`. -/
theorem errata_bracketing_points_strict_counterexample :
    let x₀ : EuclideanSpace ℝ (Fin 1) := (2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
    let G₀ : ℝ := 1 / 2
    HasLipschitzHessian huberCubicObj 1 ∧ ConvexOn ℝ Set.univ huberCubicObj ∧
      HasBoundedHessian huberCubicObj 1 ∧ IsLocalStronglyConvex huberCubicObj 0 1 ∧
      x₀ ≠ 0 ∧ (∀ z : EuclideanSpace ℝ (Fin 1), ‖∇ huberCubicObj z‖ ≤ G₀) ∧
      ‖∇ huberCubicObj x₀‖ = G₀ ∧
      ∀ {η : ℝ}, 0 < η → η < 1 →
        (msRBInit huberCubicObj x₀ x₀ 0 1 G₀ η 2 (1 / 100)).earlyTerm = false ∧
        msPsi huberCubicObj (msSigmaMax 1 G₀ η) (msY x₀ x₀ 0 (msSigmaMax 1 G₀ η)) = η / 1 := by
  intro x₀ G₀
  have hlip : HasLipschitzHessian huberCubicObj 1 := by
    refine (hasLipschitzHessian_iff huberCubicObj 1).mpr
      ⟨one_pos, contDiff_two_huberCubicObj, fun x y ↦ ?_⟩
    rw [one_mul, gradHessian_huberCubicObj x, gradHessian_huberCubicObj y, ← sub_smul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (x - y)) fun v ↦ ?_
    simp only [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul,
      Real.norm_eq_abs, huberUnit_norm, mul_one]
    have hlip_s := huberCubicSecond_lip ⟪huberUnit, x⟫_ℝ ⟪huberUnit, y⟫_ℝ
    have hxy : |⟪huberUnit, x⟫_ℝ - ⟪huberUnit, y⟫_ℝ| ≤ ‖x - y‖ := by
      rw [← inner_sub_right]
      exact (abs_real_inner_le_norm huberUnit (x - y)).trans (by rw [huberUnit_norm, one_mul])
    have hv : |⟪huberUnit, v⟫_ℝ| ≤ ‖v‖ :=
      (abs_real_inner_le_norm huberUnit v).trans (by rw [huberUnit_norm, one_mul])
    exact mul_le_mul (hlip_s.trans hxy) hv (abs_nonneg _) (norm_nonneg _)
  have hconv : ConvexOn ℝ Set.univ huberCubicObj := by
    refine TauCeti.convexOn_of_hasFDerivAt_gradient (H := gradHessian huberCubicObj) convex_univ
      isOpen_univ (fun x _ ↦ contDiff_two_huberCubicObj.differentiable (by decide) x)
      (fun x _ ↦ hasFDerivAt_gradHessian (differentiableAt_gradient_iff_differentiableAt_fderiv.mpr
        (((contDiff_two_huberCubicObj.fderiv_right (m := 1) (by decide)).differentiable
          (by decide)) x)))
      fun x _ v ↦ ?_
    rw [real_inner_comm, gradHessian_huberCubicObj x, smul_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_right,
      inner_smul_right, real_inner_comm v huberUnit, ← sq]
    exact mul_nonneg (huberCubicSecond_range _).1 (sq_nonneg _)
  have hκH : HasBoundedHessian huberCubicObj 1 := by
    refine (hasBoundedHessian_iff huberCubicObj 1).mpr ⟨one_pos, fun x ↦ ?_⟩
    rw [gradHessian_huberCubicObj x]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    simp only [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul,
      Real.norm_eq_abs, huberUnit_norm, mul_one, one_mul]
    have h1 := abs_of_nonneg (huberCubicSecond_range ⟪huberUnit, x⟫_ℝ).1
    have h2 : huberCubicSecond ⟪huberUnit, x⟫_ℝ ≤ 1 := (huberCubicSecond_range _).2
    have hv : |⟪huberUnit, v⟫_ℝ| ≤ ‖v‖ :=
      (abs_real_inner_le_norm huberUnit v).trans (by rw [huberUnit_norm, one_mul])
    calc |huberCubicSecond ⟪huberUnit, x⟫_ℝ| * |⟪huberUnit, v⟫_ℝ| ≤ 1 * ‖v‖ := by
          rw [h1]; exact mul_le_mul h2 hv (abs_nonneg _) zero_le_one
      _ = ‖v‖ := one_mul _
  have hlsc : IsLocalStronglyConvex huberCubicObj 0 1 := by
    refine isLocalStronglyConvex_of_convexOn hconv contDiff_two_huberCubicObj one_pos ?_ fun v ↦ ?_
    · rw [gradient_huberCubicObj, inner_zero_right]
      simp [huberCubicDeriv]
    · rw [gradHessian_huberCubicObj, inner_zero_right,
        show huberCubicSecond 0 = 1 by simp [huberCubicSecond], one_smul,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_right,
        real_inner_comm v huberUnit, ← sq, one_mul]
      have hv_eq : v = v 0 • huberUnit := by
        ext i; fin_cases i; simp [huberUnit]
      have hnorm : ‖v‖ ^ 2 = ⟪huberUnit, v⟫_ℝ ^ 2 := by
        conv_lhs => rw [hv_eq]
        rw [norm_smul, Real.norm_eq_abs, huberUnit_norm, mul_one, sq_abs]
        simp [huberUnit, PiLp.inner_apply]
      rw [hnorm, real_inner_comm huberUnit v]
  have hx₀_ne : x₀ ≠ 0 := fun h ↦ by
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simp [x₀] at h2
  have hgrad_all : ∀ z : EuclideanSpace ℝ (Fin 1), ‖∇ huberCubicObj z‖ ≤ G₀ := fun z ↦ by
    rw [gradient_huberCubicObj, norm_smul, Real.norm_eq_abs, huberUnit_norm, mul_one]
    exact huberCubicDeriv_abs_le _
  have hx₀_inner : ⟪huberUnit, x₀⟫_ℝ = 2 := by
    dsimp only [x₀, huberUnit]
    rw [inner_smul_right, show ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ)⟫_ℝ =
      ‖EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) (1 : ℝ)‖ ^ 2 from real_inner_self_eq_norm_sq _]
    simp
  have hx₀_grad_norm : ‖∇ huberCubicObj x₀‖ = G₀ := by
    rw [gradient_huberCubicObj, hx₀_inner,
      show huberCubicDeriv 2 = 1 / 2 by simp [huberCubicDeriv]; norm_num,
      norm_smul, Real.norm_eq_abs, huberUnit_norm, mul_one]
    norm_num [G₀]
  have hx₀_hess : gradHessian huberCubicObj x₀ = 0 := by
    rw [gradHessian_huberCubicObj, hx₀_inner,
      show huberCubicSecond 2 = 0 by simp [huberCubicSecond], zero_smul]
  have hnotET : ((2 : ℝ) - 1) * msSigmaMin 1 (1 / 100) 2 <
      (trPlusPair huberCubicObj (msY x₀ x₀ 0 (msSigmaMin 1 (1 / 100) 2))
        (msSigmaMin 1 (1 / 100) 2) (msSigmaMin 1 (1 / 100) 2 / 1)).2 := by
    set σMin := msSigmaMin 1 (1 / 100) 2
    have hσMin_pos : 0 < σMin := msSigmaMin_pos one_pos (by norm_num) (by norm_num)
    have hσMin_sq : σMin ^ 2 = 2 / 500 := by
      dsimp only [σMin]; rw [msSigmaMin_sq zero_le_one (by norm_num) (by norm_num)]; norm_num
    set pMin := trPlusPair huberCubicObj (msY x₀ x₀ 0 σMin) σMin (σMin / 1)
    have hKKT := trPlusPair_isTRPlusKKT hconv contDiff_two_huberCubicObj (msY x₀ x₀ 0 σMin)
      hσMin_pos.le (Or.inl (div_pos hσMin_pos one_pos))
    have hstat := hKKT.stationarity_add
    have hy0 : msY x₀ x₀ 0 σMin = x₀ := msY_zero_left x₀ x₀ hσMin_pos
    rw [hy0, hx₀_hess, zero_add] at hstat
    have hp_eq : trPlusPair huberCubicObj x₀ σMin (σMin / 1) = pMin := by
      dsimp only [pMin]; rw [hy0]
    have heq : (σMin + pMin.2) • pMin.1 = -∇ huberCubicObj x₀ := by
      rw [← hp_eq]
      simpa [smul_apply, ContinuousLinearMap.id_apply] using hstat
    have hnorm_stat : (σMin + pMin.2) * ‖pMin.1‖ = 1 / 2 := by
      have hn := congrArg norm heq
      rw [norm_smul, norm_neg, hx₀_grad_norm, Real.norm_of_nonneg
        (add_nonneg hσMin_pos.le hKKT.lam_nonneg)] at hn
      exact hn.trans (by norm_num [G₀])
    have hp_le : ‖pMin.1‖ ≤ σMin := (hKKT.norm_le).trans_eq (div_one σMin)
    have hprod_le : 1 / 2 ≤ (σMin + pMin.2) * σMin := by
      have hmul := mul_le_mul_of_nonneg_left hp_le (add_nonneg hσMin_pos.le hKKT.lam_nonneg)
      linarith
    nlinarith [hσMin_sq, hσMin_pos]
  refine ⟨hlip, hconv, hκH, hlsc, hx₀_ne, hgrad_all, hx₀_grad_norm, fun {η} hη _ ↦ ⟨?_, ?_⟩⟩
  · rw [msRBInit_def]; dsimp only
    split_ifs with h
    · exact absurd h (not_le_of_gt hnotET)
    · rfl
  · set σMax := msSigmaMax 1 G₀ η
    have hσMax_pos : 0 < σMax := msSigmaMax_pos one_pos (by norm_num [G₀]) hη
    rw [msY_zero_left x₀ x₀ hσMax_pos, msPsi_eq, hx₀_hess]
    have hres : resolventCLM (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) σMax
        (∇ huberCubicObj x₀) = σMax⁻¹ • ∇ huberCubicObj x₀ := by
      have hH := Optimization.isPositive_gradHessian_of_convexOn hconv contDiff_two_huberCubicObj x₀
      rw [hx₀_hess] at hH
      have happ : ((0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) +
          σMax • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))
          (σMax⁻¹ • ∇ huberCubicObj x₀) = ∇ huberCubicObj x₀ := by
        simp [smul_smul, hσMax_pos.ne']
      have h2 := congrArg (resolventCLM 0 σMax) happ
      rw [Optimization.resolventCLM_apply_shifted hH hσMax_pos] at h2
      exact h2.symm
    rw [hres, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hσMax_pos), hx₀_grad_norm]
    have hsq : σMax ^ 2 = G₀ / η := by
      dsimp only [σMax]; rw [msSigmaMax_sq zero_le_one (by norm_num [G₀]) hη.le, one_mul]
    calc (1 / σMax) * (σMax⁻¹ * G₀) = G₀ / σMax ^ 2 := by ring
      _ = G₀ / (G₀ / η) := by rw [hsq]
      _ = η / 1 := by field_simp [show G₀ ≠ 0 by norm_num [G₀], hη.ne']

end BracketingCounterexample

/-! ### Section 3: Appendix C Intermediate Inequality in `lem.growth of Ak` -/

section AppendixCGrowthCounterexample

private lemma quadFinOne_grad (x : EuclideanSpace ℝ (Fin 1)) :
    ∇ (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x = x := by
  have hfd : HasGradientAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (((hasFDerivAt_id x).norm_sq).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v; simp [innerSL_apply_apply]
  exact hfd.gradient

private lemma quadFinOne_hess (x : EuclideanSpace ℝ (Fin 1)) :
    gradHessian (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  have hfd : HasFDerivAt
      (∇ (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) x := by
    rw [show ∇ (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) = id from
      funext quadFinOne_grad]
    exact hasFDerivAt_id x
  exact gradHessian_eq_of_hasFDerivAt hfd

private lemma msATRRun_one_of_et_false {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {M G₀ M₀ θ η γ epsG : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (het : (msRBExec f x₀ x₀ 0 θ η G₀ M₀ M epsG).2.2.2.2.1 = false) :
    let res := msRBExec f x₀ x₀ 0 θ η G₀ M₀ M epsG
    msATRRun f M G₀ M₀ θ η γ epsG x₀ 1 =
      ⟨res.1, x₀ - (γ * msAlpha 0 res.2.1) • ∇ f res.1,
        0 + msAlpha 0 res.2.1, 1, false, 0 + res.2.2.2.2.2⟩ := by
  rw [msATRRun_succ, msATRRun_zero, msATRInit_def,
    msATRStep_of_not_terminated_et_false (st := ⟨x₀, x₀, 0, 0, false, 0⟩) rfl het]

/-- Counterexample to the intermediate Appendix C display in `\label{lem.growth of Ak}`:
`A_k ≥ ∑_{i=0}^{k-1} ‖d_i‖ ^ (-1/2)`.
On `f(x) = (1 / 2) * ‖x‖ ^ 2` in `EuclideanSpace ℝ (Fin 1)` (`M = 1`, `xStar = 0`) initialized at
`x₀ = single 0 100` (`D₀ = 100`) with `θ = 2`, `η = 1 / 2`, `γ = 1 / 2`, `epsG = 1 / 100`:
Algorithm 3 does not early-terminate at `k = 0`, produces `σ₀ > 1`, `A₁ = 1 / σ₀`, and
`0 < ‖d₀‖ ≤ σ₀`, so `A₁ = 1 / σ₀ < 1 / √‖d₀‖ = ‖d₀‖ ^ (-1 / 2)`. -/
theorem errata_growth_of_Ak_intermediate_counterexample :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (100 : ℝ)
    let θ : ℝ := 2
    let η : ℝ := 1 / 2
    let γ : ℝ := 1 / 2
    let epsG : ℝ := 1 / 100
    let M₀ := msM0 γ ‖x₀ - 0‖
    let G₀ := msG0 f 0 1 γ ‖x₀ - 0‖
    let res := msRBExec f x₀ x₀ 0 θ η G₀ M₀ 1 epsG
    let st₁ := msATRRun f 1 G₀ M₀ θ η γ epsG x₀ 1
    HasLipschitzHessian f 1 ∧ ConvexOn ℝ Set.univ f ∧ HasBoundedHessian f 1 ∧
      IsLocalStronglyConvex f 0 1 ∧ st₁.terminated = false ∧ 0 < ‖res.2.2.1‖ ∧
      st₁.A < ‖res.2.2.1‖ ^ (-(1 : ℝ) / 2) := by
  intro f x₀ θ η γ epsG M₀ G₀ res st₁
  have hf_cd : ContDiff ℝ 2 f := by simpa [f] using contDiff_const.mul (contDiff_id.norm_sq ℝ)
  have hlip : HasLipschitzHessian f 1 := by
    refine (hasLipschitzHessian_iff f 1).mpr ⟨one_pos, hf_cd, fun x y ↦ ?_⟩
    rw [quadFinOne_hess x, quadFinOne_hess y, sub_self, norm_zero]; positivity
  have hconv : ConvexOn ℝ Set.univ f := by
    refine TauCeti.convexOn_of_hasFDerivAt_gradient (H := gradHessian f) convex_univ isOpen_univ
      (fun x _ ↦ hf_cd.differentiable (by decide) x)
      (fun x _ ↦ hasFDerivAt_gradHessian (differentiableAt_gradient_iff_differentiableAt_fderiv.mpr
        (((hf_cd.fderiv_right (m := 1) (by decide)).differentiable (by decide)) x)))
      fun x _ v ↦ by
        rw [quadFinOne_hess x, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]; positivity
  have hκH : HasBoundedHessian f 1 := by
    refine (hasBoundedHessian_iff f 1).mpr ⟨one_pos, fun x ↦ ?_⟩
    rw [quadFinOne_hess x]; exact ContinuousLinearMap.norm_id_le
  have hlsc : IsLocalStronglyConvex f 0 1 := by
    refine isLocalStronglyConvex_of_forall_hessian_lower hf_cd one_pos (quadFinOne_grad 0)
      fun x v ↦ ?_
    rw [quadFinOne_hess x, ContinuousLinearMap.id_apply, one_mul, real_inner_self_eq_norm_sq]
  have hx₀_norm : ‖x₀‖ = 100 := by simp [x₀]
  have hD₀_pos : 0 < ‖x₀ - 0‖ := by rw [sub_zero, hx₀_norm]; norm_num
  have hM₀_pos : 0 < M₀ := msM0_pos hD₀_pos
  have hG₀_pos : 0 < G₀ := msG0_pos f 0 one_pos hD₀_pos
  set σMin := msSigmaMin 1 epsG θ
  have hσMin_sq : σMin ^ 2 = 2 / 500 := by
    dsimp only [σMin]; rw [msSigmaMin_sq zero_le_one (by norm_num [epsG]) (by norm_num [θ])]
    norm_num [epsG, θ]
  have hσMin_pos : 0 < σMin := msSigmaMin_pos one_pos (by norm_num [epsG]) (by norm_num [θ])
  have hσMin_lt : σMin < 1 := by nlinarith [hσMin_sq, hσMin_pos]
  have hnotET : (θ - 1) * σMin <
      (trPlusPair f (msY x₀ x₀ 0 σMin) σMin (σMin / 1)).2 := by
    have hKKT0 := trPlusPair_isTRPlusKKT hconv hf_cd (msY x₀ x₀ 0 σMin) hσMin_pos.le
      (Or.inl (div_pos hσMin_pos one_pos))
    set p0 := trPlusPair f (msY x₀ x₀ 0 σMin) σMin (σMin / 1)
    have hstat := hKKT0.stationarity_add
    rw [msY_zero_left x₀ x₀ hσMin_pos, quadFinOne_hess, quadFinOne_grad] at hstat
    have hnorm_stat : (1 + σMin + p0.2) * ‖p0.1‖ = ‖x₀‖ := by
      have heq : (1 + σMin + p0.2) • p0.1 = -x₀ := by
        simpa [add_apply, smul_apply, ContinuousLinearMap.id_apply, add_smul, add_assoc] using hstat
      have hn := congrArg norm heq
      rw [norm_smul, norm_neg, Real.norm_of_nonneg
        (by linarith [hσMin_pos, hKKT0.lam_nonneg])] at hn
      exact hn
    have hprod_le : (1 + σMin + p0.2) * σMin ≥ 100 := by
      have hp_le : ‖p0.1‖ ≤ σMin := by simpa only [div_one] using hKKT0.norm_le
      have hmul := mul_le_mul_of_nonneg_left hp_le
        (add_nonneg (add_nonneg zero_le_one hσMin_pos.le) hKKT0.lam_nonneg)
      nlinarith
    nlinarith [show θ - 1 = 1 by norm_num [θ]]
  have hgrad0 : ∀ σ > 0, ‖∇ f (msY x₀ x₀ 0 σ)‖ ≤ G₀ := fun σ hσ ↦ by
    rw [msY_zero_left x₀ x₀ hσ, quadFinOne_grad, hx₀_norm]
    dsimp only [G₀]; rw [msG0_def]
    have hm_le : (100 : ℝ) ≤ msM0 γ ‖x₀ - 0‖ := by
      simpa [sub_zero, hx₀_norm] using le_msM0 (γ := γ) hD₀_pos.le
    rw [quadFinOne_hess, ContinuousLinearMap.norm_id]
    nlinarith [hm_le]
  have hbis := lem_bisection_bound (η := η) (θ := θ) (epsG := epsG)
    hlip hconv x₀ x₀ 0 le_rfl hM₀_pos
    (le_msM0 (γ := γ) hD₀_pos.le) (le_msM0 (γ := γ) hD₀_pos.le)
    hG₀_pos (by norm_num [η]) (by norm_num [η]) (by norm_num [θ]) (by norm_num [epsG])
    hgrad0 hnotET
  have het_f : res.2.2.2.2.1 = false := hbis.2.1
  have hσ_pos : 0 < res.2.1 := lt_of_lt_of_le hσMin_pos hbis.2.2.2.1.1
  have hst1_eq : st₁ = ⟨res.1, x₀ - (γ * msAlpha 0 res.2.1) • ∇ f res.1,
      0 + msAlpha 0 res.2.1, 1, false, 0 + res.2.2.2.2.2⟩ :=
    msATRRun_one_of_et_false het_f
  have hA1_eq : st₁.A = 1 / res.2.1 := by
    rw [hst1_eq, zero_add, msAlpha_zero_left hσ_pos]
  have hd_norm_lo : (1 / 2 : ℝ) * res.2.1 ≤ ‖res.2.2.1‖ := by
    simpa only [div_one] using hbis.2.2.2.2.2.2.2.1
  have hd_norm_hi : ‖res.2.2.1‖ ≤ res.2.1 := by
    simpa only [div_one] using hbis.2.2.2.2.1.norm_le
  have hσ_gt_one : 1 < res.2.1 := by
    have hstat := hbis.2.2.2.2.1.stationarity_add
    rw [msY_zero_left x₀ x₀ hσ_pos, quadFinOne_hess, quadFinOne_grad] at hstat
    have hn : (1 + (res.2.1 + res.2.2.2.1)) * ‖res.2.2.1‖ = 100 := by
      have heq : (1 + (res.2.1 + res.2.2.2.1)) • res.2.2.1 = -x₀ := by
        simpa [add_apply, smul_apply, ContinuousLinearMap.id_apply, add_smul, add_assoc] using hstat
      have h1 := congrArg norm heq
      rw [norm_smul, norm_neg, hx₀_norm, Real.norm_of_nonneg
        (by linarith [hσ_pos, hbis.2.2.2.2.2.1])] at h1
      exact h1
    have hlam_le : res.2.2.2.1 ≤ res.2.1 := by
      simpa only [show θ - 1 = 1 by norm_num [θ], one_mul] using hbis.2.2.2.2.2.2.1
    by_contra hle
    push Not at hle
    have hprod : (1 + (res.2.1 + res.2.2.2.1)) * ‖res.2.2.1‖ ≤ 3 := by
      nlinarith [hd_norm_hi, hlam_le, hσ_pos, norm_nonneg res.2.2.1]
    linarith
  have hd_pos : 0 < ‖res.2.2.1‖ := lt_of_lt_of_le (by linarith) hd_norm_lo
  have hinv_lt : 1 / res.2.1 < 1 / Real.sqrt res.2.1 := by
    have hlt_sqrt : Real.sqrt res.2.1 < res.2.1 := by
      have hsq : (Real.sqrt res.2.1) ^ 2 < res.2.1 ^ 2 := by
        rw [Real.sq_sqrt hσ_pos.le]; nlinarith [hσ_gt_one]
      nlinarith [Real.sqrt_nonneg res.2.1, hσ_pos]
    exact one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr hσ_pos) hlt_sqrt
  have hsqrt_le : 1 / Real.sqrt res.2.1 ≤ 1 / Real.sqrt ‖res.2.2.1‖ :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr hd_pos) (Real.sqrt_le_sqrt hd_norm_hi)
  have hrpow_eq : ‖res.2.2.1‖ ^ (-(1 : ℝ) / 2) = 1 / Real.sqrt ‖res.2.2.1‖ := by
    rw [neg_div, Real.rpow_neg hd_pos.le, ← Real.sqrt_eq_rpow, one_div]
  refine ⟨hlip, hconv, hκH, hlsc, by rw [hst1_eq], hd_pos, ?_⟩
  rw [hA1_eq, hrpow_eq]
  exact hinv_lt.trans_le hsqrt_le

end AppendixCGrowthCounterexample

end Papers.arxiv_2511_00680
