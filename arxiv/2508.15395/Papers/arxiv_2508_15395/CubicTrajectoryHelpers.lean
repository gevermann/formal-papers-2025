module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingqi Liu, Tianlu Pan, Jingjun Tan, Renxin
   Zhong, Can Chen, "Integrated Take-off Management and Trajectory Optimization for Merging
   Control in Urban Air Mobility Corridors", arXiv:2508.15395v1, https://arxiv.org/abs/2508.15395v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Interpolation.CubicHermiteBasis
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2508_15395.Defs

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cubic Hermite Trajectory and Analytic Helpers (`arXiv:2508.15395v1`)

Reusable trigonometric and square-root numerical bounds, piecewise-continuous gluing on closed
intervals, cubic Hermite interpolation polynomials (`cubicHermite`, `cubicHermite'`,
`cubicHermite''`) with zero initial displacement, derivative and envelope estimates, and closed-form
$L^2$ integral identities for trajectory admissibility and cost evaluations.
-/

public section

namespace Papers.arxiv_2508_15395

section TrigAndPiecewise

/-- Numerical upper bound `tan(2.58°) < 0.08` for the corridor obstacle-limitation-surface slope. -/
theorem tan_deg_258_lt : Real.tan (2.58 * Real.pi / 180) < 0.08 := by
  have hθ0 : 0 ≤ 2.58 * Real.pi / 180 := by positivity [Real.pi_pos]
  have hθ1 : 2.58 * Real.pi / 180 < 0.06 := by nlinarith only [Real.pi_lt_four]
  have hcos : (0.9 : ℝ) ≤ Real.cos (2.58 * Real.pi / 180) := by
    nlinarith only [Real.one_sub_sq_div_two_le_cos (x := 2.58 * Real.pi / 180), hθ0, hθ1]
  rw [Real.tan_eq_sin_div_cos, div_lt_iff₀ (by linarith only [hcos])]
  nlinarith only [Real.sin_le hθ0, hθ1, hcos]

/-- Two-sided decimal bracket `1.7320 < √3 < 1.7321`. -/
theorem sqrt3_bounds : (1.7320 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 1.7321 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  exact ⟨by by_contra h; push Not at h; nlinarith only [h, hsq, h0],
    by by_contra h; push Not at h; nlinarith only [h, hsq, h0]⟩

/-- Continuity of a two-piece function on `[t₀, t₂]` whose pieces are continuous on `[t₀, t₁]`
and `[t₁, t₂]` and agree at the junction `t₁`. -/
theorem continuousOn_piecewise_Icc {f₁ f₂ : ℝ → ℝ} {t₀ t₁ t₂ : ℝ} (h01 : t₀ ≤ t₁) (h12 : t₁ ≤ t₂)
    (hc₁ : ContinuousOn f₁ (Set.Icc t₀ t₁)) (hc₂ : ContinuousOn f₂ (Set.Icc t₁ t₂))
    (hmatch : f₁ t₁ = f₂ t₁) :
    ContinuousOn (fun t ↦ if t ≤ t₁ then f₁ t else f₂ t) (Set.Icc t₀ t₂) := by
  have hleft : ContinuousOn (fun t ↦ if t ≤ t₁ then f₁ t else f₂ t) (Set.Icc t₀ t₁) :=
    hc₁.congr fun t ht ↦ by
      split_ifs with hle
      · rfl
      · exact absurd ht.2 hle
  have hright : ContinuousOn (fun t ↦ if t ≤ t₁ then f₁ t else f₂ t) (Set.Icc t₁ t₂) :=
    hc₂.congr fun t ht ↦ by
      split_ifs with hle
      · rw [le_antisymm hle ht.1, hmatch]
      · rfl
  rw [← Set.Icc_union_Icc_eq_Icc h01 h12]
  exact hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc

end TrigAndPiecewise

section CubicHermite

/-- Cubic Hermite position interpolant on `[t₀, t₀ + T]` starting at `0` with initial velocity
`v₀`, terminal displacement `b`, and terminal velocity `v₁`. -/
@[expose] noncomputable def cubicHermite (v₀ b v₁ t₀ T t : ℝ) : ℝ :=
  NumericalAnalysis.cubicHermite t₀ T (0 : ℝ) v₀ b v₁ t

/-- First time derivative (velocity) of `cubicHermite v₀ b v₁ t₀ T`. -/
@[expose] noncomputable def cubicHermite' (v₀ b v₁ t₀ T t : ℝ) : ℝ :=
  let s := (t - t₀) / T
  v₀ * (1 - 4 * s + 3 * s ^ 2) + (b / T) * (6 * s - 6 * s ^ 2) + v₁ * (3 * s ^ 2 - 2 * s)

/-- Second time derivative (acceleration) of `cubicHermite v₀ b v₁ t₀ T`. -/
@[expose] noncomputable def cubicHermite'' (v₀ b v₁ t₀ T t : ℝ) : ℝ :=
  let s := (t - t₀) / T
  (v₀ * (-4 + 6 * s) + (b / T) * (6 - 12 * s) + v₁ * (6 * s - 2)) / T

/-- Explicit polynomial formula for `cubicHermite v₀ b v₁ t₀ T t` in normalized coordinate
`s = (t - t₀) / T`. -/
theorem cubicHermite_eq_formula (v₀ b v₁ t₀ T t : ℝ) :
    cubicHermite v₀ b v₁ t₀ T t =
      let s := (t - t₀) / T
      T * v₀ * (s - 2 * s ^ 2 + s ^ 3) + b * (3 * s ^ 2 - 2 * s ^ 3) +
        T * v₁ * (s ^ 3 - s ^ 2) := by
  change NumericalAnalysis.cubicHermite t₀ T (0 : ℝ) v₀ b v₁ t = _
  rw [NumericalAnalysis.cubicHermite_apply, NumericalAnalysis.hermiteH00_apply,
    NumericalAnalysis.hermiteH10_apply, NumericalAnalysis.hermiteH01_apply,
    NumericalAnalysis.hermiteH11_apply]
  simp only [smul_eq_mul]
  ring

/-- Unapplied definitional equation for `cubicHermite`. -/
theorem cubicHermite_def (v₀ b v₁ t₀ T : ℝ) :
    cubicHermite v₀ b v₁ t₀ T = fun t ↦
      let s := (t - t₀) / T
      T * v₀ * (s - 2 * s ^ 2 + s ^ 3) + b * (3 * s ^ 2 - 2 * s ^ 3) +
        T * v₁ * (s ^ 3 - s ^ 2) :=
  funext (cubicHermite_eq_formula v₀ b v₁ t₀ T)

/-- Pointwise evaluation equation for `cubicHermite`. -/
@[simp]
theorem cubicHermite_apply (v₀ b v₁ t₀ T t : ℝ) :
    cubicHermite v₀ b v₁ t₀ T t =
      let s := (t - t₀) / T
      T * v₀ * (s - 2 * s ^ 2 + s ^ 3) + b * (3 * s ^ 2 - 2 * s ^ 3) +
        T * v₁ * (s ^ 3 - s ^ 2) :=
  cubicHermite_eq_formula v₀ b v₁ t₀ T t

/-- Unapplied definitional equation for `cubicHermite'`. -/
theorem cubicHermite'_def (v₀ b v₁ t₀ T : ℝ) :
    cubicHermite' v₀ b v₁ t₀ T = fun t ↦
      let s := (t - t₀) / T
      v₀ * (1 - 4 * s + 3 * s ^ 2) + (b / T) * (6 * s - 6 * s ^ 2) +
        v₁ * (3 * s ^ 2 - 2 * s) := rfl

/-- Pointwise evaluation equation for `cubicHermite'`. -/
@[simp]
theorem cubicHermite'_apply (v₀ b v₁ t₀ T t : ℝ) :
    cubicHermite' v₀ b v₁ t₀ T t =
      let s := (t - t₀) / T
      v₀ * (1 - 4 * s + 3 * s ^ 2) + (b / T) * (6 * s - 6 * s ^ 2) +
        v₁ * (3 * s ^ 2 - 2 * s) := rfl

/-- Unapplied definitional equation for `cubicHermite''`. -/
theorem cubicHermite''_def (v₀ b v₁ t₀ T : ℝ) :
    cubicHermite'' v₀ b v₁ t₀ T = fun t ↦
      let s := (t - t₀) / T
      (v₀ * (-4 + 6 * s) + (b / T) * (6 - 12 * s) + v₁ * (6 * s - 2)) / T := rfl

/-- Pointwise evaluation equation for `cubicHermite''`. -/
@[simp]
theorem cubicHermite''_apply (v₀ b v₁ t₀ T t : ℝ) :
    cubicHermite'' v₀ b v₁ t₀ T t =
      let s := (t - t₀) / T
      (v₀ * (-4 + 6 * s) + (b / T) * (6 - 12 * s) + v₁ * (6 * s - 2)) / T := rfl

/-- Global continuity of `cubicHermite v₀ b v₁ t₀ T`. -/
theorem continuous_cubicHermite (v₀ b v₁ t₀ T : ℝ) :
    Continuous (cubicHermite v₀ b v₁ t₀ T) :=
  (NumericalAnalysis.contDiff_cubicHermite t₀ T (0 : ℝ) v₀ b v₁ 0).continuous

/-- Global continuity of `cubicHermite' v₀ b v₁ t₀ T`. -/
theorem continuous_cubicHermite' (v₀ b v₁ t₀ T : ℝ) :
    Continuous (cubicHermite' v₀ b v₁ t₀ T) := by
  rw [cubicHermite'_def]; fun_prop

/-- Global continuity of `cubicHermite'' v₀ b v₁ t₀ T`. -/
theorem continuous_cubicHermite'' (v₀ b v₁ t₀ T : ℝ) :
    Continuous (cubicHermite'' v₀ b v₁ t₀ T) := by
  rw [cubicHermite''_def]; fun_prop

/-- `cubicHermite'` is the derivative of `cubicHermite` whenever `T ≠ 0`. -/
theorem hasDerivAt_cubicHermite {v₀ b v₁ t₀ T : ℝ} (hT : T ≠ 0) (t : ℝ) :
    HasDerivAt (cubicHermite v₀ b v₁ t₀ T) (cubicHermite' v₀ b v₁ t₀ T t) t := by
  refine (NumericalAnalysis.hasDerivAt_cubicHermite hT (0 : ℝ) v₀ b v₁ t).congr_deriv ?_
  rw [cubicHermite'_apply]
  simp only [smul_eq_mul]
  ring

/-- `cubicHermite''` is the derivative of `cubicHermite'` whenever `T ≠ 0`. -/
theorem hasDerivAt_cubicHermite' {v₀ b v₁ t₀ T : ℝ} (hT : T ≠ 0) (t : ℝ) :
    HasDerivAt (cubicHermite' v₀ b v₁ t₀ T) (cubicHermite'' v₀ b v₁ t₀ T t) t := by
  have hs : HasDerivAt (fun u ↦ (u - t₀) / T) (1 / T) t := by
    simpa using ((hasDerivAt_id t).fun_sub (hasDerivAt_const t t₀)).div_const T
  convert (((hasDerivAt_const t 1).sub (hs.const_mul 4)).add
    ((hs.fun_pow 2).const_mul 3) |>.const_mul v₀).add
    ((hs.const_mul 6).sub ((hs.fun_pow 2).const_mul 6) |>.const_mul (b / T)) |>.add
    (((hs.fun_pow 2).const_mul 3).sub (hs.const_mul 2) |>.const_mul v₁)
  · ext u; simp only [cubicHermite'_apply, Pi.add_apply, Pi.sub_apply]
  · dsimp only [cubicHermite''_apply]; norm_num; field_simp [hT]; ring

/-- Left boundary value `cubicHermite v₀ b v₁ t₀ T t₀ = 0`. -/
theorem cubicHermite_left (v₀ b v₁ t₀ T : ℝ) : cubicHermite v₀ b v₁ t₀ T t₀ = 0 :=
  NumericalAnalysis.cubicHermite_left t₀ T (0 : ℝ) v₀ b v₁

/-- Left boundary slope `cubicHermite' v₀ b v₁ t₀ T t₀ = v₀`. -/
theorem cubicHermite'_left (v₀ b v₁ t₀ T : ℝ) : cubicHermite' v₀ b v₁ t₀ T t₀ = v₀ := by simp

/-- Right boundary value `cubicHermite v₀ b v₁ t₀ T (t₀ + T) = b` when `T ≠ 0`. -/
theorem cubicHermite_right {v₀ b v₁ t₀ T : ℝ} (hT : T ≠ 0) :
    cubicHermite v₀ b v₁ t₀ T (t₀ + T) = b :=
  NumericalAnalysis.cubicHermite_right hT (0 : ℝ) v₀ b v₁

/-- Right boundary slope `cubicHermite' v₀ b v₁ t₀ T (t₀ + T) = v₁` when `T ≠ 0`. -/
theorem cubicHermite'_right {v₀ b v₁ t₀ T : ℝ} (hT : T ≠ 0) :
    cubicHermite' v₀ b v₁ t₀ T (t₀ + T) = v₁ := by simp [hT]; ring

/-- Range bound `0 ≤ cubicHermite v₀ b 0 t₀ T t ≤ b` on `[t₀, t₀ + T]` when `v₀ * T ≤ 3 * b`. -/
theorem cubicHermite_z_range {v₀ b t₀ T t : ℝ} (hT : 0 < T) (hb : 0 ≤ b)
    (hv₀ : 0 ≤ v₀) (hcap : v₀ * T ≤ 3 * b) (ht : t ∈ Set.Icc t₀ (t₀ + T)) :
    0 ≤ cubicHermite v₀ b 0 t₀ T t ∧ cubicHermite v₀ b 0 t₀ T t ≤ b := by
  set s := (t - t₀) / T; have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr ht.1) hT.le
  have hs1 : s ≤ 1 := (div_le_one hT).mpr (by linarith only [ht.2])
  have hlo : cubicHermite v₀ b 0 t₀ T t = s * (T * v₀ * (1 - s) ^ 2 + b * s * (3 - 2 * s)) := by
    rw [cubicHermite_apply]; dsimp [s]; ring
  have hhi : b - cubicHermite v₀ b 0 t₀ T t =
      (1 - s) ^ 2 * (b * (1 - s) + (3 * b - T * v₀) * s) := by
    rw [cubicHermite_apply]; dsimp [s]; ring
  have hnn : 0 ≤ (1 - s) ^ 2 * (b * (1 - s) + (3 * b - T * v₀) * s) :=
    mul_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg hb (by linarith only [hs1]))
      (mul_nonneg (by linarith only [hcap]) hs0))
  exact ⟨hlo ▸ mul_nonneg hs0 (add_nonneg (mul_nonneg (mul_nonneg hT.le hv₀) (sq_nonneg _))
    (mul_nonneg (mul_nonneg hb hs0) (by linarith only [hs1]))), by linarith only [hhi, hnn]⟩

/-- Range bound `0 ≤ cubicHermite 0 b v₁ t₀ T t ≤ b` on `[t₀, t₀ + T]` when `T * v₁ ≤ 3 * b`. -/
theorem cubicHermite_x_range {b v₁ t₀ T t : ℝ} (hT : 0 < T) (hb : 0 ≤ b)
    (hv₁ : 0 ≤ v₁) (hcap : T * v₁ ≤ 3 * b) (ht : t ∈ Set.Icc t₀ (t₀ + T)) :
    0 ≤ cubicHermite 0 b v₁ t₀ T t ∧ cubicHermite 0 b v₁ t₀ T t ≤ b := by
  set s := (t - t₀) / T; have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr ht.1) hT.le
  have hs1 : s ≤ 1 := (div_le_one hT).mpr (by linarith only [ht.2])
  have hlo : cubicHermite 0 b v₁ t₀ T t = s ^ 2 * ((1 - s) * (3 * b - T * v₁) + s * b) := by
    rw [cubicHermite_apply]; dsimp [s]; ring
  have hhi : b - cubicHermite 0 b v₁ t₀ T t =
      (1 - s) ^ 2 * (b * (1 + 2 * s)) + T * v₁ * s ^ 2 * (1 - s) := by
    rw [cubicHermite_apply]; dsimp [s]; ring
  have hnn : 0 ≤ (1 - s) ^ 2 * (b * (1 + 2 * s)) + T * v₁ * s ^ 2 * (1 - s) :=
    add_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg hb (by linarith only [hs0])))
      (mul_nonneg (mul_nonneg (mul_nonneg hT.le hv₁) (sq_nonneg _)) (by linarith only [hs1]))
  exact ⟨hlo ▸ mul_nonneg (sq_nonneg _) (add_nonneg
    (mul_nonneg (by linarith only [hs1]) (by linarith only [hcap])) (mul_nonneg hs0 hb)),
    by linarith only [hhi, hnn]⟩

/-- Derivative envelope on `[t₀, t₀ + T]` for `cubicHermite' v₀ b 0 t₀ T` via quadratic vertex
completion when `4 * v₀ < 6 * (b / T)`. -/
theorem cubicHermite'_z_bound {v₀ b t₀ T t : ℝ} (hT : 0 < T) (hv₀ : 0 ≤ v₀)
    (h2 : 4 * v₀ < 6 * (b / T)) (ht : t ∈ Set.Icc t₀ (t₀ + T)) :
    0 ≤ cubicHermite' v₀ b 0 t₀ T t ∧
      cubicHermite' v₀ b 0 t₀ T t ≤
        v₀ + (6 * (b / T) - 4 * v₀) ^ 2 / (4 * (6 * (b / T) - 3 * v₀)) := by
  set s := (t - t₀) / T; set D := 6 * (b / T) - 3 * v₀; set A := 6 * (b / T) - 4 * v₀
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr ht.1) hT.le
  have hs1 : s ≤ 1 := (div_le_one hT).mpr (by linarith only [ht.2])
  have hD : 0 < D := by dsimp [D]; linarith only [hv₀, h2]
  have hfac : cubicHermite' v₀ b 0 t₀ T t = (1 - s) * (v₀ + D * s) := by
    dsimp [cubicHermite'_apply, D, s]; ring
  have hquad : cubicHermite' v₀ b 0 t₀ T t = v₀ + A * s - D * s ^ 2 := by
    dsimp [cubicHermite'_apply, A, D, s]; ring
  have hsq : v₀ + A ^ 2 / (4 * D) - (v₀ + A * s - D * s ^ 2) = D * (s - A / (2 * D)) ^ 2 := by
    field_simp [hD.ne']; ring
  exact ⟨hfac ▸ mul_nonneg (by linarith only [hs1]) (add_nonneg hv₀ (mul_nonneg hD.le hs0)), by
    linarith only [hquad, hsq, mul_nonneg hD.le (sq_nonneg (s - A / (2 * D)))]⟩

/-- Derivative envelope on `[t₀, t₀ + T]` for `cubicHermite' 0 b v₁ t₀ T` via quadratic vertex
completion when `T * v₁ < 2 * b`. -/
theorem cubicHermite'_x_bound {b v₁ t₀ T t : ℝ} (hT : 0 < T) (hv₁ : 0 ≤ v₁)
    (h1 : T * v₁ < 2 * b) (ht : t ∈ Set.Icc t₀ (t₀ + T)) :
    0 ≤ cubicHermite' 0 b v₁ t₀ T t ∧
      cubicHermite' 0 b v₁ t₀ T t ≤
        (6 * (b / T) - 2 * v₁) ^ 2 / (4 * (6 * (b / T) - 3 * v₁)) := by
  set s := (t - t₀) / T; set D := 6 * (b / T) - 3 * v₁; set A := 6 * (b / T) - 2 * v₁
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr ht.1) hT.le
  have hs1 : s ≤ 1 := (div_le_one hT).mpr (by linarith only [ht.2])
  have hD : 0 < D := by
    rw [show D = 3 * (2 * b - T * v₁) / T by dsimp [D]; field_simp [hT.ne']; ring]
    exact div_pos (by linarith only [h1]) hT
  have hA : 0 < A := by dsimp [A]; dsimp [D] at hD; linarith only [hD, hv₁]
  have hfac : cubicHermite' 0 b v₁ t₀ T t = s * ((1 - s) * A + s * v₁) := by
    dsimp [cubicHermite'_apply, A, s]; ring
  have hquad : cubicHermite' 0 b v₁ t₀ T t = A * s - D * s ^ 2 := by
    dsimp [cubicHermite'_apply, A, D, s]; ring
  have hsq : A ^ 2 / (4 * D) - (A * s - D * s ^ 2) = D * (s - A / (2 * D)) ^ 2 := by
    field_simp [hD.ne']; ring
  exact ⟨hfac ▸ mul_nonneg hs0 (add_nonneg (mul_nonneg (by linarith only [hs1]) hA.le)
    (mul_nonneg hs0 hv₁)), by
    linarith only [hquad, hsq, mul_nonneg hD.le (sq_nonneg (s - A / (2 * D)))]⟩

/-- Affine interpolation bound on `[t₀, t₀ + T]` for `cubicHermite'' v₀ b v₁ t₀ T` from its
endpoint values at `t₀` (`s = 0`) and `t₀ + T` (`s = 1`). -/
theorem cubicHermite''_bounds {v₀ b v₁ t₀ T lo hi t : ℝ} (hT : 0 < T)
    (h0 : lo ≤ (v₀ * (-4) + (b / T) * 6 + v₁ * (-2)) / T)
    (h0' : (v₀ * (-4) + (b / T) * 6 + v₁ * (-2)) / T ≤ hi)
    (h1 : lo ≤ (v₀ * 2 + (b / T) * (-6) + v₁ * 4) / T)
    (h1' : (v₀ * 2 + (b / T) * (-6) + v₁ * 4) / T ≤ hi) (ht : t ∈ Set.Icc t₀ (t₀ + T)) :
    lo ≤ cubicHermite'' v₀ b v₁ t₀ T t ∧ cubicHermite'' v₀ b v₁ t₀ T t ≤ hi := by
  set s := (t - t₀) / T
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr ht.1) hT.le
  have hs1 : s ≤ 1 := (div_le_one hT).mpr (by linarith only [ht.2])
  rw [show cubicHermite'' v₀ b v₁ t₀ T t =
      (1 - s) * ((v₀ * (-4) + (b / T) * 6 + v₁ * (-2)) / T) +
      s * ((v₀ * 2 + (b / T) * (-6) + v₁ * 4) / T) by dsimp [cubicHermite''_apply, s]; ring]
  exact ⟨by nlinarith only [hs0, hs1, h0, h1], by nlinarith only [hs0, hs1, h0', h1']⟩

/-- Exact $L^2$ integral of `cubicHermite'' v₀ b v₁ 0 T` over `[0, T]` via Simpson's rule on the
affine acceleration profile. -/
theorem integral_cubicHermite''_sq (v₀ b v₁ T : ℝ) (hT : T ≠ 0) :
    ∫ t in (0 : ℝ)..T, cubicHermite'' v₀ b v₁ 0 T t ^ 2 =
      (T / 3) * (((v₀ * (-4) + (b / T) * 6 + v₁ * (-2)) / T) ^ 2 +
        ((v₀ * (-4) + (b / T) * 6 + v₁ * (-2)) / T) *
          ((v₀ * 2 + (b / T) * (-6) + v₁ * 4) / T) +
        ((v₀ * 2 + (b / T) * (-6) + v₁ * 4) / T) ^ 2) := by
  set α := (v₀ * (-4) + (b / T) * 6 + v₁ * (-2)) / T
  set β := (v₀ * 2 + (b / T) * (-6) + v₁ * 4) / T
  let F : ℝ → ℝ := fun t ↦ α ^ 2 * t + α * (β - α) * t ^ 2 / T + (β - α) ^ 2 * t ^ 3 / (3 * T ^ 2)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt F (cubicHermite'' v₀ b v₁ 0 T t ^ 2) t := fun t _ ↦ by
    have h1 := ((hasDerivAt_id t).const_mul (α ^ 2)).add
      (((hasDerivAt_id t).pow 2 |>.const_mul (α * (β - α))).div_const T)
    refine (h1.add (((hasDerivAt_id t).pow 3 |>.const_mul ((β - α) ^ 2)).div_const
      (3 * T ^ 2))).congr_deriv ?_
    have hlin : cubicHermite'' v₀ b v₁ 0 T t = α + (β - α) * (t / T) := by
      dsimp [cubicHermite''_apply, α, β]; field_simp [hT]; ring
    rw [hlin]; simp only [id_eq, mul_one]; field_simp [hT]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_cubicHermite'' v₀ b v₁ 0 T).pow 2 |>.intervalIntegrable 0 T)]
  dsimp [F]; field_simp [hT]; ring

/-- Half-period mean-square identity `∫₀ᵀ cos(ω t)² dt = T / 2` whenever `sin(2 ω T) = 0`. -/
theorem integral_cos_sq_period {T ω : ℝ} (hω : ω ≠ 0) (hsin : Real.sin (2 * ω * T) = 0) :
    ∫ t in (0 : ℝ)..T, Real.cos (ω * t) ^ 2 = T / 2 := by
  let F : ℝ → ℝ := fun t ↦ t / 2 + Real.sin (2 * ω * t) / (4 * ω)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt F (Real.cos (ω * t) ^ 2) t := fun t _ ↦ by
    refine (((hasDerivAt_id t).div_const 2).add
      ((((hasDerivAt_id t).const_mul (2 * ω)).sin).div_const (4 * ω))).congr_deriv ?_
    have hdbl : Real.cos (2 * ω * t) = 2 * Real.cos (ω * t) ^ 2 - 1 := by
      simpa [mul_assoc] using Real.cos_two_mul (ω * t)
    simp only [one_div, id_eq, mul_one]; rw [hdbl]; field_simp [hω]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 T)]
  dsimp [F]; rw [mul_zero, Real.sin_zero, hsin]; ring

end CubicHermite

end Papers.arxiv_2508_15395
