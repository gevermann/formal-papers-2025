module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter M. Koolen, Muriel Felipe
   Pérez-Ortiz, Tyron Lardy, "A Generalisation of Ville's Inequality to Monotonic Lower Bounds
   and Thresholds", arXiv:2502.16019, https://arxiv.org/abs/2502.16019. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2502_16019.GaussianRewrite

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Iterated-Logarithm Threshold and Floor Pair

This module defines the monotonic floor `lilFloor`, the auxiliary super-linear curve `lilUpperAux`,
and the threshold `lilThreshold` used to derive the implicit and explicit finite-time laws of the
iterated logarithm in `arXiv:2502.16019v1`.

## Main declarations

* `Papers.arxiv_2502_16019.lilFloor`, `Papers.arxiv_2502_16019.lilUpperAux`, and
  `Papers.arxiv_2502_16019.lilThreshold`.
* `Papers.arxiv_2502_16019.lilThreshold_ge_lilFloor`,
  `Papers.arxiv_2502_16019.strictMonoOn_lilThreshold_Ici`,
  `Papers.arxiv_2502_16019.monotoneOn_lilThreshold_Ici`, and
  `Papers.arxiv_2502_16019.integral_Ioi_deriv_lilFloor_div_eq`.

## Source correspondence

* Appendix B, Lemma `\label{lem:g_is_good}` of `main.tex`
  (`arXiv:2502.16019v1`, lines 870–924): `lilFloor`, `lilUpperAux`, `lilThreshold`,
  `lilThreshold_ge_lilFloor`, `monotoneOn_lilThreshold_Ici`, `strictMonoOn_lilThreshold_Ici`,
  `integrableOn_Ioi_deriv_lilFloor_div`, and `integral_Ioi_deriv_lilFloor_div_eq`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology

namespace Papers.arxiv_2502_16019

/-! ### Monotonic threshold function for the iterated-logarithm inequality -/

/-- The logarithmic floor function `f(x) = ln(1 + x) / √(2π)` bounding `-M_n` from above. -/
def lilFloor (x : ℝ) : ℝ := Real.log (1 + x) / Real.sqrt (2 * Real.pi)

/-- Defining formula for `lilFloor`. -/
theorem lilFloor_def (x : ℝ) : lilFloor x = Real.log (1 + x) / Real.sqrt (2 * Real.pi) := by rfl

/-- `lilFloor 0 = 0`. -/
@[simp, grind =]
theorem lilFloor_zero : lilFloor 0 = 0 := by simp [lilFloor_def]

/-- `lilFloor` is nonnegative on `[0, ∞)`. -/
theorem lilFloor_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ lilFloor x :=
  div_nonneg (Real.log_nonneg (by linarith)) (by positivity)

/-- `lilFloor` is strictly positive on `(0, ∞)`. -/
theorem lilFloor_pos {x : ℝ} (hx : 0 < x) : 0 < lilFloor x :=
  div_pos (Real.log_pos (by linarith)) (by positivity)

/-- Derivative of `lilFloor` on `(-1, ∞)`. -/
theorem hasDerivAt_lilFloor {x : ℝ} (hx : -1 < x) :
    HasDerivAt lilFloor (1 / ((1 + x) * Real.sqrt (2 * Real.pi))) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := by simpa using (hasDerivAt_id x).const_add 1
  rw [funext lilFloor_def]
  exact ((h1.log (by linarith)).div_const (Real.sqrt (2 * Real.pi))).congr_deriv (div_div _ _ _)

/-- `deriv` formula for `lilFloor` on `(-1, ∞)`. -/
theorem deriv_lilFloor_of_gt {x : ℝ} (hx : -1 < x) :
    deriv lilFloor x = 1 / ((1 + x) * Real.sqrt (2 * Real.pi)) :=
  (hasDerivAt_lilFloor hx).deriv

/-- `lilFloor` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_lilFloor_Ici : StrictMonoOn lilFloor (Set.Ici 0) := by
  have hcont : ContinuousOn lilFloor (Set.Ici 0) :=
    fun x hx ↦ (hasDerivAt_lilFloor (by linarith [hx.out])).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont fun x hx ↦ ?_
  rw [interior_Ici] at hx; rw [deriv_lilFloor_of_gt (by linarith [hx.out])]
  have : 0 < 1 + x := by linarith [hx.out]
  positivity

/-- `lilFloor` is monotone increasing on `[0, ∞)`. -/
theorem monotoneOn_lilFloor_Ici : MonotoneOn lilFloor (Set.Ici 0) :=
  strictMonoOn_lilFloor_Ici.monotoneOn

/-- `lilFloor x → +∞` as `x → +∞`. -/
theorem tendsto_lilFloor_atTop : Tendsto lilFloor atTop atTop :=
  Tendsto.atTop_div_const (by positivity)
    (Real.tendsto_log_atTop.comp (tendsto_const_nhds.add_atTop tendsto_id))

/-- Auxiliary super-linear function `u(x) = (e + x) * (ln (e + x))^2 / d`. -/
def lilUpperAux (d x : ℝ) : ℝ :=
  (Real.exp 1 + x) * Real.log (Real.exp 1 + x) ^ 2 / d

/-- Defining formula for `lilUpperAux`. -/
theorem lilUpperAux_def (d x : ℝ) :
    lilUpperAux d x = (Real.exp 1 + x) * Real.log (Real.exp 1 + x) ^ 2 / d := by rfl

/-- At `x = 0`, `lilUpperAux d 0 = e / d`. -/
@[simp, grind =]
theorem lilUpperAux_zero (d : ℝ) : lilUpperAux d 0 = Real.exp 1 / d := by simp [lilUpperAux_def]

/-- `lilUpperAux d x` is strictly positive for `0 < d` and `0 ≤ x`. -/
theorem lilUpperAux_pos {d x : ℝ} (hd : 0 < d) (hx : 0 ≤ x) : 0 < lilUpperAux d x := by
  have hpos : 0 < Real.exp 1 + x := by linarith [Real.exp_pos 1]
  have hlog : 1 ≤ Real.log (Real.exp 1 + x) :=
    (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) (by linarith))
  have hlog_pos : 0 < Real.log (Real.exp 1 + x) := by linarith
  rw [lilUpperAux_def]; positivity

/-- Derivative of `lilUpperAux d` at any `x` with `-e < x`. -/
theorem hasDerivAt_lilUpperAux (d : ℝ) {x : ℝ} (hx : -Real.exp 1 < x) :
    HasDerivAt (lilUpperAux d)
      ((Real.log (Real.exp 1 + x) ^ 2 + 2 * Real.log (Real.exp 1 + x)) / d) x := by
  have hex : 0 < Real.exp 1 + x := by linarith
  have hlin : HasDerivAt (fun y : ℝ ↦ Real.exp 1 + y) 1 x := by
    simpa using (hasDerivAt_id x).const_add (Real.exp 1)
  have hsq : HasDerivAt (fun y : ℝ ↦ Real.log (Real.exp 1 + y) ^ 2)
      (2 * Real.log (Real.exp 1 + x) * (1 / (Real.exp 1 + x))) x := by
    convert (hlin.log hex.ne').pow 2 using 1; ring
  have hprod : HasDerivAt (fun y : ℝ ↦ (Real.exp 1 + y) * Real.log (Real.exp 1 + y) ^ 2)
      (Real.log (Real.exp 1 + x) ^ 2 + 2 * Real.log (Real.exp 1 + x)) x :=
    (hlin.mul hsq).congr_deriv (by field_simp [hex.ne'])
  rw [funext (lilUpperAux_def d)]; exact hprod.div_const d

/-- The iterated-logarithm threshold function `g(x) = u(f(x)) - f(x)`. -/
def lilThreshold (d x : ℝ) : ℝ := lilUpperAux d (lilFloor x) - lilFloor x

/-- Defining formula for `lilThreshold`. -/
theorem lilThreshold_def (d x : ℝ) :
    lilThreshold d x = lilUpperAux d (lilFloor x) - lilFloor x := by rfl

/-- At `x = 0`, `lilThreshold d 0 = e / d`. -/
@[simp, grind =]
theorem lilThreshold_zero (d : ℝ) : lilThreshold d 0 = Real.exp 1 / d := by simp [lilThreshold_def]

/-- For `0 < d`, `lilThreshold d 0` is strictly positive. -/
theorem lilThreshold_zero_pos {d : ℝ} (hd : 0 < d) : 0 < lilThreshold d 0 := by
  rw [lilThreshold_zero]; positivity

/-- Adding `lilFloor x` and `lilThreshold d x` recovers `lilUpperAux d (lilFloor x)`. -/
@[simp, grind =]
theorem lilFloor_add_lilThreshold (d x : ℝ) :
    lilFloor x + lilThreshold d x = lilUpperAux d (lilFloor x) := by simp [lilThreshold_def]

/-- Explicit expansion of `lilUpperAux d (lilFloor n)` matching the right-hand side of the implicit
and explicit finite-time LIL bounds. -/
theorem lilUpperAux_lilFloor_eq (d : ℝ) (n : ℕ) :
    lilUpperAux d (lilFloor n) =
      (Real.log ((n : ℝ) + 1) / Real.sqrt (2 * Real.pi) + Real.exp 1) / d *
        Real.log (Real.log ((n : ℝ) + 1) / Real.sqrt (2 * Real.pi) + Real.exp 1) ^ 2 := by
  simp only [lilUpperAux_def, lilFloor_def]; rw [add_comm (1 : ℝ) (n : ℝ), add_comm (Real.exp 1)]
  ring

/-- Tangent lower bound `u(y) ≥ (e + 3 y) / d` for `0 < d` and `0 ≤ y`. -/
theorem lilUpperAux_ge_linear {d y : ℝ} (hd : 0 < d) (hy : 0 ≤ y) :
    (Real.exp 1 + 3 * y) / d ≤ lilUpperAux d y := by
  let φ : ℝ → ℝ := fun z ↦ lilUpperAux d z - (Real.exp 1 + 3 * z) / d
  have hφ_deriv : ∀ z ∈ Set.Ici (0 : ℝ), HasDerivAt φ
      ((Real.log (Real.exp 1 + z) ^ 2 + 2 * Real.log (Real.exp 1 + z) - 3) / d) z := by
    intro z hz
    have h1 := hasDerivAt_lilUpperAux d (by linarith [Real.exp_pos 1, hz.out] : -Real.exp 1 < z)
    have hlin : HasDerivAt (fun w : ℝ ↦ Real.exp 1 + 3 * w) 3 z := by
      simpa using ((hasDerivAt_id z).const_mul 3).const_add (Real.exp 1)
    exact (h1.sub (hlin.div_const d)).congr_deriv (by ring)
  have hmono : MonotoneOn φ (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun z hz ↦ (hφ_deriv z hz).continuousAt.continuousWithinAt)
      (fun z hz ↦ (hφ_deriv z (interior_subset hz)).differentiableAt.differentiableWithinAt)
      fun z hz ↦ ?_
    have hz0 : 0 < z := by simpa [interior_Ici] using hz
    rw [(hφ_deriv z hz0.le).deriv]
    have hlog : 1 ≤ Real.log (Real.exp 1 + z) :=
      (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) (by linarith))
    exact div_nonneg (by nlinarith) hd.le
  have h0 := hmono self_mem_Ici (Set.mem_Ici.mpr hy) hy
  simp only [φ, lilUpperAux_zero, mul_zero, add_zero, sub_self] at h0
  linarith

/-- For `0 < d ≤ 1` and `0 ≤ x`, the threshold `lilThreshold d x` dominates `lilFloor x`. -/
theorem lilThreshold_ge_lilFloor {d x : ℝ} (hd₀ : 0 < d) (hd₁ : d ≤ 1) (hx : 0 ≤ x) :
    lilFloor x ≤ lilThreshold d x := by
  have hf := lilFloor_nonneg hx
  have htan := lilUpperAux_ge_linear hd₀ hf
  have hd_div : Real.exp 1 + 3 * lilFloor x ≤ (Real.exp 1 + 3 * lilFloor x) / d := by
    rw [le_div_iff₀ hd₀]; nlinarith [Real.exp_pos 1]
  rw [lilThreshold_def]; linarith [Real.exp_pos 1]

/-- For `0 < d ≤ 1`, `lilThreshold d` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_lilThreshold_Ici {d : ℝ} (hd₀ : 0 < d) (hd₁ : d ≤ 1) :
    StrictMonoOn (lilThreshold d) (Set.Ici 0) := by
  let v : ℝ → ℝ := fun y ↦ lilUpperAux d y - y
  have hv_deriv : ∀ y ∈ Set.Ici (0 : ℝ), HasDerivAt v
      ((Real.log (Real.exp 1 + y) ^ 2 + 2 * Real.log (Real.exp 1 + y)) / d - 1) y :=
    fun y hy ↦ (hasDerivAt_lilUpperAux d (by linarith [Real.exp_pos 1, hy.out])).sub
      (hasDerivAt_id y)
  have hv_mono : StrictMonoOn v (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun y hy ↦ (hv_deriv y hy).continuousAt.continuousWithinAt) fun y hy ↦ ?_
    rw [interior_Ici] at hy; rw [(hv_deriv y (Set.mem_Ici.mpr hy.out.le)).deriv]
    have hlog : 1 ≤ Real.log (Real.exp 1 + y) :=
      (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) (by linarith [hy.out]))
    have hdiv : 3 ≤ (Real.log (Real.exp 1 + y) ^ 2 + 2 * Real.log (Real.exp 1 + y)) / d := by
      rw [le_div_iff₀ hd₀]; nlinarith
    linarith
  intro x hx y hy hxy
  exact hv_mono (Set.mem_Ici.mpr (lilFloor_nonneg hx)) (Set.mem_Ici.mpr (lilFloor_nonneg hy))
    (strictMonoOn_lilFloor_Ici hx hy hxy)

/-- For `0 < d ≤ 1`, `lilThreshold d` is monotone increasing on `[0, ∞)`. -/
theorem monotoneOn_lilThreshold_Ici {d : ℝ} (hd₀ : 0 < d) (hd₁ : d ≤ 1) :
    MonotoneOn (lilThreshold d) (Set.Ici 0) :=
  (strictMonoOn_lilThreshold_Ici hd₀ hd₁).monotoneOn

/-- Helper evaluation of `∫ x in (0, ∞), f'(x) / (f(x) + g(x))` for `0 < d`. -/
private theorem integral_Ioi_deriv_lilFloor_div_eq_of_pos {d : ℝ} (hd : 0 < d) :
    ∫ x in Set.Ioi (0 : ℝ), deriv lilFloor x / (lilFloor x + lilThreshold d x) = d ∧
      IntegrableOn (fun x ↦ deriv lilFloor x / (lilFloor x + lilThreshold d x)) (Set.Ioi 0) := by
  let ψ : ℝ → ℝ := fun x ↦ -d / Real.log (Real.exp 1 + lilFloor x)
  have hψ_deriv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt ψ (deriv lilFloor x / (lilFloor x + lilThreshold d x)) x := by
    intro x hx
    have hx_gt : -1 < x := by linarith [hx.out]
    have hex_pos : 0 < Real.exp 1 + lilFloor x := by
      linarith [Real.exp_pos 1, lilFloor_nonneg hx.out]
    have hlog_ge : 1 ≤ Real.log (Real.exp 1 + lilFloor x) :=
      (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1)
        (by linarith [lilFloor_nonneg hx.out]))
    have hlog_ne : Real.log (Real.exp 1 + lilFloor x) ≠ 0 := by linarith
    have hf_d := (hasDerivAt_lilFloor hx_gt).congr_deriv (deriv_lilFloor_of_gt hx_gt).symm
    refine ((hasDerivAt_const x (-d)).div ((hf_d.const_add (Real.exp 1)).log hex_pos.ne')
      hlog_ne).congr_deriv ?_
    rw [lilFloor_add_lilThreshold, lilUpperAux_def]
    field_simp [hd.ne', hex_pos.ne', hlog_ne]; ring
  have hnonneg : ∀ x ∈ Set.Ioi (0 : ℝ),
      0 ≤ deriv lilFloor x / (lilFloor x + lilThreshold d x) := by
    intro x hx
    rw [deriv_lilFloor_of_gt (by linarith [hx.out]), lilFloor_add_lilThreshold]
    have h1 : 0 < 1 + x := by linarith [hx.out]
    have h2 : 0 < lilUpperAux d (lilFloor x) := lilUpperAux_pos hd (lilFloor_nonneg hx.out.le)
    positivity
  have htend : Tendsto ψ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_log_atTop.comp (tendsto_const_nhds.add_atTop tendsto_lilFloor_atTop))
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg' hψ_deriv hnonneg htend
  simp only [ψ, lilFloor_zero, add_zero, Real.log_exp, div_one, sub_neg_eq_add, zero_add] at hval
  exact ⟨hval, integrableOn_Ioi_deriv_of_nonneg' hψ_deriv hnonneg htend⟩

/-- Integrability on `(0, ∞)` of `deriv lilFloor x / (lilFloor x + lilThreshold d x)`. -/
theorem integrableOn_Ioi_deriv_lilFloor_div (d : ℝ) :
    IntegrableOn (fun x ↦ deriv lilFloor x / (lilFloor x + lilThreshold d x)) (Set.Ioi 0) := by
  rcases lt_trichotomy 0 d with hd | rfl | hd
  · exact (integral_Ioi_deriv_lilFloor_div_eq_of_pos hd).2
  · have hzero : (fun x : ℝ ↦ deriv lilFloor x / (lilFloor x + lilThreshold 0 x)) = 0 := by
      ext x; simp [lilFloor_add_lilThreshold, lilUpperAux_def]
    rw [hzero]; exact integrableOn_zero
  · have heq : (fun x : ℝ ↦ deriv lilFloor x / (lilFloor x + lilThreshold d x)) =
        fun x ↦ -(deriv lilFloor x / (lilFloor x + lilThreshold (-d) x)) := by
      ext x; simp only [lilFloor_add_lilThreshold, lilUpperAux_def, div_neg]; ring
    rw [heq]; exact (integral_Ioi_deriv_lilFloor_div_eq_of_pos (neg_pos.mpr hd)).2.neg

/-- Exact improper-integral calibration `∫ x in (0, ∞), f'(x) / (f(x) + g(x)) = d` for the
iterated-logarithm threshold pair `(lilFloor, lilThreshold d)`. -/
theorem integral_Ioi_deriv_lilFloor_div_eq (d : ℝ) :
    ∫ x in Set.Ioi (0 : ℝ), deriv lilFloor x / (lilFloor x + lilThreshold d x) = d := by
  rcases lt_trichotomy 0 d with hd | rfl | hd
  · exact (integral_Ioi_deriv_lilFloor_div_eq_of_pos hd).1
  · simp [lilFloor_add_lilThreshold, lilUpperAux_def]
  · have heq : (fun x : ℝ ↦ deriv lilFloor x / (lilFloor x + lilThreshold d x)) =
        fun x ↦ -(deriv lilFloor x / (lilFloor x + lilThreshold (-d) x)) := by
      ext x; simp only [lilFloor_add_lilThreshold, lilUpperAux_def, div_neg]; ring
    rw [heq, integral_neg, (integral_Ioi_deriv_lilFloor_div_eq_of_pos (neg_pos.mpr hd)).1, neg_neg]

/-! ### Crossing equivalences with `gaussianMixtureKernel` -/

/-- Rewrite of `gaussianMixtureKernel s n` in terms of `erfPotential` and `lilFloor`. -/
theorem gaussianMixtureKernel_eq_erfPotential_sub_lilFloor (s : ℝ) (n : ℕ) :
    gaussianMixtureKernel s n = erfPotential (s / Real.sqrt ((n : ℝ) + 1)) - lilFloor n := by
  rw [gaussianMixtureKernel_eq, lilFloor_def]

/-- Crossing equivalence between `gaussianMixtureKernel s n` exceeding `lilThreshold d n` and
`erfPotential (s / √(n + 1))` exceeding `lilUpperAux d (lilFloor n)`. -/
theorem lilThreshold_le_gaussianMixtureKernel_iff (d s : ℝ) (n : ℕ) :
    lilThreshold d n ≤ gaussianMixtureKernel s n ↔
      lilUpperAux d (lilFloor n) ≤ erfPotential (s / Real.sqrt ((n : ℝ) + 1)) := by
  rw [lilThreshold_def, gaussianMixtureKernel_eq_erfPotential_sub_lilFloor]
  exact sub_le_sub_iff_right (lilFloor n)

/-- Complementary non-crossing equivalence for `gaussianMixtureKernel s n ≤ lilThreshold d n`. -/
theorem gaussianMixtureKernel_le_lilThreshold_iff (d s : ℝ) (n : ℕ) :
    gaussianMixtureKernel s n ≤ lilThreshold d n ↔
      erfPotential (s / Real.sqrt ((n : ℝ) + 1)) ≤ lilUpperAux d (lilFloor n) := by
  rw [lilThreshold_def, gaussianMixtureKernel_eq_erfPotential_sub_lilFloor]
  exact sub_le_sub_iff_right (lilFloor n)

end Papers.arxiv_2502_16019
