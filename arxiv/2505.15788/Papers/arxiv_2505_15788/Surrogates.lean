module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahra Khatti, Daniel P. Robinson, Frank E.
   Curtis, "Fair Supervised Learning Through Constraints on Smooth Nonconvex Unfairness-Measure
   Surrogates", arXiv:2505.15788 (v3), https://arxiv.org/abs/2505.15788, DOI:
   https://doi.org/10.5281/zenodo.19688444. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Step-Function Surrogates for Unfairness Measures

This module formalizes the distance-to-threshold function, binary threshold prediction, and
continuous/smooth surrogate approximations of the Heaviside step function introduced in Sections 2.3
and 3.1 of Khatti, Robinson, and Curtis (`arXiv:2505.15788v3`).

## Main declarations
* `Papers.arxiv_2505_15788.distanceToThreshold`: signed margin `t(x, s, w) = N(x, s, w) - τ`.
* `Papers.arxiv_2505_15788.hardPrediction`: threshold indicator `1{N(x, s, w) > τ}`.
* `Papers.arxiv_2505_15788.piecewiseStepSurrogate`: piecewise-affine approximation
  `min (max 0 (t + 1/2)) 1`.
* `Papers.arxiv_2505_15788.chksPlus`: Chen–Harker–Kanzow–Smale smoothing
  `(t + √(t² + μ)) / 2` of `max t 0`.
* `Papers.arxiv_2505_15788.smoothedStepSurrogate`: smooth nonconvex double-CHKS surrogate `ϕ_μ`.
* `Papers.arxiv_2505_15788.scaledSurrogate`: scaled surrogate `t ↦ ϕ (α * t)`.

## Source correspondence
* `main.tex` Section 2.3 (Eq. (1)): `distanceToThreshold`, `hardPrediction`,
  `linearSurrogate`, `maxSurrogate`, `sigmoidSurrogate`.
* `main.tex` Section 3.1: `piecewiseStepSurrogate`, `chksPlus`,
  `smoothedStepUpper`, `smoothedStepSurrogate`, `scaledSurrogate`.
-/

public section

namespace Papers.arxiv_2505_15788

/-- Signed distance-to-threshold function `t(x, s, w) := N(x, s, w) - τ`. -/
@[expose] def distanceToThreshold (netOut τ : ℝ) : ℝ := netOut - τ

theorem distanceToThreshold_def (netOut τ : ℝ) :
    distanceToThreshold netOut τ = netOut - τ := rfl

/-- Hard binary prediction `1{N(x, s, w) > τ}` valued in `{0, 1} ⊆ ℝ`. -/
@[expose] noncomputable def hardPrediction (netOut τ : ℝ) : ℝ :=
  if netOut > τ then 1 else 0

theorem hardPrediction_def (netOut τ : ℝ) :
    hardPrediction netOut τ = if netOut > τ then 1 else 0 := rfl

@[simp]
theorem hardPrediction_of_gt {netOut τ : ℝ} (h : τ < netOut) :
    hardPrediction netOut τ = 1 := by
  simp [hardPrediction, h]

@[simp]
theorem hardPrediction_of_le {netOut τ : ℝ} (h : netOut ≤ τ) :
    hardPrediction netOut τ = 0 := by
  simp [hardPrediction, not_lt.mpr h]

theorem hardPrediction_eq_ite_distance_pos (netOut τ : ℝ) :
    hardPrediction netOut τ = if 0 < distanceToThreshold netOut τ then 1 else 0 := by
  simp [hardPrediction, distanceToThreshold, sub_pos]

theorem hardPrediction_mem_zero_one (netOut τ : ℝ) :
    hardPrediction netOut τ = 0 ∨ hardPrediction netOut τ = 1 := by
  by_cases h : τ < netOut
  · exact Or.inr (hardPrediction_of_gt h)
  · exact Or.inl (hardPrediction_of_le (not_lt.mp h))

/-- Linear step surrogate `ϕ(t) = t`. -/
@[expose] def linearSurrogate (t : ℝ) : ℝ := t

theorem linearSurrogate_def (t : ℝ) : linearSurrogate t = t := rfl

/-- Hinge/ReLU step surrogate `ϕ(t) = max t 0`. -/
@[expose] def maxSurrogate (t : ℝ) : ℝ := max t 0

theorem maxSurrogate_def (t : ℝ) : maxSurrogate t = max t 0 := rfl

/-- Logistic sigmoid step surrogate `ϕ(t) = (1 + exp (-t))⁻¹`. -/
@[expose] noncomputable def sigmoidSurrogate (t : ℝ) : ℝ := Real.sigmoid t

theorem sigmoidSurrogate_def (t : ℝ) : sigmoidSurrogate t = Real.sigmoid t := rfl

theorem sigmoidSurrogate_mem_Icc (t : ℝ) : sigmoidSurrogate t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.sigmoid_nonneg t, Real.sigmoid_le_one t⟩

theorem sigmoidSurrogate_zero : sigmoidSurrogate 0 = 1 / 2 := by
  simp [sigmoidSurrogate]

theorem sigmoidSurrogate_symm (t : ℝ) :
    sigmoidSurrogate (-t) - 1 / 2 = -(sigmoidSurrogate t - 1 / 2) := by
  have h := Real.sigmoid_neg t
  rw [sigmoidSurrogate_def, sigmoidSurrogate_def, h]
  ring

/-- Piecewise-affine step approximation `ϕ(t) = min (max 0 (t + 1/2)) 1`. -/
@[expose] noncomputable def piecewiseStepSurrogate (t : ℝ) : ℝ := min (max 0 (t + 1 / 2)) 1

theorem piecewiseStepSurrogate_def (t : ℝ) :
    piecewiseStepSurrogate t = min (max 0 (t + 1 / 2)) 1 := rfl

theorem piecewiseStepSurrogate_eq_comp (t : ℝ) :
    piecewiseStepSurrogate t = 1 - max (1 - max 0 (t + 1 / 2)) 0 := by
  rw [piecewiseStepSurrogate_def]
  rcases le_total 0 (t + 1 / 2) with h0 | h0
  · rw [max_eq_right h0]
    rcases le_total (t + 1 / 2) 1 with h1 | h1
    · rw [min_eq_left h1, max_eq_left (by linarith)]
      ring
    · rw [min_eq_right h1, max_eq_right (by linarith)]
      ring
  · rw [max_eq_left h0, min_eq_left (by norm_num), max_eq_left (by norm_num)]
    ring

theorem piecewiseStepSurrogate_mem_Icc (t : ℝ) :
    piecewiseStepSurrogate t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [piecewiseStepSurrogate_def]
  exact ⟨le_min (le_max_left _ _) zero_le_one, min_le_right _ _⟩

theorem piecewiseStepSurrogate_zero : piecewiseStepSurrogate 0 = 1 / 2 := by
  rw [piecewiseStepSurrogate_def]
  norm_num

theorem piecewiseStepSurrogate_symm (t : ℝ) :
    piecewiseStepSurrogate (-t) - 1 / 2 = -(piecewiseStepSurrogate t - 1 / 2) := by
  rw [piecewiseStepSurrogate_def, piecewiseStepSurrogate_def]
  rcases le_total t (-1 / 2) with h1 | h1
  · have ha : max 0 (-t + 1 / 2) = -t + 1 / 2 := max_eq_right (by linarith)
    have hb : min (-t + 1 / 2) 1 = 1 := min_eq_right (by linarith)
    have hc : max 0 (t + 1 / 2) = 0 := max_eq_left (by linarith)
    rw [ha, hb, hc, min_eq_left (by norm_num)]
    ring
  · rcases le_total t (1 / 2) with h2 | h2
    · have ha : max 0 (-t + 1 / 2) = -t + 1 / 2 := max_eq_right (by linarith)
      have hb : min (-t + 1 / 2) 1 = -t + 1 / 2 := min_eq_left (by linarith)
      have hc : max 0 (t + 1 / 2) = t + 1 / 2 := max_eq_right (by linarith)
      have hd : min (t + 1 / 2) 1 = t + 1 / 2 := min_eq_left (by linarith)
      rw [ha, hb, hc, hd]
      ring
    · have ha : max 0 (-t + 1 / 2) = 0 := max_eq_left (by linarith)
      have hc : max 0 (t + 1 / 2) = t + 1 / 2 := max_eq_right (by linarith)
      have hd : min (t + 1 / 2) 1 = 1 := min_eq_right (by linarith)
      rw [ha, min_eq_left (by norm_num), hc, hd]
      ring

/-- Chen–Harker–Kanzow–Smale smooth approximation `(t + √(t² + μ)) / 2` of `max t 0`. -/
@[expose] noncomputable def chksPlus (μ t : ℝ) : ℝ := (t + Real.sqrt (t ^ 2 + μ)) / 2

theorem chksPlus_def (μ t : ℝ) :
    chksPlus μ t = (t + Real.sqrt (t ^ 2 + μ)) / 2 := rfl

theorem chksPlus_pos {μ : ℝ} (hμ : 0 < μ) (t : ℝ) : 0 < chksPlus μ t := by
  rw [chksPlus_def]
  have hsq : t ^ 2 < t ^ 2 + μ := by linarith
  have habs : |t| < Real.sqrt (t ^ 2 + μ) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg t) hsq
  have hneg : -t ≤ |t| := neg_le_abs t
  linarith

theorem chksPlus_ge_max_zero {μ : ℝ} (hμ : 0 ≤ μ) (t : ℝ) :
    max t 0 ≤ chksPlus μ t := by
  rw [chksPlus_def]
  have habs : |t| ≤ Real.sqrt (t ^ 2 + μ) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg t])
  rcases le_total 0 t with ht | ht
  · rw [max_eq_left ht]
    have : t ≤ Real.sqrt (t ^ 2 + μ) := (le_abs_self t).trans habs
    linarith
  · rw [max_eq_right ht]
    have : -t ≤ Real.sqrt (t ^ 2 + μ) := (neg_le_abs t).trans habs
    linarith

theorem chksPlus_sub_max_zero_le {μ : ℝ} (hμ : 0 ≤ μ) (t : ℝ) :
    chksPlus μ t - max t 0 ≤ Real.sqrt μ / 2 := by
  rw [chksPlus_def]
  have hsqrt : Real.sqrt (t ^ 2 + μ) ≤ |t| + Real.sqrt μ := by
    have hnonneg : 0 ≤ |t| + Real.sqrt μ := add_nonneg (abs_nonneg t) (Real.sqrt_nonneg μ)
    rw [Real.sqrt_le_iff]
    refine ⟨hnonneg, ?_⟩
    have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
    have hmsq : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ
    nlinarith [abs_nonneg t, Real.sqrt_nonneg μ]
  rcases le_total 0 t with ht | ht
  · rw [max_eq_left ht, abs_of_nonneg ht] at *
    linarith
  · rw [max_eq_right ht, abs_of_nonpos ht] at *
    linarith

theorem contDiff_chksPlus {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ (⊤ : ℕ∞) (chksPlus μ) := by
  unfold chksPlus
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t ^ 2 + μ) :=
    (contDiff_id.pow 2).add contDiff_const
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.sqrt (t ^ 2 + μ)) :=
    h1.sqrt (fun t => by positivity)
  exact (contDiff_id.add h2).div_const 2

/-- Upper smoothed ramp `ϕ̄_μ(t) = chksPlus μ (t + 1/2)`. -/
@[expose] noncomputable def smoothedStepUpper (μ t : ℝ) : ℝ := chksPlus μ (t + 1 / 2)

theorem smoothedStepUpper_def (μ t : ℝ) :
    smoothedStepUpper μ t = chksPlus μ (t + 1 / 2) := rfl

/-- Smooth nonconvex double-CHKS step surrogate `ϕ_μ(t)`. -/
@[expose] noncomputable def smoothedStepSurrogate (μ t : ℝ) : ℝ :=
  1 - chksPlus μ (1 - smoothedStepUpper μ t)

theorem smoothedStepSurrogate_def (μ t : ℝ) :
    smoothedStepSurrogate μ t = 1 - chksPlus μ (1 - smoothedStepUpper μ t) := rfl

theorem smoothedStepSurrogate_lt_one {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    smoothedStepSurrogate μ t < 1 := by
  rw [smoothedStepSurrogate_def]
  linarith [chksPlus_pos hμ (1 - smoothedStepUpper μ t)]

theorem contDiff_smoothedStepSurrogate {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothedStepSurrogate μ) := by
  have hup : ContDiff ℝ (⊤ : ℕ∞) (smoothedStepUpper μ) :=
    (contDiff_chksPlus hμ).comp (contDiff_id.add contDiff_const)
  have hinner : ContDiff ℝ (⊤ : ℕ∞) (fun t => 1 - smoothedStepUpper μ t) :=
    contDiff_const.sub hup
  exact contDiff_const.sub ((contDiff_chksPlus hμ).comp hinner)

theorem smoothedStepSurrogate_sub_piecewise_abs_le {μ : ℝ} (hμ : 0 ≤ μ) (t : ℝ) :
    |smoothedStepSurrogate μ t - piecewiseStepSurrogate t| ≤ Real.sqrt μ := by
  rw [smoothedStepSurrogate_def, smoothedStepUpper_def, piecewiseStepSurrogate_eq_comp]
  set u := chksPlus μ (t + 1 / 2)
  set v := max 0 (t + 1 / 2)
  have hv_eq : max (t + 1 / 2) 0 = v := max_comm _ _
  have huv_lo : 0 ≤ u - v := by
    have h := chksPlus_ge_max_zero hμ (t + 1 / 2)
    rw [hv_eq] at h
    linarith
  have huv_hi : u - v ≤ Real.sqrt μ / 2 := by
    have h := chksPlus_sub_max_zero_le hμ (t + 1 / 2)
    rw [hv_eq] at h
    linarith
  have hw_lo : 0 ≤ chksPlus μ (1 - u) - max (1 - u) 0 :=
    sub_nonneg.mpr (chksPlus_ge_max_zero hμ (1 - u))
  have hw_hi : chksPlus μ (1 - u) - max (1 - u) 0 ≤ Real.sqrt μ / 2 :=
    chksPlus_sub_max_zero_le hμ (1 - u)
  have hmax_lo : max (1 - v) 0 - max (1 - u) 0 ≤ u - v := by
    rcases le_total 0 (1 - v) with h1 | h1
    · rw [max_eq_left h1]
      linarith [le_max_left (1 - u) 0]
    · rw [max_eq_right h1]
      have : 1 - u ≤ 0 := by linarith
      rw [max_eq_right this]
      linarith
  have hmax_hi : 0 ≤ max (1 - v) 0 - max (1 - u) 0 := by
    exact sub_nonneg.mpr (max_le_max_right 0 (by linarith))
  rw [abs_le]
  constructor <;> linarith

/-- Scaled surrogate `t ↦ ϕ (α * t)` for scaling factor `α`. -/
@[expose] def scaledSurrogate (ϕ : ℝ → ℝ) (α t : ℝ) : ℝ := ϕ (α * t)

theorem scaledSurrogate_def (ϕ : ℝ → ℝ) (α t : ℝ) :
    scaledSurrogate ϕ α t = ϕ (α * t) := rfl

end Papers.arxiv_2505_15788
