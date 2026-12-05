module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirill A. Chertoganov, Valery I. Shipalov,
   "High-precision newton-kantorovich method for nonlinear integral equations",
   arXiv:2510.27302, https://arxiv.org/abs/2510.27302v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2510_27302.VolterraOperator

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.ODE.Gronwall

/-!
# Fréchet Differentiability, Lipschitz Estimates, and Uniqueness for Volterra Operators

This module formalizes (under standard Lean axioms) the differential calculus and global
uniqueness properties of the nonlinear Volterra integral operator `volterraIntegralMap` and
residual operator
$$F(u)(t) = u(t) - b - \int_0^t K(t, s, u(s))\,ds$$
defined in `Papers.arxiv_2510_27302.VolterraOperator`:

1. Exact Fréchet differentiability of `volterraIntegralMap` and `volterraResidual` on
   $C([0, T], \mathbb{R})$ with derivative `volterraLinearDerivCLM`.
2. Operator-norm Lipschitz continuity of $u \mapsto F'(u)$ when $\partial K / \partial u$ is
   Lipschitz in $u$ (global, `LipschitzOnWith`, and closed-ball versions).
3. Uniqueness of continuous solutions of $F(u) = 0$ on $[0, T]$ under global or local Lipschitz
   hypotheses on $K(t, s, \cdot)$ via Grönwall's integral inequality.

## Main declarations

* `Papers.arxiv_2510_27302.hasFDerivAt_volterraIntegralMap`,
  `Papers.arxiv_2510_27302.hasFDerivAt_volterraResidual`,
  `Papers.arxiv_2510_27302.fderiv_volterraResidual`,
  `Papers.arxiv_2510_27302.differentiable_volterraResidual`: Fréchet differentiability of `F` on
  `C(Set.Icc (0 : ℝ) T, ℝ)`.
* `Papers.arxiv_2510_27302.norm_volterraLinearDerivCLM_sub_le`,
  `Papers.arxiv_2510_27302.lipschitzOnWith_volterraLinearDerivCLM`,
  `Papers.arxiv_2510_27302.norm_volterraLinearDerivCLM_sub_le_of_closedBall`: Lipschitz estimates
  for `F'` in `u`.
* `Papers.arxiv_2510_27302.eq_of_volterraResidual_eq_zero_of_lipschitzOn`,
  `Papers.arxiv_2510_27302.eq_of_volterraResidual_eq_zero_of_locallyLipschitz`: uniqueness of
  solutions of `F(u) = 0` under Lipschitz or locally Lipschitz hypotheses on `K`.

## Source correspondence

* `\label{eq:volterra}` (`template.tex`, lines 139–143):
  `Papers.arxiv_2510_27302.eq_of_volterraResidual_eq_zero_of_locallyLipschitz`.
* Section `\label{sec:theory}` (`template.tex`, lines 180–194):
  `Papers.arxiv_2510_27302.hasFDerivAt_volterraResidual`,
  `Papers.arxiv_2510_27302.fderiv_volterraResidual`,
  `Papers.arxiv_2510_27302.differentiable_volterraResidual`.
-/

public section

namespace Papers.arxiv_2510_27302

open Filter MeasureTheory Metric Set Topology intervalIntegral
open scoped NNReal

/-! ### 1. Fréchet Differentiability of the Nonlinear Volterra Operator -/

section FrechetDerivative

variable {T : ℝ}

/-- Fréchet differentiability of the nonlinear Volterra integral operator `volterraIntegralMap`. -/
theorem hasFDerivAt_volterraIntegralMap (hT : 0 ≤ T) (K K_u : ℝ → ℝ → ℝ → ℝ)
    (hK : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (hKu : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K_u p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ w : ℝ,
      HasDerivAt (K t s) (K_u t s w) w)
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) :
    HasFDerivAt (volterraIntegralMap hT K hK) (volterraLinearIntegralCLM hT K_u hKu u) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set R : ℝ := ‖u‖ + 1
  let box : Set (ℝ × ℝ × ℝ) :=
    (Set.Icc (0 : ℝ) T) ×ˢ ((Set.Icc (0 : ℝ) T) ×ˢ (Set.Icc (-R) R))
  have hbox_compact : IsCompact box :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hbox_sub : box ⊆ Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ :=
    fun p hp ↦ ⟨hp.1, ⟨hp.2.1, mem_univ _⟩⟩
  have hKu_uc : UniformContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K_u p.1 p.2.1 p.2.2) box :=
    hbox_compact.uniformContinuousOn_of_continuous (hKu.mono hbox_sub)
  set δ : ℝ := c / (T + 1)
  have hδ : 0 < δ := div_pos hc (by linarith)
  obtain ⟨η₀, hη₀, hη₀_uc⟩ := Metric.uniformContinuousOn_iff.mp hKu_uc δ hδ
  set η : ℝ := min η₀ 1
  have hη : 0 < η := lt_min hη₀ zero_lt_one
  refine Metric.eventually_nhds_iff_ball.mpr ⟨η, hη, fun {v} hv ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hv
  refine (ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg v))).2 fun t ↦ ?_
  have hv_le1 : ‖v‖ ≤ 1 := hv.le.trans (min_le_right _ _)
  have hv_lt_η₀ : ‖v‖ < η₀ := lt_of_lt_of_le hv (min_le_left _ _)
  change |volterraIntegralMap hT K hK (u + v) t - volterraIntegralMap hT K hK u t -
      volterraLinearIntegralCLM hT K_u hKu u v t| ≤ c * ‖v‖
  have hint_sub :
      volterraIntegralMap hT K hK (u + v) t - volterraIntegralMap hT K hK u t -
          volterraLinearIntegralCLM hT K_u hKu u v t =
        ∫ s in (0 : ℝ)..(t : ℝ),
          (K (t : ℝ) s (u (Set.projIcc 0 T hT s) + v (Set.projIcc 0 T hT s)) -
            K (t : ℝ) s (u (Set.projIcc 0 T hT s)) -
            K_u (t : ℝ) s (u (Set.projIcc 0 T hT s)) * v (Set.projIcc 0 T hT s)) := by
    have h1 : IntervalIntegrable
        (fun s ↦ K (t : ℝ) s (u (Set.projIcc 0 T hT s) + v (Set.projIcc 0 T hT s)))
        volume 0 (t : ℝ) := by
      simpa only [ContinuousMap.add_apply] using
        intervalIntegrable_volterraKernel hT K hK (u + v) t
    have h2 := intervalIntegrable_volterraKernel hT K hK u t
    have h3 := intervalIntegrable_volterraLinearIntegrand hT K_u hKu u v t
    simp only [volterraIntegralMap_apply, ContinuousMap.add_apply]
    have h4 : volterraLinearIntegralCLM hT K_u hKu u v t =
        ∫ s in (0 : ℝ)..(t : ℝ),
          K_u (t : ℝ) s (u (Set.projIcc 0 T hT s)) * v (Set.projIcc 0 T hT s) :=
      volterraLinearIntegralCLM_apply hT K_u hKu u v t
    rw [h4, ← intervalIntegral.integral_sub h1 h2, ← intervalIntegral.integral_sub (h1.sub h2) h3]
  rw [hint_sub]
  have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) (t : ℝ),
      ‖K (t : ℝ) s (u (Set.projIcc 0 T hT s) + v (Set.projIcc 0 T hT s)) -
          K (t : ℝ) s (u (Set.projIcc 0 T hT s)) -
          K_u (t : ℝ) s (u (Set.projIcc 0 T hT s)) * v (Set.projIcc 0 T hT s)‖ ≤ δ * ‖v‖ := by
    intro s hs
    rw [Set.uIoc_of_le t.2.1] at hs
    have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans t.2.2⟩
    let u₀ : ℝ := u (Set.projIcc 0 T hT s)
    let v₀ : ℝ := v (Set.projIcc 0 T hT s)
    have hu₀_le : |u₀| ≤ ‖u‖ := by
      simpa only [Real.norm_eq_abs] using u.norm_coe_le_norm (Set.projIcc 0 T hT s)
    have hv₀_le : |v₀| ≤ ‖v‖ := by
      simpa only [Real.norm_eq_abs] using v.norm_coe_le_norm (Set.projIcc 0 T hT s)
    have hu₀_box : ((t : ℝ), (s, u₀)) ∈ box := by
      refine ⟨t.2, ⟨hsT, ?_⟩⟩
      rw [mem_Icc]
      have habs : |u₀| ≤ R := hu₀_le.trans (by linarith)
      exact abs_le.mp habs
    let φ : ℝ → ℝ := fun w ↦ K (t : ℝ) s w - K_u (t : ℝ) s u₀ * w
    have hmvt : ∀ w ∈ Set.Icc (u₀ - ‖v‖) (u₀ + ‖v‖),
        HasDerivWithinAt φ (K_u (t : ℝ) s w - K_u (t : ℝ) s u₀)
          (Set.Icc (u₀ - ‖v‖) (u₀ + ‖v‖)) w := by
      intro w _
      have hdK : HasDerivAt (K (t : ℝ) s) (K_u (t : ℝ) s w) w := hderiv (t : ℝ) t.2 s hsT w
      have hdlin : HasDerivAt (fun x : ℝ ↦ K_u (t : ℝ) s u₀ * x) (K_u (t : ℝ) s u₀) w := by
        simpa using (hasDerivAt_id w).const_mul (K_u (t : ℝ) s u₀)
      exact (hdK.sub hdlin).hasDerivWithinAt
    have hnorm_deriv : ∀ w ∈ Set.Icc (u₀ - ‖v‖) (u₀ + ‖v‖),
        ‖K_u (t : ℝ) s w - K_u (t : ℝ) s u₀‖ ≤ δ := by
      intro w hw
      have hw_box : ((t : ℝ), (s, w)) ∈ box := by
        refine ⟨t.2, ⟨hsT, ?_⟩⟩
        have hw_abs : |w| ≤ R := by
          have : |w - u₀| ≤ ‖v‖ := abs_sub_le_iff.mpr ⟨by linarith [hw.2], by linarith [hw.1]⟩
          calc |w| = |(w - u₀) + u₀| := by ring_nf
            _ ≤ |w - u₀| + |u₀| := abs_add_le _ _
            _ ≤ ‖v‖ + ‖u‖ := add_le_add this hu₀_le
            _ ≤ 1 + ‖u‖ := add_le_add hv_le1 le_rfl
            _ = R := by ring
        exact abs_le.mp hw_abs
      have hdist : dist ((t : ℝ), (s, w)) ((t : ℝ), (s, u₀)) < η₀ := by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨by simpa using hη₀, ?_⟩
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨by simpa using hη₀, ?_⟩
        rw [Real.dist_eq]
        have : |w - u₀| ≤ ‖v‖ := abs_sub_le_iff.mpr ⟨by linarith [hw.2], by linarith [hw.1]⟩
        exact lt_of_le_of_lt this hv_lt_η₀
      have huc := hη₀_uc ((t : ℝ), (s, w)) hw_box ((t : ℝ), (s, u₀)) hu₀_box hdist
      simpa only [Real.dist_eq, Real.norm_eq_abs] using huc.le
    have hu₀_mem : u₀ ∈ Set.Icc (u₀ - ‖v‖) (u₀ + ‖v‖) := by
      exact ⟨by linarith [norm_nonneg v], by linarith [norm_nonneg v]⟩
    have huv_mem : u₀ + v₀ ∈ Set.Icc (u₀ - ‖v‖) (u₀ + ‖v‖) := by
      have hv_bounds := abs_le.mp hv₀_le
      exact ⟨by linarith [hv_bounds.1], by linarith [hv_bounds.2]⟩
    have hdiff := (convex_Icc (u₀ - ‖v‖) (u₀ + ‖v‖)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hmvt hnorm_deriv hu₀_mem huv_mem
    have hφ_eq : φ (u₀ + v₀) - φ u₀ =
        K (t : ℝ) s (u₀ + v₀) - K (t : ℝ) s u₀ - K_u (t : ℝ) s u₀ * v₀ := by
      simp only [φ]
      ring
    rw [hφ_eq, add_sub_cancel_left, Real.norm_eq_abs] at hdiff
    calc ‖K (t : ℝ) s (u₀ + v₀) - K (t : ℝ) s u₀ - K_u (t : ℝ) s u₀ * v₀‖
        = |K (t : ℝ) s (u₀ + v₀) - K (t : ℝ) s u₀ - K_u (t : ℝ) s u₀ * v₀| :=
          Real.norm_eq_abs _
      _ ≤ δ * |v₀| := hdiff
      _ ≤ δ * ‖v‖ := mul_le_mul_of_nonneg_left hv₀_le hδ.le
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr t.2.1), sub_zero] at hint
  calc |∫ s in (0 : ℝ)..(t : ℝ),
        (K (t : ℝ) s (u (Set.projIcc 0 T hT s) + v (Set.projIcc 0 T hT s)) -
          K (t : ℝ) s (u (Set.projIcc 0 T hT s)) -
          K_u (t : ℝ) s (u (Set.projIcc 0 T hT s)) * v (Set.projIcc 0 T hT s))|
      ≤ (δ * ‖v‖) * (t : ℝ) := hint
    _ ≤ (δ * ‖v‖) * (T + 1) := mul_le_mul_of_nonneg_left (by linarith [t.2.2])
        (mul_nonneg hδ.le (norm_nonneg v))
    _ = c * ‖v‖ := by
        simp only [δ]
        have hT1 : T + 1 ≠ 0 := by linarith
        field_simp

/-- Fréchet differentiability of the nonlinear Volterra residual operator `volterraResidual` on
`C(Set.Icc (0 : ℝ) T, ℝ)` with derivative `volterraLinearDerivCLM hT K_u hKu u`. -/
theorem hasFDerivAt_volterraResidual (hT : 0 ≤ T) (b : ℝ) (K K_u : ℝ → ℝ → ℝ → ℝ)
    (hK : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (hKu : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K_u p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ w : ℝ,
      HasDerivAt (K t s) (K_u t s w) w)
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) :
    HasFDerivAt (volterraResidual hT b K hK) (volterraLinearDerivCLM hT K_u hKu u) u := by
  have hid : HasFDerivAt (fun w : C(Set.Icc (0 : ℝ) T, ℝ) ↦
      w - ContinuousMap.const (Set.Icc (0 : ℝ) T) b)
      (ContinuousLinearMap.id ℝ (C(Set.Icc (0 : ℝ) T, ℝ))) u :=
    (hasFDerivAt_id u).sub_const _
  exact hid.sub (hasFDerivAt_volterraIntegralMap hT K K_u hK hKu hderiv u)

/-- Explicit formula for `fderiv ℝ (volterraResidual hT b K hK) u`. -/
theorem fderiv_volterraResidual (hT : 0 ≤ T) (b : ℝ) (K K_u : ℝ → ℝ → ℝ → ℝ)
    (hK : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (hKu : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K_u p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ w : ℝ,
      HasDerivAt (K t s) (K_u t s w) w)
    (u : C(Set.Icc (0 : ℝ) T, ℝ)) :
    fderiv ℝ (volterraResidual hT b K hK) u = volterraLinearDerivCLM hT K_u hKu u :=
  (hasFDerivAt_volterraResidual hT b K K_u hK hKu hderiv u).fderiv

/-- Global Fréchet differentiability of `volterraResidual hT b K hK` on
`C(Set.Icc (0 : ℝ) T, ℝ)`. -/
theorem differentiable_volterraResidual (hT : 0 ≤ T) (b : ℝ) (K K_u : ℝ → ℝ → ℝ → ℝ)
    (hK : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (hKu : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K_u p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ w : ℝ,
      HasDerivAt (K t s) (K_u t s w) w) :
    Differentiable ℝ (volterraResidual hT b K hK) := fun u ↦
  (hasFDerivAt_volterraResidual hT b K K_u hK hKu hderiv u).differentiableAt

end FrechetDerivative

/-! ### 2. Lipschitz Continuity of `F'` and Uniqueness of Solutions -/

section LipschitzAndUniqueness

variable {T : ℝ}

/-- Operator-norm Lipschitz estimate for `volterraLinearDerivCLM hT K_u hKu`: if
`|K_u t s (u₁ s) - K_u t s (u₂ s)| ≤ L_K * |u₁ s - u₂ s|` for all `t, s ∈ [0, T]`, then
`‖F'(u₁) - F'(u₂)‖ ≤ (T * L_K) * ‖u₁ - u₂‖`. -/
theorem norm_volterraLinearDerivCLM_sub_le (hT : 0 ≤ T) (K_u : ℝ → ℝ → ℝ → ℝ)
    (hKu : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K_u p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    {u₁ u₂ : C(Set.Icc (0 : ℝ) T, ℝ)} {L_K : ℝ}
    (hL : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) T),
      |K_u t s (u₁ ⟨s, hs⟩) - K_u t s (u₂ ⟨s, hs⟩)| ≤ L_K * |u₁ ⟨s, hs⟩ - u₂ ⟨s, hs⟩|) :
    ‖volterraLinearDerivCLM hT K_u hKu u₁ - volterraLinearDerivCLM hT K_u hKu u₂‖ ≤
      (T * L_K) * ‖u₁ - u₂‖ := by
  by_cases hzero : ‖u₁ - u₂‖ = 0
  · have heq : u₁ = u₂ := sub_eq_zero.mp (norm_eq_zero.mp hzero)
    subst heq
    simp
  have hpos_norm : 0 < ‖u₁ - u₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
  have hne : u₁ ≠ u₂ := fun heq ↦ hzero (by simp [heq])
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Set.Icc (0 : ℝ) T, u₁ s₀ ≠ u₂ s₀ := by
    by_contra hall
    push Not at hall
    exact hne (ContinuousMap.ext hall)
  have hL0 : 0 ≤ L_K := by
    have h0 := hL 0 (left_mem_Icc.mpr hT) s₀.1 s₀.2
    have hdiff_pos : 0 < |u₁ s₀ - u₂ s₀| := abs_pos.mpr (sub_ne_zero.mpr hs₀)
    have hnonneg : 0 ≤ L_K * |u₁ s₀ - u₂ s₀| := (abs_nonneg _).trans h0
    exact nonneg_of_mul_nonneg_left hnonneg hdiff_pos
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun t ↦ ?_
  rw [sub_apply, ContinuousMap.coe_sub, Pi.sub_apply,
    volterraLinearDerivCLM_apply, volterraLinearDerivCLM_apply]
  have hsub_int :
      (v t - ∫ s in (0 : ℝ)..(t : ℝ),
          K_u (t : ℝ) s (u₁ (Set.projIcc 0 T hT s)) * v (Set.projIcc 0 T hT s)) -
        (v t - ∫ s in (0 : ℝ)..(t : ℝ),
          K_u (t : ℝ) s (u₂ (Set.projIcc 0 T hT s)) * v (Set.projIcc 0 T hT s)) =
        ∫ s in (0 : ℝ)..(t : ℝ),
          (K_u (t : ℝ) s (u₂ (Set.projIcc 0 T hT s)) -
            K_u (t : ℝ) s (u₁ (Set.projIcc 0 T hT s))) * v (Set.projIcc 0 T hT s) := by
    have hi₁ := intervalIntegrable_volterraLinearIntegrand hT K_u hKu u₁ v t
    have hi₂ := intervalIntegrable_volterraLinearIntegrand hT K_u hKu u₂ v t
    have hrew : (v t - ∫ s in (0 : ℝ)..(t : ℝ),
          K_u (t : ℝ) s (u₁ (Set.projIcc 0 T hT s)) * v (Set.projIcc 0 T hT s)) -
        (v t - ∫ s in (0 : ℝ)..(t : ℝ),
          K_u (t : ℝ) s (u₂ (Set.projIcc 0 T hT s)) * v (Set.projIcc 0 T hT s)) =
        (∫ s in (0 : ℝ)..(t : ℝ),
          K_u (t : ℝ) s (u₂ (Set.projIcc 0 T hT s)) * v (Set.projIcc 0 T hT s)) -
        (∫ s in (0 : ℝ)..(t : ℝ),
          K_u (t : ℝ) s (u₁ (Set.projIcc 0 T hT s)) * v (Set.projIcc 0 T hT s)) := by ring
    rw [hrew, ← intervalIntegral.integral_sub hi₂ hi₁]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    ring
  rw [hsub_int, Real.norm_eq_abs]
  have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) (t : ℝ),
      ‖(K_u (t : ℝ) s (u₂ (Set.projIcc 0 T hT s)) -
          K_u (t : ℝ) s (u₁ (Set.projIcc 0 T hT s))) * v (Set.projIcc 0 T hT s)‖ ≤
        (L_K * ‖u₁ - u₂‖) * ‖v‖ := by
    intro s hs
    rw [Set.uIoc_of_le t.2.1] at hs
    have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans t.2.2⟩
    have hdiff_u : |u₁ ⟨s, hsT⟩ - u₂ ⟨s, hsT⟩| ≤ ‖u₁ - u₂‖ := by
      simpa only [Real.norm_eq_abs, ContinuousMap.sub_apply] using
        (u₁ - u₂).norm_coe_le_norm ⟨s, hsT⟩
    have hlip : |K_u (t : ℝ) s (u₂ (Set.projIcc 0 T hT s)) -
        K_u (t : ℝ) s (u₁ (Set.projIcc 0 T hT s))| ≤ L_K * ‖u₁ - u₂‖ := by
      rw [Set.projIcc_of_mem hT hsT, abs_sub_comm]
      exact (hL (t : ℝ) t.2 s hsT).trans (mul_le_mul_of_nonneg_left hdiff_u hL0)
    have hv : |v (Set.projIcc 0 T hT s)| ≤ ‖v‖ := by
      simpa only [Real.norm_eq_abs] using v.norm_coe_le_norm (Set.projIcc 0 T hT s)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hlip hv (abs_nonneg _) (mul_nonneg hL0 hpos_norm.le)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr t.2.1), sub_zero] at hint
  calc |∫ s in (0 : ℝ)..(t : ℝ),
        (K_u (t : ℝ) s (u₂ (Set.projIcc 0 T hT s)) -
          K_u (t : ℝ) s (u₁ (Set.projIcc 0 T hT s))) * v (Set.projIcc 0 T hT s)|
      ≤ ((L_K * ‖u₁ - u₂‖) * ‖v‖) * (t : ℝ) := hint
    _ ≤ ((L_K * ‖u₁ - u₂‖) * ‖v‖) * T :=
        mul_le_mul_of_nonneg_left t.2.2 (by positivity)
    _ = (T * L_K) * ‖u₁ - u₂‖ * ‖v‖ := by ring

/-- `LipschitzOnWith` formulation of `norm_volterraLinearDerivCLM_sub_le` on a set
`S : Set C(Set.Icc (0 : ℝ) T, ℝ)`. -/
theorem lipschitzOnWith_volterraLinearDerivCLM (hT : 0 ≤ T) (K_u : ℝ → ℝ → ℝ → ℝ)
    (hKu : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K_u p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    {S : Set C(Set.Icc (0 : ℝ) T, ℝ)} {L_K : ℝ≥0}
    (hL : ∀ u₁ ∈ S, ∀ u₂ ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) T),
      |K_u t s (u₁ ⟨s, hs⟩) - K_u t s (u₂ ⟨s, hs⟩)| ≤ (L_K : ℝ) * |u₁ ⟨s, hs⟩ - u₂ ⟨s, hs⟩|) :
    LipschitzOnWith (Real.toNNReal T * L_K) (volterraLinearDerivCLM hT K_u hKu) S := by
  refine LipschitzOnWith.of_dist_le_mul fun u₁ hu₁ u₂ hu₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mul, Real.coe_toNNReal T hT]
  exact norm_volterraLinearDerivCLM_sub_le hT K_u hKu (hL u₁ hu₁ u₂ hu₂)

/-- Closed-ball Lipschitz estimate for `volterraLinearDerivCLM` around `u₀`: if `K_u` is
`L_K`-Lipschitz in `w` on `|w - u₀ s| ≤ r`, then `F'` is `(T * L_K)`-Lipschitz on
`Metric.closedBall u₀ r`. -/
theorem norm_volterraLinearDerivCLM_sub_le_of_closedBall (hT : 0 ≤ T) (K_u : ℝ → ℝ → ℝ → ℝ)
    (hKu : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K_u p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    {u₀ : C(Set.Icc (0 : ℝ) T, ℝ)} {r L_K : ℝ}
    (hL : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) T),
      ∀ w₁ w₂ : ℝ, |w₁ - u₀ ⟨s, hs⟩| ≤ r → |w₂ - u₀ ⟨s, hs⟩| ≤ r →
        |K_u t s w₁ - K_u t s w₂| ≤ L_K * |w₁ - w₂|)
    {u₁ u₂ : C(Set.Icc (0 : ℝ) T, ℝ)}
    (hu₁ : u₁ ∈ Metric.closedBall u₀ r) (hu₂ : u₂ ∈ Metric.closedBall u₀ r) :
    ‖volterraLinearDerivCLM hT K_u hKu u₁ - volterraLinearDerivCLM hT K_u hKu u₂‖ ≤
      (T * L_K) * ‖u₁ - u₂‖ := by
  refine norm_volterraLinearDerivCLM_sub_le hT K_u hKu fun t ht s hs ↦ ?_
  have hw₁ : |u₁ ⟨s, hs⟩ - u₀ ⟨s, hs⟩| ≤ r := by
    have h := (ContinuousMap.dist_apply_le_dist (f := u₁) (g := u₀) ⟨s, hs⟩).trans
      (Metric.mem_closedBall.mp hu₁)
    simpa only [Real.dist_eq] using h
  have hw₂ : |u₂ ⟨s, hs⟩ - u₀ ⟨s, hs⟩| ≤ r := by
    have h := (ContinuousMap.dist_apply_le_dist (f := u₂) (g := u₀) ⟨s, hs⟩).trans
      (Metric.mem_closedBall.mp hu₂)
    simpa only [Real.dist_eq] using h
  exact hL t ht s hs (u₁ ⟨s, hs⟩) (u₂ ⟨s, hs⟩) hw₁ hw₂

/-- **Uniqueness of Volterra solutions under Lipschitz kernel on `[0, T]`.** Any two solutions
`u₁, u₂` of `volterraResidual hT b K hK u = 0` coincide whenever `K(t, s, ·)` is Lipschitz along the
pair `(u₁, u₂)`. -/
theorem eq_of_volterraResidual_eq_zero_of_lipschitzOn (hT : 0 ≤ T) (b : ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (hK : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    {u₁ u₂ : C(Set.Icc (0 : ℝ) T, ℝ)}
    (hu₁ : volterraResidual hT b K hK u₁ = 0)
    (hu₂ : volterraResidual hT b K hK u₂ = 0)
    {L : ℝ} (hL : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) T),
      |K t s (u₁ ⟨s, hs⟩) - K t s (u₂ ⟨s, hs⟩)| ≤ L * |u₁ ⟨s, hs⟩ - u₂ ⟨s, hs⟩|) :
    u₁ = u₂ := by
  have heq₁ := (volterraResidual_eq_zero_iff hT b K hK u₁).mp hu₁
  have heq₂ := (volterraResidual_eq_zero_iff hT b K hK u₂).mp hu₂
  let φ : ℝ → ℝ := fun t ↦ |extendVolterraFn hT u₁ t - extendVolterraFn hT u₂ t|
  have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) T) :=
    ((continuous_extendVolterraFn hT u₁).sub
      (continuous_extendVolterraFn hT u₂)).abs.continuousOn
  set L₀ : ℝ := max L 0
  have hL₀ : 0 ≤ L₀ := le_max_right L 0
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) T, φ t ≤ 0 + L₀ * ∫ s in (0 : ℝ)..t, φ s := by
    intro t ht
    rw [zero_add]
    have hdiff : φ t =
        |∫ s in (0 : ℝ)..t,
          (K t s (u₁ (Set.projIcc 0 T hT s)) - K t s (u₂ (Set.projIcc 0 T hT s)))| := by
      simp only [φ, extendVolterraFn_of_mem hT _ ht]
      rw [heq₁ ⟨t, ht⟩, heq₂ ⟨t, ht⟩, add_sub_add_left_eq_sub]
      have hi₁ := intervalIntegrable_volterraKernel hT K hK u₁ ⟨t, ht⟩
      have hi₂ := intervalIntegrable_volterraKernel hT K hK u₂ ⟨t, ht⟩
      rw [← intervalIntegral.integral_sub hi₁ hi₂]
    have hpt : ∀ s ∈ Set.Icc (0 : ℝ) t,
        |K t s (u₁ (Set.projIcc 0 T hT s)) - K t s (u₂ (Set.projIcc 0 T hT s))| ≤ L₀ * φ s := by
      intro s hs
      have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
      simp only [φ, extendVolterraFn_of_mem hT _ hsT, Set.projIcc_of_mem hT hsT]
      exact (hL t ht s hsT).trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (abs_nonneg _))
    have hint1 : IntervalIntegrable
        (fun s ↦ K t s (u₁ (Set.projIcc 0 T hT s)) - K t s (u₂ (Set.projIcc 0 T hT s)))
        volume 0 t :=
      (intervalIntegrable_volterraKernel hT K hK u₁ ⟨t, ht⟩).sub
        (intervalIntegrable_volterraKernel hT K hK u₂ ⟨t, ht⟩)
    have hint1_norm : IntervalIntegrable
        (fun s ↦ ‖K t s (u₁ (Set.projIcc 0 T hT s)) - K t s (u₂ (Set.projIcc 0 T hT s))‖)
        volume 0 t :=
      hint1.norm
    have hint2 : IntervalIntegrable (fun s ↦ L₀ * φ s) volume 0 t :=
      (hφ_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1 |>.const_mul L₀
    calc φ t = ‖∫ s in (0 : ℝ)..t,
          (K t s (u₁ (Set.projIcc 0 T hT s)) - K t s (u₂ (Set.projIcc 0 T hT s)))‖ := by
          rw [hdiff, Real.norm_eq_abs]
      _ ≤ ∫ s in (0 : ℝ)..t,
          ‖K t s (u₁ (Set.projIcc 0 T hT s)) - K t s (u₂ (Set.projIcc 0 T hT s))‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ s in (0 : ℝ)..t, L₀ * φ s := by
          refine intervalIntegral.integral_mono_on ht.1 hint1_norm hint2 ?_
          intro s hs
          simpa only [Real.norm_eq_abs] using hpt s hs
      _ = L₀ * ∫ s in (0 : ℝ)..t, φ s := intervalIntegral.integral_const_mul L₀ _
  have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont hL₀ hbound
  ext t
  have ht := hgr t.1 t.2
  rw [zero_mul] at ht
  have hφ0 : φ t.1 = 0 := le_antisymm ht (abs_nonneg _)
  simp only [φ, extendVolterraFn_of_mem hT _ t.2, abs_eq_zero, sub_eq_zero] at hφ0
  exact hφ0

/-- **Uniqueness of Volterra solutions under local Lipschitz continuity in `u`.** If on every
bounded interval `[-R, R]` there is a Lipschitz constant `L` for `K(t, s, ·)` uniformly in
`t, s ∈ [0, T]`, then `volterraResidual hT b K hK` has at most one zero in
`C(Set.Icc (0 : ℝ) T, ℝ)`. -/
theorem eq_of_volterraResidual_eq_zero_of_locallyLipschitz (hT : 0 ≤ T) (b : ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (hK : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (hloc : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ w₁ ∈ Set.Icc (-R) R, ∀ w₂ ∈ Set.Icc (-R) R, |K t s w₁ - K t s w₂| ≤ L * |w₁ - w₂|)
    {u₁ u₂ : C(Set.Icc (0 : ℝ) T, ℝ)}
    (hu₁ : volterraResidual hT b K hK u₁ = 0)
    (hu₂ : volterraResidual hT b K hK u₂ = 0) :
    u₁ = u₂ := by
  set R : ℝ := max ‖u₁‖ ‖u₂‖
  have hR : 0 ≤ R := le_trans (norm_nonneg u₁) (le_max_left _ _)
  obtain ⟨L, hL⟩ := hloc R hR
  refine eq_of_volterraResidual_eq_zero_of_lipschitzOn hT b K hK hu₁ hu₂ (L := L)
      fun t ht s hs ↦ ?_
  have hw₁ : u₁ ⟨s, hs⟩ ∈ Set.Icc (-R) R := by
    have h1 : |u₁ ⟨s, hs⟩| ≤ ‖u₁‖ := by
      simpa only [Real.norm_eq_abs] using u₁.norm_coe_le_norm ⟨s, hs⟩
    exact abs_le.mp (h1.trans (le_max_left _ _))
  have hw₂ : u₂ ⟨s, hs⟩ ∈ Set.Icc (-R) R := by
    have h2 : |u₂ ⟨s, hs⟩| ≤ ‖u₂‖ := by
      simpa only [Real.norm_eq_abs] using u₂.norm_coe_le_norm ⟨s, hs⟩
    exact abs_le.mp (h2.trans (le_max_right _ _))
  exact hL t ht s hs (u₁ ⟨s, hs⟩) hw₁ (u₂ ⟨s, hs⟩) hw₂

end LipschitzAndUniqueness

end Papers.arxiv_2510_27302
