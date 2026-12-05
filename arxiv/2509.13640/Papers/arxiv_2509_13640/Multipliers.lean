/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryo Ikehata, "Local energy decay for 2-D
   wave equations with variable coefficients", arXiv:2509.13640,
   https://arxiv.org/abs/2509.13640, DOI: https://doi.org/10.1016/j.jmaa.2026.130554. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_13640.Basic

import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Divergence
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Morawetz Identity, Todorova–Yordanov Multipliers, and Weighted Energy (`arXiv:2509.13640`, §2)

This module formalizes the Section 2 multiplier identities and weighted energy estimate for the
two-dimensional variable-speed wave equation `∂ₜ² u - div (K ∇ u) = 0` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_13640.morawetzJ0`,
  `Papers.arxiv_2509_13640.lemma2_1_morawetz`: Morawetz initial functional and Lemma 2.1.
- `Papers.arxiv_2509_13640.lemma2_2_on`,
  `Papers.arxiv_2509_13640.lemma2_2_todorova_yordanov`,
  `Papers.arxiv_2509_13640.lemma2_2_of_timeDeriv`,
  `Papers.arxiv_2509_13640.lemma2_2_derivWithin`: Todorova–Yordanov pointwise identity
  (Lemma 2.2).
- `Papers.arxiv_2509_13640.weightProfile`, `Papers.arxiv_2509_13640.psi`,
  `Papers.arxiv_2509_13640.phi`: radial multiplier weights `(2-3)`–`(2-3-4)` and eikonal
  identity.
- `Papers.arxiv_2509_13640.erratum1_psi_not_differentiableAt_zero`,
  `Papers.arxiv_2509_13640.erratum1_psi_not_differentiableWithinAt_origin`,
  `Papers.arxiv_2509_13640.erratum1_psi_not_contDiffOn`: non-differentiability of `psi` at
  `x = 0` and failure of `C¹([0, ∞) × ℝ²)` regularity (Erratum #1).
- `Papers.arxiv_2509_13640.lemma2_6_weighted_energy`: far-field weighted energy bound
  (Lemma 2.6) with explicit constant `C = 1 + r₀`.

## Source correspondence

`2025-local_decay.tex`, Section 2, `\label{2-1}`–`\label{2-6}`
(lines 157–246).

## Formalization Notes

The source paper asserts `psi ∈ C¹([0, ∞) × ℝ²)` and `k₀ |∇ psi|² - (∂ₜ psi)² = 0` everywhere on
`[0, ∞) × ℝ²`, whereas `psi` is `C¹` only on `ℝ × (ℝ² \ {0})` and fails to be differentiable at
`x = 0`. Lemma 2.6 remains valid by combining `lemma2_2_of_timeDeriv` for `phi` on `ball 0 r₀` and
for `psi` on `{x | r₀ < ‖x‖}` via a smooth radial cutoff near `r₀`. See
`README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_13640

open Filter InnerProductSpace MeasureTheory Metric Set Topology VariableWave TauCeti.PDE
open scoped ContDiff Gradient RealInnerProductSpace

section Helpers

private lemma gradient_mul {a b : E2 → ℝ} {x : E2}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    ∇ (fun y ↦ a y * b y) x = a x • ∇ b x + b x • ∇ a x := by
  have hd : HasFDerivAt (fun y ↦ a y * b y) (a x • fderiv ℝ b x + b x • fderiv ℝ a x) x :=
    (ha.hasFDerivAt.mul hb.hasFDerivAt).congr_fderiv (by ext v; simp)
  change (toDual ℝ E2).symm (fderiv ℝ (fun y ↦ a y * b y) x) = _
  rw [hd.fderiv, map_add, map_smul, map_smul]; rfl

private lemma hasDerivAt_slice_time {φ : ℝ → E2 → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) (s : ℝ) (x : E2) :
    HasDerivAt (fun r ↦ φ r x) (fderiv ℝ (Function.uncurry φ) (s, x) (1, 0)) s :=
  ((hφ.differentiable one_ne_zero (s, x)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

private lemma integrable_pointwiseDiv_of_support_subset {Z : E2 → E2} (hZ : ContDiff ℝ 1 Z)
    {R : ℝ} (hsupp : Function.support Z ⊆ closedBall 0 R) : Integrable (pointwiseDiv Z) := by
  refine (continuousOn_univ.mp
    (continuousOn_pointwiseDiv isOpen_univ hZ.contDiffOn)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun y hy ↦ ?_)
  by_contra hmem
  have hev : Z =ᶠ[𝓝 y] 0 := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hmem] with z hz
    exact Function.notMem_support.mp fun h ↦ hz (hsupp h)
  exact hy (by rw [pointwiseDiv_apply, hev.fderiv_eq]; simp)

private lemma integrable_timeDeriv_of_support_subset {φ : ℝ → E2 → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) {s R : ℝ}
    (hsupp : ∀ᶠ r in 𝓝 s, Function.support (φ r) ⊆ closedBall 0 R) :
    Integrable (fun x ↦ deriv (fun r ↦ φ r x) s) := by
  have hcd : Continuous (fun x ↦ deriv (fun r ↦ φ r x) s) := by
    rw [show (fun x ↦ deriv (fun r ↦ φ r x) s) =
        fun x ↦ fderiv ℝ (Function.uncurry φ) (s, x) (1, 0)
      from funext fun x ↦ (hasDerivAt_slice_time hφ s x).deriv]
    exact ((hφ.continuous_fderiv one_ne_zero).comp
      (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  refine hcd.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun x hx ↦ ?_)
  by_contra hx'
  have hev : (fun r ↦ φ r x) =ᶠ[𝓝 s] 0 := by
    filter_upwards [hsupp] with r hr; exact Function.notMem_support.mp fun h ↦ hx' (hr h)
  exact hx (by dsimp only; rw [hev.deriv_eq]; simp)

private lemma continuousOn_setIntegral_Icc_of_support_subset
    (Ω : Set E2) {f : ℝ → E2 → ℝ} (hf : Continuous (Function.uncurry f)) {t : ℝ} (R : ℝ)
    (hsupp : ∀ s ∈ Icc 0 t, ∀ x ∉ closedBall (0 : E2) R, f s x = 0) :
    ContinuousOn (fun s ↦ ∫ x in Ω, f s x) (Icc 0 t) := by
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := 0) (b := t)).prod
    (isCompact_closedBall (0 : E2) R)).exists_bound_of_continuousOn hf.continuousOn
  let bound : E2 → ℝ := (closedBall (0 : E2) R).indicator (fun _ ↦ max M 0)
  refine continuousOn_of_dominated (bound := bound)
    (fun s _ ↦ (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun s hs ↦ Filter.Eventually.of_forall fun x ↦ ?_)
    ((integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (hs := measure_closedBall_lt_top.ne))).restrict
    (Filter.Eventually.of_forall fun x ↦
      (hf.comp (continuous_id.prodMk continuous_const)).continuousOn)
  by_cases hx : x ∈ closedBall (0 : E2) R
  · simpa [bound, hx] using (hM (s, x) ⟨hs, hx⟩).trans (le_max_left M 0)
  · rw [hsupp s hs x hx, norm_zero]; simp [bound, hx]

private lemma hasDerivAt_setIntegral_of_support_subset
    (Ω : Set E2) {φ : ℝ → E2 → ℝ} (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    {t R : ℝ} (hsupp : ∀ᶠ s in 𝓝 t, Function.support (φ s) ⊆ closedBall 0 R) :
    HasDerivAt (fun s ↦ ∫ x in Ω, φ s x) (∫ x in Ω, deriv (fun r ↦ φ r x) t) t := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hsupp
  have hderiv_eq : ∀ s x, deriv (fun r ↦ φ r x) s =
      fderiv ℝ (Function.uncurry φ) (s, x) (1, 0) :=
    fun s x ↦ (hasDerivAt_slice_time hφ s x).deriv
  obtain ⟨M, hM⟩ := ((isCompact_closedBall t (δ / 2)).prod
    (isCompact_closedBall (0 : E2) R)).exists_bound_of_continuousOn (by
      have : Continuous fun p : ℝ × E2 ↦ deriv (fun r ↦ φ r p.2) p.1 := by
        simp_rw [hderiv_eq]; exact (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
      exact this.continuousOn)
  let bound : E2 → ℝ := (closedBall (0 : E2) R).indicator (fun _ ↦ max M 0)
  have h_int : ∀ᶠ s in 𝓝 t, Integrable (φ s) (volume.restrict Ω) := by
    filter_upwards [ball_mem_nhds t (half_pos hδ)] with s hs
    exact ((hφ.continuous.comp (continuous_const.prodMk
      continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
        (hball (ball_subset_ball (half_le_self hδ.le) hs)))).restrict
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds t (half_pos hδ))
    (F := φ) (F' := fun s x ↦ deriv (fun r ↦ φ r x) s) (bound := bound)
    (h_int.mono fun _ hs ↦ hs.aestronglyMeasurable) h_int.self_of_nhds
    (integrable_timeDeriv_of_support_subset hφ hsupp).restrict.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x s hs ↦ ?_)
    ((integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (hs := measure_closedBall_lt_top.ne))).restrict
    (Filter.Eventually.of_forall fun x s _ ↦
      (hasDerivAt_slice_time hφ s x).congr_deriv (hderiv_eq s x).symm)).2
  by_cases hx : x ∈ closedBall (0 : E2) R
  · simpa [bound, hx] using (hM (s, x) ⟨ball_subset_closedBall hs, hx⟩).trans (le_max_left M 0)
  · have hev : (fun r ↦ φ r x) =ᶠ[𝓝 s] 0 := by
      filter_upwards [isOpen_ball.mem_nhds (ball_subset_ball (half_le_self hδ.le) hs)] with r hr
      exact Function.notMem_support.mp fun h ↦ hx (hball hr h)
    rw [hev.deriv_eq]; simp [bound, hx]

end Helpers

section Morawetz

/-- The Morawetz initial functional
`J₀ := (1/2) ∫ u₁(x) u₀(x) dx + ∫ u₁(x) ⟪x, ∇ u₀(x)⟫ dx` of Lemma 2.1. -/
def morawetzJ0 (u₀ u₁ : E2 → ℝ) : ℝ :=
  ((1 / 2 : ℝ) * ∫ x, u₁ x * u₀ x) + ∫ x, u₁ x * ⟪x, ∇ u₀ x⟫_ℝ

theorem morawetzJ0_def (u₀ u₁ : E2 → ℝ) :
    morawetzJ0 u₀ u₁ = ((1 / 2 : ℝ) * ∫ x, u₁ x * u₀ x) + ∫ x, u₁ x * ⟪x, ∇ u₀ x⟫_ℝ := by
  rw [morawetzJ0]

@[simp, grind =]
theorem morawetzJ0_zero_left (u₁ : E2 → ℝ) : morawetzJ0 0 u₁ = 0 := by
  simp [morawetzJ0, gradient]

@[simp, grind =]
theorem morawetzJ0_zero_right (u₀ : E2 → ℝ) : morawetzJ0 u₀ 0 = 0 := by simp [morawetzJ0]

private lemma integral_timeDeriv_mul_inner_gradient_timeDeriv
    {v : E2 → ℝ} (hv : ContDiff ℝ 1 v) (hv_cs : HasCompactSupport v) :
    ∫ x, v x * ⟪x, ∇ v x⟫_ℝ = -(∫ x, v x ^ 2) := by
  let f : E2 → ℝ := fun y ↦ (1 / 2 : ℝ) * v y ^ 2
  let Z : E2 → E2 := fun x ↦ f x • id x
  have hZ_cd : ContDiff ℝ 1 Z := (contDiff_const.mul (hv.pow 2)).smul contDiff_id
  have hdiv_zero := integral_pointwiseDiv_eq_zero_of_hasCompactSupport (μ := volume) hZ_cd
    (hv_cs.mono fun x hx h0 ↦ hx (by simp [Z, f, h0]))
  have hpt : ∀ x, pointwiseDiv Z x = v x * ⟪x, ∇ v x⟫_ℝ + v x ^ 2 := fun x ↦ by
    have hv_diff := hv.differentiable one_ne_zero x
    have hf_diff : DifferentiableAt ℝ f x := (hv_diff.pow 2).const_mul (1 / 2 : ℝ)
    have hgrad_f : ∇ f x = v x • ∇ v x := by
      have hd : HasFDerivAt f (v x • fderiv ℝ v x) x :=
        ((hv_diff.hasFDerivAt.pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv (by
          ext y; simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]; ring)
      change (toDual ℝ E2).symm (fderiv ℝ f x) = _; rw [hd.fderiv, map_smul]; rfl
    rw [pointwiseDiv_smul hf_diff differentiableAt_id, pointwiseDiv_id_euclideanFinTwo,
      hgrad_f, real_inner_smul_left, real_inner_comm (∇ v x) x]
    simp only [id_eq, f]; ring
  have hint1 : Integrable (fun x ↦ v x * ⟪x, ∇ v x⟫_ℝ) :=
    (hv.continuous.mul (continuous_id.inner
      (hv.continuous_gradient one_ne_zero))).integrable_of_hasCompactSupport hv_cs.mul_right
  have hint2 : Integrable (fun x ↦ v x ^ 2) :=
    (hv.continuous.pow 2).integrable_of_hasCompactSupport
      (hv_cs.mono fun x hx h0 ↦ hx (by simp [h0]))
  simp_rw [hpt] at hdiv_zero; rw [integral_add hint1 hint2] at hdiv_zero; linarith

private lemma integral_inner_gradient_mul_divWaveOp
    {K w : E2 → ℝ} (hK : ContDiff ℝ 1 K) (hw : ContDiff ℝ 2 w)
    (hw_cs : HasCompactSupport w) :
    ∫ x, ⟪x, ∇ w x⟫_ℝ * divWaveOp K w x =
      (1 / 2 : ℝ) * ∫ x, ⟪x, ∇ K x⟫_ℝ * ‖∇ w x‖ ^ 2 := by
  let ψ : E2 → ℝ := fun x ↦ ⟪x, ∇ w x⟫_ℝ
  have hgrad_cd : ContDiff ℝ 1 (∇ w) := hw.gradient_right (m := 1) (by norm_num)
  have hψ_cd : ContDiff ℝ 1 ψ := (contDiff_id : ContDiff ℝ 1 id).inner ℝ hgrad_cd
  have hgreen := integral_mul_divWaveOp_eq volume hK hw hψ_cd
    (hw_cs.gradient.mono fun x hx h0 ↦ hx (by dsimp only [ψ]; rw [h0, inner_zero_right]))
  have hgrad_diff := hgrad_cd.differentiable one_ne_zero
  have hw_diff := hw.differentiable (by norm_num)
  have hinner_ψ : ∀ x, ⟪∇ w x, ∇ ψ x⟫_ℝ = ⟪fderiv ℝ (∇ w) x x, ∇ w x⟫_ℝ + ‖∇ w x‖ ^ 2 :=
    fun x ↦ by
      have hd : HasFDerivAt ψ ((innerSL ℝ x).comp (fderiv ℝ (∇ w) x) + innerSL ℝ (∇ w x)) x :=
        ((hasFDerivAt_id x).inner ℝ (hgrad_diff x).hasFDerivAt).congr_fderiv (by
          ext v; simp only [fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
            ContinuousLinearMap.id_apply, id_eq, add_apply, ContinuousLinearMap.comp_apply,
            coe_innerSL_apply]
          rw [real_inner_comm v (∇ w x)])
      have hsymm : ⟪x, fderiv ℝ (∇ w) x (∇ w x)⟫_ℝ = ⟪fderiv ℝ (∇ w) x x, ∇ w x⟫_ℝ :=
        ((TauCeti.isSymmetric_of_hasFDerivAt_gradient
          (Eventually.of_forall fun y ↦ hw_diff y) (hgrad_diff x).hasFDerivAt) x (∇ w x)).symm
      rw [real_inner_comm, inner_gradient_left, hd.fderiv]
      simp only [add_apply, ContinuousLinearMap.comp_apply, coe_innerSL_apply]
      rw [hsymm, real_inner_self_eq_norm_sq]
  let g : E2 → ℝ := fun x ↦ (1 / 2 : ℝ) * K x * ‖∇ w x‖ ^ 2
  let Z : E2 → E2 := fun x ↦ g x • id x
  have hg_cd : ContDiff ℝ 1 g := (contDiff_const.mul hK).mul (hgrad_cd.norm_sq ℝ)
  have hZ_cd : ContDiff ℝ 1 Z := hg_cd.smul (contDiff_id : ContDiff ℝ 1 id)
  have hdiv_zero := integral_pointwiseDiv_eq_zero_of_hasCompactSupport (μ := volume) hZ_cd
    (hw_cs.gradient.mono fun x hx h0 ↦ hx (by simp [Z, g, h0]))
  have hpt : ∀ x, pointwiseDiv Z x =
      K x * ⟪∇ w x, ∇ ψ x⟫_ℝ + (1 / 2 : ℝ) * (⟪x, ∇ K x⟫_ℝ * ‖∇ w x‖ ^ 2) := fun x ↦ by
    have hg_fd : HasFDerivAt g
        (((1 / 2 : ℝ) * K x) • (2 • (innerSL ℝ (∇ w x)).comp (fderiv ℝ (∇ w) x)) +
          ‖∇ w x‖ ^ 2 • ((1 / 2 : ℝ) • fderiv ℝ K x)) x :=
      ((hK.differentiable one_ne_zero x).hasFDerivAt.const_mul (1 / 2 : ℝ)).mul
        (hgrad_diff x).hasFDerivAt.norm_sq
    have hgx : ⟪∇ g x, x⟫_ℝ =
        K x * ⟪fderiv ℝ (∇ w) x x, ∇ w x⟫_ℝ + (1 / 2 : ℝ) * (⟪x, ∇ K x⟫_ℝ * ‖∇ w x‖ ^ 2) := by
      rw [inner_gradient_left, hg_fd.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, coe_innerSL_apply,
        smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      rw [← inner_gradient_left, real_inner_comm (∇ K x) x, real_inner_comm (∇ w x)]; ring
    rw [pointwiseDiv_smul (hg_cd.differentiable one_ne_zero x) differentiableAt_id,
      pointwiseDiv_id_euclideanFinTwo]
    simp only [id_eq]; rw [hgx, hinner_ψ x]; dsimp only [g]; ring
  have hint1 : Integrable (fun x ↦ K x * ⟪∇ w x, ∇ ψ x⟫_ℝ) :=
    (hK.continuous.mul ((hgrad_cd.continuous).inner
      (hψ_cd.continuous_gradient one_ne_zero))).integrable_of_hasCompactSupport
      (hw_cs.gradient.mono fun x hx h0 ↦ hx (by simp [h0]))
  have hint2 : Integrable (fun x ↦ (1 / 2 : ℝ) * (⟪x, ∇ K x⟫_ℝ * ‖∇ w x‖ ^ 2)) :=
    (continuous_const.mul ((continuous_id.inner (hK.continuous_gradient one_ne_zero)).mul
      (hgrad_cd.continuous.norm.pow 2))).integrable_of_hasCompactSupport
      (hw_cs.gradient.mono fun x hx h0 ↦ hx (by simp [h0]))
  simp_rw [hpt] at hdiv_zero
  rw [integral_add hint1 hint2, integral_const_mul] at hdiv_zero
  have hgreen' : ∫ x, ⟪x, ∇ w x⟫_ℝ * divWaveOp K w x = -∫ x, K x * ⟪∇ w x, ∇ ψ x⟫_ℝ := hgreen
  linarith

/-- **Lemma 2.1** — Morawetz identity on `ℝ²` for `∂ₜ² u - div (K ∇ u) = 0`. -/
theorem lemma2_1_morawetz {K u₀ u₁ : E2 → ℝ} {u : ℝ → E2 → ℝ} {k_m L : ℝ}
    (hbc : IsBC1 K) (hK1 : HasK1 K k_m) (hinit : HasInitialData L u₀ u₁)
    (hcauchy : IsClassicalWaveCauchy K u₀ u₁ u) {t : ℝ} (ht : 0 ≤ t) :
    t * totalEnergy K u t + ((1 / 2 : ℝ) * ∫ x, timeDeriv u t x * u t x) +
        ∫ x, timeDeriv u t x * ⟪x, ∇ (u t) x⟫_ℝ =
      morawetzJ0 u₀ u₁ +
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, ∫ x, ⟪x, ∇ K x⟫_ℝ * ‖∇ (u s) x‖ ^ 2 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [morawetzJ0_def, hcauchy.initial_pos, hcauchy.initial_vel]
  have hK_cd : ContDiff ℝ 1 K := (isBC1_iff K).mp hbc |>.1
  have hu := hcauchy.toSolution.contDiff
  have hvel1 := contDiff_uncurry_timeDeriv (n := 1) hu
  have hgrad1 := contDiff_uncurry_gradient (n := 1) hu
  have hc0 : 0 < supWaveSpeed K := supWaveSpeed_pos hK1 hbc
  let R : ℝ := L + supWaveSpeed K * t
  have hsupp_u : ∀ s ∈ Icc 0 t, Function.support (u s) ⊆ closedBall 0 R := fun s hs ↦
    (support_u_subset hbc hK1 hinit hcauchy hs.1).trans
      (closedBall_subset_closedBall (by nlinarith [hc0, hs.2]))
  have hsupp_v : ∀ s ∈ Icc 0 t, Function.support (timeDeriv u s) ⊆ closedBall 0 R := fun s hs ↦
    (support_timeDeriv_subset hbc hK1 hinit hcauchy hs.1).trans
      (closedBall_subset_closedBall (by nlinarith [hc0, hs.2]))
  have hsupp_g : ∀ s ∈ Icc 0 t, Function.support (∇ (u s)) ⊆ closedBall 0 R := fun s hs ↦
    (support_gradient_subset hbc hK1 hinit hcauchy hs.1).trans
      (closedBall_subset_closedBall (by nlinarith [hc0, hs.2]))
  let φ₁ : ℝ → E2 → ℝ := fun s x ↦ timeDeriv u s x * u s x
  let φ₂ : ℝ → E2 → ℝ := fun s x ↦ timeDeriv u s x * ⟪x, ∇ (u s) x⟫_ℝ
  have hφ₁_cd : ContDiff ℝ 1 (Function.uncurry φ₁) := hvel1.mul (hu.of_le one_le_two)
  have hφ₂_cd : ContDiff ℝ 1 (Function.uncurry φ₂) :=
    hvel1.mul ((contDiff_snd : ContDiff ℝ 1 Prod.snd).inner ℝ hgrad1)
  let M : ℝ → ℝ := fun s ↦ ((1 / 2 : ℝ) * ∫ x, φ₁ s x) + ∫ x, φ₂ s x
  let F : ℝ → ℝ := fun s ↦ s * totalEnergy K u 0 + M s
  have cont_v_mul : ∀ (φ : ℝ → E2 → ℝ), Continuous (Function.uncurry φ) →
      (∀ s ∈ Icc 0 t, Function.support (φ s) ⊆ closedBall 0 R) →
      ContinuousOn (fun s ↦ ∫ x, φ s x) (Icc 0 t) := fun φ hφ hsp ↦ by
    rw [show (fun s ↦ ∫ x, φ s x) = fun s ↦ ∫ x in univ, φ s x from
      funext fun s ↦ setIntegral_univ.symm]
    exact continuousOn_setIntegral_Icc_of_support_subset univ hφ R
      fun s hs x hx ↦ Function.notMem_support.mp fun h ↦ hx (hsp s hs h)
  have hM_cont : ContinuousOn M (Icc 0 t) :=
    (continuousOn_const.mul (cont_v_mul φ₁ hφ₁_cd.continuous fun s hs x hx ↦
      hsupp_v s hs (Function.mem_support.mpr (left_ne_zero_of_mul hx)))).add
      (cont_v_mul φ₂ hφ₂_cd.continuous fun s hs x hx ↦
        hsupp_v s hs (Function.mem_support.mpr (left_ne_zero_of_mul hx)))
  have hKgrad_int : ContinuousOn (fun s ↦ ∫ x, ⟪x, ∇ K x⟫_ℝ * ‖∇ (u s) x‖ ^ 2) (Icc 0 t) :=
    cont_v_mul (fun s x ↦ ⟪x, ∇ K x⟫_ℝ * ‖∇ (u s) x‖ ^ 2)
      (((continuous_snd : Continuous (Prod.snd : ℝ × E2 → E2)).inner
        ((hK_cd.continuous_gradient one_ne_zero).comp continuous_snd)).mul
        (hgrad1.continuous.norm.pow 2))
      fun s hs x hx ↦ hsupp_g s hs (Function.mem_support.mpr fun h ↦ hx (by simp [h]))
  have hF_deriv : ∀ s ∈ Ioo 0 t,
      HasDerivAt F ((1 / 2 : ℝ) * ∫ x, ⟪x, ∇ K x⟫_ℝ * ‖∇ (u s) x‖ ^ 2) s := fun s hs ↦ by
    have hs_cc := Ioo_subset_Icc_self hs
    have hnhds : Icc 0 t ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
    have h1 := hasDerivAt_integral_of_support_subset volume hφ₁_cd (R := R)
      (by filter_upwards [hnhds] with r hr x hx
          exact hsupp_v r hr (Function.mem_support.mpr (left_ne_zero_of_mul hx)))
    have h2 := hasDerivAt_integral_of_support_subset volume hφ₂_cd (R := R)
      (by filter_upwards [hnhds] with r hr x hx
          exact hsupp_v r hr (Function.mem_support.mpr (left_ne_zero_of_mul hx)))
    have hut_cd := contDiff_slice hu s
    have hvs_cd := contDiff_slice hvel1 s
    have hvs_cs := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
      (hsupp_v s hs_cc)
    have hus_cs := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
      (hsupp_u s hs_cc)
    have hgs_cs := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
      (hsupp_g s hs_cc)
    have h_div_w : Continuous (divWaveOp K (u s)) :=
      (continuous_uncurry_divWaveOp hK_cd hu).comp (continuous_const.prodMk continuous_id)
    have hd_vel : ∀ x, HasDerivAt (fun r ↦ timeDeriv u r x) (divWaveOp K (u s) x) s :=
      fun x ↦ by
        have h := hcauchy.toSolution.pde hs.1 x; simp only [Pi.zero_apply, sub_eq_zero] at h
        rw [← h, timeDeriv_def]
        exact ((contDiff_timeCurve hvel1 x).differentiable one_ne_zero s).hasDerivAt
    have hpt1 : ∀ x, deriv (fun r ↦ φ₁ r x) s =
        divWaveOp K (u s) x * u s x + timeDeriv u s x ^ 2 := fun x ↦ by
      have hd2 : HasDerivAt (fun r ↦ u r x) (timeDeriv u s x) s := by
        rw [timeDeriv_def]
        exact ((contDiff_timeCurve hu x).differentiable (by norm_num) s).hasDerivAt
      change deriv ((fun r ↦ timeDeriv u r x) * fun r ↦ u r x) s = _
      rw [((hd_vel x).mul hd2).deriv]; ring
    have hpt2 : ∀ x, deriv (fun r ↦ φ₂ r x) s =
        ⟪x, ∇ (u s) x⟫_ℝ * divWaveOp K (u s) x +
          timeDeriv u s x * ⟪x, ∇ (timeDeriv u s) x⟫_ℝ := fun x ↦ by
      have hd2 : HasDerivAt (fun r ↦ ⟪x, ∇ (u r) x⟫_ℝ) ⟪x, ∇ (timeDeriv u s) x⟫_ℝ s :=
        ((hasDerivAt_const s x).inner ℝ (hasDerivAt_gradient_time hu s x)).congr_deriv (by simp)
      change deriv ((fun r ↦ timeDeriv u r x) * fun r ↦ ⟪x, ∇ (u r) x⟫_ℝ) s = _
      rw [((hd_vel x).mul hd2).deriv]; ring
    have hint_d1 : Integrable (fun x ↦ divWaveOp K (u s) x * u s x) :=
      (h_div_w.mul hut_cd.continuous).integrable_of_hasCompactSupport hus_cs.mul_left
    have hint_vsq : Integrable (fun x ↦ timeDeriv u s x ^ 2) :=
      (hvs_cd.continuous.pow 2).integrable_of_hasCompactSupport
        (hvs_cs.mono fun x hx h0 ↦ hx (by simp [h0]))
    have hint_d2 : Integrable (fun x ↦ ⟪x, ∇ (u s) x⟫_ℝ * divWaveOp K (u s) x) :=
      ((continuous_id.inner ((hut_cd.of_le one_le_two).continuous_gradient one_ne_zero)).mul
        h_div_w).integrable_of_hasCompactSupport (hgs_cs.mono fun x hx h0 ↦ hx
          (show ⟪x, ∇ (u s) x⟫_ℝ * divWaveOp K (u s) x = 0 by rw [h0, inner_zero_right, zero_mul]))
    have hint_vg : Integrable (fun x ↦ timeDeriv u s x * ⟪x, ∇ (timeDeriv u s) x⟫_ℝ) :=
      (hvs_cd.continuous.mul (continuous_id.inner
        (hvs_cd.continuous_gradient one_ne_zero))).integrable_of_hasCompactSupport hvs_cs.mul_right
    have hgreen1' : ∫ x, divWaveOp K (u s) x * u s x = -∫ x, K x * ‖∇ (u s) x‖ ^ 2 := by
      rw [show (fun x ↦ divWaveOp K (u s) x * u s x) = fun x ↦ u s x * divWaveOp K (u s) x from
        funext fun x ↦ mul_comm _ _,
        integral_mul_divWaveOp_eq volume hK_cd hut_cd (hut_cd.of_le one_le_two) hus_cs]
      simp_rw [real_inner_self_eq_norm_sq]
    have hM_deriv : HasDerivAt M
        (-(totalEnergy K u 0) + (1 / 2 : ℝ) * ∫ x, ⟪x, ∇ K x⟫_ℝ * ‖∇ (u s) x‖ ^ 2) s := by
      refine (((h1.const_mul (1 / 2 : ℝ)).add h2).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp_rw [hpt1, hpt2]
      rw [integral_add hint_d1 hint_vsq, integral_add hint_d2 hint_vg, hgreen1',
        integral_inner_gradient_mul_divWaveOp hK_cd hut_cd hus_cs,
        integral_timeDeriv_mul_inner_gradient_timeDeriv hvs_cd hvs_cs,
        ← energy_conserved hbc hK1 hinit hcauchy hs.1.le, totalEnergy_def]
      have hK_grad_sq : Integrable (fun x ↦ K x * ‖∇ (u s) x‖ ^ 2) :=
        (hK_cd.continuous.mul
          ((((hut_cd.of_le one_le_two).continuous_gradient one_ne_zero).norm).pow
            2)).integrable_of_hasCompactSupport (hgs_cs.mono fun x hx h0 ↦ hx (by simp [h0]))
      have hE_eq : ∫ x, energyDensity K (u s) (timeDeriv u s) x =
          ((1 / 2 : ℝ) * (∫ x, timeDeriv u s x ^ 2)) +
            (1 / 2 : ℝ) * ∫ x, K x * ‖∇ (u s) x‖ ^ 2 := by
        simp_rw [energyDensity_def, mul_add]
        rw [integral_add (hint_vsq.const_mul _) (hK_grad_sq.const_mul _),
          integral_const_mul, integral_const_mul]
      rw [hE_eq]; ring
    exact (((hasDerivAt_id s).mul_const (totalEnergy K u 0)).add hM_deriv).congr_deriv (by ring)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    ((continuousOn_id.mul continuousOn_const).add hM_cont) hF_deriv
    ((continuousOn_const.mul hKgrad_int).intervalIntegrable_of_Icc ht)
  simp only [Pi.add_apply, Pi.mul_apply, id_eq] at hFTC
  rw [intervalIntegral.integral_const_mul] at hFTC
  have hF0 : F 0 = morawetzJ0 u₀ u₁ := by
    simp [F, M, φ₁, φ₂, morawetzJ0_def, hcauchy.initial_pos, hcauchy.initial_vel]
  have hFt : F t = t * totalEnergy K u t + ((1 / 2 : ℝ) * ∫ x, timeDeriv u t x * u t x) +
      ∫ x, timeDeriv u t x * ⟪x, ∇ (u t) x⟫_ℝ := by
    rw [energy_conserved hbc hK1 hinit hcauchy ht]; dsimp only [F, M, φ₁, φ₂]; ring
  linarith

end Morawetz

section TodorovaYordanov

/-- **Lemma 2.2** on an open spatial domain `U`: pointwise Todorova–Yordanov
identity for any multiplier `η ∈ C¹([0, ∞) × U)` with `∂ₜ η(t, x) ≠ 0`. -/
theorem lemma2_2_on {K u₀ u₁ : E2 → ℝ} {u : ℝ → E2 → ℝ}
    (hbc : IsBC1 K) (hcauchy : IsClassicalWaveCauchy K u₀ u₁ u)
    {U : Set E2} (hU : IsOpen U) {η : ℝ → E2 → ℝ}
    (hη : ContDiffOn ℝ 1 (Function.uncurry η) (Ici 0 ×ˢ U))
    {t : ℝ} (ht : 0 ≤ t) {x : E2} (hx : x ∈ U)
    (hηt : derivWithin (fun s ↦ η s x) (Ici 0) t ≠ 0) :
    let η_t := derivWithin (fun s ↦ η s x) (Ici 0) t
    0 = (η_t * energyDensity K (u t) (timeDeriv u t) x +
          η t x * (timeDeriv (timeDeriv u) t x * timeDeriv u t x +
            K x * ⟪∇ (u t) x, ∇ (timeDeriv u t) x⟫_ℝ)) -
        pointwiseDiv (fun y ↦ (η t y * timeDeriv u t y * K y) • ∇ (u t) y) x +
        (K x / (2 * (-η_t))) * ‖η_t • ∇ (u t) x - timeDeriv u t x • ∇ (η t) x‖ ^ 2 +
        (1 / (2 * η_t)) * timeDeriv u t x ^ 2 * (K x * ‖∇ (η t) x‖ ^ 2 - η_t ^ 2) := by
  have hK_cd : ContDiff ℝ 1 K := (isBC1_iff K).mp hbc |>.1
  have hu := hcauchy.toSolution.contDiff
  have hη_diff_at : DifferentiableAt ℝ (η t) x :=
    (((hη.differentiableOn one_ne_zero) (t, x) ⟨ht, hx⟩).comp x
      ((differentiableAt_const t).prodMk differentiableAt_id).differentiableWithinAt
      fun y hy ↦ ⟨ht, hy⟩).differentiableAt (hU.mem_nhds hx)
  have hvel_diff : DifferentiableAt ℝ (timeDeriv u t) x :=
    (contDiff_slice (contDiff_uncurry_timeDeriv (n := 1) hu) t).differentiable one_ne_zero x
  have hKgrad_diff : DifferentiableAt ℝ (fun y ↦ K y • ∇ (u t) y) x :=
    (hK_cd.differentiable one_ne_zero x).smul
      (((contDiff_slice hu t).gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
  have hdiv_eq : pointwiseDiv (fun y ↦ (η t y * timeDeriv u t y * K y) • ∇ (u t) y) x =
      η t x * K x * ⟪∇ (timeDeriv u t) x, ∇ (u t) x⟫_ℝ +
        timeDeriv u t x * K x * ⟪∇ (η t) x, ∇ (u t) x⟫_ℝ +
        η t x * timeDeriv u t x * divWaveOp K (u t) x := by
    let φ : E2 → ℝ := fun y ↦ η t y * timeDeriv u t y
    let v : E2 → E2 := fun y ↦ K y • ∇ (u t) y
    rw [show (fun y ↦ (η t y * timeDeriv u t y * K y) • ∇ (u t) y) = fun y ↦ φ y • v y from
        funext fun y ↦ mul_smul _ _ _,
      @pointwiseDiv_smul _ _ _ _ φ v x (hη_diff_at.mul hvel_diff) hKgrad_diff]
    dsimp only [φ, v]
    rw [gradient_mul hη_diff_at hvel_diff, divWaveOp_def, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
    ring
  have hpde := hcauchy.toSolution.pde_of_nonneg hK_cd continuous_zero ht x
  simp only [Pi.zero_apply, sub_eq_zero] at hpde
  dsimp only; generalize derivWithin (fun s ↦ η s x) (Ici 0) t = η_t at hηt ⊢
  have hnorm : ‖η_t • ∇ (u t) x - timeDeriv u t x • ∇ (η t) x‖ ^ 2 =
      η_t ^ 2 * ‖∇ (u t) x‖ ^ 2 -
        2 * η_t * timeDeriv u t x * ⟪∇ (u t) x, ∇ (η t) x⟫_ℝ +
        timeDeriv u t x ^ 2 * ‖∇ (η t) x‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, sq_abs, sq_abs]; ring
  rw [energyDensity_def, hdiv_eq, hpde, hnorm, real_inner_comm (∇ (timeDeriv u t) x) (∇ (u t) x),
    real_inner_comm (∇ (η t) x) (∇ (u t) x)]
  symm
  refine (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero two_ne_zero hηt)
  field_simp [hηt]; ring

/-- **Lemma 2.2** on `[0, ∞) × ℝ²`. -/
theorem lemma2_2_todorova_yordanov {K u₀ u₁ : E2 → ℝ} {u : ℝ → E2 → ℝ}
    (hbc : IsBC1 K) (hcauchy : IsClassicalWaveCauchy K u₀ u₁ u)
    {η : ℝ → E2 → ℝ}
    (hη : ContDiffOn ℝ 1 (Function.uncurry η) (Ici 0 ×ˢ (univ : Set E2)))
    (hηt : ∀ t, 0 ≤ t → ∀ x, derivWithin (fun s ↦ η s x) (Ici 0) t ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) (x : E2) :
    let η_t := derivWithin (fun s ↦ η s x) (Ici 0) t
    0 = (η_t * energyDensity K (u t) (timeDeriv u t) x +
          η t x * (timeDeriv (timeDeriv u) t x * timeDeriv u t x +
            K x * ⟪∇ (u t) x, ∇ (timeDeriv u t) x⟫_ℝ)) -
        pointwiseDiv (fun y ↦ (η t y * timeDeriv u t y * K y) • ∇ (u t) y) x +
        (K x / (2 * (-η_t))) * ‖η_t • ∇ (u t) x - timeDeriv u t x • ∇ (η t) x‖ ^ 2 +
        (1 / (2 * η_t)) * timeDeriv u t x ^ 2 * (K x * ‖∇ (η t) x‖ ^ 2 - η_t ^ 2) :=
  lemma2_2_on hbc hcauchy isOpen_univ hη ht (mem_univ x) (hηt t ht x)

/-- **Lemma 2.2** when `η` is `C¹` on `univ ×ˢ U`, using `timeDeriv η`. -/
theorem lemma2_2_of_timeDeriv {K u₀ u₁ : E2 → ℝ} {u : ℝ → E2 → ℝ}
    (hbc : IsBC1 K) (hcauchy : IsClassicalWaveCauchy K u₀ u₁ u)
    {U : Set E2} (hU : IsOpen U) {η : ℝ → E2 → ℝ}
    (hη : ContDiffOn ℝ 1 (Function.uncurry η) (univ ×ˢ U))
    {t : ℝ} (ht : 0 ≤ t) {x : E2} (hx : x ∈ U) (hηt : timeDeriv η t x ≠ 0) :
    0 = (timeDeriv η t x * energyDensity K (u t) (timeDeriv u t) x +
          η t x * (timeDeriv (timeDeriv u) t x * timeDeriv u t x +
            K x * ⟪∇ (u t) x, ∇ (timeDeriv u t) x⟫_ℝ)) -
        pointwiseDiv (fun y ↦ (η t y * timeDeriv u t y * K y) • ∇ (u t) y) x +
        (K x / (2 * (-timeDeriv η t x))) *
          ‖timeDeriv η t x • ∇ (u t) x - timeDeriv u t x • ∇ (η t) x‖ ^ 2 +
        (1 / (2 * timeDeriv η t x)) * timeDeriv u t x ^ 2 *
          (K x * ‖∇ (η t) x‖ ^ 2 - timeDeriv η t x ^ 2) := by
  have hd : DifferentiableAt ℝ (Function.uncurry η) (t, x) :=
    (hη.contDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ t, hx⟩)).differentiableAt
      one_ne_zero
  have hdiff_at : DifferentiableAt ℝ (fun s ↦ η s x) t := by
    change DifferentiableAt ℝ (Function.uncurry η ∘ fun s ↦ (s, x)) t
    exact hd.comp t (differentiableAt_id.prodMk (differentiableAt_const x))
  have hderiv_eq : derivWithin (fun s ↦ η s x) (Ici 0) t = timeDeriv η t x := by
    rw [timeDeriv_def]
    exact hdiff_at.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
  have h := lemma2_2_on hbc hcauchy hU (hη.mono (Set.prod_mono_left (subset_univ _))) ht hx
    (by rwa [hderiv_eq])
  dsimp only at h; rwa [hderiv_eq] at h

/-- **Lemma 2.2** with `∂ₜ {η(t, x) e(t, x)}` written directly as a
`derivWithin` on `[0, ∞)`. -/
theorem lemma2_2_derivWithin {K u₀ u₁ : E2 → ℝ} {u : ℝ → E2 → ℝ}
    (hbc : IsBC1 K) (hcauchy : IsClassicalWaveCauchy K u₀ u₁ u)
    {η : ℝ → E2 → ℝ}
    (hη : ContDiffOn ℝ 1 (Function.uncurry η) (Ici 0 ×ˢ (univ : Set E2)))
    (hηt : ∀ t, 0 ≤ t → ∀ x, derivWithin (fun s ↦ η s x) (Ici 0) t ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) (x : E2) :
    let η_t := derivWithin (fun s ↦ η s x) (Ici 0) t
    0 = derivWithin (fun s ↦ η s x * energyDensity K (u s) (timeDeriv u s) x) (Ici 0) t -
        pointwiseDiv (fun y ↦ (η t y * timeDeriv u t y * K y) • ∇ (u t) y) x +
        (K x / (2 * (-η_t))) * ‖η_t • ∇ (u t) x - timeDeriv u t x • ∇ (η t) x‖ ^ 2 +
        (1 / (2 * η_t)) * timeDeriv u t x ^ 2 * (K x * ‖∇ (η t) x‖ ^ 2 - η_t ^ 2) := by
  have hη_t_diff : DifferentiableWithinAt ℝ (fun s ↦ η s x) (Ici 0) t := by
    have hg : DifferentiableWithinAt ℝ (Function.uncurry η) (Ici 0 ×ˢ (univ : Set E2)) (t, x) :=
      (hη.differentiableOn one_ne_zero) (t, x) ⟨ht, mem_univ x⟩
    have hf : DifferentiableWithinAt ℝ (fun s : ℝ ↦ (s, x)) (Ici 0) t :=
      ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const x)).differentiableWithinAt
    exact hg.comp t hf fun _ hs ↦ Set.mem_prod.mpr ⟨hs, mem_univ x⟩
  have hη_deriv : HasDerivWithinAt (fun s ↦ η s x)
      (derivWithin (fun s ↦ η s x) (Ici 0) t) (Ici 0) t :=
    hη_t_diff.hasDerivWithinAt
  have he_deriv : HasDerivWithinAt (fun s ↦ energyDensity K (u s) (timeDeriv u s) x)
      (timeDeriv (timeDeriv u) t x * timeDeriv u t x +
        K x * ⟪∇ (u t) x, ∇ (timeDeriv u t) x⟫_ℝ) (Ici 0) t := by
    simpa only [energyDensity_eq_waveEnergyDensity] using
      (hasDerivAt_waveEnergyDensity_time hcauchy.toSolution.contDiff t x).hasDerivWithinAt
  have hprod : derivWithin (fun s ↦ η s x * energyDensity K (u s) (timeDeriv u s) x) (Ici 0) t =
      derivWithin (fun s ↦ η s x) (Ici 0) t * energyDensity K (u t) (timeDeriv u t) x +
        η t x * (timeDeriv (timeDeriv u) t x * timeDeriv u t x +
          K x * ⟪∇ (u t) x, ∇ (timeDeriv u t) x⟫_ℝ) :=
    (hη_deriv.mul he_deriv).derivWithin (uniqueDiffOn_Ici 0 t ht)
  simpa only [hprod] using lemma2_2_todorova_yordanov hbc hcauchy hη hηt ht x

end TodorovaYordanov

section WeightsAndErratum

/-- One-dimensional radial weight profile `w(z) = 1 - z` (`z ≤ 0`) and `(1 + z)⁻¹` (`z > 0`). -/
def weightProfile (z : ℝ) : ℝ := if z ≤ 0 then 1 - z else (1 + z)⁻¹

theorem weightProfile_def (z : ℝ) :
    weightProfile z = if z ≤ 0 then 1 - z else (1 + z)⁻¹ := by rw [weightProfile]

@[simp, grind =]
theorem weightProfile_zero : weightProfile 0 = 1 := by simp [weightProfile]

theorem weightProfile_of_nonpos {z : ℝ} (hz : z ≤ 0) : weightProfile z = 1 - z := by
  rw [weightProfile_def, ite_eq_left_iff.mpr (fun h ↦ (h hz).elim)]

theorem weightProfile_of_pos {z : ℝ} (hz : 0 < z) : weightProfile z = (1 + z)⁻¹ := by
  rw [weightProfile_def, ite_eq_right_iff.mpr (fun h ↦ (hz.not_ge h).elim)]

theorem weightProfile_pos (z : ℝ) : 0 < weightProfile z := by
  by_cases hz : z ≤ 0
  · rw [weightProfile_of_nonpos hz]; linarith
  · rw [weightProfile_of_pos (not_le.mp hz)]; have : 0 < 1 + z := by linarith [not_le.mp hz]
    positivity

theorem hasDerivAt_weightProfile (z : ℝ) :
    HasDerivAt weightProfile (if z ≤ 0 then -1 else -((1 + z) ^ 2)⁻¹) z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have hev : weightProfile =ᶠ[𝓝 z] fun y ↦ 1 - y := by
      filter_upwards [Iio_mem_nhds hz] with y hy; exact weightProfile_of_nonpos hy.le
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hz.le).elim)]
    exact ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)).congr_of_eventuallyEq
      hev |>.congr_deriv (by ring)
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h le_rfl).elim)]
    have hL : HasDerivWithinAt weightProfile (-1) (Iic 0) 0 :=
      ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).hasDerivWithinAt).congr_deriv
        (by ring)).congr (fun y hy ↦ weightProfile_of_nonpos hy) (by simp)
    have hR : HasDerivWithinAt weightProfile (-1) (Ici 0) 0 := by
      have hd0 : HasDerivAt (fun y : ℝ ↦ (1 + y)⁻¹) (-1) 0 :=
        (((hasDerivAt_id' (0 : ℝ)).const_add (1 : ℝ)).fun_inv (by norm_num)).congr_deriv
          (by norm_num)
      refine hd0.hasDerivWithinAt.congr (fun y hy ↦ ?_) (by simp)
      rcases eq_or_lt_of_le (mem_Ici.mp hy) with rfl | hy'
      · simp
      · exact weightProfile_of_pos hy'
    have hu := hL.union hR
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hu
  · have hev : weightProfile =ᶠ[𝓝 z] fun y ↦ (1 + y)⁻¹ := by
      filter_upwards [Ioi_mem_nhds hz] with y hy; exact weightProfile_of_pos hy
    rw [ite_eq_right_iff.mpr (fun h ↦ (hz.not_ge h).elim)]
    exact ((((hasDerivAt_id' z).const_add (1 : ℝ)).fun_inv (by linarith)).congr_deriv
      (by ring)).congr_of_eventuallyEq hev

theorem deriv_weightProfile (z : ℝ) :
    deriv weightProfile z = if z ≤ 0 then -1 else -((1 + z) ^ 2)⁻¹ :=
  (hasDerivAt_weightProfile z).deriv

theorem deriv_weightProfile_neg (z : ℝ) : deriv weightProfile z < 0 := by
  rw [deriv_weightProfile]; split_ifs with hz
  · norm_num
  · have : 0 < 1 + z := by linarith [not_le.mp hz]
    exact neg_lt_zero.mpr (by positivity)

theorem contDiff_weightProfile : ContDiff ℝ 1 weightProfile := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun z ↦ (hasDerivAt_weightProfile z).differentiableAt, ?_⟩
  rw [show deriv weightProfile = fun z ↦ if z ≤ 0 then -1 else -((1 + z) ^ 2)⁻¹
    from funext deriv_weightProfile]
  have h1 : ContinuousOn (fun z : ℝ ↦ if z ≤ 0 then -1 else -((1 + z) ^ 2)⁻¹) (Iic 0) :=
    (continuous_const.continuousOn).congr fun z hz ↦ by
      rw [ite_eq_left_iff.mpr (fun h ↦ (h (mem_Iic.mp hz)).elim)]
  have h2 : ContinuousOn (fun z : ℝ ↦ if z ≤ 0 then -1 else -((1 + z) ^ 2)⁻¹) (Ici 0) := by
    have hc : ContinuousOn (fun z : ℝ ↦ -((1 + z) ^ 2)⁻¹) (Ici 0) :=
      (ContinuousOn.inv₀ ((continuous_const.add continuous_id).pow 2).continuousOn
        fun z hz ↦ by
          have : 0 < 1 + z := by linarith [mem_Ici.mp hz]
          simpa using (show 0 < (1 + z) ^ 2 by positivity).ne').neg
    refine hc.congr fun z hz ↦ ?_
    rcases eq_or_lt_of_le (mem_Ici.mp hz) with rfl | hz'
    · norm_num
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hz'.not_ge h).elim)]
  have hu := h1.union_of_isClosed h2 isClosed_Iic isClosed_Ici
  rwa [Iic_union_Ici, continuousOn_univ] at hu

/-- Todorova–Yordanov radial weight `ψ(t, x) = weightProfile (√k₀ t - ‖x‖)`. -/
def psi (k₀ t : ℝ) (x : E2) : ℝ := weightProfile (Real.sqrt k₀ * t - ‖x‖)

theorem psi_def (k₀ t : ℝ) (x : E2) :
    psi k₀ t x = weightProfile (Real.sqrt k₀ * t - ‖x‖) := by rw [psi]

@[simp, grind =]
theorem psi_zero_zero (k₀ : ℝ) : psi k₀ 0 0 = 1 := by simp [psi]

theorem psi_zero (k₀ : ℝ) (x : E2) : psi k₀ 0 x = 1 + ‖x‖ := by
  rw [psi_def, mul_zero, zero_sub, weightProfile_of_nonpos (neg_nonpos.mpr (norm_nonneg x))]; ring

theorem psi_of_le {k₀ t : ℝ} {x : E2} (hx : Real.sqrt k₀ * t ≤ ‖x‖) :
    psi k₀ t x = 1 + ‖x‖ - Real.sqrt k₀ * t := by
  rw [psi_def, weightProfile_of_nonpos (sub_nonpos.mpr hx)]; ring

theorem psi_of_lt {k₀ t : ℝ} {x : E2} (hx : ‖x‖ < Real.sqrt k₀ * t) :
    psi k₀ t x = (1 + Real.sqrt k₀ * t - ‖x‖)⁻¹ := by
  rw [psi_def, weightProfile_of_pos (sub_pos.mpr hx)]; ring_nf

theorem psi_pos (k₀ t : ℝ) (x : E2) : 0 < psi k₀ t x := weightProfile_pos _

theorem hasDerivAt_psi_time (k₀ t : ℝ) (x : E2) :
    HasDerivAt (fun s ↦ psi k₀ s x)
      (deriv weightProfile (Real.sqrt k₀ * t - ‖x‖) * Real.sqrt k₀) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.sqrt k₀ * s - ‖x‖) (Real.sqrt k₀) t := by
    simpa using ((hasDerivAt_const t (Real.sqrt k₀)).mul (hasDerivAt_id t)).sub_const ‖x‖
  rw [show (fun s ↦ psi k₀ s x) = weightProfile ∘ fun s ↦ Real.sqrt k₀ * s - ‖x‖
    from funext fun s ↦ psi_def k₀ s x]
  exact ((hasDerivAt_weightProfile _).comp t h1).congr_deriv (by rw [deriv_weightProfile])

theorem timeDeriv_psi (k₀ t : ℝ) (x : E2) :
    timeDeriv (psi k₀) t x = deriv weightProfile (Real.sqrt k₀ * t - ‖x‖) * Real.sqrt k₀ := by
  rw [timeDeriv_def, (hasDerivAt_psi_time k₀ t x).deriv]

/-- Equation `\eqref{2-3}`: `∂ₜ ψ(t, x) < 0` for `k₀ > 0`. -/
theorem timeDeriv_psi_neg {k₀ : ℝ} (hk₀ : 0 < k₀) (t : ℝ) (x : E2) :
    timeDeriv (psi k₀) t x < 0 := by
  rw [timeDeriv_psi]
  exact mul_neg_of_neg_of_pos (deriv_weightProfile_neg _) (Real.sqrt_pos.mpr hk₀)

theorem contDiffOn_psi_punctured (k₀ : ℝ) :
    ContDiffOn ℝ 1 (Function.uncurry (psi k₀)) (univ ×ˢ {x : E2 | x ≠ 0}) := by
  intro p hp
  have harg : ContDiffAt ℝ 1 (fun q : ℝ × E2 ↦ Real.sqrt k₀ * q.1 - ‖q.2‖) p :=
    ((contDiff_const.mul (contDiff_fst (n := (1 : ℕ∞)))).contDiffAt).sub
      ((contDiffAt_norm ℝ hp.2).comp p (contDiff_snd (n := (1 : ℕ∞))).contDiffAt)
  rw [show Function.uncurry (psi k₀) =
      weightProfile ∘ fun q : ℝ × E2 ↦ Real.sqrt k₀ * q.1 - ‖q.2‖
    from funext fun q ↦ psi_def k₀ q.1 q.2]
  exact (contDiff_weightProfile.contDiffAt.comp p harg).contDiffWithinAt

theorem hasGradientAt_psi (k₀ t : ℝ) {x : E2} (hx : x ≠ 0) :
    HasGradientAt (psi k₀ t)
      (-(deriv weightProfile (Real.sqrt k₀ * t - ‖x‖) * ‖x‖⁻¹) • x) x := by
  have hnorm : HasGradientAt (fun y : E2 ↦ Real.sqrt k₀ * t - ‖y‖) (-(‖x‖⁻¹ • x)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((hasFDerivAt_const (Real.sqrt k₀ * t) x).sub
      (TauCeti.hasFDerivAt_norm_of_ne hx)).congr_fderiv ?_
    ext v; simp [innerSL_apply_apply]
  have hc : HasGradientAt (psi k₀ t)
      (deriv weightProfile (Real.sqrt k₀ * t - ‖x‖) • -(‖x‖⁻¹ • x)) x := by
    rw [deriv_weightProfile]; exact (hasDerivAt_weightProfile _).comp_hasGradientAt hnorm
  simpa only [smul_neg, smul_smul, neg_smul] using hc

theorem gradient_psi (k₀ t : ℝ) {x : E2} (hx : x ≠ 0) :
    ∇ (psi k₀ t) x = -(deriv weightProfile (Real.sqrt k₀ * t - ‖x‖) * ‖x‖⁻¹) • x :=
  (hasGradientAt_psi k₀ t hx).gradient

/-- Equation `\eqref{2-3-1}` away from `x = 0`: `k₀ ‖∇ ψ(t, x)‖² - (∂ₜ ψ(t, x))² = 0`. -/
theorem eikonal_psi_eq_zero {k₀ : ℝ} (hk₀ : 0 < k₀) (t : ℝ) {x : E2} (hx : x ≠ 0) :
    k₀ * ‖∇ (psi k₀ t) x‖ ^ 2 - timeDeriv (psi k₀) t x ^ 2 = 0 := by
  rw [gradient_psi k₀ t hx, timeDeriv_psi, norm_smul, norm_neg, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), mul_assoc,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), mul_one, sq_abs, mul_pow, Real.sq_sqrt hk₀.le]
  ring

/-- `psi k₀ t` is not differentiable at the origin for any `k₀, t : ℝ`. -/
theorem psi_not_differentiableAt_zero (k₀ t : ℝ) : ¬ DifferentiableAt ℝ (psi k₀ t) 0 := by
  intro hdiff
  let c : ℝ := Real.sqrt k₀ * t
  let e : E2 := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have hdiff0 : HasFDerivAt (psi k₀ t) (fderiv ℝ (psi k₀ t) 0) ((0 : ℝ) • e) := by
    simpa only [zero_smul] using hdiff.hasFDerivAt
  have hd : HasDerivAt (fun s : ℝ ↦ psi k₀ t (s • e)) (fderiv ℝ (psi k₀ t) 0 e) 0 := by
    have hc := hdiff0.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).smul_const e)
    change HasDerivAt (fun s : ℝ ↦ psi k₀ t (s • e)) (fderiv ℝ (psi k₀ t) 0 ((1 : ℝ) • e)) 0 at hc
    simpa only [one_smul] using hc
  have hd_pos : HasDerivWithinAt (fun s : ℝ ↦ weightProfile (c - |s|))
      (-deriv weightProfile c) (Ici 0) 0 := by
    have hsub : HasDerivAt (fun s : ℝ ↦ c - s) (-1) 0 :=
      ((hasDerivAt_const (0 : ℝ) c).fun_sub (hasDerivAt_id' 0)).congr_deriv (by norm_num)
    have hc : HasDerivAt (fun s : ℝ ↦ weightProfile (c - s)) (-deriv weightProfile c) 0 :=
      (((hasDerivAt_weightProfile _).comp (0 : ℝ) hsub).congr_deriv
        (by simp [deriv_weightProfile])).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    exact hc.hasDerivWithinAt.congr (fun s hs ↦ by simp [abs_of_nonneg (mem_Ici.mp hs)]) (by simp)
  have hd_neg : HasDerivWithinAt (fun s : ℝ ↦ weightProfile (c - |s|))
      (deriv weightProfile c) (Iic 0) 0 := by
    have hadd : HasDerivAt (fun s : ℝ ↦ c + s) 1 0 :=
      ((hasDerivAt_const (0 : ℝ) c).fun_add (hasDerivAt_id' 0)).congr_deriv (by norm_num)
    have hc : HasDerivAt (fun s : ℝ ↦ weightProfile (c + s)) (deriv weightProfile c) 0 :=
      (((hasDerivAt_weightProfile _).comp (0 : ℝ) hadd).congr_deriv
        (by simp [deriv_weightProfile])).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    exact hc.hasDerivWithinAt.congr
      (fun s hs ↦ by rw [abs_of_nonpos (mem_Iic.mp hs), sub_neg_eq_add]) (by simp)
  have hd' : HasDerivAt (fun s : ℝ ↦ weightProfile (c - |s|)) (fderiv ℝ (psi k₀ t) 0 e) 0 :=
    hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      dsimp only; rw [psi_def, norm_smul, he, mul_one, Real.norm_eq_abs])
  have h_eq1 := (uniqueDiffOn_Ici 0 0 le_rfl).eq_deriv _ hd'.hasDerivWithinAt hd_pos
  have h_eq2 := (uniqueDiffOn_Iic 0 0 le_rfl).eq_deriv _ hd'.hasDerivWithinAt hd_neg
  exact (deriv_weightProfile_neg c).ne (by linarith : deriv weightProfile c = 0)

/-- **Erratum #1**: despite `\eqref{2-3}`–`\eqref{2-3-2}` claiming `ψ ∈ C¹([0, ∞) × ℝ²)`,
`psi k₀ t` is not differentiable at `0 : E2`. -/
theorem erratum1_psi_not_differentiableAt_zero (k₀ t : ℝ) :
    ¬ DifferentiableAt ℝ (psi k₀ t) 0 :=
  psi_not_differentiableAt_zero k₀ t

/-- **Erratum #1**: `Function.uncurry (psi k₀)` is not differentiable within `[0, ∞) × ℝ²` at
`(0, 0)`. -/
theorem erratum1_psi_not_differentiableWithinAt_origin (k₀ : ℝ) :
    ¬ DifferentiableWithinAt ℝ (Function.uncurry (psi k₀)) (Ici 0 ×ˢ univ) (0, 0) := fun hdiff ↦
  psi_not_differentiableAt_zero k₀ 0
    ((hdiff.comp (0 : E2) ((differentiableAt_const (0 : ℝ)).prodMk
      (differentiableAt_id (𝕜 := ℝ))).differentiableWithinAt
      fun y _ ↦ ⟨le_rfl, mem_univ y⟩).differentiableAt univ_mem)

/-- **Erratum #1**: `ψ` does not belong to `C¹([0, ∞) × ℝ²)`. -/
theorem erratum1_psi_not_contDiffOn (k₀ : ℝ) :
    ¬ ContDiffOn ℝ 1 (Function.uncurry (psi k₀)) (Ici 0 ×ˢ univ) := fun hcd ↦
  erratum1_psi_not_differentiableWithinAt_origin k₀
    ((hcd.differentiableOn one_ne_zero) (0, 0) ⟨le_rfl, mem_univ 0⟩)

/-- Auxiliary interior time-weight `φ(t) = weightProfile (√k₀ t - r₀)` of Section 2. -/
def phi (k₀ r₀ t : ℝ) : ℝ := weightProfile (Real.sqrt k₀ * t - r₀)

theorem phi_def (k₀ r₀ t : ℝ) :
    phi k₀ r₀ t = weightProfile (Real.sqrt k₀ * t - r₀) := by rw [phi]

theorem phi_of_le {k₀ r₀ t : ℝ} (ht : Real.sqrt k₀ * t ≤ r₀) :
    phi k₀ r₀ t = 1 + r₀ - Real.sqrt k₀ * t := by
  rw [phi_def, weightProfile_of_nonpos (sub_nonpos.mpr ht)]; ring

theorem phi_of_lt {k₀ r₀ t : ℝ} (ht : r₀ < Real.sqrt k₀ * t) :
    phi k₀ r₀ t = (1 + Real.sqrt k₀ * t - r₀)⁻¹ := by
  rw [phi_def, weightProfile_of_pos (sub_pos.mpr ht)]; ring_nf

theorem phi_zero {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (k₀ : ℝ) : phi k₀ r₀ 0 = 1 + r₀ := by
  rw [phi_def, mul_zero, zero_sub, weightProfile_of_nonpos (neg_nonpos.mpr hr₀)]; ring

theorem contDiff_phi (k₀ r₀ : ℝ) : ContDiff ℝ 1 (phi k₀ r₀) := by
  rw [show phi k₀ r₀ = weightProfile ∘ fun t ↦ Real.sqrt k₀ * t - r₀
    from funext fun t ↦ phi_def k₀ r₀ t]
  exact contDiff_weightProfile.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- Equation `\eqref{2-3-3}`: `φ(t) > 0` for all `t`. -/
theorem phi_pos (k₀ r₀ t : ℝ) : 0 < phi k₀ r₀ t := weightProfile_pos _

theorem hasDerivAt_phi (k₀ r₀ t : ℝ) :
    HasDerivAt (phi k₀ r₀) (deriv weightProfile (Real.sqrt k₀ * t - r₀) * Real.sqrt k₀) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.sqrt k₀ * s - r₀) (Real.sqrt k₀) t := by
    simpa using ((hasDerivAt_const t (Real.sqrt k₀)).mul (hasDerivAt_id t)).sub_const r₀
  rw [show phi k₀ r₀ = weightProfile ∘ fun s ↦ Real.sqrt k₀ * s - r₀
    from funext fun s ↦ phi_def k₀ r₀ s]
  exact ((hasDerivAt_weightProfile _).comp t h1).congr_deriv (by rw [deriv_weightProfile])

theorem deriv_phi (k₀ r₀ t : ℝ) :
    deriv (phi k₀ r₀) t = deriv weightProfile (Real.sqrt k₀ * t - r₀) * Real.sqrt k₀ :=
  (hasDerivAt_phi k₀ r₀ t).deriv

/-- Equation `\eqref{2-3-4}`: `φ'(t) < 0` for `k₀ > 0`. -/
theorem deriv_phi_neg {k₀ : ℝ} (hk₀ : 0 < k₀) (r₀ t : ℝ) : deriv (phi k₀ r₀) t < 0 := by
  rw [deriv_phi]; exact mul_neg_of_neg_of_pos (deriv_weightProfile_neg _) (Real.sqrt_pos.mpr hk₀)

theorem psi_eq_phi_of_norm_eq (k₀ r₀ t : ℝ) {x : E2} (hx : ‖x‖ = r₀) :
    psi k₀ t x = phi k₀ r₀ t := by rw [psi_def, phi_def, hx]

end WeightsAndErratum

section WeightedEnergy

private lemma radialCutoff_zero {r₀ : ℝ} (hr₀ : 0 < r₀) {x : E2} (hx : ‖x‖ ≤ r₀ / 2) :
    Real.smoothTransition ((‖x‖ - r₀ / 2) / (r₀ / 4)) = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))

private lemma radialCutoff_one {r₀ : ℝ} (hr₀ : 0 < r₀) {x : E2} (hx : 3 * r₀ / 4 ≤ ‖x‖) :
    Real.smoothTransition ((‖x‖ - r₀ / 2) / (r₀ / 4)) = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by positivity)]; linarith)

private lemma contDiff_radialCutoff {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ContDiff ℝ 1 (fun x : E2 ↦ Real.smoothTransition ((‖x‖ - r₀ / 2) / (r₀ / 4))) := by
  rw [contDiff_iff_contDiffAt]; intro x
  by_cases hx : ‖x‖ < r₀ / 2
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with y hy
    exact radialCutoff_zero hr₀ (mem_ball_zero_iff.mp hy).le
  · have hx0 : x ≠ 0 := norm_pos_iff.mp (by linarith [not_lt.mp hx, hr₀])
    exact (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).contDiffAt.comp x
      (((contDiffAt_norm ℝ hx0).sub contDiffAt_const).div_const _)

private lemma contDiff_smoothPsi {k₀ r₀ : ℝ} (hr₀ : 0 < r₀) :
    ContDiff ℝ 1 (fun p : ℝ × E2 ↦
      Real.smoothTransition ((‖p.2‖ - r₀ / 2) / (r₀ / 4)) * psi k₀ p.1 p.2) := by
  rw [contDiff_iff_contDiffAt]; intro p
  by_cases hx : ‖p.2‖ < r₀ / 2
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_univ.prod isOpen_ball).mem_nhds
      ⟨mem_univ p.1, mem_ball_zero_iff.mpr hx⟩] with q hq
    simp [radialCutoff_zero hr₀ (mem_ball_zero_iff.mp hq.2).le]
  · have hx0 : p.2 ≠ 0 := norm_pos_iff.mp (by linarith [not_lt.mp hx, hr₀])
    exact ((contDiff_radialCutoff hr₀).contDiffAt.comp p contDiff_snd.contDiffAt).mul
      ((contDiffOn_psi_punctured k₀).contDiffAt
        ((isOpen_univ.prod isOpen_ne).mem_nhds ⟨mem_univ p.1, hx0⟩))

private lemma contDiff_spatialSmoothPsi {k₀ r₀ : ℝ} (hr₀ : 0 < r₀) (s : ℝ) :
    ContDiff ℝ 1 (fun y : E2 ↦
      Real.smoothTransition ((‖y‖ - r₀ / 2) / (r₀ / 4)) * psi k₀ s y) := by
  change ContDiff ℝ 1 ((fun p : ℝ × E2 ↦
    Real.smoothTransition ((‖p.2‖ - r₀ / 2) / (r₀ / 4)) * psi k₀ p.1 p.2) ∘ fun y : E2 ↦ (s, y))
  exact (contDiff_smoothPsi (k₀ := k₀) hr₀).comp (contDiff_const.prodMk contDiff_id)

private lemma smoothFlux_eventuallyEq {K : E2 → ℝ} {u : ℝ → E2 → ℝ} {k₀ r₀ s : ℝ}
    (hr₀ : 0 < r₀) {x : E2} (hx : r₀ < ‖x‖) :
    (fun y : E2 ↦ ((Real.smoothTransition ((‖y‖ - r₀ / 2) / (r₀ / 4)) * psi k₀ s y) *
        timeDeriv u s y * K y) • ∇ (u s) y) =ᶠ[𝓝 x]
      fun y : E2 ↦ (psi k₀ s y * timeDeriv u s y * K y) • ∇ (u s) y := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
    (by change 3 * r₀ / 4 < ‖x‖; linarith)] with y hy
  rw [radialCutoff_one hr₀ (le_of_lt hy), one_mul]

private lemma sphere_ae_eq_Ioi_norm (r₀ : ℝ) :
    {x : E2 | r₀ < ‖x‖} =ᵐ[volume] {x : E2 | r₀ ≤ ‖x‖} := by
  refine ae_eq_set.mpr ⟨?_, ?_⟩
  · refine measure_mono_null (fun x hx ↦ ?_) (Measure.addHaar_sphere volume 0 r₀)
    have hx' : r₀ < ‖x‖ ∧ ¬ (r₀ ≤ ‖x‖) := hx; linarith
  · refine measure_mono_null (fun x hx ↦ ?_) (Measure.addHaar_sphere volume 0 r₀)
    have hx' : r₀ ≤ ‖x‖ ∧ ¬ (r₀ < ‖x‖) := hx
    rw [mem_sphere_zero_iff_norm]; exact le_antisymm (not_lt.mp hx'.2) hx'.1

private lemma divergence_flux_cancellation
    {K u₀ u₁ : E2 → ℝ} {u : ℝ → E2 → ℝ} {k₀ r₀ : ℝ}
    (hbc : IsBC1 K) (hK3 : HasK3 K k₀ r₀) (hcauchy : IsClassicalWaveCauchy K u₀ u₁ u)
    {s R : ℝ} (hsupp_v : Function.support (timeDeriv u s) ⊆ closedBall 0 R) :
    (∫ x in ball (0 : E2) r₀,
        pointwiseDiv (fun y ↦ (phi k₀ r₀ s * timeDeriv u s y * K y) • ∇ (u s) y) x) +
      ∫ x in {x : E2 | r₀ < ‖x‖},
        pointwiseDiv (fun y ↦ (psi k₀ s y * timeDeriv u s y * K y) • ∇ (u s) y) x = 0 := by
  have hK_cd : ContDiff ℝ 1 K := (isBC1_iff K).mp hbc |>.1
  have hr₀ : 0 < r₀ := (hasK3_iff K k₀ r₀).mp hK3 |>.1
  let χ : E2 → ℝ := fun x ↦ Real.smoothTransition ((‖x‖ - r₀ / 2) / (r₀ / 4))
  have hχψ_cd : ContDiff ℝ 1 (fun y : E2 ↦ χ y * psi k₀ s y) :=
    contDiff_spatialSmoothPsi (k₀ := k₀) hr₀ s
  have hu := hcauchy.toSolution.contDiff
  have hvel_cd := contDiff_slice (contDiff_uncurry_timeDeriv (n := 1) hu) s
  have hgrad_cd := (contDiff_slice hu s).gradient_right (m := 1) (by norm_num)
  let W₁ : E2 → E2 := fun y ↦ (phi k₀ r₀ s * timeDeriv u s y * K y) • ∇ (u s) y
  let W₂ : E2 → E2 := fun y ↦ (psi k₀ s y * timeDeriv u s y * K y) • ∇ (u s) y
  let Z : E2 → E2 := fun y ↦ ((χ y * psi k₀ s y) * timeDeriv u s y * K y) • ∇ (u s) y
  have hW₁_cd : ContDiff ℝ 1 W₁ := ((contDiff_const.mul hvel_cd).mul hK_cd).smul hgrad_cd
  have hZ_cd : ContDiff ℝ 1 Z := ((hχψ_cd.mul hvel_cd).mul hK_cd).smul hgrad_cd
  have hZ_supp : Function.support Z ⊆ closedBall 0 R := fun y hy ↦
    hsupp_v (Function.mem_support.mpr fun h ↦ hy (by simp [Z, h]))
  have hdivZ_int := integrable_pointwiseDiv_of_support_subset hZ_cd hZ_supp
  have hdiv_zero := integral_pointwiseDiv_eq_zero_of_hasCompactSupport (μ := volume) hZ_cd
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) hZ_supp)
  have hsplit : ∫ x, pointwiseDiv Z x =
      (∫ x in ball (0 : E2) r₀, pointwiseDiv Z x) +
        ∫ x in (ball (0 : E2) r₀)ᶜ, pointwiseDiv Z x := by
    rw [← setIntegral_univ, ← union_compl_self (ball (0 : E2) r₀),
      setIntegral_union disjoint_compl_right measurableSet_ball.compl
        hdivZ_int.integrableOn hdivZ_int.integrableOn]
  have hdim : 1 ≤ Module.finrank ℝ E2 := by rw [finrank_euclideanSpace_fin]; norm_num
  have hball_eq : ∫ x in ball (0 : E2) r₀, pointwiseDiv W₁ x =
      ∫ x in ball (0 : E2) r₀, pointwiseDiv Z x := by
    simp_rw [pointwiseDiv_apply]
    rw [TauCeti.setIntegral_ball_trace_fderiv_eq_sphere hdim (0 : E2) hr₀ hW₁_cd,
      TauCeti.setIntegral_ball_trace_fderiv_eq_sphere hdim (0 : E2) hr₀ hZ_cd]
    refine setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ ?_
    simp only [W₁, Z, χ]
    rw [radialCutoff_one hr₀ (by linarith [mem_sphere_zero_iff_norm.mp hy]),
      psi_eq_phi_of_norm_eq k₀ r₀ s (mem_sphere_zero_iff_norm.mp hy), one_mul]
  have hext_eq : ∫ x in (ball (0 : E2) r₀)ᶜ, pointwiseDiv Z x =
      ∫ x in {x : E2 | r₀ < ‖x‖}, pointwiseDiv W₂ x := by
    rw [show (ball (0 : E2) r₀)ᶜ = {x : E2 | r₀ ≤ ‖x‖} from by ext x; simp,
      ← setIntegral_congr_set (sphere_ae_eq_Ioi_norm r₀)]
    refine setIntegral_congr_fun (measurableSet_lt measurable_const continuous_norm.measurable)
      fun x hx ↦ ?_
    rw [pointwiseDiv_apply, pointwiseDiv_apply,
      (smoothFlux_eventuallyEq (K := K) (u := u) (k₀ := k₀) hr₀ (mem_ofPred_eq.mp hx)).fderiv_eq]
  change (∫ x in ball (0 : E2) r₀, pointwiseDiv W₁ x) +
    ∫ x in {x : E2 | r₀ < ‖x‖}, pointwiseDiv W₂ x = 0
  rw [hball_eq, ← hext_eq, ← hsplit, hdiv_zero]

/-- Explicit constant `C = 1 + r₀` form of Lemma 2.6. -/
theorem lemma2_6_weighted_energy_explicit {K : E2 → ℝ} {k_m k₀ r₀ L : ℝ}
    (hbc : IsBC1 K) (hK1 : HasK1 K k_m) (hK3 : HasK3 K k₀ r₀)
    {u₀ u₁ : E2 → ℝ} {u : ℝ → E2 → ℝ}
    (hinit : HasInitialData L u₀ u₁) (hcauchy : IsClassicalWaveCauchy K u₀ u₁ u)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in {x : E2 | r₀ ≤ ‖x‖}, psi k₀ t x * energyDensity K (u t) (timeDeriv u t) x ≤
      (1 + r₀) * ∫ x, (1 + ‖x‖) * energyDensity K u₀ u₁ x := by
  have hK_cd : ContDiff ℝ 1 K := (isBC1_iff K).mp hbc |>.1
  have hr₀ : 0 < r₀ := (hasK3_iff K k₀ r₀).mp hK3 |>.1
  have hk₀_pos : 0 < k₀ := hK1.k0_pos hK3
  have hint_init := integrable_weighted_initial_energy hbc hinit
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hrew : ∫ x in {x : E2 | r₀ ≤ ‖x‖},
          psi k₀ 0 x * energyDensity K (u 0) (timeDeriv u 0) x =
        ∫ x in {x : E2 | r₀ ≤ ‖x‖}, (1 + ‖x‖) * energyDensity K u₀ u₁ x :=
      setIntegral_congr_fun (measurableSet_le measurable_const continuous_norm.measurable)
        fun x _ ↦ by rw [psi_zero, hcauchy.initial_pos, hcauchy.initial_vel]
    have hle := setIntegral_le_integral (s := {x : E2 | r₀ ≤ ‖x‖}) hint_init (ae_of_all _ fun x ↦
      mul_nonneg (by linarith [norm_nonneg x]) (energyDensity_nonneg (hK1.nonneg x)))
    rw [hrew]
    exact le_mul_of_one_le_left (setIntegral_nonneg
      (measurableSet_le measurable_const continuous_norm.measurable) fun x _ ↦
        mul_nonneg (by linarith [norm_nonneg x]) (energyDensity_nonneg (hK1.nonneg x)))
      (by linarith) |>.trans (mul_le_mul_of_nonneg_left hle (by linarith))
  have hu := hcauchy.toSolution.contDiff
  have hvel1 := contDiff_uncurry_timeDeriv (n := 1) hu
  have hc0 : 0 < supWaveSpeed K := supWaveSpeed_pos hK1 hbc
  let R : ℝ := L + supWaveSpeed K * t
  have hsupp_v : ∀ s ∈ Icc 0 t, Function.support (timeDeriv u s) ⊆ closedBall 0 R := fun s hs ↦
    (support_timeDeriv_subset hbc hK1 hinit hcauchy hs.1).trans
      (closedBall_subset_closedBall (by nlinarith [hc0, hs.2]))
  have hsupp_e : ∀ s ∈ Icc 0 t,
      Function.support (fun x ↦ energyDensity K (u s) (timeDeriv u s) x) ⊆ closedBall 0 R :=
    fun s hs ↦ (support_energyDensity_subset hbc hK1 hinit hcauchy hs.1).trans
      (closedBall_subset_closedBall (by nlinarith [hc0, hs.2]))
  have he_cd : ContDiff ℝ 1 (Function.uncurry fun s x ↦
      energyDensity K (u s) (timeDeriv u s) x) := by
    rw [show (Function.uncurry fun s x ↦ energyDensity K (u s) (timeDeriv u s) x) =
        Function.uncurry fun s ↦ waveEnergyDensity K (u s) (timeDeriv u s)
      from funext fun p ↦ energyDensity_eq_waveEnergyDensity K (u p.1) (timeDeriv u p.1) p.2]
    exact contDiff_uncurry_waveEnergyDensity hK_cd hu
  let χ : E2 → ℝ := fun x ↦ Real.smoothTransition ((‖x‖ - r₀ / 2) / (r₀ / 4))
  let psiSmooth : ℝ → E2 → ℝ := fun s x ↦ χ x * psi k₀ s x
  have hψsm_cd : ContDiff ℝ 1 (Function.uncurry psiSmooth) := contDiff_smoothPsi (k₀ := k₀) hr₀
  let Φ_in : ℝ → E2 → ℝ := fun s x ↦ phi k₀ r₀ s * energyDensity K (u s) (timeDeriv u s) x
  let Φ_out : ℝ → E2 → ℝ := fun s x ↦ psiSmooth s x * energyDensity K (u s) (timeDeriv u s) x
  have hΦin_cd : ContDiff ℝ 1 (Function.uncurry Φ_in) :=
    ((contDiff_phi k₀ r₀).comp contDiff_fst).mul he_cd
  have hΦout_cd : ContDiff ℝ 1 (Function.uncurry Φ_out) := hψsm_cd.mul he_cd
  let Ωin : Set E2 := ball 0 r₀
  let Ωout : Set E2 := {x : E2 | r₀ < ‖x‖}
  let Fin_fn : ℝ → ℝ := fun s ↦ ∫ x in Ωin, Φ_in s x
  let Fout_fn : ℝ → ℝ := fun s ↦ ∫ x in Ωout, Φ_out s x
  have hFin_cont : ContinuousOn Fin_fn (Icc 0 t) :=
    continuousOn_setIntegral_Icc_of_support_subset Ωin hΦin_cd.continuous R fun s hs x hx ↦ by
      simp [Φ_in, Function.notMem_support.mp fun h ↦ hx (hsupp_e s hs h)]
  have hFout_cont : ContinuousOn Fout_fn (Icc 0 t) :=
    continuousOn_setIntegral_Icc_of_support_subset Ωout hΦout_cd.continuous R fun s hs x hx ↦ by
      simp [Φ_out, Function.notMem_support.mp fun h ↦ hx (hsupp_e s hs h)]
  have hχ_one : ∀ {x : E2}, r₀ < ‖x‖ → χ x = 1 := fun hx ↦ radialCutoff_one hr₀ (by linarith)
  have hderiv_nonpos : ∀ s ∈ Ioo 0 t,
      HasDerivAt (fun r ↦ Fin_fn r + Fout_fn r)
        ((∫ x in Ωin, deriv (fun r ↦ Φ_in r x) s) +
          ∫ x in Ωout, deriv (fun r ↦ Φ_out r x) s) s ∧
      (∫ x in Ωin, deriv (fun r ↦ Φ_in r x) s) +
        ∫ x in Ωout, deriv (fun r ↦ Φ_out r x) s ≤ 0 := fun s hs ↦ by
    have hs_cc := Ioo_subset_Icc_self hs
    have hnhds : Icc 0 t ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
    have hsupp_in : ∀ᶠ r in 𝓝 s, Function.support (Φ_in r) ⊆ closedBall 0 R := by
      filter_upwards [hnhds] with r hr x hx
      exact hsupp_e r hr (Function.mem_support.mpr (right_ne_zero_of_mul hx))
    have hsupp_out : ∀ᶠ r in 𝓝 s, Function.support (Φ_out r) ⊆ closedBall 0 R := by
      filter_upwards [hnhds] with r hr x hx
      exact hsupp_e r hr (Function.mem_support.mpr (right_ne_zero_of_mul hx))
    refine ⟨(hasDerivAt_setIntegral_of_support_subset Ωin hΦin_cd hsupp_in).add
      (hasDerivAt_setIntegral_of_support_subset Ωout hΦout_cd hsupp_out), ?_⟩
    let W₁ : E2 → E2 := fun y ↦ (phi k₀ r₀ s * timeDeriv u s y * K y) • ∇ (u s) y
    let W₂ : E2 → E2 := fun y ↦ (psi k₀ s y * timeDeriv u s y * K y) • ∇ (u s) y
    let Z : E2 → E2 := fun y ↦ ((χ y * psi k₀ s y) * timeDeriv u s y * K y) • ∇ (u s) y
    have hvel_cd := contDiff_slice hvel1 s
    have hgrad_cd := (contDiff_slice hu s).gradient_right (m := 1) (by norm_num)
    have hW₁_cd : ContDiff ℝ 1 W₁ := ((contDiff_const.mul hvel_cd).mul hK_cd).smul hgrad_cd
    have hZ_cd : ContDiff ℝ 1 Z :=
      (((contDiff_slice hψsm_cd s).mul hvel_cd).mul hK_cd).smul hgrad_cd
    have hint_in_L :=
      (integrable_timeDeriv_of_support_subset hΦin_cd hsupp_in).integrableOn (s := Ωin)
    have hint_out_L :=
      (integrable_timeDeriv_of_support_subset hΦout_cd hsupp_out).integrableOn (s := Ωout)
    have hint_W1 := (integrable_pointwiseDiv_of_support_subset hW₁_cd fun y hy ↦
      hsupp_v s hs_cc (Function.mem_support.mpr fun h ↦ hy (by simp [W₁, h]))).integrableOn
        (s := Ωin)
    have hint_W2 : IntegrableOn (pointwiseDiv W₂) Ωout := by
      have hint_Z := (integrable_pointwiseDiv_of_support_subset hZ_cd fun y hy ↦
        hsupp_v s hs_cc (Function.mem_support.mpr fun h ↦ hy (by simp [Z, h]))).integrableOn
          (s := Ωout)
      refine hint_Z.congr_fun (fun x hx ↦ ?_)
        (measurableSet_lt measurable_const continuous_norm.measurable)
      rw [pointwiseDiv_apply, pointwiseDiv_apply,
        (smoothFlux_eventuallyEq (K := K) (u := u) (k₀ := k₀) hr₀ (mem_ofPred_eq.mp hx)).fderiv_eq]
    have hd_e : ∀ x, HasDerivAt (fun r ↦ energyDensity K (u r) (timeDeriv u r) x)
        (timeDeriv (timeDeriv u) s x * timeDeriv u s x +
          K x * ⟪∇ (u s) x, ∇ (timeDeriv u s) x⟫_ℝ) s := fun x ↦ by
      simpa only [energyDensity_eq_waveEnergyDensity] using hasDerivAt_waveEnergyDensity_time hu s x
    have hle_in : ∀ x ∈ Ωin, deriv (fun r ↦ Φ_in r x) s ≤ pointwiseDiv W₁ x := fun x hx ↦ by
      have hd_in : deriv (fun r ↦ Φ_in r x) s =
          deriv (phi k₀ r₀) s * energyDensity K (u s) (timeDeriv u s) x +
            phi k₀ r₀ s * (timeDeriv (timeDeriv u) s x * timeDeriv u s x +
              K x * ⟪∇ (u s) x, ∇ (timeDeriv u s) x⟫_ℝ) :=
        ((hasDerivAt_phi k₀ r₀ s).congr_deriv (deriv_phi k₀ r₀ s).symm |>.mul (hd_e x)).deriv
      let η₁ : ℝ → E2 → ℝ := fun r _ ↦ phi k₀ r₀ r
      have hη₁_td : timeDeriv η₁ s x = deriv (phi k₀ r₀) s := by rw [timeDeriv_def]
      have hη₁_neg := deriv_phi_neg hk₀_pos r₀ s
      have hty := lemma2_2_of_timeDeriv hbc hcauchy isOpen_ball (η := η₁)
        ((contDiff_phi k₀ r₀).comp contDiff_fst).contDiffOn hs.1.le hx (hη₁_td ▸ hη₁_neg.ne)
      rw [hη₁_td, show ∇ (η₁ s) x = 0 by simp [η₁, gradient]] at hty
      have h3_nn : 0 ≤ (K x / (2 * (-deriv (phi k₀ r₀) s))) *
          ‖deriv (phi k₀ r₀) s • ∇ (u s) x - timeDeriv u s x • (0 : E2)‖ ^ 2 := by
        have := hK1.nonneg x; have := neg_pos.mpr hη₁_neg; positivity
      have h4_nn : 0 ≤ (1 / (2 * deriv (phi k₀ r₀) s)) * timeDeriv u s x ^ 2 *
          (K x * ‖(0 : E2)‖ ^ 2 - deriv (phi k₀ r₀) s ^ 2) := by
        have hne := hη₁_neg.ne
        rw [show (1 / (2 * deriv (phi k₀ r₀) s)) * timeDeriv u s x ^ 2 *
              (K x * ‖(0 : E2)‖ ^ 2 - deriv (phi k₀ r₀) s ^ 2) =
            (1 / 2 : ℝ) * timeDeriv u s x ^ 2 * (-deriv (phi k₀ r₀) s) by
          simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
            zero_sub]; field_simp [hne]]
        have := neg_pos.mpr hη₁_neg; positivity
      rw [hd_in]; change _ ≤ pointwiseDiv W₁ x; linarith
    have hle_out : ∀ x ∈ Ωout, deriv (fun r ↦ Φ_out r x) s ≤ pointwiseDiv W₂ x := fun x hx ↦ by
      have hχx : χ x = 1 := hχ_one (mem_ofPred_eq.mp hx)
      have hd_ψ : HasDerivAt (fun r ↦ psiSmooth r x) (timeDeriv (psi k₀) s x) s := by
        rw [show (fun r ↦ psiSmooth r x) = fun r ↦ psi k₀ r x from funext fun r ↦ by
          simp [psiSmooth, hχx], timeDeriv_psi]; exact hasDerivAt_psi_time k₀ s x
      have hd_out : deriv (fun r ↦ Φ_out r x) s =
          timeDeriv (psi k₀) s x * energyDensity K (u s) (timeDeriv u s) x +
            psi k₀ s x * (timeDeriv (timeDeriv u) s x * timeDeriv u s x +
              K x * ⟪∇ (u s) x, ∇ (timeDeriv u s) x⟫_ℝ) := by
        change deriv
          ((fun r ↦ psiSmooth r x) * fun r ↦ energyDensity K (u r) (timeDeriv u r) x) s = _
        rw [(hd_ψ.mul (hd_e x)).deriv]; simp [psiSmooth, hχx]
      have hψ_neg := timeDeriv_psi_neg hk₀_pos s x
      have hty := lemma2_2_of_timeDeriv hbc hcauchy (isOpen_lt continuous_const continuous_norm)
        (η := psi k₀) ((contDiffOn_psi_punctured k₀).mono (Set.prod_mono_right fun y hy ↦
          norm_pos_iff.mp (lt_trans hr₀ (mem_ofPred_eq.mp hy)))) hs.1.le hx hψ_neg.ne
      have heik : K x * ‖∇ (psi k₀ s) x‖ ^ 2 - timeDeriv (psi k₀) s x ^ 2 = 0 := by
        rw [(hasK3_iff K k₀ r₀).mp hK3 |>.2 x hx]
        exact eikonal_psi_eq_zero hk₀_pos s (norm_pos_iff.mp (lt_trans hr₀ (mem_ofPred_eq.mp hx)))
      have h3_nn : 0 ≤ (K x / (2 * (-timeDeriv (psi k₀) s x))) *
          ‖timeDeriv (psi k₀) s x • ∇ (u s) x - timeDeriv u s x • ∇ (psi k₀ s) x‖ ^ 2 := by
        have := hK1.nonneg x; have := neg_pos.mpr hψ_neg; positivity
      rw [heik, mul_zero, add_zero] at hty; rw [hd_out]; change _ ≤ pointwiseDiv W₂ x; linarith
    calc (∫ x in Ωin, deriv (fun r ↦ Φ_in r x) s) + ∫ x in Ωout, deriv (fun r ↦ Φ_out r x) s
        ≤ (∫ x in Ωin, pointwiseDiv W₁ x) + ∫ x in Ωout, pointwiseDiv W₂ x :=
          add_le_add (setIntegral_mono_on hint_in_L hint_W1 measurableSet_ball hle_in)
            (setIntegral_mono_on hint_out_L hint_W2
              (measurableSet_lt measurable_const continuous_norm.measurable) hle_out)
      _ = 0 := divergence_flux_cancellation hbc hK3 hcauchy (hsupp_v s hs_cc)
  have hmono_t : Fin_fn t + Fout_fn t ≤ Fin_fn 0 + Fout_fn 0 :=
    (antitoneOn_of_deriv_nonpos (f := fun r ↦ Fin_fn r + Fout_fn r)
      (convex_Icc 0 t) (hFin_cont.add hFout_cont)
      (by rw [interior_Icc]
          exact fun s hs ↦ (hderiv_nonpos s hs).1.differentiableAt.differentiableWithinAt)
      (by rw [interior_Icc]
          exact fun s hs ↦ by rw [(hderiv_nonpos s hs).1.deriv]; exact (hderiv_nonpos s hs).2))
      (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have hFin_t_nn : 0 ≤ Fin_fn t := setIntegral_nonneg measurableSet_ball fun x _ ↦
    mul_nonneg (phi_pos k₀ r₀ t).le (energyDensity_nonneg (hK1.nonneg x))
  have hLHS_eq : ∫ x in {x : E2 | r₀ ≤ ‖x‖},
        psi k₀ t x * energyDensity K (u t) (timeDeriv u t) x = Fout_fn t := by
    rw [← setIntegral_congr_set (sphere_ae_eq_Ioi_norm r₀)]
    refine setIntegral_congr_fun (measurableSet_lt measurable_const continuous_norm.measurable)
      fun x hx ↦ ?_
    simp only [Φ_out, psiSmooth, hχ_one (mem_ofPred_eq.mp hx), one_mul]
  have mk_int0 : ∀ {Φ : ℝ → E2 → ℝ}, ContDiff ℝ 1 (Function.uncurry Φ) →
      Function.support (Φ 0) ⊆ closedBall 0 R → Integrable (Φ 0) := fun hΦ hsp ↦
    (hΦ.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) hsp)
  have hRHS_in : Fin_fn 0 ≤ ∫ x in Ωin, (1 + r₀) * ((1 + ‖x‖) * energyDensity K u₀ u₁ x) := by
    refine setIntegral_mono_on (mk_int0 hΦin_cd fun x hx ↦ hsupp_e 0 (left_mem_Icc.mpr ht)
      (Function.mem_support.mpr (right_ne_zero_of_mul hx))).integrableOn
      (hint_init.const_mul (1 + r₀)).integrableOn measurableSet_ball fun x _ ↦ ?_
    simp only [Φ_in, phi_zero hr₀.le, hcauchy.initial_pos, hcauchy.initial_vel]
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (energyDensity_nonneg (hK1.nonneg x)) (by linarith [norm_nonneg x]))
      (by linarith)
  have hRHS_out : Fout_fn 0 ≤ ∫ x in Ωout, (1 + r₀) * ((1 + ‖x‖) * energyDensity K u₀ u₁ x) := by
    refine setIntegral_mono_on (mk_int0 hΦout_cd fun x hx ↦ hsupp_e 0 (left_mem_Icc.mpr ht)
      (Function.mem_support.mpr (right_ne_zero_of_mul hx))).integrableOn
      (hint_init.const_mul (1 + r₀)).integrableOn
      (measurableSet_lt measurable_const continuous_norm.measurable) fun x hx ↦ ?_
    simp only [Φ_out, psiSmooth, hχ_one (mem_ofPred_eq.mp hx), one_mul, psi_zero,
      hcauchy.initial_pos, hcauchy.initial_vel]
    exact le_mul_of_one_le_left
      (mul_nonneg (by linarith [norm_nonneg x]) (energyDensity_nonneg (hK1.nonneg x)))
      (by linarith)
  have hsum_eq : (∫ x in Ωin, (1 + r₀) * ((1 + ‖x‖) * energyDensity K u₀ u₁ x)) +
        ∫ x in Ωout, (1 + r₀) * ((1 + ‖x‖) * energyDensity K u₀ u₁ x) =
      (1 + r₀) * ∫ x, (1 + ‖x‖) * energyDensity K u₀ u₁ x := by
    have hcomp : Ωout =ᵐ[volume] Ωinᶜ := by
      rw [show Ωinᶜ = {x : E2 | r₀ ≤ ‖x‖} from by ext x; simp [Ωin]]
      exact sphere_ae_eq_Ioi_norm r₀
    rw [setIntegral_congr_set hcomp]; dsimp only [Ωin]
    rw [← setIntegral_union disjoint_compl_right measurableSet_ball.compl
        (hint_init.const_mul (1 + r₀)).integrableOn (hint_init.const_mul (1 + r₀)).integrableOn,
      union_compl_self, setIntegral_univ, integral_const_mul]
  rw [hLHS_eq]; linarith

/-- **Lemma 2.6** — global far-field weighted energy estimate with constant
`C = 1 + r₀ > 0` independent of `L, u₀, u₁, u, t`. -/
theorem lemma2_6_weighted_energy {K : E2 → ℝ} {k_m k₀ r₀ : ℝ}
    (hbc : IsBC1 K) (hK1 : HasK1 K k_m) (hK3 : HasK3 K k₀ r₀) :
    ∃ C > 0, ∀ {L : ℝ} {u₀ u₁ : E2 → ℝ} {u : ℝ → E2 → ℝ},
      HasInitialData L u₀ u₁ → IsClassicalWaveCauchy K u₀ u₁ u → ∀ t, 0 ≤ t →
        ∫ x in {x : E2 | r₀ ≤ ‖x‖},
            psi k₀ t x * energyDensity K (u t) (timeDeriv u t) x ≤
          C * ∫ x, (1 + ‖x‖) * energyDensity K u₀ u₁ x :=
  ⟨1 + r₀, by linarith [(hasK3_iff K k₀ r₀).mp hK3 |>.1], fun hinit hcauchy t ht ↦
    lemma2_6_weighted_energy_explicit hbc hK1 hK3 hinit hcauchy ht⟩

end WeightedEnergy

end Papers.arxiv_2509_13640

end
