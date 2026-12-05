module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Tauchnitz, "Optimal control problems
   with free right end point", arXiv:2503.07134, https://arxiv.org/abs/2503.07134. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.07134/README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import Papers.arxiv_2503_07134.HalfLineSpaces
public import Papers.arxiv_2503_07134.PiecewiseSpaces
public import Papers.arxiv_2503_07134.VolterraControlDefs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_07134.LinearIntegralEquations
import Papers.arxiv_2503_07134.VolterraStieltjes

/-!
# Volterra Integral Optimal Control: State Gradients and Needle Controls

This module formalizes the spatial gradients of the Stieltjes and continuous-adjoint Volterra
Pontryagin functions (`H^ℐ`, `H₀^ℐ`) under strip regularity `𝒜^ℐ_Lip`, the Stieltjes-operator
representation of `-∇_x H^ℐ`, and elementary needle variation controls (`volterraNeedleControl`)
for Section 5 (`5-2-PMP.tex`, `5-4-Beweis.tex`) of Nico Tauchnitz's monograph *Optimal control
problems with free right end point* (`arXiv:2503.07134v1`) under standard Lean axioms.

## Main declarations

* `hasGradientAt_volterraPontryagin`, `gradient_volterraPontryagin`: state Fréchet gradient of
  `volterraPontryagin` on `[t₀, t₁)` for `p ∈ PC₁([t₀, t₁), E)`.
* `hasGradientAt_volterraContinuousPontryagin`, `gradient_volterraContinuousPontryagin`: state
  Fréchet gradient of `volterraContinuousPontryagin` on `[t₀, t₁]` for `p₀ ∈ PC₁([t₀, t₁], E)`.
* `neg_gradient_volterraPontryagin_eq_stieltjes`: Stieltjes-operator representation of
  `-∇_x H^ℐ(t, x_*(t), u, p)`.
* `volterraNeedleControl`, `volterraNeedleControl_def`, `volterraNeedleControl_of_mem`,
  `volterraNeedleControl_of_notMem`, `isPiecewiseContinuousOn_volterraNeedleControl`,
  `mapsTo_volterraNeedleControl`: elementary needle controls and piecewise continuity.

## Source correspondence

* `5-2-PMP.tex` (lines 1–68): `hasGradientAt_volterraPontryagin`, `gradient_volterraPontryagin`,
  `hasGradientAt_volterraContinuousPontryagin`, `gradient_volterraContinuousPontryagin`.
* `5-4-Beweis.tex` (lines 1–32): `neg_gradient_volterraPontryagin_eq_stieltjes`,
  `volterraNeedleControl`.

## Formalization notes

None.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2503_07134

/-! ### Strip Regularity Helpers and State Gradients of `H^ℐ` and `H₀^ℐ` -/

section StripHelpersAndGradients

private lemma tube_uniform_osc_on_compact {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {a b : ℝ} (hab : a ≤ b) {V : Set E} (hV : IsOpen V)
    {Ψ : ℝ → E → F} (hΨ : ContinuousOn (fun p : ℝ × E ↦ Ψ p.1 p.2) (Icc a b ×ˢ V))
    {x₀ : E} (hx₀ : x₀ ∈ V) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, Metric.ball x₀ δ ⊆ V ∧
      ∀ τ ∈ Icc a b, ∀ z ∈ Metric.ball x₀ δ, ‖Ψ τ z - Ψ τ x₀‖ < ε := by
  classical
  have hcont_at : ∀ τ ∈ Icc a b, ∃ r > 0,
      ∀ τ' ∈ Icc a b, ∀ z ∈ V, |τ' - τ| < r → ‖z - x₀‖ < r → ‖Ψ τ' z - Ψ τ x₀‖ < ε / 2 := by
    intro τ hτ
    obtain ⟨r, hr0, hr⟩ := Metric.continuousWithinAt_iff.mp
      (hΨ (τ, x₀) ⟨hτ, hx₀⟩) (ε / 2) (half_pos hε)
    refine ⟨r, hr0, fun τ' hτ' z hz hτ_d hz_d ↦ ?_⟩
    rw [← dist_eq_norm]
    have hmem : (τ', z) ∈ Icc a b ×ˢ V := ⟨hτ', hz⟩
    have hdist : dist (τ', z) (τ, x₀) < r := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by rwa [Real.dist_eq], by rwa [dist_eq_norm]⟩
    exact hr hmem hdist
  choose r hr0 hr using hcont_at
  have hcov : Icc a b ⊆ ⋃ τ : Icc a b, Metric.ball τ.1 (r τ.1 τ.2) := fun τ hτ ↦
    mem_iUnion.mpr ⟨⟨τ, hτ⟩, Metric.mem_ball_self (hr0 τ hτ)⟩
  obtain ⟨F, hF_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun τ : Icc a b ↦ Metric.ball τ.1 (r τ.1 τ.2)) (fun _ ↦ isOpen_ball) hcov
  have hF_ne : F.Nonempty := by
    obtain ⟨p, hp⟩ := mem_iUnion.mp (hF_cov (left_mem_Icc.mpr hab))
    exact ⟨p, (mem_iUnion.mp hp).1⟩
  obtain ⟨δ_V, hδ_V, hball_V⟩ := Metric.isOpen_iff.mp hV x₀ hx₀
  let r_min : ℝ := F.inf' hF_ne fun p ↦ r p.1 p.2
  have hr_min : 0 < r_min := (Finset.lt_inf'_iff hF_ne).mpr fun p _ ↦ hr0 p.1 p.2
  refine ⟨min δ_V r_min, lt_min hδ_V hr_min,
    fun z hz ↦ hball_V ((Metric.mem_ball.mp hz).trans_le (min_le_left _ _)),
    fun τ hτ z hz ↦ ?_⟩
  obtain ⟨p, hp⟩ := mem_iUnion.mp (hF_cov hτ)
  obtain ⟨hpF, hp_ball⟩ := mem_iUnion.mp hp
  have hp_d : |τ - p.1| < r p.1 p.2 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hp_ball
  have hz_V : z ∈ V := hball_V ((Metric.mem_ball.mp hz).trans_le (min_le_left _ _))
  have hz_r : ‖z - x₀‖ < r p.1 p.2 := by
    rw [← dist_eq_norm]
    exact (Metric.mem_ball.mp hz).trans_le ((min_le_right _ _).trans (Finset.inf'_le _ hpF))
  have h1 := hr p.1 p.2 τ hτ z hz_V hp_d hz_r
  have h2 := hr p.1 p.2 τ hτ x₀ hx₀ hp_d (by simpa using hr0 p.1 p.2)
  calc ‖Ψ τ z - Ψ τ x₀‖ = ‖(Ψ τ z - Ψ p.1 x₀) - (Ψ τ x₀ - Ψ p.1 x₀)‖ := by congr 1; abel
    _ ≤ ‖Ψ τ z - Ψ p.1 x₀‖ + ‖Ψ τ x₀ - Ψ p.1 x₀‖ := norm_sub_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

private lemma intervalIntegrable_adjoint_pwDeriv {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace X]
    {P : VolterraControlProblem E X} {x_star q : ℝ → E} {γ t : ℝ} {x₀ : E} {u : X}
    (ht01 : P.t₀ < P.t₁) (hreg : P.IsLipRegularWith x_star γ) (ht : t ∈ Icc P.t₀ P.t₁)
    (hx₀ : ‖x₀ - x_star t‖ < γ) (hq : IsPiecewiseContinuousOn q P.t₀ P.t₁) :
    IntervalIntegrable (fun τ ↦ ContinuousLinearMap.adjoint
      (fderiv ℝ (fun y ↦ P.φ τ t y u) x₀) (q τ)) volume t P.t₁ := by
  rw [VolterraControlProblem.isLipRegularWith_iff] at hreg
  obtain ⟨_, _, _, _, _, hφx_cont, _⟩ := hreg
  have hcont_φx : ContinuousOn
      (fun τ ↦ ContinuousLinearMap.adjoint (fderiv ℝ (fun y ↦ P.φ τ t y u) x₀))
      (Icc P.t₀ P.t₁) := by
    have hmap : ContinuousOn (fun τ : ℝ ↦ (τ, t, x₀, u)) (Icc P.t₀ P.t₁) :=
      continuous_id.continuousOn.prodMk (continuousOn_const.prodMk continuousOn_const)
    have hcomp := hφx_cont.comp hmap fun τ hτ ↦ ⟨hτ, ht, hx₀⟩
    exact ContinuousLinearMap.adjoint.continuous.comp_continuousOn hcomp
  have hpc : IsPiecewiseContinuousOn (fun τ ↦ ContinuousLinearMap.adjoint
      (fderiv ℝ (fun y ↦ P.φ τ t y u) x₀) (q τ)) P.t₀ P.t₁ :=
    (isPiecewiseContinuousOn_of_continuousOn hcont_φx).clm_apply hq
  exact (hpc.intervalIntegrable ht01.le).mono_set
    (uIcc_subset_uIcc (uIcc_of_le ht01.le ▸ ht) (uIcc_of_le ht01.le ▸ right_mem_Icc.mpr ht01.le))

private lemma hasGradientAt_integral_inner_phi {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace X]
    {P : VolterraControlProblem E X} {x_star q : ℝ → E} {γ t : ℝ} {x₀ : E} {u : X}
    (ht01 : P.t₀ < P.t₁) (hreg : P.IsLipRegularWith x_star γ) (ht : t ∈ Icc P.t₀ P.t₁)
    (hx₀ : ‖x₀ - x_star t‖ < γ) (hq : IsPiecewiseContinuousOn q P.t₀ P.t₁) :
    HasGradientAt (fun y ↦ ∫ τ in t..P.t₁, ⟪P.φ τ t y u, q τ⟫_ℝ)
      (∫ τ in t..P.t₁,
        ContinuousLinearMap.adjoint (fderiv ℝ (fun y ↦ P.φ τ t y u) x₀) (q τ)) x₀ := by
  have hreg' := (VolterraControlProblem.isLipRegularWith_iff P x_star γ).mp hreg
  obtain ⟨_, _, hφ_cont, hdiff, _, hφx_cont, _⟩ := hreg'
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero,
    Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨Mq₀, hMq₀⟩ := hq.bddAbove_norm
  let Mq : ℝ := max Mq₀ 1
  have hMq_pos : 0 < Mq := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMq_bd : ∀ τ ∈ Icc P.t₀ P.t₁, ‖q τ‖ ≤ Mq := fun τ hτ ↦
    (hMq₀ ⟨τ, hτ, rfl⟩).trans (le_max_left _ _)
  have hlen_pos : 0 < P.t₁ - t + 1 := by linarith [ht.2]
  let ε₁ : ℝ := ε / (Mq * (P.t₁ - t + 1))
  have hε₁ : 0 < ε₁ := div_pos hε (mul_pos hMq_pos hlen_pos)
  have hΨ_cont : ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (fun y ↦ P.φ p.1 t y u) p.2)
      (Icc P.t₀ P.t₁ ×ˢ Metric.ball (x_star t) γ) := by
    refine hφx_cont.comp
      (continuous_fst.continuousOn.prodMk (continuousOn_const.prodMk
        (continuous_snd.continuousOn.prodMk continuousOn_const)))
      fun (p : ℝ × E) hp ↦ ⟨hp.1, ht, ?_⟩
    simpa [Metric.mem_ball, dist_eq_norm] using hp.2
  obtain ⟨δ, hδ, hball_sub, hosc⟩ := tube_uniform_osc_on_compact
    (V := Metric.ball (x_star t) γ) (Ψ := fun τ y ↦ fderiv ℝ (fun z ↦ P.φ τ t z u) y)
    ht01.le Metric.isOpen_ball hΨ_cont (Metric.mem_ball.mpr (by rwa [dist_eq_norm])) hε₁
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : E) hδ) fun h hh ↦ ?_
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hx₀h : x₀ + h ∈ Metric.ball (x_star t) γ :=
    hball_sub (Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hh))
  have hint_fn : ∀ y ∈ Metric.ball (x_star t) γ,
      IntervalIntegrable (fun τ ↦ ⟪P.φ τ t y u, q τ⟫_ℝ) volume t P.t₁ := by
    intro y hy
    have hmap_y : ContinuousOn (fun τ : ℝ ↦ (τ, t, y, u)) (Icc P.t₀ P.t₁) :=
      continuous_id.continuousOn.prodMk
        (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_const))
    have hcont_φy : ContinuousOn (fun τ ↦ P.φ τ t y u) (Icc P.t₀ P.t₁) :=
      hφ_cont.comp hmap_y fun τ hτ ↦ ⟨hτ, ht, by simpa [Metric.mem_ball, dist_eq_norm] using hy⟩
    have hpc_y : IsPiecewiseContinuousOn (fun τ ↦ ⟪P.φ τ t y u, q τ⟫_ℝ) P.t₀ P.t₁ :=
      (isPiecewiseContinuousOn_of_continuousOn
        ((innerSL ℝ (E := E)).continuous.comp_continuousOn hcont_φy)).clm_apply hq
    exact (hpc_y.intervalIntegrable ht01.le).mono_set
      (uIcc_subset_uIcc (uIcc_of_le ht01.le ▸ ht) (uIcc_of_le ht01.le ▸ right_mem_Icc.mpr ht01.le))
  have hint_g : IntervalIntegrable (fun τ ↦ ContinuousLinearMap.adjoint
      (fderiv ℝ (fun y ↦ P.φ τ t y u) x₀) (q τ)) volume t P.t₁ :=
    intervalIntegrable_adjoint_pwDeriv ht01 hreg ht hx₀ hq
  let Lh : E →L[ℝ] ℝ := InnerProductSpace.toDual ℝ E h
  have hdual_eq : (InnerProductSpace.toDual ℝ E
      (∫ τ in t..P.t₁, ContinuousLinearMap.adjoint (fderiv ℝ (fun y ↦ P.φ τ t y u) x₀) (q τ)))
      h = ∫ τ in t..P.t₁, ⟪fderiv ℝ (fun y ↦ P.φ τ t y u) x₀ h, q τ⟫_ℝ := by
    rw [InnerProductSpace.toDual_apply_apply, real_inner_comm,
      ← InnerProductSpace.toDual_apply_apply (x := h)]
    change Lh (∫ τ in t..P.t₁,
        ContinuousLinearMap.adjoint (fderiv ℝ (fun y ↦ P.φ τ t y u) x₀) (q τ)) = _
    rw [← Lh.intervalIntegral_comp_comm hint_g]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    dsimp [Lh]
    exact ContinuousLinearMap.adjoint_inner_right _ _ _
  rw [hdual_eq]
  have hint_lin_lh : IntervalIntegrable (fun τ ↦ Lh (ContinuousLinearMap.adjoint
      (fderiv ℝ (fun y ↦ P.φ τ t y u) x₀) (q τ))) volume t P.t₁ :=
    ⟨Lh.integrable_comp hint_g.1, Lh.integrable_comp hint_g.2⟩
  have hint_lin : IntervalIntegrable
      (fun τ ↦ ⟪fderiv ℝ (fun y ↦ P.φ τ t y u) x₀ h, q τ⟫_ℝ) volume t P.t₁ := by
    refine hint_lin_lh.congr fun τ _ ↦ ?_
    dsimp [Lh]
    exact ContinuousLinearMap.adjoint_inner_right _ _ _
  rw [← intervalIntegral.integral_sub (hint_fn (x₀ + h) hx₀h)
    (hint_fn x₀ (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))),
    ← intervalIntegral.integral_sub
      ((hint_fn (x₀ + h) hx₀h).sub (hint_fn x₀ (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))))
      hint_lin]
  have hbound : ‖∫ τ in t..P.t₁, (⟪P.φ τ t (x₀ + h) u, q τ⟫_ℝ - ⟪P.φ τ t x₀ u, q τ⟫_ℝ -
      ⟪fderiv ℝ (fun y ↦ P.φ τ t y u) x₀ h, q τ⟫_ℝ)‖ ≤ (ε₁ * Mq * ‖h‖) * |P.t₁ - t| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
    rw [uIoc_of_le ht.2] at hτ
    have hτ_cc : τ ∈ Icc P.t₀ P.t₁ := ⟨ht.1.trans hτ.1.le, hτ.2⟩
    have hmvt : ‖P.φ τ t (x₀ + h) u - P.φ τ t x₀ u -
        fderiv ℝ (fun y ↦ P.φ τ t y u) x₀ h‖ ≤ ε₁ * ‖h‖ := by
      have hm : ‖P.φ τ t (x₀ + h) u - P.φ τ t x₀ u -
          (fderiv ℝ (fun y ↦ P.φ τ t y u) x₀) ((x₀ + h) - x₀)‖ ≤ ε₁ * ‖(x₀ + h) - x₀‖ :=
        (convex_ball x₀ δ).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
          (f := fun y ↦ P.φ τ t y u) (φ := fderiv ℝ (fun y ↦ P.φ τ t y u) x₀) (C := ε₁)
          (fun z hz ↦ (hdiff t ht z
            (by simpa [Metric.mem_ball, dist_eq_norm] using hball_sub hz) u).2 τ hτ_cc)
          (fun z hz ↦ (hosc τ hτ_cc z hz).le)
          (Metric.mem_ball_self hδ) (Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hh))
      simpa [add_sub_cancel_left] using hm
    have hinner_eq : ⟪P.φ τ t (x₀ + h) u, q τ⟫_ℝ - ⟪P.φ τ t x₀ u, q τ⟫_ℝ -
        ⟪fderiv ℝ (fun y ↦ P.φ τ t y u) x₀ h, q τ⟫_ℝ =
        ⟪P.φ τ t (x₀ + h) u - P.φ τ t x₀ u - fderiv ℝ (fun y ↦ P.φ τ t y u) x₀ h, q τ⟫_ℝ := by
      rw [inner_sub_left, inner_sub_left]
    rw [hinner_eq, Real.norm_eq_abs]
    calc |⟪P.φ τ t (x₀ + h) u - P.φ τ t x₀ u - fderiv ℝ (fun y ↦ P.φ τ t y u) x₀ h, q τ⟫_ℝ|
        ≤ ‖P.φ τ t (x₀ + h) u - P.φ τ t x₀ u - fderiv ℝ (fun y ↦ P.φ τ t y u) x₀ h‖ *
            ‖q τ‖ := abs_real_inner_le_norm _ _
      _ ≤ (ε₁ * ‖h‖) * Mq := mul_le_mul hmvt (hMq_bd τ hτ_cc) (norm_nonneg _) (by positivity)
      _ = ε₁ * Mq * ‖h‖ := by ring
  refine hbound.trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]
  have hle_t : P.t₁ - t ≤ P.t₁ - t + 1 := le_add_of_nonneg_right zero_le_one
  calc (ε₁ * Mq * ‖h‖) * (P.t₁ - t)
      ≤ (ε₁ * Mq * ‖h‖) * (P.t₁ - t + 1) := mul_le_mul_of_nonneg_left hle_t (by positivity)
    _ = (ε₁ * Mq * (P.t₁ - t + 1)) * ‖h‖ := by ring
    _ = ε * ‖h‖ := by dsimp [ε₁]; field_simp [hMq_pos.ne', hlen_pos.ne']

private lemma hasGradientAt_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {f' x₀ : E} (hf : HasGradientAt f f' x₀) :
    HasGradientAt (fun y ↦ -f y) (-f') x₀ := by
  rw [hasGradientAt_iff_hasFDerivAt, map_neg]
  exact (hasGradientAt_iff_hasFDerivAt.mp hf).neg

private lemma hasGradientAt_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {f' g' x₀ : E}
    (hf : HasGradientAt f f' x₀) (hg : HasGradientAt g g' x₀) :
    HasGradientAt (fun y ↦ f y + g y) (f' + g') x₀ := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact (hasGradientAt_iff_hasFDerivAt.mp hf).add (hasGradientAt_iff_hasFDerivAt.mp hg)

private lemma hasGradientAt_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {f' g' x₀ : E}
    (hf : HasGradientAt f f' x₀) (hg : HasGradientAt g g' x₀) :
    HasGradientAt (fun y ↦ f y - g y) (f' - g') x₀ := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sub]
  exact (hasGradientAt_iff_hasFDerivAt.mp hf).sub (hasGradientAt_iff_hasFDerivAt.mp hg)

private lemma hasGradientAt_inner_const_of_differentiableAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {g : E → E} {x₀ w : E}
    (hg : DifferentiableAt ℝ g x₀) :
    HasGradientAt (fun y ↦ ⟪g y, w⟫_ℝ) (ContinuousLinearMap.adjoint (fderiv ℝ g x₀) w) x₀ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomp := (InnerProductSpace.toDual ℝ E w).hasFDerivAt.comp x₀ hg.hasFDerivAt
  have hfun : (⇑(InnerProductSpace.toDual ℝ E w) ∘ g) = fun y ↦ ⟪g y, w⟫_ℝ := by
    ext y
    dsimp [Function.comp]
    exact real_inner_comm _ _
  have hderiv : (InnerProductSpace.toDual ℝ E)
      (ContinuousLinearMap.adjoint (fderiv ℝ g x₀) w) =
      (InnerProductSpace.toDual ℝ E w).comp (fderiv ℝ g x₀) := by
    ext v
    rw [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
      InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left]
  rw [← hfun, hderiv]
  exact hcomp

/-- **State gradient of `volterraPontryagin P · u p`**: for `p ∈ PC₁([t₀, t₁), E)`,
`t ∈ [t₀, t₁)`, and `‖x₀ - x_*(t)‖ < γ`, `y ↦ volterraPontryagin P t y u p` has gradient
`-∫_{t}^{t₁} φ_x^T(τ, t, x₀, u) ṗ(τ) dτ - φ_x^T(t₁, t, x₀, u)(p(t₁) - p(t₁⁻)) - ∇_x f(t, x₀, u)`.
-/
theorem hasGradientAt_volterraPontryagin {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace X]
    {P : VolterraControlProblem E X} {x_star p : ℝ → E} {γ t : ℝ} {x₀ : E} {u : X}
    (ht01 : P.t₀ < P.t₁) (hreg : P.IsLipRegularWith x_star γ)
    (hp : IsPiecewiseC1HalfOpen p P.t₀ P.t₁) (ht : t ∈ Ico P.t₀ P.t₁)
    (hx₀ : ‖x₀ - x_star t‖ < γ) :
    HasGradientAt (fun y ↦ volterraPontryagin P t y u p)
      (-(∫ τ in t..P.t₁,
          ContinuousLinearMap.adjoint (fderiv ℝ (fun y ↦ P.φ τ t y u) x₀) (pwDeriv p P.t₁ τ)) -
        ContinuousLinearMap.adjoint (fderiv ℝ (fun y ↦ P.φ P.t₁ t y u) x₀)
          (p P.t₁ - Function.leftLim p P.t₁) -
        gradient (fun y ↦ P.f t y u) x₀) x₀ := by
  obtain ⟨_, _, hφ_cont, hdiff, _, _, _⟩ :=
    (VolterraControlProblem.isLipRegularWith_iff P x_star γ).mp hreg
  have ⟨g₀, hg₀, hpeq⟩ := hp
  let q : ℝ → E := pwDeriv g₀ P.t₁
  have hq_pc : IsPiecewiseContinuousOn q P.t₀ P.t₁ := isPiecewiseContinuousOn_pwDeriv hg₀ ht01.le
  have h1 := hasGradientAt_integral_inner_phi (u := u) ht01 hreg (Ico_subset_Icc_self ht) hx₀ hq_pc
  have h2 := hasGradientAt_inner_const_of_differentiableAt (w := p P.t₁ - Function.leftLim p P.t₁)
    ((hdiff t (Ico_subset_Icc_self ht) x₀ hx₀ u).2 P.t₁ (right_mem_Icc.mpr ht01.le))
  have h3 : HasGradientAt (fun y ↦ P.f t y u) (gradient (fun y ↦ P.f t y u) x₀) x₀ :=
    (hdiff t (Ico_subset_Icc_self ht) x₀ hx₀ u).1.hasGradientAt
  have hcomb := hasGradientAt_sub (hasGradientAt_sub (hasGradientAt_neg h1) h2) h3
  have hae : ∀ᵐ τ ∂volume, τ ∈ uIoc t P.t₁ → pwDeriv p P.t₁ τ = q τ := by
    have h0 := IsPiecewiseC1HalfOpen.pwDeriv_ae_eq hpeq
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at h0
    filter_upwards [h0] with τ hτ hmem
    rw [uIoc_of_le ht.2.le] at hmem
    exact hτ ⟨ht.1.trans_lt hmem.1, hmem.2⟩
  have hint_q : ∫ τ in t..P.t₁,
      ContinuousLinearMap.adjoint (fderiv ℝ (fun y ↦ P.φ τ t y u) x₀) (q τ) =
      ∫ τ in t..P.t₁, ContinuousLinearMap.adjoint (fderiv ℝ (fun y ↦ P.φ τ t y u) x₀)
        (pwDeriv p P.t₁ τ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae] with τ hτ hmem
    rw [hτ hmem]
  rw [hint_q] at hcomb
  refine hcomb.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds x₀ (sub_pos.mpr hx₀)] with y hy
  have hy_lt : ‖y - x_star t‖ < γ := by
    have h1 : ‖y - x₀‖ < γ - ‖x₀ - x_star t‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    calc ‖y - x_star t‖ = ‖(y - x₀) + (x₀ - x_star t)‖ := by congr 1; abel
      _ ≤ ‖y - x₀‖ + ‖x₀ - x_star t‖ := norm_add_le _ _
      _ < γ := by linarith
  have hmap_y : ContinuousOn (fun τ : ℝ ↦ (τ, t, y, u)) (Icc P.t₀ P.t₁) :=
    continuous_id.continuousOn.prodMk
      (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_const))
  have hφy : ContinuousOn (fun τ ↦ P.φ τ t y u) (Icc P.t₀ P.t₁) :=
    hφ_cont.comp hmap_y fun τ hτ ↦ ⟨hτ, Ico_subset_Icc_self ht, hy_lt⟩
  rw [volterraPontryagin_eq_integral_pwDeriv ht01 hp (Ico_subset_Icc_self ht) hφy, ite_eq_left ht.2]
  have hint_pq : ∫ τ in t..P.t₁, ⟪P.φ τ t y u, pwDeriv p P.t₁ τ⟫_ℝ =
      ∫ τ in t..P.t₁, ⟪P.φ τ t y u, q τ⟫_ℝ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae] with τ hτ hmem
    rw [hτ hmem]
  rw [hint_pq]

/-- Explicit gradient formula for `volterraPontryagin P t · u p` on `[t₀, t₁)`. -/
theorem gradient_volterraPontryagin {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace X] {P : VolterraControlProblem E X}
    {x_star p : ℝ → E} {γ t : ℝ} {x₀ : E} {u : X} (ht01 : P.t₀ < P.t₁)
    (hreg : P.IsLipRegularWith x_star γ) (hp : IsPiecewiseC1HalfOpen p P.t₀ P.t₁)
    (ht : t ∈ Ico P.t₀ P.t₁) (hx₀ : ‖x₀ - x_star t‖ < γ) :
    gradient (fun y ↦ volterraPontryagin P t y u p) x₀ =
      -(∫ τ in t..P.t₁,
          ContinuousLinearMap.adjoint (fderiv ℝ (fun y ↦ P.φ τ t y u) x₀) (pwDeriv p P.t₁ τ)) -
        ContinuousLinearMap.adjoint (fderiv ℝ (fun y ↦ P.φ P.t₁ t y u) x₀)
          (p P.t₁ - Function.leftLim p P.t₁) -
        gradient (fun y ↦ P.f t y u) x₀ :=
  (hasGradientAt_volterraPontryagin ht01 hreg hp ht hx₀).gradient

/-- **State gradient of `volterraContinuousPontryagin P · u p`**: for `p ∈ PC₁([t₀, t₁], E)`,
`t ∈ [t₀, t₁]`, and `‖x₀ - x_*(t)‖ < γ`, `y ↦ volterraContinuousPontryagin P t y u p` has
gradient `-∫_{t}^{t₁} φ_x^T(τ, t, x₀, u) ṗ(τ) dτ + φ_x^T(t₁, t, x₀, u) p(t₁) - ∇_x f(t, x₀, u)`.
-/
theorem hasGradientAt_volterraContinuousPontryagin {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace X]
    {P : VolterraControlProblem E X} {x_star p : ℝ → E} {γ t : ℝ} {x₀ : E} {u : X}
    (ht01 : P.t₀ < P.t₁) (hreg : P.IsLipRegularWith x_star γ)
    (hp : TauCeti.IsPiecewiseC1On p P.t₀ P.t₁) (ht : t ∈ Icc P.t₀ P.t₁)
    (hx₀ : ‖x₀ - x_star t‖ < γ) :
    HasGradientAt (fun y ↦ volterraContinuousPontryagin P t y u p)
      (-(∫ τ in t..P.t₁,
          ContinuousLinearMap.adjoint (fderiv ℝ (fun y ↦ P.φ τ t y u) x₀) (pwDeriv p P.t₁ τ)) +
        ContinuousLinearMap.adjoint (fderiv ℝ (fun y ↦ P.φ P.t₁ t y u) x₀) (p P.t₁) -
        gradient (fun y ↦ P.f t y u) x₀) x₀ := by
  obtain ⟨_, _, _, hdiff, _, _, _⟩ :=
    (VolterraControlProblem.isLipRegularWith_iff P x_star γ).mp hreg
  have hq_pc : IsPiecewiseContinuousOn (pwDeriv p P.t₁) P.t₀ P.t₁ :=
    isPiecewiseContinuousOn_pwDeriv hp ht01.le
  have h1 := hasGradientAt_integral_inner_phi (u := u) ht01 hreg ht hx₀ hq_pc
  have h2 := hasGradientAt_inner_const_of_differentiableAt (w := p P.t₁)
    ((hdiff t ht x₀ hx₀ u).2 P.t₁ (right_mem_Icc.mpr ht01.le))
  have h3 : HasGradientAt (fun y ↦ P.f t y u) (gradient (fun y ↦ P.f t y u) x₀) x₀ :=
    (hdiff t ht x₀ hx₀ u).1.hasGradientAt
  have hcomb := hasGradientAt_sub (hasGradientAt_add (hasGradientAt_neg h1) h2) h3
  simpa only [volterraContinuousPontryagin_apply] using hcomb

/-- Explicit gradient formula for `volterraContinuousPontryagin P t · u p` on `[t₀, t₁]`. -/
theorem gradient_volterraContinuousPontryagin {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace X]
    {P : VolterraControlProblem E X} {x_star p : ℝ → E} {γ t : ℝ} {x₀ : E} {u : X}
    (ht01 : P.t₀ < P.t₁) (hreg : P.IsLipRegularWith x_star γ)
    (hp : TauCeti.IsPiecewiseC1On p P.t₀ P.t₁) (ht : t ∈ Icc P.t₀ P.t₁)
    (hx₀ : ‖x₀ - x_star t‖ < γ) :
    gradient (fun y ↦ volterraContinuousPontryagin P t y u p) x₀ =
      -(∫ τ in t..P.t₁,
          ContinuousLinearMap.adjoint (fderiv ℝ (fun y ↦ P.φ τ t y u) x₀) (pwDeriv p P.t₁ τ)) +
        ContinuousLinearMap.adjoint (fderiv ℝ (fun y ↦ P.φ P.t₁ t y u) x₀) (p P.t₁) -
        gradient (fun y ↦ P.f t y u) x₀ :=
  (hasGradientAt_volterraContinuousPontryagin ht01 hreg hp ht hx₀).gradient

/-- Stieltjes-operator representation of `-gradient (volterraPontryagin P t · (u_star t) p)` at
`x_star t` for `t ∈ [t₀, t₁)`. -/
theorem neg_gradient_volterraPontryagin_eq_stieltjes {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace X]
    {P : VolterraControlProblem E X} {x_star p : ℝ → E} {γ t : ℝ} {u : X}
    (ht01 : P.t₀ < P.t₁) (hreg : P.IsLipRegularWith x_star γ)
    (hp : IsPiecewiseC1HalfOpen p P.t₀ P.t₁) (ht : t ∈ Ico P.t₀ P.t₁) :
    -gradient (fun y ↦ volterraPontryagin P t y u p) (x_star t) =
      (∫ᵛ τ in Ioc t P.t₁,
        ContinuousLinearMap.adjoint (fderiv ℝ (fun y ↦ P.φ τ t y u) (x_star t))
          ∂[ContinuousLinearMap.id ℝ (E →L[ℝ] E); volterraStieltjesMeasure p P.t₀ P.t₁]) +
        gradient (fun y ↦ P.f t y u) (x_star t) := by
  obtain ⟨hγ, _, _, _, _, hφx_cont, _⟩ :=
    (VolterraControlProblem.isLipRegularWith_iff P x_star γ).mp hreg
  have hx_t : ‖x_star t - x_star t‖ < γ := by simpa using hγ
  have hcont_L : ContinuousOn
      (fun τ ↦ ContinuousLinearMap.adjoint (fderiv ℝ (fun y ↦ P.φ τ t y u) (x_star t)))
      (Icc P.t₀ P.t₁) := by
    have hmap : ContinuousOn (fun τ : ℝ ↦ (τ, t, x_star t, u)) (Icc P.t₀ P.t₁) :=
      continuous_id.continuousOn.prodMk (continuousOn_const.prodMk continuousOn_const)
    exact ContinuousLinearMap.adjoint.continuous.comp_continuousOn
      (hφx_cont.comp hmap fun τ hτ ↦ ⟨hτ, Ico_subset_Icc_self ht, hx_t⟩)
  rw [gradient_volterraPontryagin ht01 hreg hp ht hx_t,
    volterraStieltjesMeasure_eq_of_isPiecewiseC1HalfOpen hp ht01.le,
    stieltjes_clm_Ioc_eq (isPiecewiseContinuousOn_of_continuousOn hcont_L) hp ht01 ht]
  abel

end StripHelpersAndGradients

/-! ### Elementary Needle Controls -/

section NeedleControls

/-- Elementary needle variation control `u_λ(t) = v` on `[τ - λ, τ)` and `u_*(t)` elsewhere. -/
noncomputable def volterraNeedleControl {X : Type*} (u_star : ℝ → X) (τ : ℝ) (v : X)
    (lam t : ℝ) : X :=
  if t ∈ Ico (τ - lam) τ then v else u_star t

/-- Definitional unfolding of `volterraNeedleControl`. -/
lemma volterraNeedleControl_def {X : Type*} (u_star : ℝ → X) (τ : ℝ) (v : X) (lam : ℝ) :
    volterraNeedleControl u_star τ v lam =
      fun t ↦ if t ∈ Ico (τ - lam) τ then v else u_star t := by
  rfl

/-- Evaluation of `volterraNeedleControl` inside `[τ - λ, τ)`. -/
@[simp, grind =]
lemma volterraNeedleControl_of_mem {X : Type*} (u_star : ℝ → X) (τ : ℝ) (v : X)
    (lam t : ℝ) (ht : t ∈ Ico (τ - lam) τ) :
    volterraNeedleControl u_star τ v lam t = v := by
  rw [volterraNeedleControl_def]
  exact ite_eq_left ht

/-- Evaluation of `volterraNeedleControl` outside `[τ - λ, τ)`. -/
@[simp, grind =]
lemma volterraNeedleControl_of_notMem {X : Type*} (u_star : ℝ → X) (τ : ℝ) (v : X)
    (lam t : ℝ) (ht : t ∉ Ico (τ - lam) τ) :
    volterraNeedleControl u_star τ v lam t = u_star t := by
  rw [volterraNeedleControl_def]
  exact ite_eq_right ht

/-- Piecewise continuity of `volterraNeedleControl u_* τ v λ` on `[a, b]` when `a < τ - λ < τ < b`.
-/
theorem isPiecewiseContinuousOn_volterraNeedleControl {X : Type*} [TopologicalSpace X]
    {u_star : ℝ → X} {a b τ lam : ℝ} (v : X) (hu : IsPiecewiseContinuousOn u_star a b)
    (hlam : 0 < lam) (hlo : a < τ - lam) (hhi : τ < b) :
    IsPiecewiseContinuousOn (volterraNeedleControl u_star τ v lam) a b := by
  have h1 := hu.piecewise_lt (isPiecewiseContinuousOn_of_continuousOn
    (f := fun _ ↦ v) continuousOn_const) ⟨hlo, by linarith⟩
  refine (h1.piecewise_lt hu ⟨by linarith, hhi⟩).congr fun t _ ↦ ?_
  by_cases hlt1 : t < τ - lam
  · simp [mem_Ico, hlt1, show t < τ by linarith, not_le.mpr hlt1]
  · by_cases hlt2 : t < τ
    · simp [mem_Ico, hlt1, hlt2, le_of_not_gt hlt1]
    · simp [mem_Ico, hlt2]

/-- `volterraNeedleControl` maps `[a, b]` into `U` when `u_*` maps `[a, b]` into `U` and `v ∈ U`.
-/
theorem mapsTo_volterraNeedleControl {X : Type*} {u_star : ℝ → X} {U : Set X} {a b : ℝ}
    (τ : ℝ) {v : X} (lam : ℝ) (hu : MapsTo u_star (Icc a b) U) (hv : v ∈ U) :
    MapsTo (volterraNeedleControl u_star τ v lam) (Icc a b) U := fun t ht ↦ by
  rw [volterraNeedleControl_def]; dsimp only; split_ifs; exacts [hv, hu ht]

end NeedleControls

end Papers.arxiv_2503_07134
