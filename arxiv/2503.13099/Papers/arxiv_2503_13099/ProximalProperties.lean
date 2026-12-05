/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shima Shabani, Michael Breuß,
   "Semi-Monotone Goldstein Line Search Strategy with Application in Sparse Recovery",
   arXiv:2503.13099, https://arxiv.org/abs/2503.13099. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_13099.Defs
public import PaperLib.Optimization.FirstOrder.ProximalGradient

/-!
# Proximal Operator Properties, Epigraph Stationarity, and Descent Estimates

Bridges the paper's proximal operator `proxOp` and forward–backward proximal gradient step
`proxStep` to `TauCeti.proximalMap` and `TauCeti.proxGradStep`, and proves the variational
characterization of `proxOp`, the three core properties of Lemma 1 (`P1`–`P3`), the first-order
epigraph stationarity equivalences, and the descent bounds of Remark 1.

## Main declarations

* `Papers.arxiv_2503_13099.proxOp_eq_proximalMap`,
  `Papers.arxiv_2503_13099.proxStep_eq_proxGradStep`,
  `Papers.arxiv_2503_13099.proxOp_eq_iff_isMinOn`,
  `Papers.arxiv_2503_13099.proxOp_isMinOn`: variational characterization and bridges to
  `TauCeti.proximalMap` and `TauCeti.proxGradStep`.
* `Papers.arxiv_2503_13099.proxOp_variational_ineq`,
  `Papers.arxiv_2503_13099.norm_proxOp_sub_sq_le_inner`,
  `Papers.arxiv_2503_13099.lipschitzWith_proxOp`,
  `Papers.arxiv_2503_13099.norm_proxOp_sub_le`: epigraph variational inequality (`P1`), firm
  nonexpansiveness (`P2`), and nonexpansiveness (`P3`) of the proximal operator.
* `Papers.arxiv_2503_13099.isStationary_iff_forall_compositeObj_le`,
  `Papers.arxiv_2503_13099.isStationary_iff_proxStep_eq_self`: global optimality and fixed-point
  equivalences for first-order epigraph stationarity.
* `Papers.arxiv_2503_13099.isStationary_iff_proxDir_eq_zero`,
  `Papers.arxiv_2503_13099.descentMeasure_proxDir_le`,
  `Papers.arxiv_2503_13099.descentMeasure_proxDir_neg_of_ne_zero`,
  `Papers.arxiv_2503_13099.norm_proxDir_pow_four_div_sq_le`: stationarity characterization via
  vanishing search direction, negative quadratic descent bound, and uniform ratio upper bound.

## Source correspondence

Read against `SSVM2025-Submitted.tex` (`arXiv:2503.13099`):

* `\label{e:dpro1}` (lines 273–276): `proxOp_eq_proximalMap`, `proxStep_eq_proxGradStep`,
  `proxOp_eq_iff_isMinOn`, `proxOp_isMinOn`, `proxOp_obj_le`.
* `\label{rem1}` (lines 423–434), `\label{e:desdks}` (line 431), `\label{e:sup}` (line 449):
  `isStationary_iff_proxDir_eq_zero`, `descentMeasure_proxDir_le_neg_div`,
  `descentMeasure_proxDir_le`, `descentMeasure_proxDir_neg_of_ne_zero`,
  `norm_proxDir_pow_four_div_sq_le`.
* `\label{e:optcon}` (lines 463–467): `isStationary_iff_forall_le`,
  `isStationary_iff_forall_compositeObj_le`, `isStationary_iff_proxStep_eq_self`.
* `Lemma 1` / `\label{pr:pro1}` (lines 469–489): `proxOp_variational_ineq` (`P1`),
  `norm_proxOp_sub_sq_le_inner` (`P2`), `lipschitzWith_proxOp` and `norm_proxOp_sub_le` (`P3`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2503_13099

section Helpers

private lemma convex_ereal_epigraph {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {c : H → ℝ} (hc : ConvexOn ℝ univ c) :
    Convex ℝ {p : H × ℝ | (c p.1 : EReal) ≤ p.2} := by
  have heq : {p : H × ℝ | (c p.1 : EReal) ≤ p.2} = epigraphSet c := by
    ext p
    simp [mem_epigraphSet_iff]
  rw [heq]
  exact convex_epigraphSet_of_convexOn hc

private lemma lowerSemicontinuous_coe_ereal {H : Type*} [TopologicalSpace H]
    {c : H → ℝ} (hc : Continuous c) :
    LowerSemicontinuous (fun y : H ↦ (c y : EReal)) :=
  (continuous_coe_real_ereal.comp hc).lowerSemicontinuous

private lemma mem_moreauYosidaResolvent_coe_iff {H : Type*} [NormedAddCommGroup H]
    (f : H → ℝ) {γ : ℝ≥0} (hγ : 0 < γ) (x y : H) :
    y ∈ TauCeti.moreauYosidaResolvent (fun z ↦ (f z : EReal)) γ x ↔
      IsMinOn (fun z ↦ f z + ‖x - z‖ ^ 2 / (2 * (γ : ℝ))) univ y := by
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, isMinOn_univ_iff]
  refine forall_congr' fun z ↦ ?_
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ,
    dist_eq_norm, dist_eq_norm, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]

end Helpers

section ProximalBridge

/-- For positive `ϑ`, `proxOp c ϑ x` coincides with `TauCeti.proximalMap` on
`(fun y ↦ (c y : EReal))` with nonnegative parameter `⟨ϑ, hϑ.le⟩`. -/
theorem proxOp_eq_proximalMap {H : Type*} [NormedAddCommGroup H]
    (c : H → ℝ) {ϑ : ℝ} (hϑ : 0 < ϑ) (x : H) :
    proxOp c ϑ x = TauCeti.proximalMap (fun y ↦ (c y : EReal)) ⟨ϑ, hϑ.le⟩ x := by
  rw [proxOp_def]
  congr 1
  exact Subtype.ext (Real.coe_toNNReal ϑ hϑ.le)

/-- For positive `μ` and `τ` and a continuous convex regularizer `c`, the forward–backward step
`proxStep c g μ τ x` coincides with `TauCeti.proxGradStep` for the scaled regularizer `μ * c`. -/
theorem proxStep_eq_proxGradStep {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (c : H → ℝ) (g : H → H) {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ)
    (hc_conv : ConvexOn ℝ univ c) (hc_cont : Continuous c) (x : H) :
    proxStep c g μ τ x =
      TauCeti.proxGradStep g (fun y ↦ ((μ * c y : ℝ) : EReal)) ⟨τ, hτ.le⟩ x := by
  have hμτ : 0 < μ * τ := mul_pos hμ hτ
  let γ₁ : ℝ≥0 := ⟨μ * τ, hμτ.le⟩
  let γ₂ : ℝ≥0 := ⟨τ, hτ.le⟩
  have hγ₁ : 0 < γ₁ := NNReal.coe_pos.1 hμτ
  have hγ₂ : 0 < γ₂ := NNReal.coe_pos.1 hτ
  let u := x - τ • g x
  rw [proxStep_def, proxOp_eq_proximalMap c hμτ (x - τ • g x)]
  change TauCeti.proximalMap (fun y ↦ (c y : EReal)) γ₁ u =
    TauCeti.proximalMap (fun y ↦ ((μ * c y : ℝ) : EReal)) γ₂ u
  have hμc_conv : ConvexOn ℝ univ (fun y ↦ μ * c y) := hc_conv.smul hμ.le
  refine (TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent
    (TauCeti.isProper_coe _) (convex_ereal_epigraph hμc_conv)
    (lowerSemicontinuous_coe_ereal (continuous_const.mul hc_cont)) hγ₂).2 ?_
  have hp_mem : TauCeti.proximalMap (fun y ↦ (c y : EReal)) γ₁ u ∈
      TauCeti.moreauYosidaResolvent (fun y ↦ (c y : EReal)) γ₁ u :=
    TauCeti.proximalMap_mem_moreauYosidaResolvent
      (TauCeti.isProper_coe c) (convex_ereal_epigraph hc_conv)
      (lowerSemicontinuous_coe_ereal hc_cont) hγ₁ u
  rw [mem_moreauYosidaResolvent_coe_iff c hγ₁, isMinOn_univ_iff] at hp_mem
  rw [mem_moreauYosidaResolvent_coe_iff (fun y ↦ μ * c y) hγ₂, isMinOn_univ_iff]
  intro z
  have hmul := mul_le_mul_of_nonneg_left (hp_mem z) hμ.le
  have hμ_ne : μ ≠ 0 := hμ.ne'
  have hτ_ne : τ ≠ 0 := hτ.ne'
  have h_id (w : H) : μ * (c w + ‖u - w‖ ^ 2 / (2 * (γ₁ : ℝ))) =
      μ * c w + ‖u - w‖ ^ 2 / (2 * (γ₂ : ℝ)) := by
    change μ * (c w + ‖u - w‖ ^ 2 / (2 * (μ * τ))) = μ * c w + ‖u - w‖ ^ 2 / (2 * τ)
    field_simp
  rwa [h_id, h_id] at hmul

/-- Variational characterization of the proximal operator: for a continuous convex function `c`
and `0 < ϑ`, `p = proxOp c ϑ x` if and only if `p` globally minimizes
`y ↦ ϑ * c y + (1 / 2) * ‖x - y‖ ^ 2`. -/
theorem proxOp_eq_iff_isMinOn {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {c : H → ℝ} (hc_conv : ConvexOn ℝ univ c) (hc_cont : Continuous c)
    {ϑ : ℝ} (hϑ : 0 < ϑ) {x p : H} :
    p = proxOp c ϑ x ↔ IsMinOn (fun y ↦ ϑ * c y + (1 / 2) * ‖x - y‖ ^ 2) univ p := by
  let γ : ℝ≥0 := ⟨ϑ, hϑ.le⟩
  have hγ : 0 < γ := NNReal.coe_pos.1 hϑ
  rw [proxOp_eq_proximalMap c hϑ x]
  change p = TauCeti.proximalMap (fun y ↦ (c y : EReal)) γ x ↔ _
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent
    (TauCeti.isProper_coe c) (convex_ereal_epigraph hc_conv)
    (lowerSemicontinuous_coe_ereal hc_cont) hγ,
    mem_moreauYosidaResolvent_coe_iff c hγ, isMinOn_univ_iff, isMinOn_univ_iff]
  refine forall_congr' fun z ↦ ?_
  have hϑ_ne : ϑ ≠ 0 := hϑ.ne'
  have hscale (w : H) : ϑ * c w + (1 / 2) * ‖x - w‖ ^ 2 =
      ϑ * (c w + ‖x - w‖ ^ 2 / (2 * (γ : ℝ))) := by
    change ϑ * c w + (1 / 2) * ‖x - w‖ ^ 2 = ϑ * (c w + ‖x - w‖ ^ 2 / (2 * ϑ))
    field_simp
  rw [hscale p, hscale z, mul_le_mul_iff_of_pos_left hϑ]

/-- `proxOp c ϑ x` is a global minimizer of `y ↦ ϑ * c y + (1 / 2) * ‖x - y‖ ^ 2` for `0 < ϑ`. -/
theorem proxOp_isMinOn {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {c : H → ℝ} (hc_conv : ConvexOn ℝ univ c) (hc_cont : Continuous c)
    {ϑ : ℝ} (hϑ : 0 < ϑ) (x : H) :
    IsMinOn (fun y ↦ ϑ * c y + (1 / 2) * ‖x - y‖ ^ 2) univ (proxOp c ϑ x) :=
  (proxOp_eq_iff_isMinOn hc_conv hc_cont hϑ).1 rfl

/-- Pointwise proximal objective minimality inequality: for every `y : H`,
`ϑ * c (proxOp c ϑ x) + (1 / 2) * ‖x - proxOp c ϑ x‖ ^ 2 ≤ ϑ * c y + (1 / 2) * ‖x - y‖ ^ 2`. -/
theorem proxOp_obj_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {c : H → ℝ} (hc_conv : ConvexOn ℝ univ c) (hc_cont : Continuous c)
    {ϑ : ℝ} (hϑ : 0 < ϑ) (x y : H) :
    ϑ * c (proxOp c ϑ x) + (1 / 2) * ‖x - proxOp c ϑ x‖ ^ 2 ≤
      ϑ * c y + (1 / 2) * ‖x - y‖ ^ 2 :=
  proxOp_isMinOn hc_conv hc_cont hϑ x (mem_univ y)

end ProximalBridge

section ProximalOperatorProperties

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Epigraph variational inequality for the proximal operator: for any `(y, ζ) ∈ epigraphSet c`
and `0 < ϑ`, `0 ≤ ⟪proxOp c ϑ x - x, y - proxOp c ϑ x⟫ + ϑ * (ζ - c (proxOp c ϑ x))`. -/
theorem proxOp_variational_ineq {c : H → ℝ} (hc_conv : ConvexOn ℝ univ c) (hc_cont : Continuous c)
    {ϑ : ℝ} (hϑ : 0 < ϑ) (x y : H) (ζ : ℝ) (hmem : (y, ζ) ∈ epigraphSet c) :
    0 ≤ ⟪proxOp c ϑ x - x, y - proxOp c ϑ x⟫ + ϑ * (ζ - c (proxOp c ϑ x)) := by
  let γ : ℝ≥0 := ⟨ϑ, hϑ.le⟩
  have hγ : 0 < γ := NNReal.coe_pos.1 hϑ
  rw [proxOp_eq_proximalMap c hϑ x]
  set p := TauCeti.proximalMap (fun z ↦ (c z : EReal)) γ x
  have hsub := TauCeti.smul_sub_proximalMap_mem_subdifferential
    (TauCeti.isProper_coe c) (convex_ereal_epigraph hc_conv)
    (lowerSemicontinuous_coe_ereal hc_cont) hγ x
  have hle := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hsub
    (EReal.coe_ne_top (c y))
  simp only [EReal.toReal_coe, innerₗ_apply_apply, real_inner_smul_right] at hle
  change c p + (γ : ℝ)⁻¹ * ⟪y - p, x - p⟫ ≤ c y at hle
  have hcomm : ⟪y - p, x - p⟫ = ⟪x - p, y - p⟫ := real_inner_comm _ _
  have hneg : ⟪x - p, y - p⟫ = -⟪p - x, y - p⟫ := by
    rw [show x - p = -(p - x) by abel, inner_neg_left]
  have hyζ : c y ≤ ζ := mem_epigraphSet_iff.1 hmem
  have hγ_coe : (γ : ℝ) = ϑ := rfl
  rw [hcomm, hneg, hγ_coe] at hle
  have hmul := mul_le_mul_of_nonneg_left (hle.trans hyζ) hϑ.le
  have hϑ_ne : ϑ ≠ 0 := hϑ.ne'
  have hsimp : ϑ * (c p + ϑ⁻¹ * -⟪p - x, y - p⟫) = ϑ * c p - ⟪p - x, y - p⟫ := by
    field_simp
    ring
  rw [hsimp] at hmul
  linarith

/-- Firm nonexpansiveness of `proxOp c ϑ` in inner-product form:
`‖proxOp c ϑ x - proxOp c ϑ y‖ ^ 2 ≤ ⟪proxOp c ϑ x - proxOp c ϑ y, x - y⟫`. -/
theorem norm_proxOp_sub_sq_le_inner {c : H → ℝ} (hc_conv : ConvexOn ℝ univ c)
    (hc_cont : Continuous c) {ϑ : ℝ} (hϑ : 0 < ϑ) (x y : H) :
    ‖proxOp c ϑ x - proxOp c ϑ y‖ ^ 2 ≤ ⟪proxOp c ϑ x - proxOp c ϑ y, x - y⟫ := by
  let γ : ℝ≥0 := ⟨ϑ, hϑ.le⟩
  have hγ : 0 < γ := NNReal.coe_pos.1 hϑ
  rw [proxOp_eq_proximalMap c hϑ x, proxOp_eq_proximalMap c hϑ y]
  exact TauCeti.norm_proximalMap_sub_sq_le_inner
    (TauCeti.isProper_coe c) (convex_ereal_epigraph hc_conv)
    (lowerSemicontinuous_coe_ereal hc_cont) hγ x y

/-- Nonexpansiveness (`1`-Lipschitz continuity) of `proxOp c ϑ` for `0 < ϑ`. -/
theorem lipschitzWith_proxOp {c : H → ℝ} (hc_conv : ConvexOn ℝ univ c) (hc_cont : Continuous c)
    {ϑ : ℝ} (hϑ : 0 < ϑ) :
    LipschitzWith 1 (proxOp c ϑ) := by
  let γ : ℝ≥0 := ⟨ϑ, hϑ.le⟩
  have hγ : 0 < γ := NNReal.coe_pos.1 hϑ
  have hfun : proxOp c ϑ = TauCeti.proximalMap (fun z ↦ (c z : EReal)) γ :=
    funext fun x ↦ proxOp_eq_proximalMap c hϑ x
  rw [hfun]
  exact TauCeti.lipschitzWith_proximalMap
    (TauCeti.isProper_coe c) (convex_ereal_epigraph hc_conv)
    (lowerSemicontinuous_coe_ereal hc_cont) hγ

/-- Norm contraction bound `‖proxOp c ϑ x - proxOp c ϑ y‖ ≤ ‖x - y‖` for `0 < ϑ`. -/
theorem norm_proxOp_sub_le {c : H → ℝ} (hc_conv : ConvexOn ℝ univ c) (hc_cont : Continuous c)
    {ϑ : ℝ} (hϑ : 0 < ϑ) (x y : H) :
    ‖proxOp c ϑ x - proxOp c ϑ y‖ ≤ ‖x - y‖ := by
  simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
    (lipschitzWith_proxOp hc_conv hc_cont hϑ).dist_le_mul x y

end ProximalOperatorProperties

section EpigraphStationarity

private lemma isStationary_iff_neg_mem_subdifferential {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {g : H → H} {c : H → ℝ} {μ : ℝ} (hμ : 0 < μ) (xStar : H) :
    IsStationary g c μ xStar ↔
      -g xStar ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ ((μ * c y : ℝ) : EReal)) xStar := by
  rw [isStationary_iff, TauCeti.mem_subdifferential_iff_forall_toReal_add_le
    (innerₗ H) (fun _ ↦ EReal.coe_ne_bot _) (EReal.coe_ne_top _)]
  simp only [EReal.toReal_coe, innerₗ_apply_apply, inner_neg_right]
  constructor
  · intro hstat y _
    have hy := hstat (y, c y) (mem_epigraphSet_iff.2 le_rfl)
    have hcomm : ⟪y - xStar, g xStar⟫ = ⟪g xStar, y - xStar⟫ := real_inner_comm _ _
    linarith
  · intro hsub p hp
    have hcp : c p.1 ≤ p.2 := mem_epigraphSet_iff.1 hp
    have h1 := hsub p.1 (EReal.coe_ne_top _)
    have hcomm : ⟪p.1 - xStar, g xStar⟫ = ⟪g xStar, p.1 - xStar⟫ := real_inner_comm _ _
    have h2 : μ * (c p.1 - c xStar) ≤ μ * (p.2 - c xStar) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hcp (c xStar)) hμ.le
    linarith

/-- Pointwise first-order optimality characterization of `IsStationary g c μ xStar` when `0 < μ`:
`IsStationary g c μ xStar ↔ ∀ y : H, 0 ≤ ⟪g xStar, y - xStar⟫ + μ * (c y - c xStar)`. -/
theorem isStationary_iff_forall_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {g : H → H} {c : H → ℝ} {μ : ℝ} (hμ : 0 < μ) (xStar : H) :
    IsStationary g c μ xStar ↔
      ∀ y : H, 0 ≤ ⟪g xStar, y - xStar⟫ + μ * (c y - c xStar) := by
  rw [isStationary_iff]
  refine ⟨fun h y ↦ h (y, c y) (mem_epigraphSet_iff.2 le_rfl), fun h p hp ↦ ?_⟩
  have hcp : c p.1 ≤ p.2 := mem_epigraphSet_iff.1 hp
  have h2 : μ * (c p.1 - c xStar) ≤ μ * (p.2 - c xStar) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right hcp (c xStar)) hμ.le
  linarith [h p.1]

/-- Global optimality equivalence for convex composite objectives: for convex `f` with gradient
`g`, convex `c`, and `0 < μ`, `xStar` is stationary iff `xStar` globally minimizes
`compositeObj f c μ`. -/
theorem isStationary_iff_forall_compositeObj_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} {g : H → H} {c : H → ℝ} {μ : ℝ}
    (hf_conv : ConvexOn ℝ univ f) (hf_deriv : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hc_conv : ConvexOn ℝ univ c) (hμ : 0 < μ) (xStar : H) :
    IsStationary g c μ xStar ↔ ∀ y : H, compositeObj f c μ xStar ≤ compositeObj f c μ y := by
  have hμc_conv : ConvexOn ℝ univ (fun y ↦ μ * c y) := hc_conv.smul hμ.le
  rw [isStationary_iff_neg_mem_subdifferential hμ xStar,
    TauCeti.neg_mem_subdifferential_iff_forall_erealCompositeObj_le
      (TauCeti.isProper_coe _) (convex_ereal_epigraph hμc_conv) hf_conv hf_deriv xStar]
  refine forall_congr' fun y ↦ ?_
  simp only [TauCeti.erealCompositeObj_coe, EReal.coe_le_coe_iff, compositeObj_def]

/-- Fixed-point equivalence for epigraph stationarity: for continuous convex `c` and `0 < μ`,
`0 < τ`, `xStar` is stationary iff `proxStep c g μ τ xStar = xStar`. -/
theorem isStationary_iff_proxStep_eq_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → H} {c : H → ℝ}
    (hc_conv : ConvexOn ℝ univ c) (hc_cont : Continuous c)
    {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ) (xStar : H) :
    IsStationary g c μ xStar ↔ proxStep c g μ τ xStar = xStar := by
  let γ : ℝ≥0 := ⟨τ, hτ.le⟩
  have hγ : 0 < γ := NNReal.coe_pos.1 hτ
  have hμc_conv : ConvexOn ℝ univ (fun y ↦ μ * c y) := hc_conv.smul hμ.le
  rw [isStationary_iff_neg_mem_subdifferential hμ xStar,
    proxStep_eq_proxGradStep c g hμ hτ hc_conv hc_cont xStar]
  exact (TauCeti.proxGradStep_eq_self_iff_neg_mem_subdifferential g
    (TauCeti.isProper_coe _) (lowerSemicontinuous_coe_ereal (continuous_const.mul hc_cont))
    (convex_ereal_epigraph hμc_conv) hγ xStar).symm

end EpigraphStationarity

section ProximalDescentDirection

/-- Stationarity equivalence via the proximal search direction: `x` is stationary for `f + μ c`
iff `proxDir c g μ τ x = 0`. -/
theorem isStationary_iff_proxDir_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → H} {c : H → ℝ}
    (hc_conv : ConvexOn ℝ univ c) (hc_cont : Continuous c)
    {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ) (x : H) :
    IsStationary g c μ x ↔ proxDir c g μ τ x = 0 := by
  rw [proxDir_def, sub_eq_zero]
  exact isStationary_iff_proxStep_eq_self hc_conv hc_cont hμ hτ x

/-- Sharp quadratic descent bound for the directional descent measure along `proxDir c g μ τ x`:
`descentMeasure g c μ x (proxDir c g μ τ x) ≤ -(1 / τ) * ‖proxDir c g μ τ x‖ ^ 2`. -/
theorem descentMeasure_proxDir_le_neg_div {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (g : H → H) {c : H → ℝ}
    (hc_conv : ConvexOn ℝ univ c) (hc_cont : Continuous c)
    {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ) (x : H) :
    descentMeasure g c μ x (proxDir c g μ τ x) ≤ -(1 / τ) * ‖proxDir c g μ τ x‖ ^ 2 := by
  set xPlus := proxStep c g μ τ x
  set d := proxDir c g μ τ x
  have hd_eq : d = xPlus - x := proxDir_def c g μ τ x
  have hxPlus_eq : xPlus = proxOp c (μ * τ) (x - τ • g x) := proxStep_def c g μ τ x
  have hxd : x + d = xPlus := add_proxDir_eq_proxStep c g μ τ x
  have hp1 := proxOp_variational_ineq hc_conv hc_cont (mul_pos hμ hτ)
    (x - τ • g x) x (c x) (mem_epigraphSet_iff.2 le_rfl)
  rw [← hxPlus_eq] at hp1
  have hsub1 : xPlus - (x - τ • g x) = d + τ • g x := by
    rw [hd_eq]; abel
  have hsub2 : x - xPlus = -d := by
    rw [hd_eq]; abel
  rw [hsub1, hsub2, inner_add_left, inner_neg_right, inner_neg_right,
    real_inner_self_eq_norm_sq, real_inner_smul_left] at hp1
  have hdes : descentMeasure g c μ x d = ⟪g x, d⟫ + μ * (c xPlus - c x) := by
    rw [descentMeasure_def, hxd]
  have hτ_le : τ * descentMeasure g c μ x d ≤ -‖d‖ ^ 2 := by
    rw [hdes]; linarith
  rw [show -(1 / τ) * ‖d‖ ^ 2 = -‖d‖ ^ 2 / τ by ring]
  exact (le_div_iff₀ hτ).2 (by linarith)

/-- Quadratic sufficient-descent inequality for the proximal search direction:
`descentMeasure g c μ x (proxDir c g μ τ x) ≤ -(1 / (2 * τ)) * ‖proxDir c g μ τ x‖ ^ 2`. -/
theorem descentMeasure_proxDir_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (g : H → H) {c : H → ℝ}
    (hc_conv : ConvexOn ℝ univ c) (hc_cont : Continuous c)
    {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ) (x : H) :
    descentMeasure g c μ x (proxDir c g μ τ x) ≤
      -(1 / (2 * τ)) * ‖proxDir c g μ τ x‖ ^ 2 := by
  have hstrong := descentMeasure_proxDir_le_neg_div g hc_conv hc_cont hμ hτ x
  have hdiv : 1 / (2 * τ) ≤ 1 / τ :=
    one_div_le_one_div_of_le hτ (by linarith)
  have hsq : 0 ≤ ‖proxDir c g μ τ x‖ ^ 2 := sq_nonneg _
  nlinarith

/-- Whenever `proxDir c g μ τ x ≠ 0`, the directional descent measure is strictly negative. -/
theorem descentMeasure_proxDir_neg_of_ne_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (g : H → H) {c : H → ℝ}
    (hc_conv : ConvexOn ℝ univ c) (hc_cont : Continuous c)
    {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ) (x : H)
    (hd : proxDir c g μ τ x ≠ 0) :
    descentMeasure g c μ x (proxDir c g μ τ x) < 0 := by
  have hle := descentMeasure_proxDir_le g hc_conv hc_cont hμ hτ x
  have hnorm_pos : 0 < ‖proxDir c g μ τ x‖ := norm_pos_iff.2 hd
  have hcoeff : 0 < 1 / (2 * τ) := by positivity
  have hneg : -(1 / (2 * τ)) * ‖proxDir c g μ τ x‖ ^ 2 < 0 := by nlinarith [sq_pos_of_pos hnorm_pos]
  exact lt_of_le_of_lt hle hneg

/-- Whenever `proxDir c g μ τ x ≠ 0`, the directional descent measure is nonzero. -/
theorem descentMeasure_proxDir_ne_zero_of_ne_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (g : H → H) {c : H → ℝ}
    (hc_conv : ConvexOn ℝ univ c) (hc_cont : Continuous c)
    {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ) (x : H)
    (hd : proxDir c g μ τ x ≠ 0) :
    descentMeasure g c μ x (proxDir c g μ τ x) ≠ 0 :=
  (descentMeasure_proxDir_neg_of_ne_zero g hc_conv hc_cont hμ hτ x hd).ne

/-- Uniform ratio bound: when `0 < τ ≤ τMax` and `Δ ≠ 0` satisfies
`Δ ≤ -(1 / (2 * τ)) * ‖d‖ ^ 2`, we have `‖d‖ ^ 4 / |Δ| ^ 2 ≤ 4 * τMax ^ 2`. -/
theorem norm_proxDir_pow_four_div_sq_le {H : Type*} [SeminormedAddCommGroup H]
    {d : H} {Δ τ τMax : ℝ} (hτ : 0 < τ) (hτMax : τ ≤ τMax)
    (hΔ_ne : Δ ≠ 0) (hΔ : Δ ≤ -(1 / (2 * τ)) * ‖d‖ ^ 2) :
    ‖d‖ ^ 4 / |Δ| ^ 2 ≤ 4 * τMax ^ 2 := by
  have hτMax_pos : 0 < τMax := lt_of_lt_of_le hτ hτMax
  have h2τ : 0 < 2 * τ := by positivity
  have h1 : (1 / (2 * τ)) * ‖d‖ ^ 2 ≤ -Δ := by linarith
  have h2 : ‖d‖ ^ 2 ≤ 2 * τ * (-Δ) := by
    have hm := mul_le_mul_of_nonneg_left h1 h2τ.le
    have h2τ_ne : 2 * τ ≠ 0 := h2τ.ne'
    have hcancel : 2 * τ * ((1 / (2 * τ)) * ‖d‖ ^ 2) = ‖d‖ ^ 2 := by field_simp
    linarith
  have hnegΔ : 0 ≤ -Δ := le_trans (by positivity) h1
  have h3 : ‖d‖ ^ 2 ≤ 2 * τMax * (-Δ) :=
    h2.trans (mul_le_mul_of_nonneg_right (by linarith) hnegΔ)
  have h4 : (‖d‖ ^ 2) ^ 2 ≤ (2 * τMax * (-Δ)) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) h3 2
  have h5 : ‖d‖ ^ 4 ≤ 4 * τMax ^ 2 * |Δ| ^ 2 := by
    rw [sq_abs]
    linarith [show (‖d‖ ^ 2) ^ 2 = ‖d‖ ^ 4 by ring,
      show (2 * τMax * (-Δ)) ^ 2 = 4 * τMax ^ 2 * Δ ^ 2 by ring]
  have habs_pos : 0 < |Δ| ^ 2 := sq_pos_of_ne_zero (abs_ne_zero.2 hΔ_ne)
  exact (div_le_iff₀ habs_pos).2 h5

/-- Specialized uniform ratio bound for `d = proxDir c g μ τ x` and
`Δ = descentMeasure g c μ x d` when `0 < τ ≤ τMax` and `d ≠ 0`. -/
theorem norm_proxDir_pow_four_div_sq_le_of_ne_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (g : H → H) {c : H → ℝ}
    (hc_conv : ConvexOn ℝ univ c) (hc_cont : Continuous c)
    {μ τ τMax : ℝ} (hμ : 0 < μ) (hτ : 0 < τ) (hτMax : τ ≤ τMax) (x : H)
    (hd : proxDir c g μ τ x ≠ 0) :
    ‖proxDir c g μ τ x‖ ^ 4 / |descentMeasure g c μ x (proxDir c g μ τ x)| ^ 2 ≤
      4 * τMax ^ 2 :=
  norm_proxDir_pow_four_div_sq_le hτ hτMax
    (descentMeasure_proxDir_ne_zero_of_ne_zero g hc_conv hc_cont hμ hτ x hd)
    (descentMeasure_proxDir_le g hc_conv hc_cont hμ hτ x)

end ProximalDescentDirection

end Papers.arxiv_2503_13099
