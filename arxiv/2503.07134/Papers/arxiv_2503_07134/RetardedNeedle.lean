module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Tauchnitz, "Optimal control problems
   with free right end point", arXiv:2503.07134, https://arxiv.org/abs/2503.07134. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.07134/README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import Papers.arxiv_2503_07134.PiecewiseSpaces
public import Papers.arxiv_2503_07134.RetardedDefs
public import Papers.arxiv_2503_07134.RetardedVariation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Needle Perturbation Trajectories and Spike Estimates for Retarded Systems

This module constructs admissible needle-perturbed trajectories `x_lam`
(`exists_needle_state_retarded`), uniform tube bounds (`exists_retarded_tube_bounds`),
first-order tube Taylor bounds (`needle_tube_fo_err`), and needle-spike integral limits
(`tendsto_needle_spike`) for Section 4.3 (`4-3-Beweis.tex`, lines 11–153) of Nico Tauchnitz's
monograph *Optimal control problems with free right end point* (`arXiv:2503.07134v1`) under
standard Lean axioms.

## Main declarations

* `retardedNeedle`: needle variation replacing `uStar` with `v` on `[τ - lam, τ)`.
* `exists_retarded_tube_bounds`: uniform bounds and derivative equicontinuity on `[t₀, t₁)`.
* `exists_needle_state_retarded`: existence, admissibility, and `O(lam)` state estimates for
  `x_lam`.
* `needle_tube_fo_err`, `tendsto_needle_spike`: tube Taylor remainder bounds and spike limits.

## Source correspondence & errata

`4-3-Beweis.tex` (`BeweisRet2`–`BeweisRet4`, lines 31–95). No errata in Sections 4.0–4.3.
-/

public section

namespace Papers.arxiv_2503_07134

open Filter MeasureTheory Metric Set Topology

/-! ### Needle Control and Delayed State Helpers -/

section NeedleControlAPI

/-- Needle control perturbation replacing `uStar` with `v` on `[τ - lam, τ)`. -/
noncomputable def retardedNeedle {X : Type*} (uStar : ℝ → X) (τ : ℝ) (v : X) (lam s : ℝ) : X :=
  if s ∈ Ico (τ - lam) τ then v else uStar s

lemma retardedNeedle_def {X : Type*} (uStar : ℝ → X) (τ : ℝ) (v : X) (lam : ℝ) :
    retardedNeedle uStar τ v lam = fun s ↦ if s ∈ Ico (τ - lam) τ then v else uStar s := by
  rfl

@[simp, grind =]
lemma retardedNeedle_apply {X : Type*} (uStar : ℝ → X) (τ : ℝ) (v : X) (lam s : ℝ) :
    retardedNeedle uStar τ v lam s = if s ∈ Ico (τ - lam) τ then v else uStar s := by
  rfl

/-- Delayed needle control coincides with `P.delayedControl uStar (s - P.Δ)` when
`s - P.Δ ∉ [τ - lam, τ)`. -/
lemma delayedControl_retardedNeedle_of_notMem {E X : Type*} (P : RetardedControlProblem E X)
    (uStar : ℝ → X) (τ : ℝ) (v : X) {lam s : ℝ} (hs : s - P.Δ ∉ Ico (τ - lam) τ) :
    P.delayedControl (retardedNeedle uStar τ v lam) (s - P.Δ) =
      P.delayedControl uStar (s - P.Δ) := by
  by_cases hlt : s - P.Δ < P.t₀
  · rw [P.delayedControl_of_lt hlt, P.delayedControl_of_lt hlt]
  · rw [P.delayedControl_of_ge (not_lt.mp hlt), P.delayedControl_of_ge (not_lt.mp hlt),
      retardedNeedle_apply, ite_eq_right hs]

/-- Delayed needle control equals `v` when `s - P.Δ ∈ [τ - lam, τ)` and `P.t₀ ≤ τ - lam`. -/
lemma delayedControl_retardedNeedle_of_mem {E X : Type*} (P : RetardedControlProblem E X)
    (uStar : ℝ → X) (τ : ℝ) (v : X) {lam s : ℝ} (hs : s - P.Δ ∈ Ico (τ - lam) τ)
    (hτ0 : P.t₀ ≤ τ - lam) :
    P.delayedControl (retardedNeedle uStar τ v lam) (s - P.Δ) = v := by
  rw [P.delayedControl_of_ge (hτ0.trans hs.1), retardedNeedle_apply, ite_eq_left hs]

/-- Delayed state stability bound `‖delayedState x₁ (s - Δ) - delayedState x₂ (s - Δ)‖ ≤ C`
inherited from `‖x₁ - x₂‖ ≤ C` on `[t₀, t₁]`. -/
lemma delayedState_sub_norm_le {E X : Type*} [NormedAddCommGroup E]
    (P : RetardedControlProblem E X) {x₁ x₂ : ℝ → E} {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ t ∈ Icc P.t₀ P.t₁, ‖x₁ t - x₂ t‖ ≤ C) {s : ℝ} (hs : s ≤ P.t₁) (hΔ : 0 ≤ P.Δ) :
    ‖P.delayedState x₁ (s - P.Δ) - P.delayedState x₂ (s - P.Δ)‖ ≤ C := by
  by_cases h0 : s - P.Δ ≤ P.t₀
  · rw [P.delayedState_of_le h0, P.delayedState_of_le h0, sub_self, norm_zero]; exact hC
  · rw [P.delayedState_of_gt (not_le.mp h0), P.delayedState_of_gt (not_le.mp h0)]
    exact hbd (s - P.Δ) ⟨(not_le.mp h0).le, by linarith⟩

/-- Delayed perturbed state agrees with the reference delayed state on `[t₀, τ + Δ - lam]`
when `x_lam = xStar` on `[t₀, τ - lam]`. -/
lemma delayedState_eqOn_before {E X : Type*} (P : RetardedControlProblem E X)
    {x_lam xStar : ℝ → E} {τ lam : ℝ} (heq : EqOn x_lam xStar (Icc P.t₀ (τ - lam)))
    {s : ℝ} (hs : s ≤ τ + P.Δ - lam) :
    P.delayedState x_lam (s - P.Δ) = P.delayedState xStar (s - P.Δ) := by
  by_cases h0 : s - P.Δ ≤ P.t₀
  · rw [P.delayedState_of_le h0, P.delayedState_of_le h0]
  · rw [P.delayedState_of_gt (not_le.mp h0), P.delayedState_of_gt (not_le.mp h0)]
    exact heq ⟨(not_le.mp h0).le, by linarith⟩

/-- Difference-quotient increment identity `lam⁻¹ • (x_lam b - xStar b) - ...` on `[a, b]`. -/
lemma needle_q_diff {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace X] (P : RetardedControlProblem E X) (ht : P.t₀ ≤ P.t₁)
    {x_lam xStar : ℝ → E} {u_lam uStar : ℝ → X}
    (hadm_l : P.IsAdmissible x_lam u_lam) (hadm_s : P.IsAdmissible xStar uStar)
    (hφ_l : IntervalIntegrable (fun s ↦ P.φ s (x_lam s) (P.delayedState x_lam (s - P.Δ))
      (u_lam s) (P.delayedControl u_lam (s - P.Δ))) volume P.t₀ P.t₁)
    (hφ_s : IntervalIntegrable (fun s ↦ P.φ s (xStar s) (P.delayedState xStar (s - P.Δ))
      (uStar s) (P.delayedControl uStar (s - P.Δ))) volume P.t₀ P.t₁)
    (lam : ℝ) {a b : ℝ} (ha : P.t₀ ≤ a) (hab : a ≤ b) (hb : b ≤ P.t₁) :
    lam⁻¹ • (x_lam b - xStar b) - lam⁻¹ • (x_lam a - xStar a) =
      lam⁻¹ • ∫ s in a..b,
        (P.φ s (x_lam s) (P.delayedState x_lam (s - P.Δ))
          (u_lam s) (P.delayedControl u_lam (s - P.Δ)) -
        P.φ s (xStar s) (P.delayedState xStar (s - P.Δ))
          (uStar s) (P.delayedControl uStar (s - P.Δ))) := by
  have hsub_u : ∀ {c d : ℝ}, P.t₀ ≤ c → c ≤ d → d ≤ P.t₁ → uIcc c d ⊆ uIcc P.t₀ P.t₁ :=
    fun h1 h2 h3 ↦ by rw [uIcc_of_le h2, uIcc_of_le ht]; exact Icc_subset_Icc h1 h3
  have hsb := intervalIntegral.integral_sub
    (hφ_l.mono_set (hsub_u le_rfl (ha.trans hab) hb))
    (hφ_s.mono_set (hsub_u le_rfl (ha.trans hab) hb))
  have hsa := intervalIntegral.integral_sub
    (hφ_l.mono_set (hsub_u le_rfl ha (hab.trans hb)))
    (hφ_s.mono_set (hsub_u le_rfl ha (hab.trans hb)))
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    ((hφ_l.sub hφ_s).mono_set (hsub_u le_rfl ha (hab.trans hb)))
    ((hφ_l.sub hφ_s).mono_set (hsub_u ha hab hb))
  rw [← smul_sub, hadm_l.integral_eq ht b ⟨ha.trans hab, hb⟩,
    hadm_l.integral_eq ht a ⟨ha, hab.trans hb⟩, hadm_s.integral_eq ht b ⟨ha.trans hab, hb⟩,
    hadm_s.integral_eq ht a ⟨ha, hab.trans hb⟩, add_sub_add_left_eq_sub,
    add_sub_add_left_eq_sub, ← hsb, ← hsa, ← hadj, add_sub_cancel_left]

end NeedleControlAPI

/-! ### Tube Bounds and Needle Trajectory Construction -/

section NeedleConstruction

/-- Uniform bounds and state-derivative equicontinuity on `[t₀, t₁)` along the Lipschitz sub-tube
of radius `γ₀ < γ` around `(xStar, uStar)` with needle value `v`. -/
lemma exists_retarded_tube_bounds {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [TopologicalSpace X]
    (P : RetardedControlProblem E X) (ht : P.t₀ < P.t₁) (hΔ : 0 < P.Δ)
    {xStar : ℝ → E} {uStar : ℝ → X}
    (hx_cont : ContinuousOn xStar (Icc P.t₀ P.t₁)) (hx₀ : xStar P.t₀ = P.x₀)
    (hu_pc : IsPiecewiseContinuousOn uStar P.t₀ P.t₁)
    {γ γ₀ : ℝ} (_hγ₀ : 0 < γ₀) (hγ₀_lt : γ₀ < γ)
    (hlip_w : P.IsLipRegularWith xStar γ) (v : X) :
    let vStar : ℝ → X := fun s ↦ P.delayedControl uStar (s - P.Δ)
    ∃ M L : ℝ, 0 < M ∧ 0 < L ∧
      (∀ s ∈ Ico P.t₀ P.t₁, ∀ x y : E,
        ‖x - xStar s‖ ≤ γ₀ → ‖y - P.delayedState xStar (s - P.Δ)‖ ≤ γ₀ →
        ‖P.φ s x y (uStar s) (vStar s)‖ ≤ M ∧
        ‖P.φ s x y v (vStar s)‖ ≤ M ∧
        ‖P.φ s x y (uStar s) v‖ ≤ M) ∧
      (∀ s ∈ Ico P.t₀ P.t₁, ∀ x y : E,
        ‖x - xStar s‖ ≤ γ₀ → ‖y - P.delayedState xStar (s - P.Δ)‖ ≤ γ₀ →
        ‖fderiv ℝ (fun z' ↦ P.φ s z' y (uStar s) (vStar s)) x‖ ≤ L ∧
        ‖fderiv ℝ (fun z' ↦ P.φ s z' y v (vStar s)) x‖ ≤ L ∧
        ‖fderiv ℝ (fun z' ↦ P.φ s z' y (uStar s) v) x‖ ≤ L ∧
        ‖fderiv ℝ (fun z' ↦ P.φ s x z' (uStar s) (vStar s)) y‖ ≤ L ∧
        ‖fderiv ℝ (fun z' ↦ P.f s z' y (uStar s) (vStar s)) x‖ ≤ L ∧
        ‖fderiv ℝ (fun z' ↦ P.f s x z' (uStar s) (vStar s)) y‖ ≤ L) ∧
      (∀ s ∈ Ico P.t₀ P.t₁, ∀ x₁ y₁ x₂ y₂ : E,
        ‖x₁ - xStar s‖ ≤ γ₀ → ‖y₁ - P.delayedState xStar (s - P.Δ)‖ ≤ γ₀ →
        ‖x₂ - xStar s‖ ≤ γ₀ → ‖y₂ - P.delayedState xStar (s - P.Δ)‖ ≤ γ₀ →
        ‖P.φ s x₁ y₁ (uStar s) (vStar s) - P.φ s x₂ y₂ (uStar s) (vStar s)‖ ≤
          L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ s ∈ Ico P.t₀ P.t₁, ∀ x₁ y₁ x₂ y₂ : E,
        ‖x₁ - xStar s‖ ≤ γ₀ → ‖y₁ - P.delayedState xStar (s - P.Δ)‖ ≤ γ₀ →
        ‖x₂ - xStar s‖ ≤ γ₀ → ‖y₂ - P.delayedState xStar (s - P.Δ)‖ ≤ γ₀ →
        ‖x₁ - x₂‖ < δ → ‖y₁ - y₂‖ < δ →
        ‖fderiv ℝ (fun z ↦ P.φ s z y₁ (uStar s) (vStar s)) x₁ -
          fderiv ℝ (fun z ↦ P.φ s z y₂ (uStar s) (vStar s)) x₂‖ < ε ∧
        ‖fderiv ℝ (fun z ↦ P.φ s x₁ z (uStar s) (vStar s)) y₁ -
          fderiv ℝ (fun z ↦ P.φ s x₂ z (uStar s) (vStar s)) y₂‖ < ε ∧
        ‖fderiv ℝ (fun z ↦ P.f s z y₁ (uStar s) (vStar s)) x₁ -
          fderiv ℝ (fun z ↦ P.f s z y₂ (uStar s) (vStar s)) x₂‖ < ε ∧
        ‖fderiv ℝ (fun z ↦ P.f s x₁ z (uStar s) (vStar s)) y₁ -
          fderiv ℝ (fun z ↦ P.f s x₂ z (uStar s) (vStar s)) y₂‖ < ε) := by
  obtain ⟨_, _, hφ_cont, hdiff, hfx_cont, hfy_cont, hφx_cont, hφy_cont, _⟩ :=
    (P.isLipRegularWith_iff xStar γ).mp hlip_w
  let vStar : ℝ → X := fun s ↦ P.delayedControl uStar (s - P.Δ)
  have hv_apc : IsAlmostPiecewiseContinuousOn vStar P.t₀ P.t₁ :=
    isAlmostPiecewiseContinuousOn_delayedControl P hu_pc ht hΔ
  let w₀ : ℝ → X × X := fun s ↦ (uStar s, vStar s)
  let w₁ : ℝ → X × X := fun s ↦ (v, vStar s)
  let w₂ : ℝ → X × X := fun s ↦ (uStar s, v)
  have hw₀_apc : IsAlmostPiecewiseContinuousOn w₀ P.t₀ P.t₁ :=
    (isAlmostPiecewiseContinuousOn_of_pc hu_pc).prodMk hv_apc
  have hw₁_apc : IsAlmostPiecewiseContinuousOn w₁ P.t₀ P.t₁ :=
    (isAlmostPiecewiseContinuousOn_const v _ _).prodMk hv_apc
  have hw₂_apc : IsAlmostPiecewiseContinuousOn w₂ P.t₀ P.t₁ :=
    (isAlmostPiecewiseContinuousOn_of_pc hu_pc).prodMk (isAlmostPiecewiseContinuousOn_const v _ _)
  obtain ⟨⟨Bφ₀, _, hbφ₀⟩, _⟩ :=
    exists_bound_and_equicont_on_tube P ht hΔ hx_cont hx₀ hγ₀_lt hw₀_apc hφ_cont
  obtain ⟨⟨Bφ₁, _, hbφ₁⟩, _⟩ :=
    exists_bound_and_equicont_on_tube P ht hΔ hx_cont hx₀ hγ₀_lt hw₁_apc hφ_cont
  obtain ⟨⟨Bφ₂, _, hbφ₂⟩, _⟩ :=
    exists_bound_and_equicont_on_tube P ht hΔ hx_cont hx₀ hγ₀_lt hw₂_apc hφ_cont
  obtain ⟨⟨Bφx₀, _, hbφx₀⟩, heq_φx⟩ :=
    exists_bound_and_equicont_on_tube P ht hΔ hx_cont hx₀ hγ₀_lt hw₀_apc hφx_cont
  obtain ⟨⟨Bφx₁, _, hbφx₁⟩, _⟩ :=
    exists_bound_and_equicont_on_tube P ht hΔ hx_cont hx₀ hγ₀_lt hw₁_apc hφx_cont
  obtain ⟨⟨Bφx₂, _, hbφx₂⟩, _⟩ :=
    exists_bound_and_equicont_on_tube P ht hΔ hx_cont hx₀ hγ₀_lt hw₂_apc hφx_cont
  obtain ⟨⟨Bφy₀, _, hbφy₀⟩, heq_φy⟩ :=
    exists_bound_and_equicont_on_tube P ht hΔ hx_cont hx₀ hγ₀_lt hw₀_apc hφy_cont
  obtain ⟨⟨Bfx₀, _, hbfx₀⟩, heq_fx⟩ :=
    exists_bound_and_equicont_on_tube P ht hΔ hx_cont hx₀ hγ₀_lt hw₀_apc hfx_cont
  obtain ⟨⟨Bfy₀, _, hbfy₀⟩, heq_fy⟩ :=
    exists_bound_and_equicont_on_tube P ht hΔ hx_cont hx₀ hγ₀_lt hw₀_apc hfy_cont
  let M : ℝ := max 1 (max Bφ₀ (max Bφ₁ Bφ₂))
  let L : ℝ := max 1 (max (max Bφx₀ (max Bφx₁ Bφx₂)) (max Bφy₀ (max Bfx₀ Bfy₀)))
  refine ⟨M, L, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_, ?_, ?_, ?_⟩
  · intro s hs x y hx hy
    exact ⟨(hbφ₀ s hs x y hx hy).trans (le_max_of_le_right (le_max_left _ _)),
      (hbφ₁ s hs x y hx hy).trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))),
      (hbφ₂ s hs x y hx hy).trans (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))⟩
  · intro s hs x y hx hy
    refine ⟨(hbφx₀ s hs x y hx hy).trans (le_max_of_le_right (le_max_of_le_left (le_max_left _ _))),
      (hbφx₁ s hs x y hx hy).trans
        (le_max_of_le_right (le_max_of_le_left (le_max_of_le_right (le_max_left _ _)))),
      (hbφx₂ s hs x y hx hy).trans
        (le_max_of_le_right (le_max_of_le_left (le_max_of_le_right (le_max_right _ _)))),
      (hbφy₀ s hs x y hx hy).trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))),
      (hbfx₀ s hs x y hx hy).trans
        (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))),
      (hbfy₀ s hs x y hx hy).trans
        (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))))⟩
  · intro s hs x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂
    have hseg_x : ∀ z ∈ segment ℝ x₂ x₁, ‖z - xStar s‖ ≤ γ₀ := fun z hz ↦
      mem_closedBall_iff_norm.mp ((convex_closedBall (xStar s) γ₀).segment_subset
        (mem_closedBall_iff_norm.mpr hx₂) (mem_closedBall_iff_norm.mpr hx₁) hz)
    have hseg_y : ∀ z ∈ segment ℝ y₂ y₁, ‖z - P.delayedState xStar (s - P.Δ)‖ ≤ γ₀ := fun z hz ↦
      mem_closedBall_iff_norm.mp ((convex_closedBall _ γ₀).segment_subset
        (mem_closedBall_iff_norm.mpr hy₂) (mem_closedBall_iff_norm.mpr hy₁) hz)
    have h1 := norm_image_sub_le_of_segment
      (g := fun z' ↦ P.φ s z' y₁ (uStar s) (vStar s)) (x₁ := x₁) (x₂ := x₂) (C := L) fun z hz ↦
        ⟨(hdiff s (Ico_subset_Icc_self hs) z y₁ ((hseg_x z hz).trans_lt hγ₀_lt)
          (hy₁.trans_lt hγ₀_lt) (uStar s) (vStar s)).2.2.1,
         (hbφx₀ s hs z y₁ (hseg_x z hz) hy₁).trans
           (le_max_of_le_right (le_max_of_le_left (le_max_left _ _)))⟩
    have h2 := norm_image_sub_le_of_segment
      (g := fun z' ↦ P.φ s x₂ z' (uStar s) (vStar s)) (x₁ := y₁) (x₂ := y₂) (C := L) fun z hz ↦
        ⟨(hdiff s (Ico_subset_Icc_self hs) x₂ z (hx₂.trans_lt hγ₀_lt)
          ((hseg_y z hz).trans_lt hγ₀_lt) (uStar s) (vStar s)).2.2.2,
         (hbφy₀ s hs x₂ z hx₂ (hseg_y z hz)).trans
           (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))⟩
    calc ‖P.φ s x₁ y₁ (uStar s) (vStar s) - P.φ s x₂ y₂ (uStar s) (vStar s)‖
        ≤ ‖P.φ s x₁ y₁ (uStar s) (vStar s) - P.φ s x₂ y₁ (uStar s) (vStar s)‖ +
          ‖P.φ s x₂ y₁ (uStar s) (vStar s) - P.φ s x₂ y₂ (uStar s) (vStar s)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ L * ‖x₁ - x₂‖ + L * ‖y₁ - y₂‖ := add_le_add h1 h2
      _ = L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := (mul_add _ _ _).symm
  · intro ε hε
    obtain ⟨δ₁, hδ₁, hd₁⟩ := heq_φx ε hε; obtain ⟨δ₂, hδ₂, hd₂⟩ := heq_φy ε hε
    obtain ⟨δ₃, hδ₃, hd₃⟩ := heq_fx ε hε; obtain ⟨δ₄, hδ₄, hd₄⟩ := heq_fy ε hε
    refine ⟨min δ₁ (min δ₂ (min δ₃ δ₄)), lt_min hδ₁ (lt_min hδ₂ (lt_min hδ₃ hδ₄)),
      fun s hs x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ hdx hdy ↦ ⟨?_, ?_, ?_, ?_⟩⟩
    · exact hd₁ s hs x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ (hdx.trans_le (min_le_left _ _))
        (hdy.trans_le (min_le_left _ _))
    · exact hd₂ s hs x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂
        (hdx.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
        (hdy.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    · exact hd₃ s hs x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂
        (hdx.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
        (hdy.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    · exact hd₄ s hs x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂
        (hdx.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
        (hdy.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))

/-- Step-by-step construction of admissible needle-perturbed state trajectories `x_lam`
for `lam ∈ (0, δ_min)` satisfying `x_lam = xStar` on `[t₀, τ - lam]` and
`‖x_lam t - xStar t‖ ≤ CK * lam` globally on `[t₀, t₁]`. -/
lemma exists_needle_state_retarded {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace X]
    (P : RetardedControlProblem E X) (ht : P.t₀ < P.t₁) (hΔ : 0 < P.Δ)
    {xStar : ℝ → E} {uStar : ℝ → X} (hadm : P.IsAdmissible xStar uStar)
    {γ γ₀ : ℝ} (hγ₀ : 0 < γ₀) (hγ₀_lt : γ₀ < γ) (hlip_w : P.IsLipRegularWith xStar γ)
    {τ : ℝ} (hτ : τ ∈ Ioo P.t₀ P.t₁) (hτ_ne : τ + P.Δ ≠ P.t₁) {v : X} (hv_mem : v ∈ P.U)
    (hu_cont_τ : ContinuousAt uStar τ) {M L : ℝ} (hM : 0 < M) (hL : 0 < L)
    (hb_φ : ∀ s ∈ Ico P.t₀ P.t₁, ∀ x y : E,
      ‖x - xStar s‖ ≤ γ₀ → ‖y - P.delayedState xStar (s - P.Δ)‖ ≤ γ₀ →
      ‖P.φ s x y (uStar s) (P.delayedControl uStar (s - P.Δ))‖ ≤ M ∧
      ‖P.φ s x y v (P.delayedControl uStar (s - P.Δ))‖ ≤ M ∧
      ‖P.φ s x y (uStar s) v‖ ≤ M)
    (hbd_φx : ∀ s ∈ Ico P.t₀ P.t₁, ∀ x y : E,
      ‖x - xStar s‖ ≤ γ₀ → ‖y - P.delayedState xStar (s - P.Δ)‖ ≤ γ₀ →
      ‖fderiv ℝ (fun z' ↦ P.φ s z' y (uStar s) (P.delayedControl uStar (s - P.Δ))) x‖ ≤ L ∧
      ‖fderiv ℝ (fun z' ↦ P.φ s z' y v (P.delayedControl uStar (s - P.Δ))) x‖ ≤ L ∧
      ‖fderiv ℝ (fun z' ↦ P.φ s z' y (uStar s) v) x‖ ≤ L)
    (hlip_φ₀ : ∀ s ∈ Ico P.t₀ P.t₁, ∀ x₁ y₁ x₂ y₂ : E,
      ‖x₁ - xStar s‖ ≤ γ₀ → ‖y₁ - P.delayedState xStar (s - P.Δ)‖ ≤ γ₀ →
      ‖x₂ - xStar s‖ ≤ γ₀ → ‖y₂ - P.delayedState xStar (s - P.Δ)‖ ≤ γ₀ →
      ‖P.φ s x₁ y₁ (uStar s) (P.delayedControl uStar (s - P.Δ)) -
        P.φ s x₂ y₂ (uStar s) (P.delayedControl uStar (s - P.Δ))‖ ≤ L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) :
    ∃ CK δ_min : ℝ, 0 < CK ∧ 0 < δ_min ∧
      (∀ lam ∈ Ioo 0 δ_min, P.t₀ < τ - lam ∧ lam < P.t₁ - τ ∧ lam < P.Δ / 2 ∧
        (P.t₁ < τ + P.Δ → P.t₁ ≤ τ + P.Δ - lam) ∧ CK * lam ≤ γ₀ / 2) ∧
      ∃ x_lam : ℝ → ℝ → E,
        (∀ lam ∈ Ioo 0 δ_min, P.IsAdmissible (x_lam lam) (retardedNeedle uStar τ v lam)) ∧
        (∀ lam ∈ Ioo 0 δ_min, EqOn (x_lam lam) xStar (Icc P.t₀ (τ - lam))) ∧
        (∀ lam ∈ Ioo 0 δ_min, ∀ t ∈ Icc P.t₀ P.t₁, ‖x_lam lam t - xStar t‖ ≤ CK * lam) := by
  classical
  obtain ⟨hx_pc1, hu_pc, hu_maps, hu₀_mem, hx₀, F_x, hFx_sub, hFx_ode⟩ :=
    (P.isAdmissible_iff xStar uStar).mp hadm
  obtain ⟨hγ, _, hφ_cont, hdiff, _, _, _, _, _⟩ := (P.isLipRegularWith_iff xStar γ).mp hlip_w
  have hx_cont : ContinuousOn xStar (Icc P.t₀ P.t₁) := uIcc_of_le ht.le ▸ hx_pc1.continuousOn
  have hy_cont := P.continuousOn_delayedState_sub hx_cont hx₀ hΔ.le
  have href_int := hadm.integral_eq ht.le
  let vStar : ℝ → X := fun s ↦ P.delayedControl uStar (s - P.Δ)
  have hw₀_apc : IsAlmostPiecewiseContinuousOn (fun s ↦ (uStar s, vStar s)) P.t₀ P.t₁ :=
    (isAlmostPiecewiseContinuousOn_of_pc hu_pc).prodMk
      (isAlmostPiecewiseContinuousOn_delayedControl P hu_pc ht hΔ)
  have href_rhs_int : IntervalIntegrable
      (fun s ↦ P.φ s (xStar s) (P.delayedState xStar (s - P.Δ)) (uStar s) (vStar s))
      volume P.t₀ P.t₁ :=
    (isAlmostPiecewiseContinuousOn_lipTube_comp P hφ_cont hx_cont hy_cont hw₀_apc
      fun _ hm ↦ ⟨hm, by simp [hγ], by simp [hγ]⟩).intervalIntegrable ht.le
  have href_int_sub : ∀ {c d : ℝ}, c ≤ d → Icc c d ⊆ Icc P.t₀ P.t₁ → ∀ t ∈ Icc c d,
      xStar t = xStar c + ∫ s in c..t, P.φ s (xStar s) (P.delayedState xStar (s - P.Δ))
        (uStar s) (vStar s) := fun {c d} _ hsub t ht_m ↦ by
    have hc_m : c ∈ Icc P.t₀ P.t₁ := hsub (left_mem_Icc.mpr (ht_m.1.trans ht_m.2))
    rw [href_int t (hsub ht_m), href_int c hc_m, ← intervalIntegral.integral_add_adjacent_intervals
      (href_rhs_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc.mpr (.inl hc_m))))
      (href_rhs_int.mono_set (uIcc_subset_uIcc (mem_uIcc.mpr (.inl hc_m))
        (mem_uIcc.mpr (.inl (hsub ht_m)))))]
    abel
  obtain ⟨K_nat, hK_nat⟩ := exists_nat_gt (max (2 * L * (P.t₁ - P.t₀)) ((P.t₁ - P.t₀) / P.Δ))
  let K : ℕ := max 1 K_nat
  have hK_pos : 0 < (K : ℝ) := by positivity
  have hhL_bound : (P.t₁ - P.t₀) / (K : ℝ) * L ≤ 1 / 2 := by
    have hK_2L : 2 * L * (P.t₁ - P.t₀) < (K : ℝ) :=
      (le_max_left _ _).trans_lt (hK_nat.trans_le (Nat.cast_le.mpr (le_max_right _ _)))
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hK_pos zero_lt_two]; linarith
  have hhΔ_bound : (P.t₁ - P.t₀) / (K : ℝ) ≤ P.Δ := by
    have hK_Δ : (P.t₁ - P.t₀) / P.Δ < (K : ℝ) :=
      (le_max_right _ _).trans_lt (hK_nat.trans_le (Nat.cast_le.mpr (le_max_right _ _)))
    rw [div_le_iff₀ hK_pos]; have := (div_lt_iff₀ hΔ).mp hK_Δ; linarith
  let C_seq : ℕ → ℝ := Nat.rec 0 (fun _ r ↦ 3 * r + 8 * M)
  have hC_nn : ∀ k, 0 ≤ C_seq k := fun k ↦ by induction k with
    | zero => exact le_rfl
    | succ k ih => dsimp only [C_seq]; positivity
  have hC_mono : ∀ {j k}, j ≤ k → C_seq j ≤ C_seq k := fun hjk ↦
    Nat.le_induction le_rfl (fun k _ ih ↦ ih.trans (by dsimp [C_seq]; linarith [hC_nn k])) _ hjk
  let CK : ℝ := max 1 (C_seq K)
  have hCK : 0 < CK := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let δ_min : ℝ := min ((τ - P.t₀) / 2) (min (P.t₁ - τ) (min (P.Δ / 2)
    (min (if P.t₁ < τ + P.Δ then (τ + P.Δ - P.t₁) / 2 else (P.t₁ - (τ + P.Δ)) / 2)
      (γ₀ / (2 * CK)))))
  have hδ_min : 0 < δ_min := by
    refine lt_min (half_pos (sub_pos.mpr hτ.1)) (lt_min (sub_pos.mpr hτ.2) (lt_min (half_pos hΔ)
      (lt_min ?_ (div_pos hγ₀ (by positivity)))))
    rcases lt_or_gt_of_ne hτ_ne with hlt | hgt
    · rw [ite_eq_right hlt.not_gt]; exact half_pos (sub_pos.mpr hlt)
    · rw [ite_eq_left hgt]; exact half_pos (sub_pos.mpr hgt)
  have hlam_props : ∀ lam ∈ Ioo 0 δ_min, P.t₀ < τ - lam ∧ lam < P.t₁ - τ ∧ lam < P.Δ / 2 ∧
      (P.t₁ < τ + P.Δ → P.t₁ ≤ τ + P.Δ - lam) ∧ CK * lam ≤ γ₀ / 2 := fun lam hlam ↦ by
    refine ⟨by linarith [hlam.2.trans_le (min_le_left _ _), hτ.1],
      hlam.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      hlam.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      fun hshort ↦ ?_, ?_⟩
    · have hlt := hlam.2.trans_le ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      rw [ite_eq_left hshort] at hlt; linarith
    · have hlt := hlam.2.trans_le ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      have := (lt_div_iff₀ (by positivity : 0 < 2 * CK)).mp hlt; linarith
  let u_lam : ℝ → ℝ → X := retardedNeedle uStar τ v
  let v_lam : ℝ → ℝ → X := fun lam s ↦ P.delayedControl (u_lam lam) (s - P.Δ)
  have hex_x_lam : ∀ lam ∈ Ioo 0 δ_min, ∃ x_lam : ℝ → E,
      P.IsAdmissible x_lam (u_lam lam) ∧ EqOn x_lam xStar (Icc P.t₀ (τ - lam)) ∧
      (∀ t ∈ Icc P.t₀ P.t₁, ‖x_lam t - xStar t‖ ≤ C_seq K * lam) := by
    intro lam hlam
    obtain ⟨hlam_τ0, _, hlam_Δ2, _, hlam_CK_half⟩ := hlam_props lam hlam
    have hlam0 : 0 < lam := hlam.1
    have hlam_Δ : lam < P.Δ := by linarith
    have hlam_CK : CK * lam < γ₀ := hlam_CK_half.trans_lt (half_lt_self hγ₀)
    have hu_lam_pc : IsPiecewiseContinuousOn (u_lam lam) P.t₀ P.t₁ := by
      have h1 : IsPiecewiseContinuousOn (fun s ↦ if s < τ - lam then uStar s else v) P.t₀ τ :=
        (hu_pc.mono_of_continuousWithinAt (Icc_subset_Icc_right hτ.2.le)
          hu_cont_τ.continuousWithinAt).piecewise_lt
            (isPiecewiseContinuousOn_of_continuousOn continuousOn_const) ⟨hlam_τ0, by linarith⟩
      refine (h1.piecewise_lt_split (hu_pc.mono_left hτ.1.le) hτ).congr fun s _ ↦ ?_
      dsimp only [u_lam]; rw [retardedNeedle_apply]
      by_cases hsτ : s < τ
      · by_cases hsl : s < τ - lam
        · simp [hsτ, hsl, not_le.mpr hsl]
        · simp [hsτ, hsl, not_lt.mp hsl]
      · simp [hsτ]
    have hu_lam_maps : MapsTo (u_lam lam) (Icc P.t₀ P.t₁) P.U := fun s hs ↦ by
      dsimp only [u_lam]; rw [retardedNeedle_apply]; split_ifs; exacts [hv_mem, hu_maps hs]
    have hv_lam_apc : IsAlmostPiecewiseContinuousOn (v_lam lam) P.t₀ P.t₁ :=
      isAlmostPiecewiseContinuousOn_delayedControl P hu_lam_pc ht hΔ
    let α : ℝ := τ - lam
    let h_grid : ℝ := (P.t₁ - α) / (K : ℝ)
    have hα_lt : α < P.t₁ := by linarith [hτ.2]
    have hh_pos : 0 < h_grid := div_pos (sub_pos.mpr hα_lt) hK_pos
    have hhL_grid : h_grid * L ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hK_pos.le) hL.le).trans
        hhL_bound
    let g : ℕ → ℝ := fun k ↦ α + (k : ℝ) * h_grid
    have hg0 : g 0 = α := by simp [g]
    have hgK : g K = P.t₁ := by dsimp [g, h_grid]; field_simp [hK_pos.ne']; ring
    have hg_step : ∀ k, g (k + 1) - g k = h_grid := fun k ↦ by dsimp [g]; push_cast; ring
    have hg_mono : Monotone g := fun j k hjk ↦
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) hh_pos.le)
    have hg_sub : ∀ k ≤ K, g k ∈ Icc P.t₀ P.t₁ := fun k hk ↦
      ⟨by linarith [(hg_mono (Nat.zero_le k) : g 0 ≤ g k), hg0], (hg_mono hk).trans_eq hgK⟩
    have hind_x : ∀ k ≤ K, ∃ xk : ℝ → E,
        TauCeti.IsPiecewiseC1On xk P.t₀ (g k) ∧ EqOn xk xStar (Icc P.t₀ α) ∧
        (∀ t ∈ Icc P.t₀ (g k), ‖xk t - xStar t‖ ≤ C_seq k * lam) ∧
        (∃ Fk : Finset ℝ, (Fk : Set ℝ) ⊆ Ioo P.t₀ (g k) ∧ ∀ s ∈ Ioo P.t₀ (g k) \ (Fk : Set ℝ),
          HasDerivAt xk (P.φ s (xk s) (P.delayedState xk (s - P.Δ))
            (u_lam lam s) (v_lam lam s)) s) := by
      intro k hk; induction k with
      | zero =>
        rw [hg0]
        refine ⟨xStar, hx_pc1.mono (by
          rw [uIcc_of_le hlam_τ0.le, uIcc_of_le ht.le]
          exact Icc_subset_Icc_right (by linarith [hτ.2])), eqOn_refl _ _,
          fun t _ ↦ by simp [C_seq], ⟨F_x.filter (· ∈ Ioo P.t₀ α),
            fun _ hr ↦ (Finset.mem_filter.mp hr).2, fun s hs ↦ ?_⟩⟩
        have hs_in : s ∈ Ioo P.t₀ P.t₁ \ (F_x : Set ℝ) := ⟨⟨hs.1.1, hs.1.2.trans hα_lt⟩,
          fun hm ↦ hs.2 (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hm, hs.1⟩))⟩
        have hu_eq : u_lam lam s = uStar s := by
          dsimp only [u_lam]; rw [retardedNeedle_apply]
          exact ite_eq_right fun hm ↦ hs.1.2.not_ge hm.1
        have hv_eq : v_lam lam s = vStar s :=
          delayedControl_retardedNeedle_of_notMem P uStar τ v
            fun hm ↦ hs.1.2.not_ge (hm.1.trans (by linarith))
        rw [hu_eq, hv_eq]; exact hFx_ode s hs_in
      | succ k ih =>
        have hk_le : k ≤ K := Nat.le_of_succ_le hk
        obtain ⟨xk, hxk_pc1, hxk_eq0, hxk_bd, ⟨Fk, hFk_sub, hFk_ode⟩⟩ := ih hk_le
        have hcd : g k < g (k + 1) := by linarith [hg_step k]
        have hsub_step : Icc (g k) (g (k + 1)) ⊆ Icc P.t₀ P.t₁ :=
          Icc_subset_Icc (hg_sub k hk_le).1 (hg_sub (k + 1) hk).2
        have hxk_x0 : xk P.t₀ = P.x₀ := (hxk_eq0 ⟨le_rfl, hlam_τ0.le⟩).trans hx₀
        have hxk_cont : ContinuousOn xk (Icc P.t₀ (g k)) :=
          uIcc_of_le (hg_sub k hk_le).1 ▸ hxk_pc1.continuousOn
        have hsub_del : ∀ s ∈ Icc (g k) (g (k + 1)), s - P.Δ ≤ g k := fun s hs ↦ by
          have hle_diff : s - g k ≤ (P.t₁ - P.t₀) / (K : ℝ) := calc
            s - g k ≤ g (k + 1) - g k := sub_le_sub_right hs.2 _
            _ = h_grid := hg_step k
            _ ≤ (P.t₁ - P.t₀) / (K : ℝ) := div_le_div_of_nonneg_right (by linarith) hK_pos.le
          linarith [hhΔ_bound]
        have hy_in_cont : ContinuousOn (fun s ↦ P.delayedState xk (s - P.Δ))
            (Icc (g k) (g (k + 1))) :=
          (P.continuousOn_delayedState_Iic hxk_cont hxk_x0).comp
            (continuous_id.sub continuous_const).continuousOn fun s hs ↦ mem_Iic.mpr (hsub_del s hs)
        have hCk_le : C_seq k * lam ≤ γ₀ := (mul_le_mul_of_nonneg_right
          ((hC_mono hk_le).trans (le_max_right _ _)) hlam0.le).trans hlam_CK.le
        have hCsucc_le : C_seq (k + 1) * lam ≤ γ₀ := (mul_le_mul_of_nonneg_right
          ((hC_mono hk).trans (le_max_right _ _)) hlam0.le).trans hlam_CK.le
        have hy_bd : ∀ s ∈ Icc (g k) (g (k + 1)),
            ‖P.delayedState xk (s - P.Δ) - P.delayedState xStar (s - P.Δ)‖ ≤ C_seq k * lam := by
          intro s hs; by_cases hlt0 : s - P.Δ ≤ P.t₀
          · rw [P.delayedState_of_le hlt0, P.delayedState_of_le hlt0, sub_self, norm_zero]
            exact mul_nonneg (hC_nn k) hlam0.le
          · have hge0 : P.t₀ < s - P.Δ := not_le.mp hlt0
            rw [P.delayedState_of_gt hge0, P.delayedState_of_gt hge0]
            exact hxk_bd (s - P.Δ) ⟨hge0.le, hsub_del s hs⟩
        have hy_bd_γ₀ := fun s hs ↦ (hy_bd s hs).trans hCk_le
        let w_lam : ℝ → X × X := fun s ↦ (u_lam lam s, v_lam lam s)
        have hw_lam_apc : IsAlmostPiecewiseContinuousOn w_lam (g k) (g (k + 1)) :=
          ((isAlmostPiecewiseContinuousOn_of_pc hu_lam_pc).prodMk hv_lam_apc).mono hcd hsub_step
        have hw_cases : ∀ s ∈ Ico P.t₀ P.t₁, ∀ x y : E,
            ‖x - xStar s‖ ≤ γ₀ → ‖y - P.delayedState xStar (s - P.Δ)‖ ≤ γ₀ →
            ((w_lam s = (uStar s, vStar s) ∨ w_lam s = (v, vStar s) ∨ w_lam s = (uStar s, v)) ∧
              ‖fderiv ℝ (fun z' ↦ P.φ s z' y (w_lam s).1 (w_lam s).2) x‖ ≤ L ∧
              ‖P.φ s x y (w_lam s).1 (w_lam s).2‖ ≤ M) := by
          intro s hs x y hx hy
          by_cases h1 : s ∈ Ico (τ - lam) τ <;> by_cases h2 : s - P.Δ ∈ Ico (τ - lam) τ
          · exfalso; linarith [h1.2, h2.1]
          · have heq : w_lam s = (v, vStar s) := Prod.ext
              (by dsimp only [w_lam, u_lam]; rw [retardedNeedle_apply, ite_eq_left h1])
              (delayedControl_retardedNeedle_of_notMem P uStar τ v h2)
            rw [heq]; exact ⟨Or.inr (Or.inl rfl), (hbd_φx s hs x y hx hy).2.1,
              (hb_φ s hs x y hx hy).2.1⟩
          · have heq : w_lam s = (uStar s, v) := Prod.ext
              (by dsimp only [w_lam, u_lam]; rw [retardedNeedle_apply, ite_eq_right h1])
              (delayedControl_retardedNeedle_of_mem P uStar τ v h2 hlam_τ0.le)
            rw [heq]; exact ⟨Or.inr (Or.inr rfl), (hbd_φx s hs x y hx hy).2.2,
              (hb_φ s hs x y hx hy).2.2⟩
          · have heq : w_lam s = (uStar s, vStar s) := Prod.ext
              (by dsimp only [w_lam, u_lam]; rw [retardedNeedle_apply, ite_eq_right h1])
              (delayedControl_retardedNeedle_of_notMem P uStar τ v h2)
            rw [heq]; exact ⟨Or.inl rfl, (hbd_φx s hs x y hx hy).1, (hb_φ s hs x y hx hy).1⟩
        have hlip_x : ∀ s ∈ Ico (g k) (g (k + 1)), ∀ x₁ x₂ : E, ‖x₁ - xStar s‖ ≤ γ₀ →
            ‖x₂ - xStar s‖ ≤ γ₀ →
            ‖P.φ s x₁ (P.delayedState xk (s - P.Δ)) (w_lam s).1 (w_lam s).2 -
              P.φ s x₂ (P.delayedState xk (s - P.Δ)) (w_lam s).1 (w_lam s).2‖ ≤ L * ‖x₁ - x₂‖ :=
          fun s hs x₁ x₂ hx₁ hx₂ ↦ by
            have hs_t₀₁ : s ∈ Ico P.t₀ P.t₁ :=
              ⟨(hg_sub k hk_le).1.trans hs.1, hs.2.trans_le (hg_sub (k + 1) hk).2⟩
            have hseg_x : ∀ z ∈ segment ℝ x₂ x₁, ‖z - xStar s‖ ≤ γ₀ := fun z hz ↦
              mem_closedBall_iff_norm.mp ((convex_closedBall (xStar s) γ₀).segment_subset
                (mem_closedBall_iff_norm.mpr hx₂) (mem_closedBall_iff_norm.mpr hx₁) hz)
            have hy_s := hy_bd_γ₀ s (Ico_subset_Icc_self hs)
            exact norm_image_sub_le_of_segment
              (g := fun z' ↦ P.φ s z' (P.delayedState xk (s - P.Δ)) (w_lam s).1 (w_lam s).2)
              fun z hz ↦ ⟨(hdiff s (Ico_subset_Icc_self hs_t₀₁) z (P.delayedState xk (s - P.Δ))
                ((hseg_x z hz).trans_lt hγ₀_lt) (hy_s.trans_lt hγ₀_lt)
                (w_lam s).1 (w_lam s).2).2.2.1,
                (hw_cases s hs_t₀₁ z _ (hseg_x z hz) hy_s).2.1⟩
        let ρ_k : ℝ := C_seq (k + 1) * lam
        let B_err : ℝ := 4 * M * lam + (1 / 2) * (C_seq k * lam)
        have hself : ‖xk (g k) - xStar (g k)‖ + B_err ≤ ρ_k / 2 := by
          have hxk_gk := hxk_bd (g k) ⟨(hg_sub k hk_le).1, le_rfl⟩
          dsimp only [B_err, ρ_k, C_seq]; linarith
        have herr_int : ∫ s in (g k)..(g (k + 1)),
            ‖P.φ s (xStar s) (P.delayedState xk (s - P.Δ)) (w_lam s).1 (w_lam s).2 -
              P.φ s (xStar s) (P.delayedState xStar (s - P.Δ)) (uStar s) (vStar s)‖ ≤ B_err := by
          let g_pw : ℝ → E := fun s ↦ P.φ s (xStar s) (P.delayedState xk (s - P.Δ))
            (w_lam s).1 (w_lam s).2
          let g_ref : ℝ → E := fun s ↦ P.φ s (xStar s) (P.delayedState xStar (s - P.Δ))
            (uStar s) (vStar s)
          have hg_pw_int : IntervalIntegrable g_pw volume (g k) (g (k + 1)) :=
            (isAlmostPiecewiseContinuousOn_lipTube_comp P hφ_cont (hx_cont.mono hsub_step)
              hy_in_cont hw_lam_apc fun s hs ↦ ⟨hsub_step hs, by simp [hγ],
                (hy_bd_γ₀ s hs).trans_lt hγ₀_lt⟩).intervalIntegrable hcd.le
          have hg_ref_int : IntervalIntegrable g_ref volume (g k) (g (k + 1)) :=
            href_rhs_int.mono_set (by
              rw [uIcc_of_le hcd.le, uIcc_of_le ht.le]; exact hsub_step)
          let bnd : ℝ → ℝ := fun s ↦
            ((Ico (τ - lam) τ).indicator (fun _ ↦ 2 * M) s +
              (Ico (τ + P.Δ - lam) (τ + P.Δ)).indicator (fun _ ↦ 2 * M) s) +
              L * (C_seq k * lam)
          have hbnd_int : IntervalIntegrable bnd volume (g k) (g (k + 1)) :=
            (intervalIntegrable_indicator_const.add intervalIntegrable_indicator_const).add
              intervalIntegrable_const
          have hpw_le : ∀ s ∈ Ico (g k) (g (k + 1)), ‖g_pw s - g_ref s‖ ≤ bnd s := fun s hs ↦ by
            have hs_t₀₁ : s ∈ Ico P.t₀ P.t₁ :=
              ⟨(hg_sub k hk_le).1.trans hs.1, hs.2.trans_le (hg_sub (k + 1) hk).2⟩
            have hy_s := hy_bd_γ₀ s (Ico_subset_Icc_self hs)
            have hlip_part :
                ‖P.φ s (xStar s) (P.delayedState xk (s - P.Δ)) (uStar s) (vStar s) -
                  P.φ s (xStar s) (P.delayedState xStar (s - P.Δ)) (uStar s) (vStar s)‖ ≤
                  L * (C_seq k * lam) := by
              have h1 := hlip_φ₀ s hs_t₀₁ (xStar s) (P.delayedState xk (s - P.Δ))
                (xStar s) (P.delayedState xStar (s - P.Δ)) (by simp [hγ₀.le]) hy_s
                (by simp [hγ₀.le]) (by simp [hγ₀.le])
              rw [sub_self, norm_zero, zero_add] at h1
              exact h1.trans (mul_le_mul_of_nonneg_left (hy_bd s (Ico_subset_Icc_self hs)) hL.le)
            have hctrl_part :
                ‖P.φ s (xStar s) (P.delayedState xk (s - P.Δ)) (w_lam s).1 (w_lam s).2 -
                  P.φ s (xStar s) (P.delayedState xk (s - P.Δ)) (uStar s) (vStar s)‖ ≤
                  (Ico (τ - lam) τ).indicator (fun _ ↦ 2 * M) s +
                    (Ico (τ + P.Δ - lam) (τ + P.Δ)).indicator (fun _ ↦ 2 * M) s := by
              have hM_pw := (hw_cases s hs_t₀₁ (xStar s) _ (by simp [hγ₀.le]) hy_s).2.2
              have hM_ref := (hb_φ s hs_t₀₁ (xStar s) _ (by simp [hγ₀.le]) hy_s).1
              have hnn1 : 0 ≤ (Ico (τ - lam) τ).indicator (fun _ ↦ 2 * M) s :=
                indicator_nonneg (fun _ _ ↦ by positivity) s
              have hnn2 : 0 ≤ (Ico (τ + P.Δ - lam) (τ + P.Δ)).indicator (fun _ ↦ 2 * M) s :=
                indicator_nonneg (fun _ _ ↦ by positivity) s
              by_cases h1 : s ∈ Ico (τ - lam) τ
              · rw [indicator_of_mem h1]
                exact ((norm_sub_le _ _).trans (add_le_add hM_pw hM_ref)).trans (by linarith)
              · by_cases h2 : s - P.Δ ∈ Ico (τ - lam) τ
                · have hs_del : s ∈ Ico (τ + P.Δ - lam) (τ + P.Δ) :=
                    ⟨by linarith [h2.1], by linarith [h2.2]⟩
                  rw [indicator_of_mem hs_del]
                  exact ((norm_sub_le _ _).trans (add_le_add hM_pw hM_ref)).trans (by linarith)
                · have heq_w : w_lam s = (uStar s, vStar s) := Prod.ext
                    (by dsimp only [w_lam, u_lam]; rw [retardedNeedle_apply, ite_eq_right h1])
                    (delayedControl_retardedNeedle_of_notMem P uStar τ v h2)
                  rw [heq_w, sub_self, norm_zero]; exact add_nonneg hnn1 hnn2
            exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hctrl_part hlip_part)
          have hint1 : ∫ s in (g k)..(g (k + 1)), ‖g_pw s - g_ref s‖ ≤
              ∫ s in (g k)..(g (k + 1)), bnd s := by
            refine intervalIntegral.integral_mono_ae_restrict hcd.le
              (hg_pw_int.sub hg_ref_int).norm hbnd_int ?_
            rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
            filter_upwards [show ∀ᵐ s ∂volume, s ≠ g (k + 1) by simp [ae_iff, measure_singleton]]
              with s hsn hs_mem
            exact hpw_le s ⟨hs_mem.1, hs_mem.2.lt_of_ne hsn⟩
          have hbnd_le : ∫ s in (g k)..(g (k + 1)), bnd s ≤ B_err := by
            have h1 : ∫ s in (g k)..(g (k + 1)),
                (Ico (τ - lam) τ).indicator (fun _ ↦ 2 * M) s ≤ 2 * M * lam :=
              (intervalIntegral_indicator_Ico_const_le hcd.le (by linarith)
                (by positivity)).trans_eq (by ring)
            have h2 : ∫ s in (g k)..(g (k + 1)),
                (Ico (τ + P.Δ - lam) (τ + P.Δ)).indicator (fun _ ↦ 2 * M) s ≤ 2 * M * lam :=
              (intervalIntegral_indicator_Ico_const_le hcd.le (by linarith)
                (by positivity)).trans_eq (by ring)
            have h3 : ∫ _ in (g k)..(g (k + 1)), L * (C_seq k * lam) ≤
                (1 / 2) * (C_seq k * lam) := by
              rw [intervalIntegral.integral_const, smul_eq_mul, hg_step k, ← mul_assoc]
              exact mul_le_mul_of_nonneg_right hhL_grid (mul_nonneg (hC_nn k) hlam0.le)
            dsimp only [bnd, B_err]
            rw [intervalIntegral.integral_add
                (intervalIntegrable_indicator_const.add intervalIntegrable_indicator_const)
                intervalIntegrable_const,
              intervalIntegral.integral_add intervalIntegrable_indicator_const
                intervalIntegrable_indicator_const]
            linarith
          exact hint1.trans hbnd_le
        obtain ⟨x_step, hstep_pc1, hstep_c, hstep_bd, _, ⟨F_s, hFs_sub, hFs_ode⟩⟩ :=
          exists_slab_retarded_step P hcd hsub_step hγ₀ hγ₀_lt (mul_nonneg (hC_nn (k + 1)) hlam0.le)
            hCsucc_le hL (by rw [hg_step k]; exact hhL_grid) hx_cont
            (fun t ht_m ↦ href_int_sub hcd.le hsub_step t ht_m)
            (href_rhs_int.mono_set (by rw [uIcc_of_le hcd.le, uIcc_of_le ht.le]; exact hsub_step))
            hφ_cont hy_in_cont hy_bd_γ₀ hw_lam_apc hlip_x hself herr_int
        let x_next : ℝ → E := fun t ↦ if t ≤ g k then xk t else x_step t
        have hdel_next : ∀ {s : ℝ}, s - P.Δ ≤ g k →
            P.delayedState x_next (s - P.Δ) = P.delayedState xk (s - P.Δ) := fun {s} hs_le ↦ by
          by_cases h0 : s - P.Δ ≤ P.t₀
          · rw [P.delayedState_of_le h0, P.delayedState_of_le h0]
          · rw [P.delayedState_of_gt (not_le.mp h0), P.delayedState_of_gt (not_le.mp h0)]
            exact ite_eq_left hs_le
        refine ⟨x_next, hxk_pc1.if_le hstep_pc1 (hg_sub k hk_le).1 hcd.le hstep_c.symm,
          fun t ht_m ↦ ?_, fun t ht_m ↦ ?_, ⟨insert (g k) (Fk ∪ F_s), ?_, fun s hs ↦ ?_⟩⟩
        · dsimp only [x_next]
          rw [ite_eq_left (ht_m.2.trans ((hg_mono (Nat.zero_le k)).trans_eq' hg0))]
          exact hxk_eq0 ht_m
        · dsimp only [x_next]; split_ifs with hle
          · exact (hxk_bd t ⟨ht_m.1, hle⟩).trans (mul_le_mul_of_nonneg_right
              (hC_mono (Nat.le_succ k)) hlam0.le)
          · exact hstep_bd t ⟨(not_le.mp hle).le, ht_m.2⟩
        · intro r hr; rcases Finset.mem_insert.mp hr with rfl | hr'
          · exact ⟨hlam_τ0.trans_le ((hg_mono (Nat.zero_le k)).trans_eq' hg0), hcd⟩
          · exact (Finset.mem_union.mp hr').elim
              (fun h1 ↦ ⟨(hFk_sub h1).1, (hFk_sub h1).2.trans hcd⟩)
              (fun h2 ↦ ⟨(hg_sub k hk_le).1.trans_lt (hFs_sub h2).1, (hFs_sub h2).2⟩)
        · have hs_ne : s ≠ g k := fun h_eq ↦ hs.2 (by simp [h_eq])
          rcases lt_or_gt_of_ne hs_ne with hlt | hgt
          · have hdx := hFk_ode s ⟨⟨hs.1.1, hlt⟩, fun hm ↦ hs.2 (by simp [hm])⟩
            rw [show xk s = x_next s from (ite_eq_left hlt.le).symm,
              ← hdel_next (by linarith [hlt, hΔ])] at hdx
            exact hdx.congr_of_eventuallyEq (by
              filter_upwards [Iio_mem_nhds hlt] with u hu; exact ite_eq_left hu.le)
          · have hdx := hFs_ode s ⟨⟨hgt, hs.1.2⟩, fun hm ↦ hs.2 (by simp [hm])⟩
            rw [show x_step s = x_next s from (ite_eq_right hgt.not_ge).symm,
              ← hdel_next (hsub_del s ⟨hgt.le, hs.1.2.le⟩)] at hdx
            exact hdx.congr_of_eventuallyEq (by
              filter_upwards [Ioi_mem_nhds hgt] with u hu; exact ite_eq_right hu.not_ge)
    obtain ⟨x_lam, hx_pc1_l, hx_eq0_l, hx_bd_l, hx_ode_l⟩ := hind_x K le_rfl
    rw [hgK] at hx_pc1_l hx_bd_l hx_ode_l
    refine ⟨x_lam, (P.isAdmissible_iff x_lam (u_lam lam)).mpr
      ⟨hx_pc1_l, hu_lam_pc, hu_lam_maps, hu₀_mem, (hx_eq0_l ⟨le_rfl, hlam_τ0.le⟩).trans hx₀,
        hx_ode_l⟩,
      hx_eq0_l, hx_bd_l⟩
  choose! x_lam hx_adm hx_eq0 hx_bd_all using fun (lam : ℝ) ↦
    fun (h : lam ∈ Ioo 0 δ_min) ↦ hex_x_lam lam h
  refine ⟨CK, δ_min, hCK, hδ_min, hlam_props, x_lam, hx_adm, hx_eq0,
    fun lam hlam t ht_m ↦ (hx_bd_all lam hlam t ht_m).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hlam.1.le)⟩

end NeedleConstruction

/-! ### Taylor Remainders and Spike Limits -/

section NeedleEstimates

/-- Simultaneous first-order Taylor remainder bound for `P.φ` and `P.f` inside the tube. -/
lemma needle_tube_fo_err {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : RetardedControlProblem E X)
    {xStar : ℝ → E} {uStar : ℝ → X} {γ γ₀ CK δ_min : ℝ}
    (hγ₀ : 0 < γ₀) (hγ₀_lt : γ₀ < γ) (hCK : 0 ≤ CK)
    (hlam_CK : ∀ lam ∈ Ioo 0 δ_min, CK * lam ≤ γ₀ / 2)
    (hdiff : ∀ t ∈ Icc P.t₀ P.t₁, ∀ x' y' : E,
      ‖x' - xStar t‖ < γ → ‖y' - P.delayedState xStar (t - P.Δ)‖ < γ → ∀ u' v' : X,
        DifferentiableAt ℝ (fun z ↦ P.f t z y' u' v') x' ∧
        DifferentiableAt ℝ (fun z ↦ P.f t x' z u' v') y' ∧
        DifferentiableAt ℝ (fun z ↦ P.φ t z y' u' v') x' ∧
        DifferentiableAt ℝ (fun z ↦ P.φ t x' z u' v') y')
    (heq_derivs : ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Ico P.t₀ P.t₁, ∀ x₁ y₁ x₂ y₂ : E,
      ‖x₁ - xStar s‖ ≤ γ₀ → ‖y₁ - P.delayedState xStar (s - P.Δ)‖ ≤ γ₀ →
      ‖x₂ - xStar s‖ ≤ γ₀ → ‖y₂ - P.delayedState xStar (s - P.Δ)‖ ≤ γ₀ →
      ‖x₁ - x₂‖ < δ → ‖y₁ - y₂‖ < δ →
      ‖fderiv ℝ (fun z ↦ P.φ s z y₁ (uStar s) (P.delayedControl uStar (s - P.Δ))) x₁ -
        fderiv ℝ (fun z ↦ P.φ s z y₂ (uStar s) (P.delayedControl uStar (s - P.Δ))) x₂‖ < ε ∧
      ‖fderiv ℝ (fun z ↦ P.φ s x₁ z (uStar s) (P.delayedControl uStar (s - P.Δ))) y₁ -
        fderiv ℝ (fun z ↦ P.φ s x₂ z (uStar s) (P.delayedControl uStar (s - P.Δ))) y₂‖ < ε ∧
      ‖fderiv ℝ (fun z ↦ P.f s z y₁ (uStar s) (P.delayedControl uStar (s - P.Δ))) x₁ -
        fderiv ℝ (fun z ↦ P.f s z y₂ (uStar s) (P.delayedControl uStar (s - P.Δ))) x₂‖ < ε ∧
      ‖fderiv ℝ (fun z ↦ P.f s x₁ z (uStar s) (P.delayedControl uStar (s - P.Δ))) y₁ -
        fderiv ℝ (fun z ↦ P.f s x₂ z (uStar s) (P.delayedControl uStar (s - P.Δ))) y₂‖ < ε) :
    let vStar : ℝ → X := fun s ↦ P.delayedControl uStar (s - P.Δ)
    ∀ ε₁ > 0, ∃ δ_eq > 0, ∀ {lam s : ℝ}, lam ∈ Ioo 0 δ_min → s ∈ Ico P.t₀ P.t₁ →
      CK * lam < δ_eq → ∀ {x₁ y₁' : E},
      ‖x₁ - xStar s‖ ≤ CK * lam → ‖y₁' - P.delayedState xStar (s - P.Δ)‖ ≤ CK * lam →
      ‖lam⁻¹ • (P.φ s x₁ y₁' (uStar s) (vStar s) -
          P.φ s (xStar s) (P.delayedState xStar (s - P.Δ)) (uStar s) (vStar s)) -
          fderiv ℝ (fun z ↦ P.φ s z (P.delayedState xStar (s - P.Δ)) (uStar s) (vStar s))
            (xStar s) (lam⁻¹ • (x₁ - xStar s)) -
          fderiv ℝ (fun z ↦ P.φ s (xStar s) z (uStar s) (vStar s))
            (P.delayedState xStar (s - P.Δ))
            (lam⁻¹ • (y₁' - P.delayedState xStar (s - P.Δ)))‖ ≤ 2 * ε₁ * CK ∧
      ‖lam⁻¹ • (P.f s x₁ y₁' (uStar s) (vStar s) -
          P.f s (xStar s) (P.delayedState xStar (s - P.Δ)) (uStar s) (vStar s)) -
          fderiv ℝ (fun z ↦ P.f s z (P.delayedState xStar (s - P.Δ)) (uStar s) (vStar s))
            (xStar s) (lam⁻¹ • (x₁ - xStar s)) -
          fderiv ℝ (fun z ↦ P.f s (xStar s) z (uStar s) (vStar s))
            (P.delayedState xStar (s - P.Δ))
            (lam⁻¹ • (y₁' - P.delayedState xStar (s - P.Δ)))‖ ≤ 2 * ε₁ * CK := by
  intro vStar ε₁ hε₁
  obtain ⟨δ_eq, hδ_eq, hd⟩ := heq_derivs ε₁ hε₁
  refine ⟨δ_eq, hδ_eq, fun {lam s} hlam hs hlt {x₁ y₁'} hx₁ hy₁' ↦ ⟨?_, ?_⟩⟩
  · refine tube_first_order_error P hγ₀_lt P.φ
      (fun t ht_m x' y' hx' hy' ↦ (hdiff t ht_m x' y' hx' hy' (uStar t) (vStar t)).2.2.1)
      (fun t ht_m x' y' hx' hy' ↦ (hdiff t ht_m x' y' hx' hy' (uStar t) (vStar t)).2.2.2)
      hs hlam.1 ((hlam_CK lam hlam).trans (half_le_self hγ₀.le)) hx₁ hy₁' hlt hε₁.le hCK
      (fun x' y' hx' hy' hdx' hdy' ↦ (hd s hs x' y' (xStar s) _ hx' hy'
        (by simp [hγ₀.le]) (by simp [hγ₀.le]) hdx' hdy').1.le)
      (fun y' hy' hdy' ↦ (hd s hs (xStar s) y' (xStar s) _ (by simp [hγ₀.le]) hy'
        (by simp [hγ₀.le]) (by simp [hγ₀.le]) (by simpa using hδ_eq) hdy').2.1.le)
  · refine tube_first_order_error P hγ₀_lt P.f
      (fun t ht_m x' y' hx' hy' ↦ (hdiff t ht_m x' y' hx' hy' (uStar t) (vStar t)).1)
      (fun t ht_m x' y' hx' hy' ↦ (hdiff t ht_m x' y' hx' hy' (uStar t) (vStar t)).2.1)
      hs hlam.1 ((hlam_CK lam hlam).trans (half_le_self hγ₀.le)) hx₁ hy₁' hlt hε₁.le hCK
      (fun x' y' hx' hy' hdx' hdy' ↦ (hd s hs x' y' (xStar s) _ hx' hy'
        (by simp [hγ₀.le]) (by simp [hγ₀.le]) hdx' hdy').2.2.1.le)
      (fun y' hy' hdy' ↦ (hd s hs (xStar s) y' (xStar s) _ (by simp [hγ₀.le]) hy'
        (by simp [hγ₀.le]) (by simp [hγ₀.le]) (by simpa using hδ_eq) hdy').2.2.2.le)

/-- Unified needle-spike limit over `[c - lam, c)` for `retardedNeedle uStar τ v`. -/
lemma tendsto_needle_spike {E X F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [TopologicalSpace X]
    (P : RetardedControlProblem E X) (ht : P.t₀ < P.t₁) (hΔ : 0 < P.Δ)
    {xStar : ℝ → E} {uStar : ℝ → X} {γ γ₀ CK δ_min τ c : ℝ}
    (hγ : 0 < γ) (hγ₀ : 0 < γ₀) (hγ₀_lt : γ₀ < γ) (hCK : 0 < CK) (hδ_min : 0 < δ_min)
    (hc : c ∈ Ioo P.t₀ P.t₁) (hc_lo : ∀ lam ∈ Ioo 0 δ_min, P.t₀ ≤ c - lam)
    (hlam_CK : ∀ lam ∈ Ioo 0 δ_min, CK * lam ≤ γ₀ / 2)
    (hx_cont : ContinuousOn xStar (Icc P.t₀ P.t₁))
    (hy_cont : ContinuousOn (fun s ↦ P.delayedState xStar (s - P.Δ)) (Icc P.t₀ P.t₁))
    (hu_pc : IsPiecewiseContinuousOn uStar P.t₀ P.t₁)
    (hu_ref : ContinuousAt uStar c)
    (hv_ref : ContinuousAt (fun s ↦ P.delayedControl uStar (s - P.Δ)) c)
    {v : X} {x_lam : ℝ → ℝ → E} {u_in v_in : ℝ → X}
    (hx_lam_cont : ∀ lam ∈ Ioo 0 δ_min, ContinuousOn (x_lam lam) (Icc P.t₀ P.t₁))
    (hx_lam_x0 : ∀ lam ∈ Ioo 0 δ_min, x_lam lam P.t₀ = P.x₀)
    (hx_bd_all : ∀ lam ∈ Ioo 0 δ_min, ∀ t ∈ Icc P.t₀ P.t₁,
      ‖x_lam lam t - xStar t‖ ≤ CK * lam)
    (hw_in : IsAlmostPiecewiseContinuousOn (fun s ↦ (u_in s, v_in s)) P.t₀ P.t₁)
    (hu_in : ContinuousAt u_in c) (hv_in : ContinuousAt v_in c)
    (hu_eq : ∀ lam ∈ Ioo 0 δ_min, ∀ s ∈ Ico (c - lam) c,
      retardedNeedle uStar τ v lam s = u_in s)
    (hv_eq : ∀ lam ∈ Ioo 0 δ_min, ∀ s ∈ Ico (c - lam) c,
      P.delayedControl (retardedNeedle uStar τ v lam) (s - P.Δ) = v_in s)
    {Ψ : ℝ × E × E × X × X → F} (hΨ : ContinuousOn Ψ (P.lipTube xStar γ)) :
    Tendsto (fun lam ↦ lam⁻¹ • ∫ s in (c - lam)..c,
        (Ψ (s, x_lam lam s, P.delayedState (x_lam lam) (s - P.Δ),
            retardedNeedle uStar τ v lam s,
            P.delayedControl (retardedNeedle uStar τ v lam) (s - P.Δ)) -
          Ψ (s, xStar s, P.delayedState xStar (s - P.Δ),
            uStar s, P.delayedControl uStar (s - P.Δ)))) (𝓝[>] 0)
      (𝓝 (Ψ (c, xStar c, P.delayedState xStar (c - P.Δ), u_in c, v_in c) -
        Ψ (c, xStar c, P.delayedState xStar (c - P.Δ),
          uStar c, P.delayedControl uStar (c - P.Δ)))) := by
  let vStar : ℝ → X := fun s ↦ P.delayedControl uStar (s - P.Δ)
  have hlim := tendsto_needle_diff P ht hγ hγ₀_lt hCK hδ_min hc hc_lo
    (fun lam hlam ↦ (hlam_CK lam hlam).trans (half_le_self hγ₀.le))
    hx_cont hy_cont hΨ hx_lam_cont
    (fun lam hlam ↦ P.continuousOn_delayedState_sub (hx_lam_cont lam hlam)
      (hx_lam_x0 lam hlam) hΔ.le)
    hx_bd_all
    (fun lam hlam s hs ↦ delayedState_sub_norm_le P (mul_nonneg hCK.le hlam.1.le)
      (hx_bd_all lam hlam) hs.2 hΔ.le)
    hw_in ((isAlmostPiecewiseContinuousOn_of_pc hu_pc).prodMk
      (isAlmostPiecewiseContinuousOn_delayedControl P hu_pc ht hΔ))
    hu_in hv_in hu_ref hv_ref
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ_min] with lam hlam
  congr 1; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [show ∀ᵐ s ∂volume, s ≠ c by simp [ae_iff, measure_singleton]] with s hsn hs_m
  rw [uIoc_of_le (by linarith [hlam.1])] at hs_m
  have hs_in : s ∈ Ico (c - lam) c := ⟨hs_m.1.le, hs_m.2.lt_of_ne hsn⟩
  rw [hu_eq lam hlam s hs_in, hv_eq lam hlam s hs_in]

end NeedleEstimates

end Papers.arxiv_2503_07134
