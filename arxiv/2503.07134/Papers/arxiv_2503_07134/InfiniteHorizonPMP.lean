module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Tauchnitz, "Optimal control problems
   with free right end point", arXiv:2503.07134, https://arxiv.org/abs/2503.07134. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.07134/README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import Papers.arxiv_2503_07134.HalfLineSpaces
public import Papers.arxiv_2503_07134.InfiniteHorizon
public import Papers.arxiv_2503_07134.InfiniteHorizonPathologies
public import Papers.arxiv_2503_07134.StandardProblemCore

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_07134.LinearHalfLineODE
import Papers.arxiv_2503_07134.NonlinearIntegralEquations
import Papers.arxiv_2503_07134.PiecewiseSpaces
import Papers.arxiv_2503_07134.StandardProblem
import Papers.arxiv_2503_07134.VolterraExistence
import TauCeti.Order.Interval.Finite

/-!
# Infinite-Horizon Optimal Control: Repaired Pontryagin Maximum Principles

This module completes Section 3.2 (`3-2-PMP.tex:72-135`) of Nico Tauchnitz's monograph *Optimal
control problems with free right end point* (`arXiv:2503.07134v1`) under standard Lean axioms,
building on `InfiniteHorizon`. Arrow sufficiency (`3-4-Arrow.tex`) lives in
`InfiniteHorizonArrow`.

## Main declarations

* `infinite_horizon_pmp_of_needle`: repaired infinite-horizon Pontryagin maximum principle
  conditional on global needle-trajectory existence, uniform convergence on `[0, ∞)`, and
  integrable domination of the discounted quotient.
* `infinite_horizon_pmp_uniform_L1`: constructive uniform-`L¹` tube-bound repair deriving
  global needle trajectories, uniform convergence, domination, and `IsLimRegular` via
  stepwise Banach contraction and half-line Gronwall stability.

## Source correspondence

* `3-2-PMP.tex` (Remark and proof, lines 72–135): `infinite_horizon_pmp_of_needle`,
  `infinite_horizon_pmp_uniform_L1`.

## Formalization notes

* `3-2-PMP.tex:46-69` (`SatzPMPUHA`): refuted in `InfiniteHorizon.satzPMPUHA_counterexample`. The
  remark at `3-2-PMP.tex:72-77` acknowledges that global existence and uniform convergence of `x_λ`
  on `[0, ∞)` are missing; `infinite_horizon_pmp_of_needle` and `infinite_horizon_pmp_uniform_L1`
  formalize both repaired forms.
-/

public section

namespace Papers.arxiv_2503_07134

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

/-! ### Repaired Infinite-Horizon Pontryagin Maximum Principle (`3-2-PMP.tex:72-135`) -/

section RepairedPMP

private lemma hasObjective_of_tube {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [ProperSpace X] {P : InfiniteHorizonControlProblem E X}
    {xStar x : ℝ → E} {u : ℝ → X} {γ : ℝ} (hϱ : 0 < P.ϱ)
    (hadm : P.IsAdmissible x u) (hreg : P.IsLipRegularWith xStar γ)
    (hx_tube : ∀ t ≥ 0, ‖x t - xStar t‖ < γ) :
    IntegrableOn (fun t ↦ Real.exp (-P.ϱ * t) * P.f t (x t) (u t)) (Ici 0) ∧
    P.HasObjective x u
      (∫ t in Ioi (0 : ℝ), Real.exp (-P.ϱ * t) * P.f t (x t) (u t)) := by
  obtain ⟨hx_pc1, hu_pc, _, _, _⟩ := (P.isAdmissible_iff _ _).mp hadm
  obtain ⟨Cu, hCu⟩ := hu_pc.1
  obtain ⟨hf_c, _, ⟨C, hC⟩, _⟩ := ((P.isLipRegularWith_iff _ _).mp hreg).2
    (Metric.closedBall 0 Cu) (isCompact_closedBall 0 Cu)
  have hu_U₁ : ∀ t ≥ 0, u t ∈ Metric.closedBall 0 Cu := fun t ht ↦
    mem_closedBall_zero_iff.mpr (hCu t ht)
  have hf_loc := isLocallyPiecewiseContinuousHalfLine_comp_tube isClosed_closedBall hf_c
    hx_pc1.continuousOn hx_tube hu_pc.locally hu_U₁
  have hint : IntegrableOn (fun t ↦ Real.exp (-P.ϱ * t) * P.f t (x t) (u t)) (Ici 0) := by
    refine integrableOn_exp_mul_of_bdd C hϱ ?_ fun t ht ↦ ?_
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
        |>.aestronglyMeasurable measurableSet_Ici).mul
          (aestronglyMeasurable_Ici_of_halfLine hf_loc)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left
        (hC (t, x t, u t) ⟨ht, hx_tube t ht, hu_U₁ t ht⟩).1 (Real.exp_pos _).le).trans_eq
        (mul_comm _ _)
  exact ⟨hint, P.hasObjective_of_integrableOn hint⟩

private lemma infinite_horizon_shadow_price {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup X] [ProperSpace X]
    {P : InfiniteHorizonControlProblem E X} {xStar p y : ℝ → E} {uStar : ℝ → X} {γ τ : ℝ}
    (hϱ : 0 < P.ϱ) (hτ : 0 ≤ τ) (hadm : P.IsAdmissible xStar uStar)
    (hreg : P.IsLipRegularWith xStar γ) (hp : IsPiecewiseC1HalfLine p)
    (hp_lim : Tendsto p atTop (𝓝 0))
    (hp_ode : ∀ t ≥ 0, derivWithin p (Ici t) t =
      -gradient (fun z ↦ infiniteHorizonPontryagin P t z (uStar t) (p t)) (xStar t))
    (hy : IsPiecewiseC1HalfLine y) (hy_lim : ∃ yInf : E, Tendsto y atTop (𝓝 yInf))
    (hy_ode : ∀ t ≥ τ, derivWithin y (Ici t) t =
      fderiv ℝ (fun z ↦ P.φ t z (uStar t)) (xStar t) (y t)) :
    ⟪p τ, y τ⟫_ℝ = -∫ t in Ioi τ,
      Real.exp (-P.ϱ * t) * ⟪gradient (fun z ↦ P.f t z (uStar t)) (xStar t), y t⟫_ℝ ∧
    IntegrableOn (fun t ↦
      Real.exp (-P.ϱ * t) * ⟪gradient (fun z ↦ P.f t z (uStar t)) (xStar t), y t⟫_ℝ)
      (Ioi τ) := by
  obtain ⟨hx_pc1, hu_pc, _, _, _⟩ := (P.isAdmissible_iff _ _).mp hadm
  obtain ⟨Cu, hCu⟩ := hu_pc.1
  let U₁ : Set X := Metric.closedBall 0 Cu
  have hu_U₁ : ∀ t ≥ 0, uStar t ∈ U₁ := fun t ht ↦ mem_closedBall_zero_iff.mpr (hCu t ht)
  obtain ⟨hγ, hreg_U₁⟩ := (P.isLipRegularWith_iff _ _).mp hreg
  obtain ⟨_, _, _, hdiff, hfx_cont, _, ⟨Cf, hCf⟩⟩ := hreg_U₁ U₁ (isCompact_closedBall 0 Cu)
  obtain ⟨Cy, hCy⟩ := hy.1
  have hfx_loc := isLocallyPiecewiseContinuousHalfLine_comp_tube isClosed_closedBall hfx_cont
    hx_pc1.continuousOn (fun _ _ ↦ by simp [hγ]) hu_pc.locally hu_U₁
  let g : ℝ → ℝ :=
    fun t ↦ Real.exp (-P.ϱ * t) * ⟪gradient (fun z ↦ P.f t z (uStar t)) (xStar t), y t⟫_ℝ
  have hg_loc : IsLocallyPiecewiseContinuousHalfLine g := by
    have hgrad_loc : IsLocallyPiecewiseContinuousHalfLine
        (fun t ↦ gradient (fun z ↦ P.f t z (uStar t)) (xStar t)) :=
      (hfx_loc.comp_continuous (InnerProductSpace.toDual ℝ E).symm.continuous).congr fun t ht ↦
        (hdiff t ht (xStar t) (by simp [hγ]) (uStar t)
          (hu_U₁ t ht)).1.hasFDerivAt.hasGradientAt.gradient.symm
    exact isLocallyPiecewiseContinuousHalfLine_map₂ continuous_mul
      (isLocallyPiecewiseContinuousHalfLine_of_continuousOn
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
      (isLocallyPiecewiseContinuousHalfLine_map₂ continuous_inner hgrad_loc
        (isLocallyPiecewiseContinuousHalfLine_of_continuousOn hy.continuousOn))
  have hg_int : IntegrableOn g (Ioi τ) := by
    refine (integrableOn_exp_mul_of_bdd (Cf * max Cy 0) hϱ
      (aestronglyMeasurable_Ici_of_halfLine hg_loc) fun t ht ↦ ?_).mono_set
      (Ioi_subset_Ici hτ)
    have hdf := (hdiff t ht (xStar t) (by simp [hγ]) (uStar t) (hu_U₁ t ht)).1
    have hgn : ‖gradient (fun z ↦ P.f t z (uStar t)) (xStar t)‖ ≤ Cf := by
      rw [← LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ E),
        ← (hasGradientAt_iff_hasFDerivAt.mp hdf.hasGradientAt).fderiv]
      exact (hCf (t, xStar t, uStar t) ⟨ht, by simp [hγ], hu_U₁ t ht⟩).1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-P.ϱ * t) * |⟪gradient (fun z ↦ P.f t z (uStar t)) (xStar t), y t⟫_ℝ|
        ≤ Real.exp (-P.ϱ * t) *
            (‖gradient (fun z ↦ P.f t z (uStar t)) (xStar t)‖ * ‖y t‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (Real.exp_pos _).le
      _ ≤ Real.exp (-P.ϱ * t) * (Cf * max Cy 0) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hgn ((hCy t ht).trans (le_max_left _ _))
            (norm_nonneg _) ((norm_nonneg _).trans hgn)) (Real.exp_pos _).le
      _ = (Cf * max Cy 0) * Real.exp (-P.ϱ * t) := mul_comm _ _
  have hT_eq : ∀ T ≥ τ, ⟪p T, y T⟫_ℝ - ⟪p τ, y τ⟫_ℝ = ∫ t in τ..T, g t := fun T hT ↦ by
    rw [← intervalIntegral_inner_pwDeriv_eq_sub
      (hp.mono hτ (hτ.trans hT)) (hy.mono hτ (hτ.trans hT)) hT]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (by simp : volume ({T} : Set ℝ) = 0)] with t ht_ne ht_u
    rw [uIoc_of_le hT] at ht_u
    have ht0 : 0 ≤ t := hτ.trans ht_u.1.le
    have hd := hdiff t ht0 (xStar t) (by simp [hγ]) (uStar t) (hu_U₁ t ht0)
    rw [pwDeriv_of_lt (ht_u.2.lt_of_ne ht_ne), pwDeriv_of_lt (ht_u.2.lt_of_ne ht_ne),
      hp_ode t ht0, hy_ode t ht_u.1.le, gradient_infiniteHorizonPontryagin P (p t) hd.2 hd.1,
      neg_sub, inner_sub_left, inner_clmAdjoint_left, inner_smul_left]
    simp only [g, conj_trivial]; ring
  obtain ⟨yInf, hy_t⟩ := hy_lim
  have hpy_lim : Tendsto (fun T : ℝ ↦ ⟪p T, y T⟫_ℝ - ⟪p τ, y τ⟫_ℝ) atTop (𝓝 (-⟪p τ, y τ⟫_ℝ)) := by
    have h1 : Tendsto (fun T : ℝ ↦ ⟪p T, y T⟫_ℝ - ⟪p τ, y τ⟫_ℝ) atTop
        (𝓝 (⟪(0 : E), yInf⟫_ℝ - ⟪p τ, y τ⟫_ℝ)) := (hp_lim.inner hy_t).sub tendsto_const_nhds
    simpa using h1
  have hint_lim : Tendsto (fun T : ℝ ↦ ⟪p T, y T⟫_ℝ - ⟪p τ, y τ⟫_ℝ) atTop
      (𝓝 (∫ t in Ioi τ, g t)) :=
    (intervalIntegral_tendsto_integral_Ioi τ hg_int tendsto_id).congr'
      (eventually_ge_atTop τ |>.mono fun T hT ↦ (hT_eq T hT).symm)
  exact ⟨by linarith [tendsto_nhds_unique hpy_lim hint_lim], hg_int⟩

private lemma isVolterraLipschitzOn_of_halfLine {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X] {P : InfiniteHorizonControlProblem E X}
    {xStar : ℝ → E} {u : ℝ → X} {U₁ : Set X} {a b γ₀ γ L M : ℝ}
    (hab : a < b) (ha0 : 0 ≤ a) (_hγ₀ : 0 < γ₀) (hγ : γ₀ < γ) (hL : 0 < L) (hM : 0 < M)
    (hU₁ : IsClosed U₁) (hφ_cont : ContinuousOn (fun q : ℝ × E × X ↦ P.φ q.1 q.2.1 q.2.2)
      {q | 0 ≤ q.1 ∧ ‖q.2.1 - xStar q.1‖ < γ ∧ q.2.2 ∈ U₁})
    (hφ_diff : ∀ t ≥ 0, ∀ x' : E, ‖x' - xStar t‖ < γ → ∀ w ∈ U₁,
      DifferentiableAt ℝ (fun y ↦ P.φ t y w) x')
    (hφ_bd : ∀ q : ℝ × E × X, 0 ≤ q.1 → ‖q.2.1 - xStar q.1‖ < γ → q.2.2 ∈ U₁ →
      ‖P.φ q.1 q.2.1 q.2.2‖ ≤ M)
    (hφ_lip : ∀ q : ℝ × E × X, 0 ≤ q.1 → ‖q.2.1 - xStar q.1‖ < γ → q.2.2 ∈ U₁ →
      ‖fderiv ℝ (fun y ↦ P.φ q.1 y q.2.2) q.2.1‖ ≤ L)
    (hu : IsPiecewiseContinuousOn u a b) (hu_mem : MapsTo u (Icc a b) U₁) :
    IsVolterraLipschitzOn (fun _ s x ↦ P.φ s x (u s)) (volterraStripS xStar a b γ₀) a b L M := by
  obtain ⟨N, s, g, hs_mono, hs0, hslast, hg_cont, hg_eq, hgb⟩ :=
    hu.exists_continuousExtension_pieces hab
  have hs_sub : ∀ i : Fin (N + 1), Icc (s i.castSucc) (s i.succ) ⊆ Icc a b := fun i _ hr ↦
    ⟨hs0 ▸ (hs_mono.monotone (Fin.zero_le _) |>.trans hr.1),
      hr.2.trans (hslast ▸ hs_mono.monotone (Fin.le_last _))⟩
  have hg_memU : ∀ i : Fin (N + 1), ∀ r ∈ Icc (s i.castSucc) (s i.succ), g i r ∈ U₁ := by
    intro i r hr
    rcases hr.2.eq_or_lt with rfl | hlt_r
    · have hlt_i : s i.castSucc < s i.succ := hs_mono Fin.castSucc_lt_succ
      have hne : (𝓝[<] s i.succ).NeBot := nhdsLT_neBot_of_exists_lt ⟨s i.castSucc, hlt_i⟩
      have hlim : Tendsto (g i) (𝓝[<] s i.succ) (𝓝 (g i (s i.succ))) :=
        ((hg_cont i _ (right_mem_Icc.mpr hlt_i.le)).tendsto).comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within id
            (tendsto_id.mono_left nhdsWithin_le_nhds) (by
              filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlt_i),
                self_mem_nhdsWithin] with w h1 h2; exact ⟨h1.le, h2.le⟩))
      refine hU₁.mem_of_tendsto hlim ?_
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlt_i), self_mem_nhdsWithin] with w h1 h2
      rw [hg_eq i ⟨h1.le, h2⟩]; exact hu_mem (hs_sub i ⟨h1.le, h2.le⟩)
    · rw [hg_eq i ⟨hr.1, hlt_r⟩]; exact hu_mem (hs_sub i hr)
  refine ⟨hab, hL, hM, ⟨N, s, fun i p ↦ P.φ p.2.1 p.2.2 (g i p.2.1), hs_mono, hs0, hslast,
    fun i ↦ hφ_cont.comp (f := fun p : ℝ × ℝ × E ↦ (p.2.1, p.2.2, g i p.2.1))
      (continuous_snd.fst.continuousOn.prodMk (continuous_snd.snd.continuousOn.prodMk
        ((hg_cont i).comp (f := fun p : ℝ × ℝ × E ↦ p.2.1) continuous_snd.fst.continuousOn
          fun _ hp ↦ hp.2))) fun p hp ↦
      ⟨ha0.trans (hs_sub i hp.2).1, (mem_volterraStripS_iff.mp hp.1).2.2.trans_lt hγ,
        hg_memU i p.2.1 hp.2⟩,
    fun i p _ hmem ↦ by dsimp only; rw [hg_eq i hmem],
    fun t x _ ↦ by dsimp only; rw [hgb]⟩, fun t s x₁ x₂ h₁ h₂ ↦ ?_, fun t s x hx ↦ ?_⟩
  · have h₁' := mem_volterraStripS_iff.mp h₁; have h₂' := mem_volterraStripS_iff.mp h₂
    have hs0' : 0 ≤ s := ha0.trans h₁'.2.1.1
    exact (convex_ball (xStar s) γ).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy ↦ hφ_diff s hs0' y (by simpa [Metric.mem_ball, dist_eq_norm] using hy) (u s)
        (hu_mem h₁'.2.1))
      (fun y hy ↦ hφ_lip (s, y, u s) hs0' (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
        (hu_mem h₁'.2.1))
      (by simpa [Metric.mem_ball, dist_eq_norm] using h₂'.2.2.trans_lt hγ)
      (by simpa [Metric.mem_ball, dist_eq_norm] using h₁'.2.2.trans_lt hγ)
  · have hx' := mem_volterraStripS_iff.mp hx
    exact hφ_bd (s, x, u s) (ha0.trans hx'.2.1.1) (hx'.2.2.trans_lt hγ) (hu_mem hx'.2.1)

private lemma exists_finset_needle_subproblem {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] [NormedAddCommGroup X] [ProperSpace X]
    {P : InfiniteHorizonControlProblem E X} {xStar : ℝ → E} {uStar : ℝ → X} {γ T : ℝ}
    (hT : 0 < T) (hadm : P.IsAdmissible xStar uStar) (hreg : P.IsLipRegularWith xStar γ)
    (hu_T : IsPiecewiseContinuousOn uStar 0 T) (R : ℝ)
    (hu_R : ∀ t ≥ 0, uStar t ∈ Metric.closedBall (0 : X) R) :
    ∃ F : Finset ℝ, (F : Set ℝ) ⊆ Ioo 0 T ∧
      ∀ τ ∈ Ioo 0 T \ (F : Set ℝ), ∀ v ∈ P.U ∩ Metric.closedBall (0 : X) R,
        ∃ (lam₀ : ℝ) (x_T : ℝ → ℝ → E) (y : ℝ → E),
          0 < lam₀ ∧ TauCeti.IsPiecewiseC1On y τ T ∧
          y τ = P.φ τ (xStar τ) v - P.φ τ (xStar τ) (uStar τ) ∧
          (∀ t ∈ Icc τ T,
            y t = y τ + ∫ s in τ..t, fderiv ℝ (fun z ↦ P.φ s z (uStar s)) (xStar s) (y s)) ∧
          (∀ lam ∈ Ioo 0 lam₀,
            ContinuousOn (x_T lam) (Icc 0 T) ∧
            (∀ t ∈ Icc 0 T,
              x_T lam t = P.x₀ + ∫ s in (0 : ℝ)..t,
                P.φ s (x_T lam s) (halfLineNeedle uStar v τ lam s)) ∧
            (∀ t ∈ Icc 0 T, ‖x_T lam t - xStar t‖ < γ)) ∧
          TendstoUniformlyOn x_T xStar (𝓝[>] 0) (Icc 0 T) ∧
          TendstoUniformlyOn (fun lam t ↦ lam⁻¹ • (x_T lam t - xStar t)) y (𝓝[>] 0) (Icc τ T) ∧
          Tendsto (fun lam ↦ lam⁻¹ * (∫ t in (0 : ℝ)..T,
              Real.exp (-P.ϱ * t) *
                (P.f t (x_T lam t) (halfLineNeedle uStar v τ lam t) -
                  P.f t (xStar t) (uStar t)))) (𝓝[>] 0)
            (𝓝 (Real.exp (-P.ϱ * τ) * (P.f τ (xStar τ) v - P.f τ (xStar τ) (uStar τ)) +
              ∫ t in τ..T,
                Real.exp (-P.ϱ * t) *
                  ⟪gradient (fun z ↦ P.f t z (uStar t)) (xStar t), y t⟫_ℝ)) := by
  let K : Set X := Metric.closedBall 0 R
  obtain ⟨hx_pc1, _, hu_mem, _, _⟩ := (P.isAdmissible_iff _ _).mp hadm
  obtain ⟨hγ, hreg_K⟩ := (P.isLipRegularWith_iff _ _).mp hreg
  obtain ⟨hf_c, hφ_c, _, hdiff, hfx_c, hφx_c, _⟩ := hreg_K K (isCompact_closedBall 0 R)
  let P_T : StandardControlProblem E K :=
    ⟨0, T, P.x₀, Subtype.val ⁻¹' (P.U ∩ K),
     (fun t x w ↦ Real.exp (-P.ϱ * t) * P.f t x w.1), (fun t x w ↦ P.φ t x w.1), fun _ ↦ 0⟩
  let uK : ℝ → K := fun t ↦
    ⟨if 0 ≤ t then uStar t else uStar 0,
      by split_ifs with ht <;> [exact hu_R t ht; exact hu_R 0 le_rfl]⟩
  have huK_eq : ∀ t ≥ 0, (uK t).1 = uStar t := fun t ht ↦ by simp [uK, ht]
  have huK_pc : IsPiecewiseContinuousOn uK 0 T := by
    obtain ⟨S, hS, hc, hj⟩ := hu_T
    refine ⟨S, hS, fun t ht ↦ tendsto_subtype_rng.mpr
      ((hc t ht).congr (fun s hs ↦ huK_eq s hs.1) (huK_eq t ht.1.1)), fun r hr ↦ ?_⟩
    have hr_oo := hS hr; obtain ⟨hR, l, hL⟩ := hj r hr
    have hl_mem : l ∈ K := isClosed_closedBall.mem_of_tendsto hL <| by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hr_oo.1), self_mem_nhdsWithin] with s h1 _
      exact hu_R s h1.le
    refine ⟨tendsto_subtype_rng.mpr
        (hR.congr (fun s hs ↦ huK_eq s (hr_oo.1.le.trans hs)) (huK_eq r hr_oo.1.le)),
      ⟨l, hl_mem⟩, tendsto_subtype_rng.mpr (hL.congr' (by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hr_oo.1)] with s hs
        exact (huK_eq s hs.le).symm))⟩
  have hmap_cont : ContinuousOn (fun q : ℝ × E × K ↦ (q.1, q.2.1, q.2.2.1))
      {q | q.1 ∈ Icc 0 T ∧ ‖q.2.1 - xStar q.1‖ < γ} :=
    continuous_fst.continuousOn.prodMk (continuous_snd.fst.continuousOn.prodMk
      (continuous_subtype_val.comp continuous_snd.snd).continuousOn)
  have hmap_maps : MapsTo (fun q : ℝ × E × K ↦ (q.1, q.2.1, q.2.2.1))
      {q | q.1 ∈ Icc 0 T ∧ ‖q.2.1 - xStar q.1‖ < γ}
      {q | 0 ≤ q.1 ∧ ‖q.2.1 - xStar q.1‖ < γ ∧ q.2.2 ∈ K} :=
    fun q hq ↦ ⟨hq.1.1, hq.2, q.2.2.2⟩
  have hPT_reg : P_T.IsLipRegularWith xStar γ := by
    refine (P_T.isLipRegularWith_iff _ _).mpr ⟨hγ,
      (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn.mul
        (hf_c.comp hmap_cont hmap_maps),
      hφ_c.comp hmap_cont hmap_maps,
      fun t ht x' hx' w ↦ let hd := hdiff t ht.1 x' hx' w.1 w.2; ⟨hd.1.const_mul _, hd.2⟩,
      ContinuousOn.congr
        ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn.smul
          (hfx_c.comp hmap_cont hmap_maps)) (fun q hq ↦ by
          have hd := (hdiff q.1 hq.1.1 q.2.1 hq.2 q.2.2.1 q.2.2.2).1
          have h_smul : (fun y ↦ Real.exp (-P.ϱ * q.1) * P.f q.1 y q.2.2.1) =
              Real.exp (-P.ϱ * q.1) • fun y ↦ P.f q.1 y q.2.2.1 := funext fun _ ↦ rfl
          change fderiv ℝ (fun y ↦ Real.exp (-P.ϱ * q.1) * P.f q.1 y q.2.2.1) q.2.1 = _
          rw [h_smul, (hd.hasFDerivAt.const_smul (Real.exp (-P.ϱ * q.1))).fderiv]; rfl),
      hφx_c.comp hmap_cont hmap_maps, contDiffAt_const⟩
  have hφ_star_pc : IsPiecewiseContinuousOn (fun t ↦ P_T.φ t (xStar t) (uK t)) 0 T :=
    isPiecewiseContinuousOn_comp_strip hT.le
      (hφ_c.comp hmap_cont hmap_maps) (uIcc_of_le hT.le ▸ (hx_pc1.2 T hT.le).continuousOn)
      (fun _ _ ↦ by simp [hγ]) huK_pc
  have hPT_adm : P_T.IsAdmissible xStar uK :=
    P_T.isAdmissible_of_integral_eq hT huK_pc
      (fun t ht ↦ ⟨by rw [huK_eq t ht.1]; exact hu_mem ht.1, (uK t).2⟩) hφ_star_pc
      fun t ht ↦ by simpa [P_T, huK_eq t ht.1] using
        (hadm.integral_eq ht.1).trans (by
          congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [huK_eq s (uIcc_of_le ht.1 ▸ hs).1])
  obtain ⟨F, hF_sub, hneedle⟩ :=
    exists_needleVariation_trajectory hPT_adm (hPT_reg.isPiecewiseLipRegularWith hT)
  refine ⟨F, hF_sub, fun τ hτ v hv ↦ ?_⟩
  obtain ⟨lam₀, x_T, y, hlam₀, hy_pc1, hy_τ, hy_int, _, hadm_l, hunif_x, _, hunif_y, hJ_lim⟩ :=
    hneedle τ hτ ⟨v, hv.2⟩ hv
  have hu_needle_eq : ∀ lam t, 0 ≤ t →
      (needleControl uK τ ⟨v, hv.2⟩ lam t).1 = halfLineNeedle uStar v τ lam t := fun lam t ht ↦ by
    rw [needleControl_def, halfLineNeedle_apply]
    dsimp only
    split_ifs <;> [rfl; rw [huK_eq t ht]]
  refine ⟨lam₀, x_T, y, hlam₀, hy_pc1, by simpa [P_T, huK_eq τ hτ.1.1.le] using hy_τ,
    fun t ht ↦ by
      rw [hy_int t ht]; congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
      simp [P_T, huK_eq s (hτ.1.1.le.trans (uIcc_of_le ht.1 ▸ hs).1)],
    fun lam hlam ↦ ?_, hunif_x, hunif_y, ?_⟩
  · obtain ⟨hadm_PT, _, hx_γ⟩ := hadm_l lam hlam
    have hPT_adm' := (P_T.isAdmissible_iff _ _).mp hadm_PT
    have hxT_c : ContinuousOn (x_T lam) (Icc 0 T) := uIcc_of_le hT.le ▸ hPT_adm'.2.1.continuousOn
    have hφ_pc := isPiecewiseContinuousOn_comp_strip hT.le (hφ_c.comp hmap_cont hmap_maps)
      hxT_c hx_γ hPT_adm'.2.2.1
    have hint_PT := (P_T.pwDeriv_eq_iff_integral_eq hT hPT_adm'.2.1 hPT_adm'.2.2.2.2.1 hφ_pc).mp
      hPT_adm'.2.2.2.2.2
    refine ⟨hxT_c, fun t ht ↦ ?_, hx_γ⟩
    rw [hint_PT t ht]; congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    simp [P_T, hu_needle_eq lam s (uIcc_of_le ht.1 ▸ hs).1]
  · have hgrad_congr :
        (P_T.f τ (xStar τ) ⟨v, hv.2⟩ - P_T.f τ (xStar τ) (uK τ) +
          (∫ t in τ..T, ⟪gradient (fun z ↦ P_T.f t z (uK t)) (xStar t), y t⟫_ℝ) +
          ⟪gradient P_T.S (xStar P_T.t₁), y P_T.t₁⟫_ℝ) =
        Real.exp (-P.ϱ * τ) * (P.f τ (xStar τ) v - P.f τ (xStar τ) (uStar τ)) +
          ∫ t in τ..T,
            Real.exp (-P.ϱ * t) * ⟪gradient (fun z ↦ P.f t z (uStar t)) (xStar t), y t⟫_ℝ := by
      have hS0 : gradient P_T.S (xStar P_T.t₁) = 0 :=
        (hasGradientAt_const (c := (0 : ℝ)) (x := xStar P_T.t₁)).gradient
      have hcongr_int : ∫ t in τ..T, ⟪gradient (fun z ↦ P_T.f t z (uK t)) (xStar t), y t⟫_ℝ =
          ∫ t in τ..T, Real.exp (-P.ϱ * t) *
            ⟪gradient (fun z ↦ P.f t z (uStar t)) (xStar t), y t⟫_ℝ := by
        refine intervalIntegral.integral_congr fun t ht_u ↦ ?_
        have ht0 : 0 ≤ t := hτ.1.1.le.trans (uIcc_of_le hτ.1.2.le ▸ ht_u).1
        have hd := (hdiff t ht0 (xStar t) (by simp [hγ]) (uStar t) (hu_R t ht0)).1
        have hfeq : (fun z ↦ P_T.f t z (uK t)) =
            Real.exp (-P.ϱ * t) • fun z ↦ P.f t z (uStar t) := by
          ext z; simp [P_T, huK_eq t ht0]
        have hfd : HasFDerivAt (fun z ↦ P_T.f t z (uK t))
            (Real.exp (-P.ϱ * t) • fderiv ℝ (fun z ↦ P.f t z (uStar t)) (xStar t))
            (xStar t) := by
          rw [hfeq]; exact hd.hasFDerivAt.const_smul (Real.exp (-P.ϱ * t))
        have hg : gradient (fun z ↦ P_T.f t z (uK t)) (xStar t) =
            Real.exp (-P.ϱ * t) • gradient (fun z ↦ P.f t z (uStar t)) (xStar t) := by
          rw [hfd.hasGradientAt.gradient, map_smul, ← hd.hasFDerivAt.hasGradientAt.gradient]
        rw [hg, inner_smul_left]; simp
      rw [hS0, inner_zero_left, add_zero, hcongr_int]
      simp only [P_T, huK_eq τ hτ.1.1.le]; ring
    rw [← hgrad_congr]
    refine hJ_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hlam₀] with lam hlam
    obtain ⟨hadm_PT, _, hx_γ⟩ := hadm_l lam hlam
    have hPT_adm' := (P_T.isAdmissible_iff _ _).mp hadm_PT
    have hf_disc_c :
        ContinuousOn (fun q : ℝ × E × K ↦ Real.exp (-P.ϱ * q.1) * P.f q.1 q.2.1 q.2.2)
          {q | q.1 ∈ Icc 0 T ∧ ‖q.2.1 - xStar q.1‖ < γ} :=
      (Real.continuous_exp.comp
        ((continuous_const (y := -P.ϱ)).mul continuous_fst)).continuousOn.mul
        (hf_c.comp hmap_cont hmap_maps)
    have hf1 := (isPiecewiseContinuousOn_comp_strip hT.le hf_disc_c
      (uIcc_of_le hT.le ▸ hPT_adm'.2.1.continuousOn) hx_γ hPT_adm'.2.2.1).intervalIntegrable hT.le
    have hf2 := (isPiecewiseContinuousOn_comp_strip hT.le hf_disc_c
      (uIcc_of_le hT.le ▸ (hx_pc1.2 T hT.le).continuousOn)
      (fun _ _ ↦ by simp [hγ]) huK_pc).intervalIntegrable hT.le
    rw [div_eq_inv_mul, StandardControlProblem.objective_apply,
      StandardControlProblem.objective_apply, show P_T.S = fun _ ↦ 0 from rfl,
      add_zero, add_zero, ← intervalIntegral.integral_sub hf1 hf2]
    congr 1; refine intervalIntegral.integral_congr fun t ht_u ↦ ?_
    have ht0 : 0 ≤ t := (uIcc_of_le hT.le ▸ ht_u).1
    simp only [huK_eq t ht0, hu_needle_eq lam t ht0]; ring

private lemma tendsto_quot_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {L : E →L[ℝ] ℝ} {x₀ y : E} {x : ℝ → E}
    (hf : HasFDerivAt F L x₀) (hq : Tendsto (fun lam ↦ lam⁻¹ • (x lam - x₀)) (𝓝[>] 0) (𝓝 y)) :
    Tendsto (fun lam ↦ lam⁻¹ * (F (x lam) - F x₀)) (𝓝[>] 0) (𝓝 (L y)) := by
  have hx_tend : Tendsto x (𝓝[>] 0) (𝓝 x₀) := by
    have h0 : Tendsto (fun lam : ℝ ↦ lam • (lam⁻¹ • (x lam - x₀))) (𝓝[>] 0) (𝓝 ((0 : ℝ) • y)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).smul hq
    rw [zero_smul] at h0
    have h1 : Tendsto (fun lam : ℝ ↦ x lam - x₀) (𝓝[>] 0) (𝓝 0) :=
      h0.congr' (eventually_nhdsWithin_of_forall fun lam (hlam : 0 < lam) ↦ by
        rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul])
    simpa using h1.add_const x₀
  have hdiff : Tendsto (fun lam ↦ lam⁻¹ * (F (x lam) - F x₀) - L (lam⁻¹ • (x lam - x₀)))
      (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let M : ℝ := ‖y‖ + 1
    have hM : 0 < M := by positivity
    have hlo : ∀ᶠ lam in 𝓝[>] 0,
        ‖F (x lam) - F x₀ - L (x lam - x₀)‖ ≤ (ε / 2 / M) * ‖x lam - x₀‖ :=
      hx_tend.eventually (Asymptotics.IsLittleO.bound hf.isLittleO (div_pos (half_pos hε) hM))
    filter_upwards [self_mem_nhdsWithin, hlo,
      hq.eventually (Metric.ball_mem_nhds y one_pos)] with lam (hlam : 0 < lam) hbd hyb
    rw [dist_zero_right, Real.norm_eq_abs]
    have hqn : ‖lam⁻¹ • (x lam - x₀)‖ ≤ M :=
      (norm_le_norm_add_norm_sub' _ y).trans (by linarith [mem_ball_iff_norm.mp hyb])
    have hrew : lam⁻¹ * (F (x lam) - F x₀) - L (lam⁻¹ • (x lam - x₀)) =
        lam⁻¹ * (F (x lam) - F x₀ - L (x lam - x₀)) := by rw [map_smul, smul_eq_mul]; ring
    rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hlam)]
    calc lam⁻¹ * |F (x lam) - F x₀ - L (x lam - x₀)|
        ≤ lam⁻¹ * ((ε / 2 / M) * ‖x lam - x₀‖) :=
          mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hbd) (inv_pos.mpr hlam).le
      _ = (ε / 2 / M) * ‖lam⁻¹ • (x lam - x₀)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam)]; ring
      _ ≤ (ε / 2 / M) * M := mul_le_mul_of_nonneg_left hqn (div_pos (half_pos hε) hM).le
      _ = ε / 2 := div_mul_cancel₀ (ε / 2) hM.ne'
      _ < ε := half_lt_self hε
  simpa using hdiff.add (L.continuous.tendsto y |>.comp hq)

/-- **Repaired infinite-horizon Pontryagin Maximum Principle (conditional on global needle
existence, uniform convergence, and integrable domination of the discounted quotient)**: resolves
`3-2-PMP.tex:72-135` without the literal `SatzPMPUHA` gap. -/
theorem infinite_horizon_pmp_of_needle {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] [NormedAddCommGroup X] [ProperSpace X]
    {P : InfiniteHorizonControlProblem E X} {xStar : ℝ → E} {uStar : ℝ → X} {γ : ℝ}
    (hϱ : 0 < P.ϱ) (hmin : P.IsStrongLocalMin xStar uStar)
    (hreg : P.IsLipRegularWith xStar γ) (hlim : P.IsLimRegular xStar uStar)
    (hneedle : ∀ τ > 0, ContinuousAt uStar τ → ∀ v ∈ P.U,
      ∃ (lam₀ : ℝ) (x_lam : ℝ → ℝ → E), 0 < lam₀ ∧
        (∀ lam ∈ Ioo 0 lam₀, P.IsAdmissible (x_lam lam) (halfLineNeedle uStar v τ lam)) ∧
        TendstoUniformlyOn x_lam xStar (𝓝[>] 0) (Ici 0) ∧
        ∃ g : ℝ → ℝ, IntegrableOn g (Ioi τ) ∧
          ∀ᶠ lam in 𝓝[>] 0, ∀ t ∈ Ioi τ,
            Real.exp (-P.ϱ * t) * (‖x_lam lam t - xStar t‖ / lam) ≤ g t) :
    ∃ p : ℝ → E,
      IsPiecewiseC1HalfLine p ∧
      Tendsto p atTop (𝓝 0) ∧
      (∀ t ≥ 0, derivWithin p (Ici t) t =
        -gradient (fun y ↦ infiniteHorizonPontryagin P t y (uStar t) (p t)) (xStar t)) ∧
      (∀ T > 0, ∃ F : Finset ℝ, (F : Set ℝ) ⊆ Ioo 0 T ∧ ∀ t ∈ Ioo 0 T \ (F : Set ℝ),
        HasDerivAt p
          (-gradient (fun y ↦ infiniteHorizonPontryagin P t y (uStar t) (p t)) (xStar t)) t) ∧
      (∀ᵐ t ∂(volume.restrict (Ici 0)),
        (∀ v ∈ P.U, infiniteHorizonPontryagin P t (xStar t) v (p t) ≤
          infiniteHorizonPontryagin P t (xStar t) (uStar t) (p t)) ∧
        infiniteHorizonPontryagin P t (xStar t) (uStar t) (p t) =
          infiniteHorizonHamiltonian P t (xStar t) (p t)) ∧
      (∀ q : ℝ → E, IsPiecewiseC1HalfLine q → Tendsto q atTop (𝓝 0) →
        (∀ T > 0, ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 T \ (F : Set ℝ),
          HasDerivAt q
            (-gradient (fun y ↦ infiniteHorizonPontryagin P t y (uStar t) (q t)) (xStar t)) t) →
        EqOn q p (Ici 0)) := by
  obtain ⟨hadm, _, ε_min, hε_min, hloc⟩ := (P.isStrongLocalMin_iff _ _).mp hmin
  obtain ⟨hx_pc1, hu_pc, hu_mem, _, _⟩ := (P.isAdmissible_iff _ _).mp hadm
  obtain ⟨Cu, hCu⟩ := hu_pc.1
  obtain ⟨hγ, hreg_U₁⟩ := (P.isLipRegularWith_iff _ _).mp hreg
  obtain ⟨p, hp_pc1, hp_lim, hp_dw, hp_fd, hp_uniq⟩ :=
    existsUnique_infiniteHorizon_adjoint hϱ hadm hreg hlim
  choose T_fn hT_gt hu_T_pc using fun n : ℕ ↦ hu_pc.locally.exists_isPiecewiseContinuousOn_gt
    (Nat.cast_nonneg n)
  have hTn_pos (n : ℕ) : 0 < T_fn n := (Nat.cast_nonneg n).trans_lt (hT_gt n)
  let R_fn : ℕ → ℝ := fun k ↦ max Cu 0 + k
  have hu_R (k : ℕ) : ∀ t ≥ 0, uStar t ∈ Metric.closedBall (0 : X) (R_fn k) := fun t ht ↦
    mem_closedBall_zero_iff.mpr ((hCu t ht).trans ((le_max_left Cu 0).trans
      (le_add_of_nonneg_right (Nat.cast_nonneg k))))
  choose S_u hSu using fun n : ℕ ↦ hu_pc.locally.2.2 (T_fn n) (hTn_pos n)
  choose F_nk hF_sub hF_nk using fun p : ℕ × ℕ ↦
    exists_finset_needle_subproblem (hTn_pos p.1) hadm hreg (hu_T_pc p.1) (R_fn p.2) (hu_R p.2)
  let N_set : Set ℝ :=
    ({0} : Set ℝ) ∪ (⋃ n : ℕ, (S_u n : Set ℝ)) ∪ (⋃ p : ℕ × ℕ, (F_nk p : Set ℝ))
  have hN_null : volume N_set = 0 :=
    measure_union_null (measure_union_null (measure_singleton 0)
      (measure_iUnion_null fun n ↦ (S_u n).finite_toSet.measure_zero _))
      (measure_iUnion_null fun p ↦ (F_nk p).finite_toSet.measure_zero _)
  have hae_max : ∀ᵐ τ ∂(volume.restrict (Ici (0 : ℝ))), ∀ v ∈ P.U,
      infiniteHorizonPontryagin P τ (xStar τ) v (p τ) ≤
        infiniteHorizonPontryagin P τ (xStar τ) (uStar τ) (p τ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr hN_null)] with τ (hτ0 : 0 ≤ τ) hτN v hv
    have hτ_pos : 0 < τ := hτ0.lt_of_ne' fun h ↦ hτN (Or.inl (Or.inl h))
    let n₀ : ℕ := ⌈τ⌉₊
    have hn₀_gt : τ < T_fn n₀ := (Nat.le_ceil τ).trans_lt (hT_gt n₀)
    let T₀ : ℝ := T_fn n₀
    have hcont_u : ContinuousAt uStar τ := by
      have hnotS : τ ∉ (S_u n₀ : Set ℝ) := fun h ↦ hτN (Or.inl (Or.inr (mem_iUnion.mpr ⟨n₀, h⟩)))
      exact (hSu n₀ τ ⟨⟨hτ0, hn₀_gt.le⟩, hnotS⟩).continuousAt (Ici_mem_nhds hτ_pos)
    obtain ⟨k, hk⟩ := exists_nat_ge ‖v‖
    let K : Set X := Metric.closedBall 0 (R_fn k)
    have hv_K : v ∈ P.U ∩ K := ⟨hv, mem_closedBall_zero_iff.mpr
      (hk.trans (le_add_of_nonneg_left (le_max_right Cu 0)))⟩
    obtain ⟨_, hφ_c, ⟨C_K, hC_K⟩, hdiff_K, _, hφx_c, ⟨Cf_K, hCf_K⟩⟩ :=
      hreg_U₁ K (isCompact_closedBall 0 (R_fn k))
    let M : ℝ := max C_K 1; let L_lip : ℝ := max Cf_K 1
    have hφx_loc := isLocallyPiecewiseContinuousHalfLine_comp_tube isClosed_closedBall hφx_c
      hx_pc1.continuousOn (fun _ _ ↦ by simp [hγ]) hu_pc.locally (hu_R k)
    let A : ℝ → E →L[ℝ] E := fun t ↦ fderiv ℝ (fun z ↦ P.φ t z (uStar t)) (xStar t)
    obtain ⟨y_glob, hy_pc1, hy_lim, hy_τ_eq, hy_ode, _⟩ :=
      existsUnique_isPiecewiseC1HalfLine_linearODE_coe hφx_loc
        (isLocallyPiecewiseContinuousHalfLine_of_continuousOn continuousOn_const)
        ((P.isLimRegular_iff _ _).mp hlim)
        (by simp : IntegrableOn (fun _ : ℝ ↦ ‖(0 : E)‖) (Ici 0))
        (P.φ τ (xStar τ) v - P.φ τ (xStar τ) (uStar τ)) hτ_pos.le
    obtain ⟨lam₁, x_lam, hlam₁, hadm_lam, hunif_lam, g_dom, hg_dom_int, hdom_ev⟩ :=
      hneedle τ hτ_pos hcont_u v hv
    have hmatch (n : ℕ) (hn : τ < T_fn n) :
        (∃ (x_T : ℝ → ℝ → E) (y_n : ℝ → E),
          (∀ᶠ lam in 𝓝[>] 0, EqOn (x_lam lam) (x_T lam) (Icc 0 (T_fn n))) ∧
          EqOn y_n y_glob (Icc τ (T_fn n)) ∧
          Tendsto (fun l ↦ l⁻¹ * (∫ t in (0 : ℝ)..T_fn n, Real.exp (-P.ϱ * t) *
            (P.f t (x_T l t) (halfLineNeedle uStar v τ l t) - P.f t (xStar t) (uStar t))))
            (𝓝[>] 0) (𝓝 (Real.exp (-P.ϱ * τ) * (P.f τ (xStar τ) v - P.f τ (xStar τ) (uStar τ)) +
              ∫ t in τ..T_fn n, Real.exp (-P.ϱ * t) *
                ⟪gradient (fun z ↦ P.f t z (uStar t)) (xStar t), y_n t⟫_ℝ))) ∧
        (∀ t ∈ Icc τ (T_fn n),
          Tendsto (fun lam ↦ lam⁻¹ • (x_lam lam t - xStar t)) (𝓝[>] 0) (𝓝 (y_glob t))) := by
      have hτ_free : τ ∈ Ioo 0 (T_fn n) \ (F_nk (n, k) : Set ℝ) :=
        ⟨⟨hτ_pos, hn⟩, fun h ↦ hτN (Or.inr (mem_iUnion.mpr ⟨(n, k), h⟩))⟩
      obtain ⟨lam_T, x_T, y_n, hlam_T, hy_n_pc1, hy_n_τ, hy_n_int, hxT_sol, hunif_T, hunif_yn,
          hJ_T⟩ := hF_nk (n, k) τ hτ_free v hv_K
      have hy_eq : EqOn y_n y_glob (Icc τ (T_fn n)) := by
        let z_n : ℝ → E := fun s ↦ y_n (Set.projIcc τ (T_fn n) hn.le s).1
        have hz_n_cont : ContinuousOn z_n (Ici 0) :=
          ((uIcc_of_le hn.le ▸ hy_n_pc1.continuousOn).comp_continuous
            (continuous_subtype_val.comp continuous_projIcc)
            fun s ↦ (Set.projIcc τ (T_fn n) hn.le s).2).continuousOn
        have hz_n_eq : EqOn z_n y_n (Icc τ (T_fn n)) := fun s hs ↦ by
          dsimp only [z_n]; rw [Set.projIcc_of_mem hn.le hs]
        have hAz_loc := hφx_loc.clm_apply (isLocallyPiecewiseContinuousHalfLine_of_continuousOn
          hz_n_cont)
        have hAg_loc := hφx_loc.clm_apply
          (isLocallyPiecewiseContinuousHalfLine_of_continuousOn hy_pc1.continuousOn)
        have hy_g_int : ∀ t ∈ Icc τ (T_fn n),
            y_glob t = y_glob τ + ∫ s in τ..t, A s (y_glob s) := fun t ht ↦ by
          obtain ⟨Fy, _, hFy⟩ := exists_finset_pwDeriv_eq_deriv
            (hy_pc1.2 (T_fn n) (hTn_pos n).le) (hTn_pos n).le
          have hint := intervalIntegral_eq_sub_of_pc1_hasDerivAt
            (hy_pc1.2 (T_fn n) (hTn_pos n).le) (hTn_pos n).le (fun s hs ↦ by
              obtain ⟨hd, heq⟩ := hFy s hs; rw [pwDeriv_of_lt hs.1.2] at heq
              have := hy_ode s hs.1.1.le; simp only [add_zero] at this
              exact (heq.symm.trans this) ▸ hd.hasDerivAt) ⟨hτ_pos.le, hn.le⟩
            ⟨hτ_pos.le.trans ht.1, ht.2⟩
          rw [hint]; abel
        have hgr : ∀ t ∈ Icc τ (T_fn n),
            ‖y_n t - y_glob t‖ ≤ 0 + L_lip * ∫ s in τ..t, ‖y_n s - y_glob s‖ := fun t ht ↦ by
          have ht0 : 0 ≤ t := hτ_pos.le.trans ht.1
          have hsub_eq : y_n t - y_glob t = ∫ s in τ..t, (A s (z_n s) - A s (y_glob s)) := by
            have h1 : ∫ s in τ..t, A s (y_n s) = ∫ s in τ..t, A s (z_n s) :=
              intervalIntegral.integral_congr fun s hs ↦ by
                rw [hz_n_eq (uIcc_subset_Icc (left_mem_Icc.mpr hn.le) ht hs)]
            have hi_z : IntervalIntegrable (fun s ↦ A s (z_n s)) volume τ t :=
              hAz_loc.intervalIntegrable hτ_pos.le ht0
            have hi_g : IntervalIntegrable (fun s ↦ A s (y_glob s)) volume τ t :=
              hAg_loc.intervalIntegrable hτ_pos.le ht0
            rw [hy_n_int t ht, hy_g_int t ht, hy_n_τ, hy_τ_eq, h1,
              add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hi_z hi_g]
          have hnorm_u : IntervalIntegrable (fun s ↦ L_lip * ‖y_n s - y_glob s‖) volume τ t :=
            ((((uIcc_of_le hn.le ▸ hy_n_pc1.continuousOn).mono (Icc_subset_Icc_right ht.2)).sub
              (hy_pc1.continuousOn.mono fun _ h ↦
                hτ_pos.le.trans h.1)).norm.intervalIntegrable_of_Icc ht.1).const_mul L_lip
          rw [hsub_eq, zero_add, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_ hnorm_u
          filter_upwards with s hs
          have hs_cc : s ∈ Icc τ (T_fn n) := ⟨hs.1.le, hs.2.trans ht.2⟩
          rw [hz_n_eq hs_cc, ← map_sub]
          refine (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          exact (hCf_K (s, xStar s, uStar s) ⟨hτ_pos.le.trans hs_cc.1, by simp [hγ],
            hu_R k s (hτ_pos.le.trans hs_cc.1)⟩).2.trans (le_max_left Cf_K 1)
        intro t ht
        have hle := gronwall_integral_nonneg_right hn.le
          ((uIcc_of_le hn.le ▸ hy_n_pc1.continuousOn).sub
            (hy_pc1.continuousOn.mono fun _ h ↦ hτ_pos.le.trans h.1)).norm
          (fun _ _ ↦ norm_nonneg _) le_rfl (by positivity) hgr t ht
        rw [zero_mul] at hle; exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
      have hlam_eq : ∀ᶠ lam in 𝓝[>] 0, EqOn (x_lam lam) (x_T lam) (Icc 0 (T_fn n)) := by
        have hx_tube_lam := (Metric.tendstoUniformlyOn_iff.mp hunif_lam) (γ / 2) (half_pos hγ)
        have hx_tube_T := (Metric.tendstoUniformlyOn_iff.mp hunif_T) (γ / 2) (half_pos hγ)
        filter_upwards [Ioo_mem_nhdsGT (lt_min hlam₁ (lt_min hlam_T hτ_pos)),
          hx_tube_lam, hx_tube_T] with lam hlam hbd hbd_T
        have hlam₁' : lam ∈ Ioo 0 lam₁ := ⟨hlam.1, hlam.2.trans_le (min_le_left _ _)⟩
        have hlamT' : lam ∈ Ioo 0 lam_T :=
          ⟨hlam.1, hlam.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
        have hlamτ' : lam < τ := hlam.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        have hu_lam_pc : IsPiecewiseContinuousOn (halfLineNeedle uStar v τ lam) 0 (T_fn n) :=
          (isPiecewiseContinuousOn_needleControl v (hu_T_pc n) hlam.1 (sub_pos.mpr hlamτ') hn).congr
            fun s _ ↦ by rw [needleControl_def, halfLineNeedle_apply]
        have hu_lam_U : MapsTo (halfLineNeedle uStar v τ lam) (Icc 0 (T_fn n)) K := fun s hs ↦ by
          rw [halfLineNeedle_apply]; split_ifs; exacts [hv_K.2, hu_R k s hs.1]
        have hVol := isVolterraLipschitzOn_of_halfLine (hTn_pos n) le_rfl (half_pos hγ)
          (half_lt_self hγ) (by positivity : 0 < L_lip) (by positivity : 0 < M)
          isClosed_closedBall hφ_c (fun t ht x' hx' w hw ↦ (hdiff_K t ht x' hx' w hw).2)
          (fun q hq1 hq2 hq3 ↦ (hC_K q ⟨hq1, hq2, hq3⟩).2.trans (le_max_left _ _))
          (fun q hq1 hq2 hq3 ↦ (hCf_K q ⟨hq1, hq2, hq3⟩).2.trans (le_max_left _ _))
          hu_lam_pc hu_lam_U
        have hadm_l := (P.isAdmissible_iff _ _).mp (hadm_lam lam hlam₁')
        obtain ⟨hxT_c, hxT_int, _⟩ := hxT_sol lam hlamT'
        exact volterra_eqOn_of_eq_forcing hVol (hTn_pos n).le Subset.rfl
          (left_mem_Icc.mpr (hTn_pos n).le)
          (hadm_l.1.continuousOn.mono Icc_subset_Ici_self) hxT_c
          (fun _ ht' _ hs' ↦ ⟨ht', hs', by rw [← dist_eq_norm, dist_comm]; exact (hbd _ hs'.1).le⟩)
          (fun _ ht' _ hs' ↦ ⟨ht', hs', by
            rw [← dist_eq_norm, dist_comm]; exact (hbd_T _ hs').le⟩)
          (fun t ht' ↦ (hadm_lam lam hlam₁').integral_eq ht'.1) hxT_int (fun _ _ ↦ rfl)
      refine ⟨⟨x_T, y_n, hlam_eq, hy_eq, hJ_T⟩, fun t ht ↦ ?_⟩
      have htend_yn := hunif_yn.tendsto_at ht
      rw [hy_eq ht] at htend_yn
      exact htend_yn.congr' (hlam_eq.mono fun lam heq ↦ by
        dsimp only; rw [heq ⟨hτ_pos.le.trans ht.1, ht.2⟩])
    have h_obj_star := hasObjective_of_tube hϱ hadm hreg (fun _ _ ↦ by simp [hγ])
    have hx_tube_lam := (Metric.tendstoUniformlyOn_iff.mp hunif_lam) γ hγ
    have hx_min_lam := (Metric.tendstoUniformlyOn_iff.mp hunif_lam) ε_min hε_min
    obtain ⟨⟨x_T0, y_0, hlam_eq0, hy_eq0, hJ0⟩, _⟩ := hmatch n₀ hn₀_gt
    have hbound_K : ∀ t ≥ 0, ∀ x' ∈ Metric.ball (xStar t) γ, ∀ w ∈ K,
        ‖fderiv ℝ (fun y ↦ P.f t y w) x'‖ ≤ Cf_K := fun t ht x' hx' w hw ↦
      (hCf_K (t, x', w) ⟨ht, by simpa [Metric.mem_ball, dist_eq_norm] using hx', hw⟩).1
    have hf_mvt : ∀ t ≥ 0, ∀ x' ∈ Metric.ball (xStar t) γ,
        |P.f t x' (uStar t) - P.f t (xStar t) (uStar t)| ≤ Cf_K * ‖x' - xStar t‖ :=
      fun t ht x' hx' ↦ Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun y hy ↦ (hdiff_K t ht y (by simpa [Metric.mem_ball, dist_eq_norm] using hy) (uStar t)
          (hu_R k t ht)).1)
        (fun y hy ↦ hbound_K t ht y hy (uStar t) (hu_R k t ht)) (convex_ball _ _)
        (Metric.mem_ball_self hγ) hx'
    let g_grad : ℝ → ℝ :=
      fun t ↦ Real.exp (-P.ϱ * t) * ⟪gradient (fun z ↦ P.f t z (uStar t)) (xStar t), y_glob t⟫_ℝ
    have h_tail_lim : Tendsto (fun lam ↦ ∫ t in Ioi T₀, lam⁻¹ * (Real.exp (-P.ϱ * t) *
        (P.f t (x_lam lam t) (halfLineNeedle uStar v τ lam t) - P.f t (xStar t) (uStar t))))
        (𝓝[>] 0) (𝓝 (∫ t in Ioi T₀, g_grad t)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ max Cf_K 0 * g_dom t)
        ?_ ?_ ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT hlam₁, hx_tube_lam] with lam hlam htube
        have hadm_l := hadm_lam lam hlam
        have h_obj_l := (hasObjective_of_tube hϱ hadm_l hreg fun t ht ↦ by
          rw [← dist_eq_norm, dist_comm]; exact htube t ht).1
        exact (((h_obj_l.sub h_obj_star.1).mono_set
          Ioi_subset_Ici_self).aestronglyMeasurable.mono_set
          (Ioi_subset_Ioi (hτ_pos.le.trans hn₀_gt.le))).const_mul lam⁻¹ |>.congr
          (ae_of_all _ fun t ↦ by dsimp only [Pi.sub_apply]; ring)
      · filter_upwards [Ioo_mem_nhdsGT hlam₁, hx_tube_lam, hdom_ev] with lam hlam htube hdom
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : T₀ < t)
        have ht_τ : τ < t := hn₀_gt.trans ht
        have ht0 : 0 ≤ t := hτ0.trans ht_τ.le
        have hn_eq : halfLineNeedle uStar v τ lam t = uStar t := by
          simp [halfLineNeedle_apply, ht_τ.not_gt]
        rw [hn_eq, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hlam.1),
          abs_mul, abs_of_pos (Real.exp_pos _)]
        have hmvt := hf_mvt t ht0 (x_lam lam t)
          (by rw [Metric.mem_ball, dist_comm]; exact htube t ht0)
        calc lam⁻¹ * (Real.exp (-P.ϱ * t) *
              |P.f t (x_lam lam t) (uStar t) - P.f t (xStar t) (uStar t)|)
            ≤ lam⁻¹ * (Real.exp (-P.ϱ * t) * (Cf_K * ‖x_lam lam t - xStar t‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmvt (Real.exp_pos _).le)
                (inv_pos.mpr hlam.1).le
          _ ≤ max Cf_K 0 * (Real.exp (-P.ϱ * t) * (‖x_lam lam t - xStar t‖ / lam)) := by
              rw [div_eq_mul_inv]; nlinarith [le_max_left Cf_K 0, mul_nonneg
                (Real.exp_pos (-P.ϱ * t)).le
                (mul_nonneg (norm_nonneg (x_lam lam t - xStar t)) (inv_pos.mpr hlam.1).le)]
          _ ≤ max Cf_K 0 * g_dom t := mul_le_mul_of_nonneg_left (hdom t ht_τ) (le_max_right _ _)
      · exact (hg_dom_int.mono_set (Ioi_subset_Ioi hn₀_gt.le)).const_mul (max Cf_K 0)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : T₀ < t)
        have ht_τ : τ < t := hn₀_gt.trans ht
        have ht0 : 0 ≤ t := hτ0.trans ht_τ.le
        obtain ⟨n, hn⟩ : ∃ n : ℕ, t < T_fn n := ⟨⌈t⌉₊, (Nat.le_ceil t).trans_lt (hT_gt ⌈t⌉₊)⟩
        have hquot := (hmatch n (ht_τ.trans hn)).2 t ⟨ht_τ.le, hn.le⟩
        have hdf := (hdiff_K t ht0 (xStar t) (by simp [hγ]) (uStar t)
          (hu_R k t ht0)).1
        have hfd_lim := tendsto_quot_fderiv hdf.hasFDerivAt hquot
        have hgrad_inner : (fderiv ℝ (fun y ↦ P.f t y (uStar t)) (xStar t)) (y_glob t) =
            ⟪gradient (fun z ↦ P.f t z (uStar t)) (xStar t), y_glob t⟫_ℝ := by
          rw [(hasGradientAt_iff_hasFDerivAt.mp hdf.hasGradientAt).fderiv,
            InnerProductSpace.toDual_apply_apply]
        have heq_fn : (fun lam ↦ lam⁻¹ * (Real.exp (-P.ϱ * t) *
            (P.f t (x_lam lam t) (halfLineNeedle uStar v τ lam t) - P.f t (xStar t) (uStar t)))) =
            fun lam ↦ Real.exp (-P.ϱ * t) *
              (lam⁻¹ * (P.f t (x_lam lam t) (uStar t) - P.f t (xStar t) (uStar t))) := by
          ext lam; simp [halfLineNeedle_apply, ht_τ.not_gt]; ring
        rw [heq_fn]; dsimp only [g_grad]; rw [← hgrad_inner]
        exact tendsto_const_nhds.mul hfd_lim
    obtain ⟨hshadow, hg_grad_int⟩ := infinite_horizon_shadow_price hϱ hτ0 hadm hreg hp_pc1
      hp_lim hp_dw hy_pc1 hy_lim (fun t ht ↦ by
        have := hy_ode t (hτ0.trans ht); simp only [add_zero] at this; exact this)
    have h_prefix_lim : Tendsto (fun lam ↦ ∫ t in (0 : ℝ)..T₀, lam⁻¹ * (Real.exp (-P.ϱ * t) *
        (P.f t (x_lam lam t) (halfLineNeedle uStar v τ lam t) - P.f t (xStar t) (uStar t))))
        (𝓝[>] 0) (𝓝 (Real.exp (-P.ϱ * τ) * (P.f τ (xStar τ) v - P.f τ (xStar τ) (uStar τ)) +
          ∫ t in τ..T₀, g_grad t)) := by
      have hcongr_int : ∫ t in τ..T₀,
          Real.exp (-P.ϱ * t) * ⟪gradient (fun z ↦ P.f t z (uStar t)) (xStar t), y_0 t⟫_ℝ =
          ∫ t in τ..T₀, g_grad t :=
        intervalIntegral.integral_congr fun t ht_u ↦ by
          rw [hy_eq0 (uIcc_of_le hn₀_gt.le ▸ ht_u)]
      rw [← hcongr_int]
      refine hJ0.congr' ?_
      filter_upwards [hlam_eq0] with lam hlam_eq
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht_u ↦ ?_
      rw [hlam_eq (uIcc_of_le (hTn_pos n₀).le ▸ ht_u)]
    have hsplit_g : (∫ t in τ..T₀, g_grad t) + (∫ t in Ioi T₀, g_grad t) =
        ∫ t in Ioi τ, g_grad t :=
      intervalIntegral.integral_interval_add_Ioi hg_grad_int
        (hg_grad_int.mono_set (Ioi_subset_Ioi hn₀_gt.le))
    have h_tot_lim : Tendsto (fun lam ↦ lam⁻¹ * (∫ t in Ioi (0 : ℝ), Real.exp (-P.ϱ * t) *
        (P.f t (x_lam lam t) (halfLineNeedle uStar v τ lam t) - P.f t (xStar t) (uStar t))))
        (𝓝[>] 0) (𝓝 (Real.exp (-P.ϱ * τ) * (P.f τ (xStar τ) v - P.f τ (xStar τ) (uStar τ)) +
          ∫ t in Ioi τ, g_grad t)) := by
      have hsum := h_prefix_lim.add h_tail_lim
      have hlim_eq : Real.exp (-P.ϱ * τ) * (P.f τ (xStar τ) v - P.f τ (xStar τ) (uStar τ)) +
          (∫ t in τ..T₀, g_grad t) + ∫ t in Ioi T₀, g_grad t =
          Real.exp (-P.ϱ * τ) * (P.f τ (xStar τ) v - P.f τ (xStar τ) (uStar τ)) +
          ∫ t in Ioi τ, g_grad t := by rw [add_assoc, hsplit_g]
      rw [hlim_eq] at hsum
      refine hsum.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hlam₁, hx_tube_lam] with lam hlam htube
      have hadm_l := hadm_lam lam hlam
      have h_obj_l := (hasObjective_of_tube hϱ hadm_l hreg fun t ht ↦ by
        rw [← dist_eq_norm, dist_comm]; exact htube t ht).1
      have h_diff_int : IntegrableOn (fun t ↦ lam⁻¹ * (Real.exp (-P.ϱ * t) *
          (P.f t (x_lam lam t) (halfLineNeedle uStar v τ lam t) - P.f t (xStar t) (uStar t))))
          (Ioi (0 : ℝ)) :=
        (((h_obj_l.sub h_obj_star.1).mono_set Ioi_subset_Ici_self).const_mul lam⁻¹).congr
          (ae_of_all _ fun t ↦ by dsimp only [Pi.sub_apply]; ring)
      have hadd := intervalIntegral.integral_interval_add_Ioi h_diff_int
        (h_diff_int.mono_set (Ioi_subset_Ioi (hTn_pos n₀).le))
      rw [← integral_const_mul]; exact hadd
    have h_ev_nn : ∀ᶠ lam in 𝓝[>] 0, 0 ≤ lam⁻¹ * (∫ t in Ioi (0 : ℝ), Real.exp (-P.ϱ * t) *
        (P.f t (x_lam lam t) (halfLineNeedle uStar v τ lam t) - P.f t (xStar t) (uStar t))) := by
      filter_upwards [Ioo_mem_nhdsGT hlam₁, hx_tube_lam, hx_min_lam] with lam hlam htube hmin_lam
      have hadm_l := hadm_lam lam hlam
      have h_obj_l := hasObjective_of_tube hϱ hadm_l hreg fun t ht ↦ by
        rw [← dist_eq_norm, dist_comm]; exact htube t ht
      obtain ⟨w, hw_obj, hw_le⟩ := hloc (x_lam lam) (halfLineNeedle uStar v τ lam) hadm_l
        fun t ht ↦ by rw [← dist_eq_norm, dist_comm]; exact hmin_lam t ht
      have h_obj_eq : P.objective (x_lam lam) (halfLineNeedle uStar v τ lam) =
          ∫ t in Ioi (0 : ℝ),
            Real.exp (-P.ϱ * t) * P.f t (x_lam lam t) (halfLineNeedle uStar v τ lam t) :=
        h_obj_l.2.objective_eq
      rw [hw_obj.objective_eq] at h_obj_eq
      rw [h_obj_star.2.objective_eq] at hw_le
      have hsub_le : 0 ≤ (∫ t in Ioi (0 : ℝ), Real.exp (-P.ϱ * t) *
          P.f t (x_lam lam t) (halfLineNeedle uStar v τ lam t)) -
          ∫ t in Ioi (0 : ℝ), Real.exp (-P.ϱ * t) * P.f t (xStar t) (uStar t) := by
        linarith
      rw [← integral_sub (h_obj_l.1.mono_set Ioi_subset_Ici_self)
        (h_obj_star.1.mono_set Ioi_subset_Ici_self)] at hsub_le
      refine mul_nonneg (inv_nonneg.mpr hlam.1.le) (hsub_le.trans_eq ?_)
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
    have h_nn := ge_of_tendsto h_tot_lim h_ev_nn
    have hshadow' : ∫ t in Ioi τ, g_grad t =
        -⟪p τ, P.φ τ (xStar τ) v - P.φ τ (xStar τ) (uStar τ)⟫_ℝ := by
      dsimp only [g_grad]
      have hsh := hshadow; rw [hy_τ_eq] at hsh; linarith [hsh]
    rw [hshadow', inner_sub_right] at h_nn
    simp only [infiniteHorizonPontryagin_apply]
    linarith
  refine ⟨p, hp_pc1, hp_lim, hp_dw, hp_fd, ?_, hp_uniq⟩
  filter_upwards [ae_restrict_mem measurableSet_Ici, hae_max] with t ht0 ht_max
  refine ⟨ht_max, ?_⟩
  rw [infiniteHorizonHamiltonian_apply]
  exact (csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨_, mem_image_of_mem _ (hu_mem ht0)⟩ (by rintro _ ⟨v, hv, rfl⟩; exact ht_max v hv)
    fun w hw ↦ ⟨_, mem_image_of_mem _ (hu_mem ht0), hw⟩).symm

end RepairedPMP

/-! ### Constructive Uniform-`L¹` Tube-Bound Repair (`3-2-PMP.tex:72-135`) -/

section UniformL1PMP

private lemma continuousOn_paste_Icc_hl {E : Type*} [TopologicalSpace E] {g₁ g₂ : ℝ → E}
    {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b) (h₁ : ContinuousOn g₁ (Icc a m))
    (h₂ : ContinuousOn g₂ (Icc m b)) (hm : g₁ m = g₂ m) :
    ContinuousOn (fun t ↦ if t < m then g₁ t else g₂ t) (Icc a b) := fun t ht ↦ by
  rcases lt_trichotomy t m with hlt | rfl | hgt
  · refine ((h₁ t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq ?_
      (ite_eq_left_iff.mpr fun h ↦ (h hlt).elim)
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt), self_mem_nhdsWithin] with u hu1 hu2
      exact ⟨hu2.1, hu1.le⟩
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with u hu
      exact ite_eq_left_iff.mpr fun h ↦ (h hu).elim
  · have hL : ContinuousWithinAt (fun u ↦ if u < t then g₁ u else g₂ u) (Icc a t) t :=
      (h₁ t ⟨ham, le_rfl⟩).congr (fun u hu ↦ by
        rcases hu.2.eq_or_lt with rfl | h; · simp [hm]
        · exact ite_eq_left_iff.mpr fun hc ↦ (hc h).elim) (by simp [hm])
    have hR : ContinuousWithinAt (fun u ↦ if u < t then g₁ u else g₂ u) (Icc t b) t :=
      (h₂ t ⟨le_rfl, hmb⟩).congr (fun u hu ↦ ite_eq_right_iff.mpr fun h ↦ (h.not_ge hu.1).elim)
        (by simp)
    rw [ContinuousWithinAt, ← Icc_union_Icc_eq_Icc ham hmb, nhdsWithin_union, tendsto_sup]
    exact ⟨hL, hR⟩
  · refine ((h₂ t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq ?_
      (ite_eq_right_iff.mpr fun h ↦ (h.not_gt hgt).elim)
    · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt), self_mem_nhdsWithin] with u hu1 hu2
      exact ⟨hu1.le, hu2.2⟩
    · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with u hu
      exact ite_eq_right_iff.mpr fun h ↦ (h.not_gt hu).elim

private lemma exists_global_needle_uniform_L1 {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup X] [ProperSpace X]
    {P : InfiniteHorizonControlProblem E X} {xStar : ℝ → E} {uStar : ℝ → X}
    {γ τ : ℝ} {L_tube : ℝ → ℝ} (hτ : 0 < τ)
    (hadm : P.IsAdmissible xStar uStar) (hreg : P.IsLipRegularWith xStar γ)
    (hL_int : IntegrableOn L_tube (Ici 0))
    (hL_bd : ∀ t ≥ 0, ∀ x' : E, ‖x' - xStar t‖ < γ →
      ‖fderiv ℝ (fun y ↦ P.φ t y (uStar t)) x'‖ ≤ L_tube t)
    {v : X} (hv : v ∈ P.U) :
    ∃ (lam₀ : ℝ) (x_lam : ℝ → ℝ → E), 0 < lam₀ ∧
      (∀ lam ∈ Ioo 0 lam₀, P.IsAdmissible (x_lam lam) (halfLineNeedle uStar v τ lam)) ∧
      TendstoUniformlyOn x_lam xStar (𝓝[>] 0) (Ici 0) ∧
      ∃ C_g : ℝ, 0 ≤ C_g ∧ ∀ lam ∈ Ioo 0 lam₀, ∀ t ≥ 0,
        ‖x_lam lam t - xStar t‖ ≤ C_g * lam := by
  classical
  obtain ⟨hx_pc1, hu_pc, hu_mem, hx₀, _⟩ := (P.isAdmissible_iff _ _).mp hadm
  obtain ⟨Cx, hCx⟩ := hx_pc1.1
  obtain ⟨Cu, hCu⟩ := hu_pc.1
  let R : ℝ := max Cu ‖v‖
  let K : Set X := Metric.closedBall 0 R
  have hu_K : ∀ t ≥ 0, uStar t ∈ K := fun t ht ↦
    mem_closedBall_zero_iff.mpr ((hCu t ht).trans (le_max_left _ _))
  have hv_K : v ∈ K := mem_closedBall_zero_iff.mpr (le_max_right _ _)
  obtain ⟨hγ, hreg_K⟩ := (P.isLipRegularWith_iff _ _).mp hreg
  obtain ⟨_, hφ_c, ⟨C₀, hC₀⟩, hdiff_K, _, hφx_c, ⟨L₀, hL₀⟩⟩ := hreg_K K (isCompact_closedBall 0 R)
  let C_K : ℝ := max C₀ 1; let L_K : ℝ := max L₀ 1
  have hCK_pos : 0 < C_K := by positivity
  have hLK_pos : 0 < L_K := by positivity
  have hL_nn : ∀ t ≥ 0, 0 ≤ L_tube t := fun t ht ↦
    (norm_nonneg _).trans (hL_bd t ht (xStar t) (by simp [hγ]))
  have hL_int_Ioi : IntegrableOn L_tube (Ioi 0) := hL_int.mono_set Ioi_subset_Ici_self
  let I_L : ℝ := ∫ s in Ioi (0 : ℝ), L_tube s
  have hIL_nn : 0 ≤ I_L := setIntegral_nonneg measurableSet_Ioi fun s hs ↦ hL_nn s hs.le
  let E_L : ℝ := Real.exp I_L
  have hEL_ge1 : 1 ≤ E_L := Real.one_le_exp hIL_nn
  have hEL_pos : 0 < E_L := Real.exp_pos _
  let C_g : ℝ := 2 * C_K * E_L
  have hCg_pos : 0 < C_g := by positivity
  let h : ℝ := min (1 / (2 * L_K)) (γ / (8 * C_K))
  have hh_pos : 0 < h := by positivity
  have hhL : h * L_K < 1 := by
    calc h * L_K ≤ (1 / (2 * L_K)) * L_K := mul_le_mul_of_nonneg_right (min_le_left _ _) hLK_pos.le
      _ = 1 / 2 := by field_simp [hLK_pos.ne']
      _ < 1 := by norm_num
  have h2hC : 2 * h * C_K ≤ γ / 4 := by
    calc 2 * h * C_K ≤ 2 * (γ / (8 * C_K)) * C_K := by
          gcongr; exact min_le_right _ _
      _ = γ / 4 := by field_simp [hCK_pos.ne']; ring
  let lam₀ : ℝ := min (τ / 2) (min (1 / (2 * L_K)) (min (γ / (4 * C_K)) (γ / (8 * C_g))))
  have hlam₀_pos : 0 < lam₀ := by positivity
  let a : ℕ → ℝ := fun n ↦ τ + n * h
  have ha0 : a 0 = τ := by simp [a]
  have ha_step (n : ℕ) : a n < a (n + 1) := by
    dsimp [a]; push_cast; linarith
  have ha_ge (n : ℕ) : τ ≤ a n := by dsimp [a]; linarith [mul_nonneg (Nat.cast_nonneg n) hh_pos.le]
  have hφ_lip_u (c d : ℝ) (hc0 : 0 ≤ c) (hcd : c < d) :
      ∃ u_cd : ℝ → X,
        EqOn u_cd uStar (Ico c d) ∧
        IsVolterraLipschitzOn (fun _ s x ↦ P.φ s x (u_cd s)) (volterraStripS xStar c d (γ / 2))
          c d L_K C_K := by
    obtain ⟨T_gt, hT_gt, hu_T⟩ := hu_pc.locally.exists_isPiecewiseContinuousOn_gt (hc0.trans hcd.le)
    obtain ⟨l_d, hl_d⟩ := hu_pc.locally.2.1 d (hc0.trans_lt hcd)
    let u_cd : ℝ → X := fun s ↦ if s < d then uStar s else l_d
    have hu_eq : EqOn u_cd uStar (Ico c d) := fun _ hs ↦ ite_eq_left hs.2
    have hne : (𝓝[<] d).NeBot := nhdsLT_neBot_of_exists_lt ⟨c, hcd⟩
    have hl_K : l_d ∈ K := isClosed_closedBall.mem_of_tendsto hl_d <| by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (hc0.trans_lt hcd)),
        self_mem_nhdsWithin] with s h1 _
      exact hu_K s h1.le
    have hu_mem_cd : MapsTo u_cd (Icc c d) K := fun s hs ↦ by
      dsimp only [u_cd]; split_ifs; exacts [hu_K s (hc0.trans hs.1), hl_K]
    have hu_pc_cd : IsPiecewiseContinuousOn u_cd c d := by
      obtain ⟨S, hS, hc, hj⟩ := hu_T
      refine ⟨S.filter (· ∈ Ioo c d), fun x hx ↦ (Finset.mem_filter.mp hx).2,
        fun t ht ↦ ?_, fun r hr ↦ ?_⟩
      · rcases ht.1.2.eq_or_lt with rfl | htd
        · refine ContinuousWithinAt.mono ?_ Icc_subset_Iic_self
          rw [ContinuousWithinAt, ← insert_Iio, nhdsWithin_insert, tendsto_sup]
          refine ⟨tendsto_pure_nhds _ _, ?_⟩
          rw [show u_cd t = l_d from ite_eq_right (lt_irrefl t)]
          exact hl_d.congr' (by
            filter_upwards [self_mem_nhdsWithin] with s hs; exact (ite_eq_left hs).symm)
        · rcases ht.1.1.eq_or_lt with rfl | hct
          · refine ((hu_pc.locally.1 c hc0).mono Icc_subset_Ici_self).congr_of_eventuallyEq
              ?_ (ite_eq_left htd)
            filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htd)] with s hs
            exact ite_eq_left hs
          · have htS : t ∉ S := fun hm ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_filter.mpr
              ⟨hm, hct, htd⟩))
            refine ((hc t ⟨⟨hc0.trans ht.1.1, htd.le.trans hT_gt.le⟩, htS⟩).mono
              (Icc_subset_Icc hc0 hT_gt.le)).congr_of_eventuallyEq ?_ (ite_eq_left htd)
            filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htd)] with s hs
            exact ite_eq_left hs
      · have hr' := Finset.mem_filter.mp hr
        obtain ⟨hR, l_r, hL⟩ := hj r hr'.1
        refine ⟨hR.congr_of_eventuallyEq
          (by filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hr'.2.2)] with s hs
              exact ite_eq_left hs) (ite_eq_left hr'.2.2),
          l_r, hL.congr' (by
            filter_upwards [self_mem_nhdsWithin] with s hs
            exact (ite_eq_left (hs.trans hr'.2.2)).symm)⟩
    refine ⟨u_cd, hu_eq, isVolterraLipschitzOn_of_halfLine hcd hc0 (half_pos hγ) (half_lt_self hγ)
      hLK_pos hCK_pos isClosed_closedBall hφ_c
      (fun t ht x' hx' w hw ↦ (hdiff_K t ht x' hx' w hw).2)
      (fun q h1 h2 h3 ↦ (hC₀ q ⟨h1, h2, h3⟩).2.trans (le_max_left _ _))
      (fun q h1 h2 h3 ↦ (hL₀ q ⟨h1, h2, h3⟩).2.trans (le_max_left _ _))
      hu_pc_cd hu_mem_cd⟩
  have hex_step (n : ℕ) (y : E) (hy : ‖y - xStar (a n)‖ ≤ γ / 4) :
      ∃ x : ℝ → E,
        ContinuousOn x (Icc (a n) (a (n + 1))) ∧
        (∀ t ∈ Icc (a n) (a (n + 1)), ‖x t - xStar t‖ ≤ γ / 2) ∧
        (∀ t ∈ Icc (a n) (a (n + 1)), x t = y + ∫ s in a n..t, P.φ s (x s) (uStar s)) ∧
        (∀ t ∈ Icc (a n) (a (n + 1)),
          ‖x t - xStar t‖ ≤ ‖y - xStar (a n)‖ * Real.exp (∫ s in a n..t, L_tube s)) := by
    have han0 : 0 ≤ a n := hτ.le.trans (ha_ge n)
    obtain ⟨u_n, hu_n_eq, hVol⟩ := hφ_lip_u (a n) (a (n + 1)) han0 (ha_step n)
    have hφ_star_loc := isLocallyPiecewiseContinuousHalfLine_comp_tube isClosed_closedBall hφ_c
      hx_pc1.continuousOn (fun _ _ ↦ by simp [hγ]) hu_pc.locally hu_K
    have hxs_t : ∀ t ≥ a n,
        xStar t = xStar (a n) + ∫ s in a n..t, P.φ s (xStar s) (uStar s) := fun t ht ↦ by
      rw [hadm.integral_eq (han0.trans ht), hadm.integral_eq han0,
        ← intervalIntegral.integral_add_adjacent_intervals
          (hφ_star_loc.intervalIntegrable le_rfl han0)
          (hφ_star_loc.intervalIntegrable han0 (han0.trans ht))]
      abel
    have hxs_sub (t : ℝ) (ht : t ∈ Icc (a n) (a (n + 1))) :
        ‖xStar (a n) - xStar t‖ ≤ C_K * h := by
      have heq := sub_eq_iff_eq_add'.mpr (hxs_t t ht.1)
      rw [norm_sub_rev, heq]
      refine (intervalIntegral.norm_integral_le_of_norm_le ht.1 (Eventually.of_forall fun s hs ↦
        (hC₀ (s, xStar s, uStar s) ⟨han0.trans hs.1.le, by simp [hγ],
          hu_K s (han0.trans hs.1.le)⟩).2.trans (le_max_left C₀ 1))
        intervalIntegrable_const).trans ?_
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hlen : t - a n ≤ h := by dsimp [a] at ht ⊢; push_cast at ht; linarith [ht.2]
      exact (mul_le_mul_of_nonneg_right hlen hCK_pos.le).trans_eq (mul_comm _ _)
    have hrad_eq : max (a n - a n) (a (n + 1) - a n) = h := by
      rw [sub_self, show a (n + 1) - a n = h by dsimp [a]; push_cast; ring, max_eq_right hh_pos.le]
    obtain ⟨x, hx_c, hx_bd, hx_eq_cd, _⟩ := volterra_contraction_on_subinterval hVol
      (ha_step n).le Subset.rfl (left_mem_Icc.mpr (ha_step n).le)
      (hx_pc1.continuousOn.mono (fun _ ht' ↦ han0.trans ht'.1)) (ξ := fun _ ↦ y) continuousOn_const
      (half_pos hγ) (fun _ ht' _ hs' _ hv' ↦ mem_volterraStripS_iff.mpr ⟨ht', hs', hv'⟩)
      (by rw [hrad_eq]; exact hhL) (fun t ht ↦ by
        rw [hrad_eq]
        have h1 : ‖y - xStar t‖ ≤ ‖y - xStar (a n)‖ + C_K * h :=
          (norm_sub_le_norm_sub_add_norm_sub y (xStar (a n)) (xStar t)).trans
            (add_le_add le_rfl (hxs_sub t ht))
        have h1' : ‖y - xStar t‖ + h * C_K ≤ ‖y - xStar (a n)‖ + 2 * h * C_K := by
          linarith [h1, mul_comm h C_K]
        linarith)
    have hae_u : ∀ t ∈ Icc (a n) (a (n + 1)),
        (fun s ↦ P.φ s (x s) (u_n s)) =ᵐ[volume.restrict (uIoc (a n) t)]
          fun s ↦ P.φ s (x s) (uStar s) := fun t ht ↦ by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [compl_mem_ae_iff.mpr (by simp : volume ({a (n + 1)} : Set ℝ) = 0)] with
        s hs_ne hs_u
      have hs_cc : s ∈ Icc (a n) (a (n + 1)) :=
        uIcc_subset_Icc (left_mem_Icc.mpr (ha_step n).le) ht (uIoc_subset_uIcc hs_u)
      rw [hu_n_eq ⟨hs_cc.1, hs_cc.2.lt_of_ne hs_ne⟩]
    have hx_eq : ∀ t ∈ Icc (a n) (a (n + 1)), x t = y + ∫ s in a n..t, P.φ s (x s) (uStar s) :=
      fun t ht ↦ (hx_eq_cd t ht).trans
        (by rw [intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp
          (hae_u t ht))])
    have hx_gron : ∀ t ∈ Icc (a n) (a (n + 1)),
        ‖x t - xStar t‖ ≤ ‖y - xStar (a n)‖ * Real.exp (∫ s in a n..t, L_tube s) := by
      have hx_diff_eq : ∀ t ∈ Icc (a n) (a (n + 1)),
          x t - xStar t = (y - xStar (a n)) +
            ∫ s in a n..t, (P.φ s (x s) (uStar s) - P.φ s (xStar s) (uStar s)) := fun t ht ↦ by
        have h1 := hφ_star_loc.intervalIntegrable han0 (han0.trans ht.1)
        have h2 := ((hVol.intervalIntegrable_comp (ha_step n).le Subset.rfl hx_c
          (fun _ ht' _ hs' ↦ mem_volterraStripS_iff.mpr ⟨ht', hs', hx_bd _ hs'⟩) ht).mono_set
          (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le (ha_step n).le ▸ ht))).congr_ae
          (hae_u t ht)
        rw [hx_eq t ht, hxs_t t ht.1, add_sub_add_comm, ← intervalIntegral.integral_sub h2 h1]
      refine gronwall_integrableOn_nonneg_right (ha_step n).le
        ((hx_c.sub (hx_pc1.continuousOn.mono fun _ ht ↦ han0.trans ht.1)).norm)
        (fun _ _ ↦ norm_nonneg _) (hL_int.mono_set fun _ ht ↦ han0.trans ht.1)
        (fun s hs ↦ hL_nn s (han0.trans hs.1)) (norm_nonneg _) fun t ht ↦ ?_
      rw [hx_diff_eq t ht]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      have hL_ii : IntervalIntegrable (fun s ↦ L_tube s * ‖x s - xStar s‖) volume (a n) t := by
        have hL_sub := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hL_int.mono_set fun s hs ↦ han0.trans hs.1)
        rw [show (fun s ↦ L_tube s * ‖x s - xStar s‖) = fun s ↦ ‖x s - xStar s‖ * L_tube s from
          funext fun _ ↦ mul_comm _ _]
        exact hL_sub.continuousOn_mul (uIcc_of_le ht.1 ▸
          ((hx_c.sub (hx_pc1.continuousOn.mono fun _ ht' ↦ han0.trans ht'.1)).mono
            (Icc_subset_Icc_right ht.2)).norm)
      refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_ hL_ii
      filter_upwards with s hs
      have hs_cc : s ∈ Icc (a n) (a (n + 1)) := ⟨hs.1.le, hs.2.trans ht.2⟩
      have hs0 : 0 ≤ s := han0.trans hs_cc.1
      exact (convex_ball (xStar s) γ).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz ↦ (hdiff_K s hs0 z (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
          (uStar s) (hu_K s hs0)).2)
        (fun z hz ↦ hL_bd s hs0 z (by simpa [Metric.mem_ball, dist_eq_norm] using hz))
        (Metric.mem_ball_self hγ)
        (by simpa [Metric.mem_ball, dist_eq_norm] using (hx_bd s hs_cc).trans_lt (half_lt_self hγ))
    exact ⟨x, hx_c, hx_bd, hx_eq, hx_gron⟩
  let stepFn : ℕ → E → ℝ → E := fun n y ↦
    if hy : ‖y - xStar (a n)‖ ≤ γ / 4 then (hex_step n y hy).choose else xStar
  let wSeg (lam : ℝ) (hlam : lam ∈ Ioo 0 lam₀) :
      { w : ℝ → E // ContinuousOn w (Icc (τ - lam) τ) ∧
        (∀ t ∈ Icc (τ - lam) τ, ‖w t - xStar t‖ ≤ 2 * C_K * lam) ∧
        (∀ t ∈ Icc (τ - lam) τ,
          w t = xStar (τ - lam) + ∫ s in (τ - lam)..t, P.φ s (w s) v) } := by
    have hlamτ : lam < τ / 2 := hlam.2.trans_le (min_le_left _ _)
    have hc0 : 0 ≤ τ - lam := by linarith
    have hcd : τ - lam < τ := sub_lt_self τ hlam.1
    have hVol_v := isVolterraLipschitzOn_of_halfLine hcd hc0 (half_pos hγ) (half_lt_self hγ)
      hLK_pos hCK_pos isClosed_closedBall hφ_c
      (fun t ht x' hx' w hw ↦ (hdiff_K t ht x' hx' w hw).2)
      (fun q h1 h2 h3 ↦ (hC₀ q ⟨h1, h2, h3⟩).2.trans (le_max_left _ _))
      (fun q h1 h2 h3 ↦ (hL₀ q ⟨h1, h2, h3⟩).2.trans (le_max_left _ _))
      (isPiecewiseContinuousOn_of_continuousOn continuousOn_const) (fun _ _ ↦ hv_K)
    have hlam_L : lam * L_K < 1 := by
      have h1 : lam < 1 / (2 * L_K) := hlam.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      calc lam * L_K < (1 / (2 * L_K)) * L_K := mul_lt_mul_of_pos_right h1 hLK_pos
        _ = 1 / 2 := by field_simp [hLK_pos.ne']
        _ < 1 := by norm_num
    have hlam_C : 2 * C_K * lam ≤ γ / 2 := by
      have h1 : lam ≤ γ / (4 * C_K) :=
        hlam.2.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      calc 2 * C_K * lam ≤ 2 * C_K * (γ / (4 * C_K)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = γ / 2 := by field_simp [hCK_pos.ne']; ring
    have hrad : max ((τ - lam) - (τ - lam)) (τ - (τ - lam)) = lam := by
      rw [sub_self, sub_sub_cancel, max_eq_right hlam.1.le]
    have hxs_diff : ∀ t ∈ Icc (τ - lam) τ, ‖xStar (τ - lam) - xStar t‖ ≤ C_K * lam := fun t ht ↦ by
      have heq : xStar t - xStar (τ - lam) = ∫ s in (τ - lam)..t, P.φ s (xStar s) (uStar s) := by
        rw [hadm.integral_eq (hc0.trans ht.1), hadm.integral_eq hc0]
        have hloc := isLocallyPiecewiseContinuousHalfLine_comp_tube isClosed_closedBall hφ_c
          hx_pc1.continuousOn (fun _ _ ↦ by simp [hγ]) hu_pc.locally hu_K
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hloc.intervalIntegrable le_rfl hc0) (hloc.intervalIntegrable hc0 (hc0.trans ht.1))]
        abel
      rw [norm_sub_rev, heq]
      calc ‖∫ s in (τ - lam)..t, P.φ s (xStar s) (uStar s)‖
          ≤ C_K * |t - (τ - lam)| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
              have hs_cc : s ∈ Icc (τ - lam) τ :=
                (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2) (uIoc_subset_uIcc hs)
              exact (hC₀ (s, xStar s, uStar s) ⟨hc0.trans hs_cc.1, by simp [hγ],
                hu_K s (hc0.trans hs_cc.1)⟩).2.trans (le_max_left _ _)
        _ ≤ C_K * lam := by
            rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
            exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) hCK_pos.le
    have hex := volterra_contraction_on_subinterval hVol_v hcd.le Subset.rfl
      (left_mem_Icc.mpr hcd.le) (hx_pc1.continuousOn.mono fun _ ht ↦ hc0.trans ht.1)
      (ξ := fun _ ↦ xStar (τ - lam)) continuousOn_const
      (mul_pos (by positivity) hlam.1)
      (fun _ ht' _ hs' _ hv' ↦ mem_volterraStripS_iff.mpr ⟨ht', hs', hv'.trans hlam_C⟩)
      (by rw [hrad]; exact hlam_L) (fun t ht ↦ by
        rw [hrad, mul_comm lam C_K]; linarith [hxs_diff t ht])
    exact ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2.1, hex.choose_spec.2.2.1⟩
  let stateSeq (lam : ℝ) (hlam : lam ∈ Ioo 0 lam₀) : ℕ → E :=
    Nat.rec ((wSeg lam hlam).1 τ) fun n y ↦ stepFn n y (a (n + 1))
  let x_lam : ℝ → ℝ → E := fun lam t ↦
    if hlam : lam ∈ Ioo 0 lam₀ then
      if t < τ - lam then xStar t
      else if t < τ then (wSeg lam hlam).1 t
      else stepFn (Nat.floor ((t - τ) / h)) (stateSeq lam hlam (Nat.floor ((t - τ) / h))) t
    else xStar t
  have hi_L : ∀ {u v : ℝ}, τ ≤ u → u ≤ v → IntervalIntegrable L_tube volume u v :=
    fun hu huv ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr
      (hL_int.mono_set fun _ hs ↦ hτ.le.trans (hu.trans hs.1))
  have hint_IL : ∀ t ≥ τ, ∫ s in τ..t, L_tube s ≤ I_L := fun t ht ↦ by
    rw [intervalIntegral.integral_of_le ht]
    exact setIntegral_mono_set hL_int_Ioi
      ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ hL_nn s hs.le)
      (Eventually.of_forall (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hτ.le)))
  have hstate_bd (lam : ℝ) (hlam : lam ∈ Ioo 0 lam₀) :
      ∀ n : ℕ,
        ‖stateSeq lam hlam n - xStar (a n)‖ ≤
          (2 * C_K * lam) * Real.exp (∫ s in τ..(a n), L_tube s) ∧
        ‖stateSeq lam hlam n - xStar (a n)‖ ≤ γ / 4 := by
    have hEL_est : ∀ m : ℕ,
        (2 * C_K * lam) * Real.exp (∫ s in τ..(a m), L_tube s) ≤ γ / 4 := fun m ↦ by
      have h1 : (2 * C_K * lam) * Real.exp (∫ s in τ..(a m), L_tube s) ≤ C_g * lam :=
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hint_IL (a m) (ha_ge m)))
          (mul_nonneg (by positivity) hlam.1.le)).trans_eq (by dsimp [C_g]; ring)
      have hlam_Cg : lam ≤ γ / (8 * C_g) :=
        hlam.2.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have h2 : C_g * lam ≤ γ / 8 :=
        (mul_le_mul_of_nonneg_left hlam_Cg hCg_pos.le).trans_eq (by field_simp [hCg_pos.ne'])
      linarith
    intro n
    induction n with
    | zero =>
      have h0 : ‖stateSeq lam hlam 0 - xStar (a 0)‖ ≤ 2 * C_K * lam := by
        simpa [stateSeq, ha0] using (wSeg lam hlam).2.2.1 τ ⟨by linarith [hlam.1], le_rfl⟩
      have h0' : ‖stateSeq lam hlam 0 - xStar (a 0)‖ ≤
          (2 * C_K * lam) * Real.exp (∫ s in τ..(a 0), L_tube s) := by
        simpa [ha0, intervalIntegral.integral_same] using h0
      exact ⟨h0', h0'.trans (hEL_est 0)⟩
    | succ n ih =>
      have hstep : stateSeq lam hlam (n + 1) =
          (hex_step n (stateSeq lam hlam n) ih.2).choose (a (n + 1)) := by
        change stepFn n (stateSeq lam hlam n) (a (n + 1)) = _
        dsimp only [stepFn]; rw [dite_eq_left ih.2]
      have hgr := (hex_step n (stateSeq lam hlam n) ih.2).choose_spec.2.2.2
        (a (n + 1)) (right_mem_Icc.mpr (ha_step n).le)
      have h_est : ‖stateSeq lam hlam (n + 1) - xStar (a (n + 1))‖ ≤
          (2 * C_K * lam) * Real.exp (∫ s in τ..(a (n + 1)), L_tube s) := by
        rw [hstep]
        calc ‖(hex_step n (stateSeq lam hlam n) ih.2).choose (a (n + 1)) - xStar (a (n + 1))‖
            ≤ ‖stateSeq lam hlam n - xStar (a n)‖ *
                Real.exp (∫ s in a n..a (n + 1), L_tube s) := hgr
          _ ≤ ((2 * C_K * lam) * Real.exp (∫ s in τ..a n, L_tube s)) *
                Real.exp (∫ s in a n..a (n + 1), L_tube s) :=
              mul_le_mul_of_nonneg_right ih.1 (Real.exp_pos _).le
          _ = (2 * C_K * lam) * Real.exp (∫ s in τ..a (n + 1), L_tube s) := by
              rw [mul_assoc, ← Real.exp_add, intervalIntegral.integral_add_adjacent_intervals
                (hi_L le_rfl (ha_ge n)) (hi_L (ha_ge n) (ha_step n).le)]
      exact ⟨h_est, h_est.trans (hEL_est (n + 1))⟩
  have hseg_eq (lam : ℝ) (hlam : lam ∈ Ioo 0 lam₀) (n : ℕ) :
      EqOn (x_lam lam) ((hex_step n (stateSeq lam hlam n) (hstate_bd lam hlam n).2).choose)
        (Icc (a n) (a (n + 1))) := by
    intro t ht
    have hlamτ : lam < τ / 2 := hlam.2.trans_le (min_le_left _ _)
    have ht_ge_τ : τ ≤ t := (ha_ge n).trans ht.1
    have hnot1 : ¬ t < τ - lam := by linarith [hlam.1]
    have hnot2 : ¬ t < τ := not_lt.mpr ht_ge_τ
    rcases ht.2.eq_or_lt with rfl | ht_lt
    · have hfloor : Nat.floor ((a (n + 1) - τ) / h) = n + 1 := by
        have hval : (a (n + 1) - τ) / h = (n + 1 : ℕ) := by
          dsimp [a]; push_cast; field_simp [hh_pos.ne']; ring
        rw [hval, Nat.floor_natCast]
      have hlhs : x_lam lam (a (n + 1)) = stateSeq lam hlam (n + 1) := by
        dsimp only [x_lam]
        rw [dite_eq_left hlam, ite_eq_right (by linarith [ha_ge (n + 1), hlam.1]),
          ite_eq_right (not_lt.mpr (ha_ge (n + 1))), hfloor]
        have hstep_init := (hex_step (n + 1) (stateSeq lam hlam (n + 1))
          (hstate_bd lam hlam (n + 1)).2).choose_spec.2.2.1 (a (n + 1))
          (left_mem_Icc.mpr (ha_step (n + 1)).le)
        simp only [intervalIntegral.integral_same, add_zero] at hstep_init
        dsimp only [stepFn]; rw [dite_eq_left (hstate_bd lam hlam (n + 1)).2, hstep_init]
      have hrhs : stateSeq lam hlam (n + 1) =
          (hex_step n (stateSeq lam hlam n) (hstate_bd lam hlam n).2).choose (a (n + 1)) := by
        change stepFn n (stateSeq lam hlam n) (a (n + 1)) = _
        dsimp only [stepFn]; rw [dite_eq_left (hstate_bd lam hlam n).2]
      exact hlhs.trans hrhs
    · have hfloor : Nat.floor ((t - τ) / h) = n := by
        rw [Nat.floor_eq_iff (div_nonneg (sub_nonneg.mpr ht_ge_τ) hh_pos.le)]
        refine ⟨(le_div_iff₀ hh_pos).mpr ?_, (div_lt_iff₀ hh_pos).mpr ?_⟩
        · dsimp [a] at ht; linarith [ht.1]
        · dsimp [a] at ht_lt; push_cast at ht_lt; linarith
      dsimp only [x_lam]
      rw [dite_eq_left hlam, ite_eq_right hnot1, ite_eq_right hnot2, hfloor]
      dsimp only [stepFn]; rw [dite_eq_left (hstate_bd lam hlam n).2]
  have hstate_eq (lam : ℝ) (hlam : lam ∈ Ioo 0 lam₀) (m : ℕ) :
      x_lam lam (a m) = stateSeq lam hlam m := by
    have hs0 := (hex_step m (stateSeq lam hlam m) (hstate_bd lam hlam m).2).choose_spec.2.2.1
      (a m) (left_mem_Icc.mpr (ha_step m).le)
    simp only [intervalIntegral.integral_same, add_zero] at hs0
    exact (hseg_eq lam hlam m (left_mem_Icc.mpr (ha_step m).le)).trans hs0
  have hglobal_bd : ∀ lam ∈ Ioo 0 lam₀, ∀ t ≥ 0, ‖x_lam lam t - xStar t‖ ≤ C_g * lam := by
    intro lam hlam t ht
    have hlamτ : lam < τ / 2 := hlam.2.trans_le (min_le_left _ _)
    by_cases h1 : t < τ - lam
    · have hx_eq : x_lam lam t = xStar t := by
        dsimp only [x_lam]; rw [dite_eq_left hlam, ite_eq_left h1]
      rw [hx_eq, sub_self, norm_zero]; exact mul_nonneg hCg_pos.le hlam.1.le
    · by_cases h2 : t < τ
      · have hx_eq : x_lam lam t = (wSeg lam hlam).1 t := by
          dsimp only [x_lam]; rw [dite_eq_left hlam, ite_eq_right h1, ite_eq_left h2]
        rw [hx_eq]
        have hbd_w := (wSeg lam hlam).2.2.1 t ⟨not_lt.mp h1, h2.le⟩
        calc ‖(wSeg lam hlam).1 t - xStar t‖ ≤ 2 * C_K * lam := hbd_w
          _ = 2 * C_K * 1 * lam := by ring
          _ ≤ 2 * C_K * E_L * lam :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hEL_ge1 (by positivity)) hlam.1.le
          _ = C_g * lam := by dsimp [C_g]
      · have ht_τ : τ ≤ t := not_lt.mp h2
        let n : ℕ := Nat.floor ((t - τ) / h)
        have hn_lo : a n ≤ t := by
          have := Nat.floor_le (div_nonneg (sub_nonneg.mpr ht_τ) hh_pos.le)
          dsimp [a]; linarith [(le_div_iff₀ hh_pos).mp this]
        have hn_hi : t < a (n + 1) := by
          have := Nat.lt_floor_add_one ((t - τ) / h)
          dsimp [a]; push_cast; linarith [(div_lt_iff₀ hh_pos).mp this]
        have ht_cc : t ∈ Icc (a n) (a (n + 1)) := ⟨hn_lo, hn_hi.le⟩
        rw [hseg_eq lam hlam n ht_cc]
        have hgr := (hex_step n (stateSeq lam hlam n) (hstate_bd lam hlam n).2).choose_spec.2.2.2
          t ht_cc
        calc ‖(hex_step n (stateSeq lam hlam n) (hstate_bd lam hlam n).2).choose t - xStar t‖
            ≤ ‖stateSeq lam hlam n - xStar (a n)‖ *
                Real.exp (∫ s in a n..t, L_tube s) := hgr
          _ ≤ ((2 * C_K * lam) * Real.exp (∫ s in τ..a n, L_tube s)) *
                Real.exp (∫ s in a n..t, L_tube s) :=
              mul_le_mul_of_nonneg_right (hstate_bd lam hlam n).1 (Real.exp_pos _).le
          _ = (2 * C_K * lam) * Real.exp (∫ s in τ..t, L_tube s) := by
              rw [mul_assoc, ← Real.exp_add, intervalIntegral.integral_add_adjacent_intervals
                (hi_L le_rfl (ha_ge n)) (hi_L (ha_ge n) hn_lo)]
          _ ≤ (2 * C_K * lam) * E_L :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hint_IL t ht_τ))
                (mul_nonneg (by positivity) hlam.1.le)
          _ = C_g * lam := by dsimp [C_g]; ring
  have hadm_all : ∀ lam ∈ Ioo 0 lam₀,
      P.IsAdmissible (x_lam lam) (halfLineNeedle uStar v τ lam) := by
    intro lam hlam
    have hlamτ : lam < τ / 2 := hlam.2.trans_le (min_le_left _ _)
    have hlam_Cg : lam < γ / (8 * C_g) :=
      hlam.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hCg_lam_lt : C_g * lam < γ / 2 := by
      calc C_g * lam < C_g * (γ / (8 * C_g)) := mul_lt_mul_of_pos_left hlam_Cg hCg_pos
        _ = γ / 8 := by field_simp [hCg_pos.ne']
        _ < γ / 2 := by linarith
    have hx_tube : ∀ t ≥ 0, ‖x_lam lam t - xStar t‖ < γ := fun t ht ↦
      (hglobal_bd lam hlam t ht).trans_lt (hCg_lam_lt.trans (half_lt_self hγ))
    have hx_bdd : ∃ C : ℝ, ∀ t ≥ 0, ‖x_lam lam t‖ ≤ C :=
      ⟨max Cx 0 + C_g * lam, fun t ht ↦ by
        calc ‖x_lam lam t‖ ≤ ‖xStar t‖ + ‖x_lam lam t - xStar t‖ := norm_le_norm_add_norm_sub' _ _
          _ ≤ max Cx 0 + C_g * lam :=
              add_le_add ((hCx t ht).trans (le_max_left _ _)) (hglobal_bd lam hlam t ht)⟩
    have hx_cont_Icc : ∀ N : ℕ, ContinuousOn (x_lam lam) (Icc 0 (a N)) := by
      intro N
      induction N with
      | zero =>
        rw [ha0]
        have hc_mid : ContinuousOn (fun t ↦ if t < τ then (wSeg lam hlam).1 t
            else (wSeg lam hlam).1 τ) (Icc (τ - lam) τ) :=
          ((wSeg lam hlam).2.1).congr fun t ht ↦ by
            rcases ht.2.eq_or_lt with rfl | hlt <;> [simp; exact ite_eq_left hlt]
        have hw_left : (wSeg lam hlam).1 (τ - lam) = xStar (τ - lam) := by
          simpa using (wSeg lam hlam).2.2.2 (τ - lam) ⟨le_rfl, (sub_lt_self τ hlam.1).le⟩
        have hc := continuousOn_paste_Icc_hl (by linarith : (0 : ℝ) ≤ τ - lam)
          (sub_lt_self τ hlam.1).le (hx_pc1.continuousOn.mono fun _ ht ↦ ht.1) hc_mid
          (by simp [hlam.1, hw_left])
        refine hc.congr fun t ht ↦ ?_
        dsimp only [x_lam]; rw [dite_eq_left hlam]
        split_ifs with h1 h2
        · rfl
        · rfl
        · have hteq : t = τ := le_antisymm ht.2 (not_lt.mp h2)
          rw [hteq, show Nat.floor ((τ - τ) / h) = 0 from by simp]
          have hs0 := (hex_step 0 (stateSeq lam hlam 0) (hstate_bd lam hlam 0).2).choose_spec.2.2.1
            (a 0) (left_mem_Icc.mpr (ha_step 0).le)
          simp only [ha0, intervalIntegral.integral_same, add_zero] at hs0
          dsimp only [stepFn]; rw [dite_eq_left (hstate_bd lam hlam 0).2, hs0]; rfl
      | succ n ih =>
        have hstep_c := (hex_step n (stateSeq lam hlam n) (hstate_bd lam hlam n).2).choose_spec.1
        have hpaste_eq : x_lam lam (a n) =
            (hex_step n (stateSeq lam hlam n) (hstate_bd lam hlam n).2).choose (a n) :=
          hseg_eq lam hlam n (left_mem_Icc.mpr (ha_step n).le)
        have hc := continuousOn_paste_Icc_hl (hτ.le.trans (ha_ge n)) (ha_step n).le ih hstep_c
          hpaste_eq
        refine hc.congr fun t ht ↦ ?_
        dsimp only
        split_ifs with hlt
        · rfl
        · exact hseg_eq lam hlam n ⟨not_lt.mp hlt, ht.2⟩
    have hx_cont : ContinuousOn (x_lam lam) (Ici 0) := fun t ht ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt ((t - τ) / h)
      have ht_lt : t < a N := by dsimp [a]; linarith [(div_lt_iff₀ hh_pos).mp hN]
      refine ((hx_cont_Icc N t ⟨ht, ht_lt.le⟩).mono_of_mem_nhdsWithin ?_)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht_lt), self_mem_nhdsWithin] with s h1 h2
      exact ⟨h2, h1.le⟩
    have hu_n_pc : IsPiecewiseContinuousHalfLine (halfLineNeedle uStar v τ lam) := by
      refine ⟨⟨R, fun t ht ↦ by
        rw [halfLineNeedle_apply]; split_ifs <;> [exact le_max_right _ _; exact (hCu t ht).trans
          (le_max_left _ _)]⟩,
        isLocallyPiecewiseContinuousHalfLine_iff_exists_gt.mpr fun T₀ hT₀ ↦ ?_⟩
      obtain ⟨T', hTT', hu_T'⟩ :=
        hu_pc.locally.exists_isPiecewiseContinuousOn_gt (le_max_of_le_left hT₀)
      exact ⟨T', (le_max_left T₀ τ).trans_lt hTT',
        (isPiecewiseContinuousOn_needleControl v hu_T' hlam.1 (by linarith)
          ((le_max_right T₀ τ).trans_lt hTT')).congr fun s _ ↦ by
            rw [needleControl_def, halfLineNeedle_apply]⟩
    have hu_n_mem : MapsTo (halfLineNeedle uStar v τ lam) (Ici 0) P.U := fun t ht ↦ by
      rw [halfLineNeedle_apply]; split_ifs; exacts [hv, hu_mem ht]
    have hu_n_K : ∀ t ≥ 0, halfLineNeedle uStar v τ lam t ∈ K := fun t ht ↦ by
      rw [halfLineNeedle_apply]; split_ifs; exacts [hv_K, hu_K t ht]
    have hφ_loc := isLocallyPiecewiseContinuousHalfLine_comp_tube isClosed_closedBall hφ_c
      hx_cont hx_tube hu_n_pc.locally hu_n_K
    have hx_mid_int : ∀ t ∈ Icc (τ - lam) τ,
        x_lam lam t = P.x₀ + ∫ s in (0 : ℝ)..t,
          P.φ s (x_lam lam s) (halfLineNeedle uStar v τ lam s) := by
      intro t ht
      have h0t : 0 ≤ τ - lam := by linarith
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hφ_loc.intervalIntegrable le_rfl h0t) (hφ_loc.intervalIntegrable h0t (h0t.trans ht.1))
      have hi1 : ∫ s in (0 : ℝ)..(τ - lam),
          P.φ s (x_lam lam s) (halfLineNeedle uStar v τ lam s) = xStar (τ - lam) - P.x₀ := by
        have hcongr : ∫ s in (0 : ℝ)..(τ - lam),
            P.φ s (x_lam lam s) (halfLineNeedle uStar v τ lam s) =
            ∫ s in (0 : ℝ)..(τ - lam), P.φ s (xStar s) (uStar s) := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [compl_mem_ae_iff.mpr (by simp : volume ({τ - lam} : Set ℝ) = 0)] with
            s hs_ne hs_u
          have hs_cc : s ∈ Icc 0 (τ - lam) := uIcc_of_le h0t ▸ uIoc_subset_uIcc hs_u
          have hs_lt : s < τ - lam := hs_cc.2.lt_of_ne hs_ne
          have hx_s : x_lam lam s = xStar s := by
            dsimp only [x_lam]; rw [dite_eq_left hlam, ite_eq_left hs_lt]
          rw [hx_s, halfLineNeedle_apply, ite_eq_right (fun h ↦ hs_lt.not_ge h.1)]
        rw [hcongr, hadm.integral_eq h0t]; abel
      have hi2 : ∫ s in (τ - lam)..t,
          P.φ s (x_lam lam s) (halfLineNeedle uStar v τ lam s) =
          (wSeg lam hlam).1 t - xStar (τ - lam) := by
        have hcongr : ∫ s in (τ - lam)..t,
            P.φ s (x_lam lam s) (halfLineNeedle uStar v τ lam s) =
            ∫ s in (τ - lam)..t, P.φ s ((wSeg lam hlam).1 s) v := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [compl_mem_ae_iff.mpr (by simp : volume ({τ} : Set ℝ) = 0)] with
            s hs_ne hs_u
          have hs_cc : s ∈ Icc (τ - lam) τ :=
            uIcc_subset_Icc (left_mem_Icc.mpr (ht.1.trans ht.2)) ht (uIoc_subset_uIcc hs_u)
          have hs_lt : s < τ := hs_cc.2.lt_of_ne hs_ne
          have hx_s : x_lam lam s = (wSeg lam hlam).1 s := by
            dsimp only [x_lam]
            rw [dite_eq_left hlam, ite_eq_right (not_lt.mpr hs_cc.1), ite_eq_left hs_lt]
          rw [hx_s, halfLineNeedle_apply, ite_eq_left ⟨hs_cc.1, hs_lt⟩]
        rw [hcongr, (wSeg lam hlam).2.2.2 t ht]; abel
      have hxt : x_lam lam t = (wSeg lam hlam).1 t := by
        rcases ht.2.eq_or_lt with rfl | hlt
        · simpa [ha0, stateSeq] using hstate_eq lam hlam 0
        · dsimp only [x_lam]
          rw [dite_eq_left hlam, ite_eq_right (not_lt.mpr ht.1), ite_eq_left hlt]
      rw [hxt, ← hadj, hi1, hi2]; abel
    have htail_step (n : ℕ) (han_eq : x_lam lam (a n) = P.x₀ + ∫ s in (0 : ℝ)..(a n),
        P.φ s (x_lam lam s) (halfLineNeedle uStar v τ lam s)) :
        ∀ t ∈ Icc (a n) (a (n + 1)), x_lam lam t = P.x₀ + ∫ s in (0 : ℝ)..t,
          P.φ s (x_lam lam s) (halfLineNeedle uStar v τ lam s) := fun t ht ↦ by
      have han0 : 0 ≤ a n := hτ.le.trans (ha_ge n)
      have hstep := (hex_step n (stateSeq lam hlam n)
        (hstate_bd lam hlam n).2).choose_spec.2.2.1 t ht
      have hcongr : ∫ s in a n..t, P.φ s ((hex_step n (stateSeq lam hlam n)
          (hstate_bd lam hlam n).2).choose s) (uStar s) =
          ∫ s in a n..t, P.φ s (x_lam lam s) (halfLineNeedle uStar v τ lam s) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        have hs_cc : s ∈ Icc (a n) (a (n + 1)) :=
          uIcc_subset_Icc (left_mem_Icc.mpr (ha_step n).le) ht hs
        rw [hseg_eq lam hlam n hs_cc, halfLineNeedle_apply,
          ite_eq_right (fun h ↦ ((ha_ge n).trans hs_cc.1).not_gt h.2)]
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hφ_loc.intervalIntegrable le_rfl han0) (hφ_loc.intervalIntegrable han0 (han0.trans ht.1))
      rw [hseg_eq lam hlam n ht, hstep, hcongr, ← hstate_eq lam hlam n, han_eq, ← hadj]; abel
    have hx_tail_int : ∀ n : ℕ, ∀ t ∈ Icc (a n) (a (n + 1)),
        x_lam lam t = P.x₀ + ∫ s in (0 : ℝ)..t,
          P.φ s (x_lam lam s) (halfLineNeedle uStar v τ lam s) := fun n ↦ by
      induction n with
      | zero => exact htail_step 0 (ha0 ▸ hx_mid_int τ ⟨by linarith [hlam.1], le_rfl⟩)
      | succ n ih => exact htail_step (n + 1) (ih (a (n + 1)) (right_mem_Icc.mpr (ha_step n).le))
    refine P.isAdmissible_of_integral_eq hx_bdd hu_n_pc hu_n_mem hφ_loc fun t ht ↦ ?_
    by_cases h1 : t ≤ τ - lam
    · have hcongr : ∫ s in (0 : ℝ)..t, P.φ s (x_lam lam s) (halfLineNeedle uStar v τ lam s) =
          ∫ s in (0 : ℝ)..t, P.φ s (xStar s) (uStar s) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr (by simp : volume ({τ - lam} : Set ℝ) = 0)] with
          s hs_ne hs_u
        have hs_cc : s ∈ Icc 0 (τ - lam) :=
          Icc_subset_Icc_right h1 ((uIcc_of_le ht) ▸ uIoc_subset_uIcc hs_u)
        have hs_lt : s < τ - lam := hs_cc.2.lt_of_ne hs_ne
        have hx_s : x_lam lam s = xStar s := by
          dsimp only [x_lam]; rw [dite_eq_left hlam, ite_eq_left hs_lt]
        rw [hx_s, halfLineNeedle_apply, ite_eq_right (fun h ↦ hs_lt.not_ge h.1)]
      rcases h1.eq_or_lt with rfl | hlt
      · exact hx_mid_int (τ - lam) ⟨le_rfl, sub_le_self τ hlam.1.le⟩
      · have hxt : x_lam lam t = xStar t := by
          dsimp only [x_lam]; rw [dite_eq_left hlam, ite_eq_left hlt]
        rw [hxt, hcongr, hadm.integral_eq ht]
    · by_cases h2 : t ≤ τ
      · exact hx_mid_int t ⟨(not_le.mp h1).le, h2⟩
      · have ht_τ : τ ≤ t := (not_le.mp h2).le
        let n : ℕ := Nat.floor ((t - τ) / h)
        have hn_lo : a n ≤ t := by
          have := Nat.floor_le (div_nonneg (sub_nonneg.mpr ht_τ) hh_pos.le)
          dsimp [a]; linarith [(le_div_iff₀ hh_pos).mp this]
        have hn_hi : t < a (n + 1) := by
          have := Nat.lt_floor_add_one ((t - τ) / h)
          dsimp [a]; push_cast; linarith [(div_lt_iff₀ hh_pos).mp this]
        exact hx_tail_int n t ⟨hn_lo, hn_hi.le⟩
  refine ⟨lam₀, x_lam, hlam₀_pos, hadm_all, ?_, C_g, hCg_pos.le, hglobal_bd⟩
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [Ioo_mem_nhdsGT (lt_min hlam₀_pos (div_pos hε hCg_pos))] with lam hlam t ht
  rw [dist_comm, dist_eq_norm]
  calc ‖x_lam lam t - xStar t‖ ≤ C_g * lam :=
        hglobal_bd lam ⟨hlam.1, hlam.2.trans_le (min_le_left _ _)⟩ t ht
    _ < C_g * (ε / C_g) := mul_lt_mul_of_pos_left (hlam.2.trans_le (min_le_right _ _)) hCg_pos
    _ = ε := mul_div_cancel₀ ε hCg_pos.ne'

/-- **Constructive uniform-`L¹` repair of the infinite-horizon Pontryagin Maximum Principle**:
replacing literal `SatzPMPUHA`'s missing global sensitivity control with a uniform `L¹` Lipschitz
bound `L_tube ∈ L¹([0, ∞))` on the `γ`-tube around `x_*` along `u_*` (`‖φ_x(t, x', u_*(t))‖ ≤
L_tube(t)`) proves global existence, uniform convergence, and integrable domination of needle
variations (deriving `IsLimRegular` automatically), yielding the full adjoint ODE, transversality
`p(t) → 0`, Pontryagin maximum condition, and uniqueness. -/
theorem infinite_horizon_pmp_uniform_L1 {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] [NormedAddCommGroup X] [ProperSpace X]
    {P : InfiniteHorizonControlProblem E X} {xStar : ℝ → E} {uStar : ℝ → X} {γ : ℝ}
    {L_tube : ℝ → ℝ} (hϱ : 0 < P.ϱ) (hmin : P.IsStrongLocalMin xStar uStar)
    (hreg : P.IsLipRegularWith xStar γ) (hL_int : IntegrableOn L_tube (Ici 0))
    (hL_bd : ∀ t ≥ 0, ∀ x' : E, ‖x' - xStar t‖ < γ →
      ‖fderiv ℝ (fun y ↦ P.φ t y (uStar t)) x'‖ ≤ L_tube t) :
    ∃ p : ℝ → E,
      IsPiecewiseC1HalfLine p ∧
      Tendsto p atTop (𝓝 0) ∧
      (∀ t ≥ 0, derivWithin p (Ici t) t =
        -gradient (fun y ↦ infiniteHorizonPontryagin P t y (uStar t) (p t)) (xStar t)) ∧
      (∀ T > 0, ∃ F : Finset ℝ, (F : Set ℝ) ⊆ Ioo 0 T ∧ ∀ t ∈ Ioo 0 T \ (F : Set ℝ),
        HasDerivAt p
          (-gradient (fun y ↦ infiniteHorizonPontryagin P t y (uStar t) (p t)) (xStar t)) t) ∧
      (∀ᵐ t ∂(volume.restrict (Ici 0)),
        (∀ v ∈ P.U, infiniteHorizonPontryagin P t (xStar t) v (p t) ≤
          infiniteHorizonPontryagin P t (xStar t) (uStar t) (p t)) ∧
        infiniteHorizonPontryagin P t (xStar t) (uStar t) (p t) =
          infiniteHorizonHamiltonian P t (xStar t) (p t)) ∧
      (∀ q : ℝ → E, IsPiecewiseC1HalfLine q → Tendsto q atTop (𝓝 0) →
        (∀ T > 0, ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 T \ (F : Set ℝ),
          HasDerivAt q
            (-gradient (fun y ↦ infiniteHorizonPontryagin P t y (uStar t) (q t)) (xStar t)) t) →
        EqOn q p (Ici 0)) := by
  obtain ⟨hadm, _, _, _, _⟩ := (P.isStrongLocalMin_iff _ _).mp hmin
  obtain ⟨hx_pc1, hu_pc, _, _, _⟩ := (P.isAdmissible_iff _ _).mp hadm
  obtain ⟨Cu, hCu⟩ := hu_pc.1
  obtain ⟨hγ, hreg_U₁⟩ := (P.isLipRegularWith_iff _ _).mp hreg
  obtain ⟨_, _, _, _, _, hφx_c, _⟩ := hreg_U₁ (Metric.closedBall 0 Cu) (isCompact_closedBall 0 Cu)
  have hφx_loc := isLocallyPiecewiseContinuousHalfLine_comp_tube isClosed_closedBall hφx_c
    hx_pc1.continuousOn (fun _ _ ↦ by simp [hγ]) hu_pc.locally
    fun t ht ↦ mem_closedBall_zero_iff.mpr (hCu t ht)
  have hlim : P.IsLimRegular xStar uStar := by
    rw [InfiniteHorizonControlProblem.isLimRegular_iff]
    refine Integrable.mono' hL_int (aestronglyMeasurable_Ici_of_halfLine hφx_loc).norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hL_bd t ht (xStar t) (by simp [hγ])
  refine infinite_horizon_pmp_of_needle hϱ hmin hreg hlim fun τ hτ _ v hv ↦ ?_
  obtain ⟨lam₀, x_lam, hlam₀, hadm_lam, hunif, C_g, _, hbd⟩ :=
    exists_global_needle_uniform_L1 hτ hadm hreg hL_int hL_bd hv
  refine ⟨lam₀, x_lam, hlam₀, hadm_lam, hunif, fun t ↦ C_g * Real.exp (-P.ϱ * t),
    (integrableOn_exp_mul_Ioi (by linarith : -P.ϱ < 0) τ).const_mul C_g, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hlam₀] with lam hlam t (ht : τ < t)
  have ht0 : 0 ≤ t := hτ.le.trans ht.le
  rw [mul_comm C_g]
  refine mul_le_mul_of_nonneg_left ((div_le_iff₀ hlam.1).mpr ?_) (Real.exp_pos _).le
  exact hbd lam hlam t ht0

end UniformL1PMP

end Papers.arxiv_2503_07134

