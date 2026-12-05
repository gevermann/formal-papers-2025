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
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import Papers.arxiv_2503_07134.PiecewiseSpaces
public import Papers.arxiv_2503_07134.StandardProblemCore

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Algebra
import Papers.arxiv_2503_07134.NonlinearIntegralEquations
import Papers.arxiv_2503_07134.Spaces
import Papers.arxiv_2503_07134.VolterraDifferentiability
import Papers.arxiv_2503_07134.VolterraExistence

/-!
# Standard Free-Right-Endpoint Optimal Control: PMP, Marginal Interpretations, Games

This module formalizes Chapter 1 (`1-0-Standardaufgabe.tex`, `1-1-PMP.tex:1-69`,
`1-2-Beweis.tex:1-126`, `1-3-Interpretation.tex:1-48`, and `1-7-Kapitalismusspiel.tex:12-48`) of
Nico Tauchnitz's monograph *Optimal control problems with free right end point*
(`arXiv:2503.07134v1`) under standard Lean axioms, building on and publicly re-exporting
`Papers.«arxiv-2503.07134».StandardProblemCore`. Arrow sufficiency (`1-4-Arrow.tex`) lives in
`Papers.«arxiv-2503.07134».StandardArrow`.

## Main declarations

* Re-exported from `StandardProblemCore`: `clmAdjoint`, `standardPontryagin`,
  `hasGradientAt_standardPontryagin`, `gradient_standardPontryagin`,
  `intervalIntegral_inner_pwDeriv_eq_sub`, `StandardControlProblem`,
  `StandardControlProblem.objective`, `StandardControlProblem.IsAdmissible`,
  `StandardControlProblem.IsStrongLocalMin`, `StandardControlProblem.IsGlobalMin`,
  `StandardControlProblem.IsLipRegular`, `StandardControlProblem.IsPiecewiseLipRegular`,
  `isPiecewiseLipRegular_of_fixed_opponent`, `existsUnique_adjoint_piecewise`,
  `existsUnique_adjoint`, `needleControl`, `shadow_price_opportunity_cost`.
* `exists_needleVariation_trajectory`, `marginal_objective_pontryagin_diff`: needle variation
  sensitivity and Section 1.3 marginal objective identity.
* `standardHamiltonian`, `pontryagin_maximum_principle_piecewise`,
  `pontryagin_maximum_principle`, `pontryagin_maximum_principle_zero_scrap`,
  `DifferentialGameProblem`, `differential_game_nash_pmp`: standard/piecewise PMP and coupled
  two-player differential game Nash PMP.

## Source correspondence

* `1-1-PMP.tex` (`SatzPMPeinfach`): `StandardControlProblem`, `standardPontryagin`,
  `pontryagin_maximum_principle`, `pontryagin_maximum_principle_zero_scrap`.
* `1-2-Beweis.tex`: `existsUnique_adjoint`, `needleControl`, `exists_needleVariation_trajectory`.
* `1-3-Interpretation.tex` (`Interpretation1`, `Interpretation2`): `shadow_price_opportunity_cost`,
  `marginal_objective_pontryagin_diff`.
* `1-7-Kapitalismusspiel.tex` (`12-48`): `StandardControlProblem.IsPiecewiseLipRegular`,
  `isPiecewiseLipRegular_of_fixed_opponent`, `pontryagin_maximum_principle_piecewise`,
  `DifferentialGameProblem`, `differential_game_nash_pmp`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2503_07134

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace


/-! ### Needle Variation Sensitivity and Marginal Interpretations -/

section AdjointAndNeedleVariation

private lemma isVolterraUniformC1On_congr_strip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : ℝ → ℝ → E → E} {Fx Gx : ℝ → ℝ → E → (E →L[ℝ] E)} {R : Set (ℝ × ℝ × E)} {a b L M : ℝ}
    (hU : IsVolterraUniformC1On F Fx R a b L M)
    (heq : ∀ t r x, (t, r, x) ∈ R → F t r x = G t r x ∧ Fx t r x = Gx t r x)
    (hfd : ∀ t r x, (∃ ρ > 0, ∀ z : E, ‖z - x‖ < ρ → (t, r, z) ∈ R) →
      HasFDerivAt (G t r) (Gx t r x) x) :
    IsVolterraUniformC1On G Gx R a b L M := by
  rw [isVolterraUniformC1On_iff] at hU ⊢
  obtain ⟨hlip, ⟨N', s', Φx, hs'_mono, hs'0, hs'last, hΦx_c, hΦx_Ico, hΦx_b⟩, _, hbd, hunif⟩ := hU
  rw [isVolterraLipschitzOn_iff] at hlip
  obtain ⟨ht, hL, hM, ⟨Nl, sl, Φl, hsl_mono, hsl0, hsllast, hΦl_c, hΦl_Ico, hΦl_b⟩,
    hlip_x, hbd_F⟩ := hlip
  refine ⟨(isVolterraLipschitzOn_iff _ _ _ _ _ _).mpr ⟨ht, hL, hM,
      ⟨Nl, sl, Φl, hsl_mono, hsl0, hsllast, hΦl_c,
        fun i p hp hm ↦ (hΦl_Ico i p hp hm).trans (heq p.1 p.2.1 p.2.2 hp).1,
        fun t x hp ↦ (hΦl_b t x hp).trans (heq t b x hp).1⟩,
      fun t r x₁ x₂ h₁ h₂ ↦ by
        rw [← (heq t r x₁ h₁).1, ← (heq t r x₂ h₂).1]; exact hlip_x t r x₁ x₂ h₁ h₂,
      fun t r x hp ↦ by rw [← (heq t r x hp).1]; exact hbd_F t r x hp⟩,
    ⟨N', s', Φx, hs'_mono, hs'0, hs'last, hΦx_c,
      fun i p hp hm ↦ (hΦx_Ico i p hp hm).trans (heq p.1 p.2.1 p.2.2 hp).2,
      fun t x hp ↦ (hΦx_b t x hp).trans (heq t b x hp).2⟩,
    hfd, fun t r x hp ↦ by rw [← (heq t r x hp).2]; exact hbd t r x hp,
    fun ε hε ↦ let ⟨δ, hδ, hd⟩ := hunif ε hε
      ⟨δ, hδ, fun t r x₁ x₂ h₁ h₂ hlt ↦ by
        rw [← (heq t r x₁ h₁).2, ← (heq t r x₂ h₂).2]; exact hd t r x₁ x₂ h₁ h₂ hlt⟩⟩

private lemma piecewiseLip_volterraUniformC1 {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] [TopologicalSpace X] {P : StandardControlProblem E X}
    {x_star : ℝ → E} {u : ℝ → X} {γ₀ γ : ℝ} (ht : P.t₀ < P.t₁) (hγ₀ : 0 < γ₀) (hγ : γ₀ < γ)
    (hx_star : ContinuousOn x_star (Icc P.t₀ P.t₁))
    (hreg : P.IsPiecewiseLipRegularWith x_star γ) (hu : IsPiecewiseContinuousOn u P.t₀ P.t₁) :
    ∃ L > 0, ∃ M > 0, IsVolterraUniformC1On (fun _ s x ↦ P.φ s x (u s))
      (fun _ s x ↦ fderiv ℝ (fun y ↦ P.φ s y (u s)) x)
      (volterraStripS x_star P.t₀ P.t₁ γ₀) P.t₀ P.t₁ L M := by
  obtain ⟨N, idx, _, φ_g, _, φx_g, hidx, _, hφg, _, hφxg, hderiv_g, hag⟩ :=
    exists_lifted_piecewiseLip ht hx_star hreg
  obtain ⟨L, hL, M, hM, hU⟩ := isVolterraUniformC1On_comp_of_proper
    (F := fun _ s x w ↦ φ_g s x w) (Fx := fun _ s x w ↦ φx_g s x w) ht hγ₀ hγ hx_star
    (hidx.prodMk hu) (hφg.comp continuous_snd.continuousOn fun _ hq ↦ ⟨hq.2.1, hq.2.2⟩)
    (hφxg.comp continuous_snd.continuousOn fun _ hq ↦ ⟨hq.2.1, hq.2.2⟩)
    (fun _ _ s hs x hx w ↦ (hderiv_g s hs x hx w).2)
  refine ⟨L, hL, M, hM, isVolterraUniformC1On_congr_strip hU (fun _ r x hp ↦ ?_)
    fun _ r x ⟨ρ, hρ, hb⟩ ↦ ?_⟩
  · rw [mem_volterraStripS_iff] at hp
    have h := hag r hp.2.1 x (hp.2.2.trans_lt hγ) (u r); exact ⟨h.2.1, h.2.2.2.2.2⟩
  · have hp := hb x (by simpa using hρ); rw [mem_volterraStripS_iff] at hp
    exact (hag r hp.2.1 x (hp.2.2.trans_lt hγ) (u r)).2.2.2.1.hasFDerivAt

private lemma piecewiseLip_augVolterraUniformC1 {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] [TopologicalSpace X] {P : StandardControlProblem E X}
    {x_star : ℝ → E} {u : ℝ → X} {γ₀ γ : ℝ} (ht : P.t₀ < P.t₁) (hγ₀ : 0 < γ₀) (hγ : γ₀ < γ)
    (hx_star : ContinuousOn x_star (Icc P.t₀ P.t₁))
    (hreg : P.IsPiecewiseLipRegularWith x_star γ) (hu : IsPiecewiseContinuousOn u P.t₀ P.t₁)
    (ref_r : ℝ → ℝ) (href_r : ContinuousOn ref_r (Icc P.t₀ P.t₁)) :
    ∃ L > 0, ∃ M > 0,
      IsVolterraUniformC1On (fun _ s (xr : E × ℝ) ↦ (P.φ s xr.1 (u s), P.f s xr.1 (u s)))
        (fun _ s (xr : E × ℝ) ↦
          ((fderiv ℝ (fun y ↦ P.φ s y (u s)) xr.1).comp (ContinuousLinearMap.fst ℝ E ℝ)).prod
          ((fderiv ℝ (fun y ↦ P.f s y (u s)) xr.1).comp (ContinuousLinearMap.fst ℝ E ℝ)))
        (volterraStripS (fun t ↦ (x_star t, ref_r t)) P.t₀ P.t₁ γ₀) P.t₀ P.t₁ L M := by
  obtain ⟨N, idx, f_g, φ_g, fx_g, φx_g, hidx, hfg, hφg, hfxg, hφxg, hderiv_g, hag⟩ :=
    exists_lifted_piecewiseLip ht hx_star hreg
  let ref : ℝ → E × ℝ := fun r ↦ (x_star r, ref_r r)
  have hfst {s : ℝ} {xr : E × ℝ} (h : ‖xr - ref s‖ < γ) : ‖xr.1 - x_star s‖ < γ :=
    (le_max_left ‖xr.1 - x_star s‖ ‖xr.2 - ref_r s‖).trans_lt h
  have hproj : ContinuousOn (fun q : ℝ × ℝ × (E × ℝ) × (Fin (N + 1) × X) ↦
      (q.2.1, q.2.2.1.1, q.2.2.2))
      {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ q.2.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.2.1 - ref q.2.1‖ < γ} :=
    continuous_snd.fst.continuousOn.prodMk
      ((continuous_fst.comp continuous_snd.snd.fst).continuousOn.prodMk
        continuous_snd.snd.snd.continuousOn)
  have hprodL : Continuous fun p : (E →L[ℝ] E) × (E →L[ℝ] ℝ) ↦
      (p.1.comp (ContinuousLinearMap.fst ℝ E ℝ)).prod
        (p.2.comp (ContinuousLinearMap.fst ℝ E ℝ)) :=
    (ContinuousLinearMap.prodL (𝕜 := ℝ) (E := E × ℝ) (F := E) (G := ℝ) (S := ℝ)).continuous.comp
      ((continuous_fst.clm_comp continuous_const).prodMk
        (continuous_snd.clm_comp continuous_const))
  obtain ⟨L, hL, M, hM, hU⟩ := isVolterraUniformC1On_comp_of_proper
    (F := fun _ s xr w ↦ (φ_g s xr.1 w, f_g s xr.1 w))
    (Fx := fun _ s xr w ↦ ((φx_g s xr.1 w).comp (ContinuousLinearMap.fst ℝ E ℝ)).prod
      ((fx_g s xr.1 w).comp (ContinuousLinearMap.fst ℝ E ℝ)))
    ht hγ₀ hγ (hx_star.prodMk href_r) (hidx.prodMk hu)
    ((hφg.comp hproj fun _ hq ↦ ⟨hq.2.1, hfst hq.2.2⟩).prodMk
      (hfg.comp hproj fun _ hq ↦ ⟨hq.2.1, hfst hq.2.2⟩))
    (hprodL.comp_continuousOn ((hφxg.comp hproj fun _ hq ↦ ⟨hq.2.1, hfst hq.2.2⟩).prodMk
      (hfxg.comp hproj fun _ hq ↦ ⟨hq.2.1, hfst hq.2.2⟩)))
    (fun _ _ s hs xr hxr w ↦
      ((hderiv_g s hs xr.1 (hfst hxr) w).2.comp xr
        (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt).prodMk
      ((hderiv_g s hs xr.1 (hfst hxr) w).1.comp xr
        (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt))
  refine ⟨L, hL, M, hM, isVolterraUniformC1On_congr_strip hU (fun _ r xr hp ↦ ?_)
    fun _ r xr ⟨ρ, hρ, hb⟩ ↦ ?_⟩
  · rw [mem_volterraStripS_iff] at hp
    have h := hag r hp.2.1 xr.1 (hfst (hp.2.2.trans_lt hγ)) (u r)
    exact ⟨Prod.ext h.2.1 h.1, by simp [h.2.2.2.2.1, h.2.2.2.2.2]⟩
  · have hp := hb xr (by simpa using hρ); rw [mem_volterraStripS_iff] at hp
    have h := hag r hp.2.1 xr.1 (hfst (hp.2.2.trans_lt hγ)) (u r)
    exact (h.2.2.2.1.hasFDerivAt.comp xr (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt).prodMk
      (h.2.2.1.hasFDerivAt.comp xr (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt)


private lemma continuousOn_paste_Icc {E : Type*} [TopologicalSpace E] {g₁ g₂ : ℝ → E}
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

private lemma spike_integral_tendsto {E Z : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {x_star : ℝ → E} {w_sel : ℝ → ℝ → E} {g₁ : ℝ → E → Z} {g₂ : ℝ → Z}
    {τ η₀ γ K lam₀ : ℝ} (hη₀ : 0 < η₀) (hγ : 0 < γ) (hK : 0 < K) (hlam₀ : 0 < lam₀)
    (hlam_η : lam₀ ≤ η₀) (hlam_γ : K * lam₀ ≤ γ / 2)
    (hx : ContinuousOn x_star (Icc (τ - η₀) τ))
    (hg₁ : ContinuousOn (fun p : ℝ × E ↦ g₁ p.1 p.2)
      {p | p.1 ∈ Icc (τ - η₀) τ ∧ ‖p.2 - x_star p.1‖ < γ})
    (hg₂ : ContinuousOn g₂ (Icc (τ - η₀) τ))
    (hw_bd : ∀ lam ∈ Ioo 0 lam₀, ∀ s ∈ Icc (τ - lam) τ, ‖w_sel lam s - x_star s‖ ≤ K * lam)
    (hi₁ : ∀ lam ∈ Ioo 0 lam₀, IntervalIntegrable (fun s ↦ g₁ s (w_sel lam s)) volume (τ - lam) τ)
    (hi₂ : ∀ lam ∈ Ioo 0 lam₀, IntervalIntegrable g₂ volume (τ - lam) τ) :
    Tendsto (fun lam ↦ lam⁻¹ • ∫ s in (τ - lam)..τ, (g₁ s (w_sel lam s) - g₂ s))
      (𝓝[>] 0) (𝓝 (g₁ τ (x_star τ) - g₂ τ)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have hτ_η : τ ∈ Icc (τ - η₀) τ := ⟨by linarith, le_rfl⟩
  obtain ⟨δ₁, hδ₁, hc₁⟩ :=
    Metric.continuousOn_iff.mp hg₁ (τ, x_star τ) ⟨hτ_η, by simp [hγ]⟩ (ε / 3) (by positivity)
  obtain ⟨δ₂, hδ₂, hc₂⟩ := Metric.continuousOn_iff.mp hg₂ τ hτ_η (ε / 3) (by positivity)
  obtain ⟨δ₃, hδ₃, hxc⟩ := Metric.continuousOn_iff.mp hx τ hτ_η (δ₁ / 2) (half_pos hδ₁)
  let μ₀ : ℝ := min (min lam₀ (min δ₁ δ₂)) (min δ₃ ((δ₁ / 2) / K))
  have hμ₀ : 0 < μ₀ := lt_min (lt_min hlam₀ (lt_min hδ₁ hδ₂))
    (lt_min hδ₃ (div_pos (half_pos hδ₁) hK))
  filter_upwards [Ioo_mem_nhdsGT hμ₀] with lam hlam
  have hlam' : lam ∈ Ioo 0 lam₀ :=
    ⟨hlam.1, hlam.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  let g_diff : Z := g₁ τ (x_star τ) - g₂ τ
  have hconst_int : g_diff = lam⁻¹ • ∫ _ in (τ - lam)..τ, g_diff := by
    rw [intervalIntegral.integral_const, sub_sub_cancel, smul_smul,
      inv_mul_cancel₀ hlam.1.ne', one_smul]
  change dist _ g_diff < ε
  rw [dist_eq_norm, hconst_int, ← smul_sub,
    ← intervalIntegral.integral_sub ((hi₁ lam hlam').sub (hi₂ lam hlam')) intervalIntegrable_const,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam.1)]
  have hint_le : ‖∫ s in (τ - lam)..τ, ((g₁ s (w_sel lam s) - g₂ s) - g_diff)‖ ≤
      (2 * ε / 3) * |τ - (τ - lam)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    have hs_sub : s ∈ Icc (τ - lam) τ :=
      uIcc_of_le (by linarith [hlam.1] : τ - lam ≤ τ) ▸ uIoc_subset_uIcc hs
    have hs_η : s ∈ Icc (τ - η₀) τ := ⟨by linarith [hs_sub.1, hlam'.2, hlam_η], hs_sub.2⟩
    have hw_γ : ‖w_sel lam s - x_star s‖ < γ := (hw_bd lam hlam' s hs_sub).trans_lt <|
      (mul_lt_mul_of_pos_left hlam'.2 hK).trans_le (hlam_γ.trans (half_lt_self hγ).le)
    have hds : dist s τ < min δ₁ (min δ₂ δ₃) := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hs_sub.2])]
      have h1 : lam < δ₁ := hlam.2.trans_le
        ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have h2 : lam < δ₂ := hlam.2.trans_le
        ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have h3 : lam < δ₃ := hlam.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      exact lt_min (by linarith [hs_sub.1])
        (lt_min (by linarith [hs_sub.1]) (by linarith [hs_sub.1]))
    have hw_τ : dist (w_sel lam s) (x_star τ) < δ₁ := by
      rw [dist_eq_norm]
      have hl : lam < (δ₁ / 2) / K :=
        hlam.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have h1 : ‖w_sel lam s - x_star s‖ < δ₁ / 2 := (hw_bd lam hlam' s hs_sub).trans_lt
        ((mul_lt_mul_of_pos_left hl hK).trans_eq (mul_div_cancel₀ _ hK.ne'))
      have h2 : ‖x_star s - x_star τ‖ < δ₁ / 2 := by
        rw [← dist_eq_norm]; exact hxc s hs_η (lt_min_iff.mp (lt_min_iff.mp hds).2).2
      calc ‖w_sel lam s - x_star τ‖ ≤ ‖w_sel lam s - x_star s‖ + ‖x_star s - x_star τ‖ :=
            norm_sub_le_norm_sub_add_norm_sub ..
        _ < δ₁ / 2 + δ₁ / 2 := add_lt_add h1 h2
        _ = δ₁ := add_halves δ₁
    have hd₁ : ‖g₁ s (w_sel lam s) - g₁ τ (x_star τ)‖ < ε / 3 := by
      rw [← dist_eq_norm]; refine hc₁ (s, w_sel lam s) ⟨hs_η, hw_γ⟩ ?_
      rw [Prod.dist_eq, max_lt_iff]; exact ⟨(lt_min_iff.mp hds).1, hw_τ⟩
    have hd₂ : ‖g₂ s - g₂ τ‖ < ε / 3 := by
      rw [← dist_eq_norm]; exact hc₂ s hs_η (lt_min_iff.mp (lt_min_iff.mp hds).2).1
    have hrew : (g₁ s (w_sel lam s) - g₂ s) - g_diff =
        (g₁ s (w_sel lam s) - g₁ τ (x_star τ)) - (g₂ s - g₂ τ) := by dsimp [g_diff]; abel
    rw [hrew]; exact (norm_sub_le _ _).trans (by linarith)
  calc lam⁻¹ * ‖∫ s in (τ - lam)..τ, ((g₁ s (w_sel lam s) - g₂ s) - g_diff)‖
      ≤ lam⁻¹ * ((2 * ε / 3) * |τ - (τ - lam)|) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hlam.1.le)
    _ = 2 * ε / 3 := by
        rw [sub_sub_cancel, abs_of_pos hlam.1, ← mul_assoc, mul_comm lam⁻¹,
          mul_assoc, inv_mul_cancel₀ hlam.1.ne', mul_one]
    _ < ε := by linarith

/-- **Needle variation existence and linearized sensitivity**: outside a finite set `F ⊆ (t₀, t₁)`
of control/data jump points, for every `τ ∈ (t₀, t₁) \ F` and `v ∈ U`, the needle-varied control
`needleControl u_* τ v λ` generates for small `λ > 0` an admissible trajectory `x_λ` converging
uniformly to `x_*`, whose difference quotient `(x_λ - x_*) / λ` converges uniformly on `[τ, t₁]`
to the piecewise-`C¹` solution `y` of the linearized equation with initial jump
`y(τ) = φ(τ, x_*(τ), v) - φ(τ, x_*(τ), u_*(τ))`, together with the marginal objective limit. -/
theorem exists_needleVariation_trajectory {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] [TopologicalSpace X]
    {P : StandardControlProblem E X} {x_star : ℝ → E} {u_star : ℝ → X} {γ : ℝ}
    (hadm : P.IsAdmissible x_star u_star) (hreg : P.IsPiecewiseLipRegularWith x_star γ) :
    ∃ F : Finset ℝ, (F : Set ℝ) ⊆ Ioo P.t₀ P.t₁ ∧
      ∀ τ ∈ Ioo P.t₀ P.t₁ \ (F : Set ℝ), ∀ v ∈ P.U,
        ∃ (lam₀ : ℝ) (x_lam : ℝ → ℝ → E) (y : ℝ → E),
          0 < lam₀ ∧ TauCeti.IsPiecewiseC1On y τ P.t₁ ∧
          y τ = P.φ τ (x_star τ) v - P.φ τ (x_star τ) (u_star τ) ∧
          (∀ t ∈ Icc τ P.t₁,
            y t = y τ + ∫ s in τ..t, fderiv ℝ (fun z ↦ P.φ s z (u_star s)) (x_star s) (y s)) ∧
          (∀ t ∈ Icc τ P.t₁,
            pwDeriv y P.t₁ t = fderiv ℝ (fun z ↦ P.φ t z (u_star t)) (x_star t) (y t)) ∧
          (∀ lam ∈ Ioo 0 lam₀,
            P.IsAdmissible (x_lam lam) (needleControl u_star τ v lam) ∧
            (∀ t ∈ Icc P.t₀ (τ - lam), x_lam lam t = x_star t) ∧
            (∀ t ∈ Icc P.t₀ P.t₁, ‖x_lam lam t - x_star t‖ < γ)) ∧
          TendstoUniformlyOn x_lam x_star (𝓝[>] 0) (Icc P.t₀ P.t₁) ∧
          Tendsto (fun lam ↦ lam⁻¹ • (x_lam lam τ - x_star τ)) (𝓝[>] 0) (𝓝 (y τ)) ∧
          TendstoUniformlyOn (fun lam t ↦ lam⁻¹ • (x_lam lam t - x_star t)) y
            (𝓝[>] 0) (Icc τ P.t₁) ∧
          Tendsto (fun lam ↦ (P.objective (x_lam lam) (needleControl u_star τ v lam) -
              P.objective x_star u_star) / lam) (𝓝[>] 0)
            (𝓝 (P.f τ (x_star τ) v - P.f τ (x_star τ) (u_star τ) +
              (∫ t in τ..P.t₁, ⟪gradient (fun z ↦ P.f t z (u_star t)) (x_star t), y t⟫_ℝ) +
              ⟪gradient P.S (x_star P.t₁), y P.t₁⟫_ℝ)) := by
  obtain ⟨ht, hx_pc1, hu_pc, hu_mem, hx₀, hx_ode⟩ := (P.isAdmissible_iff _ _).mp hadm
  have hreg' := (P.isPiecewiseLipRegularWith_iff _ _).mp hreg
  have hγ : 0 < γ := hreg'.1
  let γ₀ : ℝ := γ / 2
  have hγ₀ : 0 < γ₀ := half_pos hγ
  have hγ_lt : γ₀ < γ := half_lt_self hγ
  have hx_cont : ContinuousOn x_star (Icc P.t₀ P.t₁) := uIcc_of_le ht.le ▸ hx_pc1.continuousOn
  obtain ⟨hfs_pc, hφs_pc, hfxs_pc, hφxs_pc⟩ :=
    piecewiseLip_comp_pc ht hx_cont hreg hx_cont (fun _ _ ↦ by simp [hγ]) hu_pc
  have hx_int : ∀ t ∈ Icc P.t₀ P.t₁,
      x_star t = P.x₀ + ∫ s in P.t₀..t, P.φ s (x_star s) (u_star s) :=
    (P.pwDeriv_eq_iff_integral_eq ht hx_pc1 hx₀ hφs_pc).mp hx_ode
  obtain ⟨N, idx, f_g, φ_g, _, _, hidx, hfg, hφg, _, _, _, hag⟩ :=
    exists_lifted_piecewiseLip ht hx_cont hreg
  obtain ⟨S_idx, hS_idx, hc_idx, _⟩ := id hidx
  obtain ⟨S_u, hS_u, hc_u, _⟩ := id hu_pc
  refine ⟨S_idx ∪ S_u, fun r hr ↦ (Finset.mem_union.mp hr).elim (hS_idx ·) (hS_u ·),
    fun τ hτ v hv ↦ ?_⟩
  have hτ_oo : τ ∈ Ioo P.t₀ P.t₁ := hτ.1
  have hτ_cc : τ ∈ Icc P.t₀ P.t₁ := Ioo_subset_Icc_self hτ_oo
  obtain ⟨η₁, hη₁, hball_free⟩ := Metric.isOpen_iff.mp
    (isOpen_Ioo.sdiff (S_idx ∪ S_u).finite_toSet.isClosed) τ hτ
  have hidx_at : ContinuousAt idx τ :=
    (hc_idx τ ⟨hτ_cc, fun h ↦ hτ.2 (Finset.mem_coe.mpr (Finset.mem_union_left _ h))⟩).continuousAt
      (Icc_mem_nhds hτ_oo.1 hτ_oo.2)
  obtain ⟨η₂, hη₂, hidx_const⟩ := Metric.mem_nhds_iff.mp
    (hidx_at.preimage_mem_nhds ((isOpen_discrete ({idx τ} : Set (Fin (N + 1)))).mem_nhds rfl))
  let η₀ : ℝ := min (η₁ / 2) (η₂ / 2)
  have hη₀ : 0 < η₀ := lt_min (half_pos hη₁) (half_pos hη₂)
  have hfree_η (s : ℝ) (hs : s ∈ Icc (τ - η₀) τ) :
      s ∈ Ioo P.t₀ P.t₁ \ ((S_idx ∪ S_u : Finset ℝ) : Set ℝ) ∧ idx s = idx τ := by
    have hd₁ : dist s τ < η₁ := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.2])]
      linarith [hs.1, min_le_left (η₁ / 2) (η₂ / 2), half_lt_self hη₁]
    have hd₂ : dist s τ < η₂ := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.2])]
      linarith [hs.1, min_le_right (η₁ / 2) (η₂ / 2), half_lt_self hη₂]
    exact ⟨hball_free hd₁, hidx_const hd₂⟩
  have hu_cont_η : ContinuousOn u_star (Icc (τ - η₀) τ) := fun s hs ↦ by
    have hsf := (hfree_η s hs).1
    exact ((hc_u s ⟨Ioo_subset_Icc_self hsf.1,
      fun h ↦ hsf.2 (Finset.mem_coe.mpr (Finset.mem_union_right _ h))⟩).continuousAt
      (Icc_mem_nhds hsf.1.1 hsf.1.2)).continuousWithinAt
  obtain ⟨L_v, hLv, M_v, hMv, hVol_v⟩ := piecewiseLip_volterraUniformC1 ht hγ₀ hγ_lt hx_cont hreg
    (isPiecewiseContinuousOn_of_continuousOn (f := fun _ ↦ v) continuousOn_const)
  obtain ⟨_, _, M_s, hMs, hVol_s⟩ := piecewiseLip_volterraUniformC1 ht hγ₀ hγ_lt hx_cont hreg hu_pc
  let r_ref : ℝ → ℝ := fun t ↦ ∫ s in P.t₀..t, P.f s (x_star s) (u_star s)
  have hr_ref_c : ContinuousOn r_ref (Icc P.t₀ P.t₁) :=
    (intervalIntegral.continuousOn_primitive_interval'
      (hfs_pc.intervalIntegrable ht.le) left_mem_uIcc).mono (uIcc_of_le ht.le).superset
  obtain ⟨_, _, _, _, hVol_a⟩ :=
    piecewiseLip_augVolterraUniformC1 ht hγ₀ hγ_lt hx_cont hreg hu_pc r_ref hr_ref_c
  let ref_a : ℝ → E × ℝ := fun t ↦ (x_star t, r_ref t)
  have hsub_u (a b : ℝ) (ha : a ∈ Icc P.t₀ P.t₁) (hb : b ∈ Icc P.t₀ P.t₁) :=
    uIcc_subset_uIcc (uIcc_of_le ht.le ▸ ha) (uIcc_of_le ht.le ▸ hb)
  have hx_sol_τ (t : ℝ) (ht_m : t ∈ Icc τ P.t₁) :
      x_star t = x_star τ + ∫ s in τ..t, P.φ s (x_star s) (u_star s) := by
    have hi := hφs_pc.intervalIntegrable ht.le
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hi.mono_set (hsub_u P.t₀ τ (left_mem_Icc.mpr ht.le) hτ_cc))
      (hi.mono_set (hsub_u τ t hτ_cc ⟨hτ_oo.1.le.trans ht_m.1, ht_m.2⟩))
    rw [hx_int t ⟨hτ_oo.1.le.trans ht_m.1, ht_m.2⟩, hx_int τ hτ_cc, ← hadj]; abel
  have hxa_sol (t : ℝ) (ht_m : t ∈ Icc τ P.t₁) : ref_a t = ref_a τ +
      ∫ s in τ..t, (P.φ s (ref_a s).1 (u_star s), P.f s (ref_a s).1 (u_star s)) := by
    have ht_all : t ∈ Icc P.t₀ P.t₁ := ⟨hτ_oo.1.le.trans ht_m.1, ht_m.2⟩
    have hi_p : IntervalIntegrable (fun s ↦ (P.φ s (x_star s) (u_star s),
        P.f s (x_star s) (u_star s))) volume τ t :=
      ((hφs_pc.prodMk hfs_pc).intervalIntegrable ht.le).mono_set (hsub_u τ t hτ_cc ht_all)
    have hsnd := (ContinuousLinearMap.snd ℝ E ℝ).intervalIntegral_comp_comm hi_p
    have hadj_f := intervalIntegral.integral_add_adjacent_intervals
      ((hfs_pc.intervalIntegrable ht.le).mono_set (hsub_u P.t₀ τ (left_mem_Icc.mpr ht.le) hτ_cc))
      ((hfs_pc.intervalIntegrable ht.le).mono_set (hsub_u τ t hτ_cc ht_all))
    have hfst := (ContinuousLinearMap.fst ℝ E ℝ).intervalIntegral_comp_comm hi_p
    dsimp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at hfst hsnd
    ext
    · change x_star t = x_star τ +
        (∫ s in τ..t, (P.φ s (x_star s) (u_star s), P.f s (x_star s) (u_star s))).1
      rw [← hfst]; exact hx_sol_τ t ht_m
    · change r_ref t = r_ref τ +
        (∫ s in τ..t, (P.φ s (x_star s) (u_star s), P.f s (x_star s) (u_star s))).2
      rw [← hsnd]; dsimp only [r_ref]; rw [← hadj_f]
  obtain ⟨δ_Ψ, Ψ, hδ_Ψ, hΨ_c1, _, hΨ₀, hΨ_tube, hΨ_sol, _, hΨ_var⟩ :=
    contDiffAt_volterra_initialValue_tube hVol_a hτ_oo.2 (Icc_subset_Icc_left hτ_oo.1.le) hγ₀
      ((hx_cont.prodMk hr_ref_c).mono (Icc_subset_Icc_left hτ_oo.1.le))
      (fun _ ht' _ hs' _ hxr ↦ ⟨⟨hτ_oo.1.le.trans ht'.1, ht'.2⟩, ⟨hτ_oo.1.le.trans hs'.1, hs'.2⟩,
        hxr.le⟩) ((hx_cont.prodMk hr_ref_c).mono (Icc_subset_Icc_left hτ_oo.1.le))
      (fun _ _ ↦ by simp [hγ₀]) hxa_sol
  let ι_fst : (E × ℝ) →L[ℝ] E := ContinuousLinearMap.fst ℝ E ℝ
  let ι_snd : (E × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ E ℝ
  let Φ : E → C(Icc τ P.t₁, E) := fun z ↦
    ContinuousMap.comp ⟨Prod.fst, continuous_fst⟩ (Ψ (z, r_ref τ))
  let Φ_r : E → C(Icc τ P.t₁, ℝ) := fun z ↦
    ContinuousMap.comp ⟨Prod.snd, continuous_snd⟩ (Ψ (z, r_ref τ))
  have hΦ_0 (t : Icc τ P.t₁) : Φ (x_star τ) t = x_star t.1 := congrArg Prod.fst (hΨ₀ t)
  have hΦr_0 (t : Icc τ P.t₁) : Φ_r (x_star τ) t = r_ref t.1 := congrArg Prod.snd (hΨ₀ t)
  let y_τ : E := P.φ τ (x_star τ) v - P.φ τ (x_star τ) (u_star τ)
  let y_a_C : C(Icc τ P.t₁, E × ℝ) := fderiv ℝ Ψ (ref_a τ) (y_τ, 0)
  let y : ℝ → E :=
    Set.IccExtend hτ_oo.2.le (ContinuousMap.comp ⟨Prod.fst, continuous_fst⟩ y_a_C)
  let y_r : ℝ → ℝ :=
    Set.IccExtend hτ_oo.2.le (ContinuousMap.comp ⟨Prod.snd, continuous_snd⟩ y_a_C)
  have hya_int (t : ℝ) (ht_m : t ∈ Icc τ P.t₁) :
      (y t, y_r t) = (y_τ, 0) + ∫ s in τ..t,
        (((fderiv ℝ (fun z ↦ P.φ s z (u_star s)) (x_star s)).comp ι_fst).prod
          ((fderiv ℝ (fun z ↦ P.f s z (u_star s)) (x_star s)).comp ι_fst) (y s, y_r s)) := by
    have hvar := (hΨ_var (y_τ, 0)).2.1 ⟨t, ht_m⟩
    have hy1 : y t = (y_a_C ⟨t, ht_m⟩).1 :=
      Set.IccExtend_of_mem hτ_oo.2.le (ContinuousMap.comp ⟨Prod.fst, continuous_fst⟩ y_a_C) ht_m
    have hy2 : y_r t = (y_a_C ⟨t, ht_m⟩).2 :=
      Set.IccExtend_of_mem hτ_oo.2.le (ContinuousMap.comp ⟨Prod.snd, continuous_snd⟩ y_a_C) ht_m
    have heq_ext : ∫ s in τ..t,
        ((((fderiv ℝ (fun z ↦ P.φ s z (u_star s)) (x_star s)).comp ι_fst).prod
          ((fderiv ℝ (fun z ↦ P.f s z (u_star s)) (x_star s)).comp ι_fst))
          (Set.IccExtend hτ_oo.2.le y_a_C s)) =
        ∫ s in τ..t, (((fderiv ℝ (fun z ↦ P.φ s z (u_star s)) (x_star s)).comp ι_fst).prod
          ((fderiv ℝ (fun z ↦ P.f s z (u_star s)) (x_star s)).comp ι_fst) (y s, y_r s)) := by
      refine intervalIntegral.integral_congr fun s hs_u ↦ ?_
      have hs_m : s ∈ Icc τ P.t₁ := uIcc_subset_Icc (left_mem_Icc.mpr hτ_oo.2.le) ht_m hs_u
      dsimp only [y, y_r]
      rw [Set.IccExtend_of_mem hτ_oo.2.le y_a_C hs_m,
        Set.IccExtend_of_mem hτ_oo.2.le (ContinuousMap.comp ⟨Prod.fst, continuous_fst⟩ y_a_C) hs_m,
        Set.IccExtend_of_mem hτ_oo.2.le (ContinuousMap.comp ⟨Prod.snd, continuous_snd⟩ y_a_C) hs_m]
      rfl
    rw [hy1, hy2, ← heq_ext]; exact hvar
  have hy_rhs_pc : IsPiecewiseContinuousOn
      (fun s ↦ fderiv ℝ (fun z ↦ P.φ s z (u_star s)) (x_star s) (y s)) τ P.t₁ :=
    ((hφxs_pc.mono_left hτ_oo.1.le).prodMk (isPiecewiseContinuousOn_of_continuousOn
      (ContinuousMap.comp ⟨Prod.fst, continuous_fst⟩ y_a_C).continuous.Icc_extend'.continuousOn)
      |>.comp_continuous isBoundedBilinearMap_apply.continuous)
  have hyf_rhs_pc : IsPiecewiseContinuousOn
      (fun s ↦ fderiv ℝ (fun z ↦ P.f s z (u_star s)) (x_star s) (y s)) τ P.t₁ :=
    ((hfxs_pc.mono_left hτ_oo.1.le).prodMk (isPiecewiseContinuousOn_of_continuousOn
      (ContinuousMap.comp ⟨Prod.fst, continuous_fst⟩ y_a_C).continuous.Icc_extend'.continuousOn)
      |>.comp_continuous isBoundedBilinearMap_apply.continuous)
  have hy_int (t : ℝ) (ht_m : t ∈ Icc τ P.t₁) :
      y t = y_τ + ∫ s in τ..t, fderiv ℝ (fun z ↦ P.φ s z (u_star s)) (x_star s) (y s) := by
    have hi_a := ((hy_rhs_pc.prodMk hyf_rhs_pc).intervalIntegrable hτ_oo.2.le).mono_set
      (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hτ_oo.2.le ▸ ht_m))
    have hfst := (ι_fst.intervalIntegral_comp_comm hi_a).symm
    have h1 := congrArg Prod.fst (hya_int t ht_m)
    rw [Prod.fst_add] at h1
    exact h1.trans (congrArg (y_τ + ·) hfst)
  have hyr_t₁ :
      y_r P.t₁ = ∫ s in τ..P.t₁, fderiv ℝ (fun z ↦ P.f s z (u_star s)) (x_star s) (y s) := by
    have hi_a := (hy_rhs_pc.prodMk hyf_rhs_pc).intervalIntegrable hτ_oo.2.le
    have hsnd := (ι_snd.intervalIntegral_comp_comm hi_a).symm
    have h1 := congrArg Prod.snd (hya_int P.t₁ (right_mem_Icc.mpr hτ_oo.2.le))
    rw [Prod.snd_add, zero_add] at h1
    exact h1.trans hsnd
  have hy_τ : y τ = y_τ := by simpa using hy_int τ (left_mem_Icc.mpr hτ_oo.2.le)
  have hy_pc1 : TauCeti.IsPiecewiseC1On y τ P.t₁ :=
    ((TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const).add
      (intervalIntegral_isPiecewiseContinuousOn_isPiecewiseC1On hy_rhs_pc hτ_oo.2.le)).congr
      (uIcc_of_le hτ_oo.2.le ▸ fun t ht' ↦ hy_int t ht')
  have hy_pw (t : ℝ) (ht_m : t ∈ Icc τ P.t₁) :
      pwDeriv y P.t₁ t = fderiv ℝ (fun z ↦ P.φ t z (u_star t)) (x_star t) (y t) := by
    rw [pwDeriv_congr hτ_oo.2 (fun u hu ↦ hy_int u hu) ht_m]
    have hsh : pwDeriv (fun u ↦ y_τ + ∫ s in τ..u,
        fderiv ℝ (fun z ↦ P.φ s z (u_star s)) (x_star s) (y s)) P.t₁ t =
        pwDeriv (fun u ↦ ∫ s in τ..u,
          fderiv ℝ (fun z ↦ P.φ s z (u_star s)) (x_star s) (y s)) P.t₁ t := by
      rcases ht_m.2.eq_or_lt with rfl | hlt
      · rw [pwDeriv_of_ge le_rfl, pwDeriv_of_ge le_rfl, derivWithin_const_add y_τ]
      · rw [pwDeriv_of_lt hlt, pwDeriv_of_lt hlt, derivWithin_const_add y_τ]
    rw [hsh, pwDeriv_intervalIntegral_eq_of_mem_Icc hy_rhs_pc hτ_oo.2 ht_m]
  let K : ℝ := M_s + M_v
  have hK : 0 < K := add_pos hMs hMv
  let lam₀ : ℝ := min (min η₀ (1 / (2 * L_v))) (min (γ₀ / (2 * K)) (δ_Ψ / (2 * K)))
  have hlam₀ : 0 < lam₀ := lt_min (lt_min hη₀ (by positivity))
    (lt_min (div_pos hγ₀ (by positivity)) (div_pos hδ_Ψ (by positivity)))
  have hex_w (lam : ℝ) (hlam : lam ∈ Ioo 0 lam₀) :
      ∃ w : ℝ → E, ContinuousOn w (Icc (τ - lam) τ) ∧
        (∀ t ∈ Icc (τ - lam) τ, ‖w t - x_star t‖ ≤ K * lam) ∧
        (∀ t ∈ Icc (τ - lam) τ, w t = x_star (τ - lam) + ∫ s in (τ - lam)..t, P.φ s (w s) v) := by
    have hlam_η : lam < η₀ := hlam.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hlo_t₀ : P.t₀ < τ - lam :=
      (hfree_η (τ - lam) ⟨by linarith, by linarith [hlam.1]⟩).1.1.1
    have hsub : Icc (τ - lam) τ ⊆ Icc P.t₀ P.t₁ :=
      fun s hs ↦ ⟨hlo_t₀.le.trans hs.1, hs.2.trans hτ_oo.2.le⟩
    have hrad : max ((τ - lam) - (τ - lam)) (τ - (τ - lam)) = lam := by simp [hlam.1.le]
    have hKL : K * lam < γ₀ := by
      have h1 : lam < γ₀ / (2 * K) := hlam.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      calc K * lam < K * (γ₀ / (2 * K)) := mul_lt_mul_of_pos_left h1 hK
        _ = γ₀ / 2 := by field_simp [hK.ne']
        _ < γ₀ := half_lt_self hγ₀
    have hq : max ((τ - lam) - (τ - lam)) (τ - (τ - lam)) * L_v < 1 := by
      rw [hrad]
      have h1 : lam < 1 / (2 * L_v) := hlam.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      calc lam * L_v < (1 / (2 * L_v)) * L_v := mul_lt_mul_of_pos_right h1 hLv
        _ = 1 / 2 := by field_simp [hLv.ne']
        _ < 1 := by norm_num
    have hVol_s_lip := (isVolterraUniformC1On_iff _ _ _ _ _ _ _).mp hVol_s |>.1
    have hVol_v_lip := (isVolterraUniformC1On_iff _ _ _ _ _ _ _).mp hVol_v |>.1
    have hmap (t : ℝ) (ht_m : t ∈ Icc (τ - lam) τ) :
        ‖x_star (τ - lam) - x_star t‖ +
          max ((τ - lam) - (τ - lam)) (τ - (τ - lam)) * M_v ≤ K * lam := by
      rw [hrad]
      have hi := hφs_pc.intervalIntegrable ht.le
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hi.mono_set (hsub_u P.t₀ (τ - lam) (left_mem_Icc.mpr ht.le)
          (hsub ⟨le_rfl, by linarith [hlam.1]⟩)))
        (hi.mono_set (hsub_u (τ - lam) t (hsub ⟨le_rfl, by linarith [hlam.1]⟩) (hsub ht_m)))
      have hdiff : x_star t - x_star (τ - lam) =
          ∫ s in (τ - lam)..t, P.φ s (x_star s) (u_star s) := by
        rw [hx_int t (hsub ht_m), hx_int (τ - lam) (hsub ⟨le_rfl, by linarith [hlam.1]⟩),
          ← hadj]
        abel
      have hnorm : ‖x_star (τ - lam) - x_star t‖ ≤ M_s * |t - (τ - lam)| := by
        rw [norm_sub_rev, hdiff]
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
        have hs_cc : s ∈ Icc P.t₀ P.t₁ := hsub (uIcc_subset_Icc ⟨le_rfl, by linarith [hlam.1]⟩
          ht_m (uIoc_subset_uIcc hs))
        exact hVol_s_lip.norm_le ⟨left_mem_Icc.mpr ht.le, hs_cc, by simp [hγ₀.le]⟩
      have habs : |t - (τ - lam)| ≤ lam := by
        rw [abs_of_nonneg (by linarith [ht_m.1])]; linarith [ht_m.2]
      calc ‖x_star (τ - lam) - x_star t‖ + lam * M_v
          ≤ M_s * lam + lam * M_v :=
            add_le_add (hnorm.trans (mul_le_mul_of_nonneg_left habs hMs.le)) le_rfl
        _ = K * lam := by dsimp only [K]; ring
    obtain ⟨w, hw_c, hw_bd, hw_eq, _⟩ := volterra_contraction_on_subinterval hVol_v_lip
      (by linarith [hlam.1]) hsub ⟨le_rfl, by linarith [hlam.1]⟩ (hx_cont.mono hsub)
      continuousOn_const (mul_pos hK hlam.1)
      (fun _ ht' _ hs' _ hv' ↦ mem_volterraStripS_iff.mpr ⟨hsub ht', hsub hs', hv'.trans hKL.le⟩)
      hq hmap
    exact ⟨w, hw_c, hw_bd, hw_eq⟩
  let w_sel : ℝ → ℝ → E := fun lam ↦ if h : lam ∈ Ioo 0 lam₀ then (hex_w lam h).choose else x_star
  let x_lam : ℝ → ℝ → E := fun lam t ↦
    if lam ∈ Ioo 0 lam₀ then
      if t < τ - lam then x_star t
      else if t < τ then w_sel lam t
      else Set.IccExtend hτ_oo.2.le (Φ (w_sel lam τ)) t
    else x_star t
  have hprops (lam : ℝ) (hlam : lam ∈ Ioo 0 lam₀) :
      let w := w_sel lam
      ContinuousOn w (Icc (τ - lam) τ) ∧
      (∀ t ∈ Icc (τ - lam) τ, ‖w t - x_star t‖ ≤ K * lam) ∧
      (∀ t ∈ Icc (τ - lam) τ, w t = x_star (τ - lam) + ∫ s in (τ - lam)..t, P.φ s (w s) v) ∧
      (w τ, r_ref τ) ∈ Metric.ball (ref_a τ) δ_Ψ ∧
      P.IsAdmissible (x_lam lam) (needleControl u_star τ v lam) ∧
      (∀ t ∈ Icc P.t₀ (τ - lam), x_lam lam t = x_star t) ∧
      (∀ t ∈ Icc (τ - lam) τ, x_lam lam t = w t) ∧
      (∀ t : Icc τ P.t₁, x_lam lam t.1 = Φ (w τ) t) ∧
      (∀ t ∈ Icc P.t₀ P.t₁, ‖x_lam lam t - x_star t‖ < γ₀) ∧
      (Φ_r (w τ) ⟨P.t₁, right_mem_Icc.mpr hτ_oo.2.le⟩ - r_ref τ =
        ∫ s in τ..P.t₁, P.f s (x_lam lam s) (u_star s)) := by
    have hw_spec : ContinuousOn (w_sel lam) (Icc (τ - lam) τ) ∧
        (∀ t ∈ Icc (τ - lam) τ, ‖w_sel lam t - x_star t‖ ≤ K * lam) ∧
        (∀ t ∈ Icc (τ - lam) τ,
          w_sel lam t = x_star (τ - lam) + ∫ s in (τ - lam)..t, P.φ s (w_sel lam s) v) := by
      dsimp only [w_sel]; split_ifs; exact (hex_w lam hlam).choose_spec
    obtain ⟨hw_c, hw_bd, hw_eq⟩ := hw_spec
    have hlam_η : lam < η₀ := hlam.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hlo_t₀ : P.t₀ < τ - lam :=
      (hfree_η (τ - lam) ⟨by linarith, by linarith [hlam.1]⟩).1.1.1
    have hKL_γ : K * lam < γ₀ := by
      have h1 : lam < γ₀ / (2 * K) := hlam.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      calc K * lam < K * (γ₀ / (2 * K)) := mul_lt_mul_of_pos_left h1 hK
        _ = γ₀ / 2 := by field_simp [hK.ne']
        _ < γ₀ := half_lt_self hγ₀
    have hw_ball : (w_sel lam τ, r_ref τ) ∈ Metric.ball (ref_a τ) δ_Ψ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_self]
      have h1 : lam < δ_Ψ / (2 * K) := hlam.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      refine ⟨?_, hδ_Ψ⟩
      calc ‖w_sel lam τ - x_star τ‖ ≤ K * lam := hw_bd τ ⟨by linarith [hlam.1], le_rfl⟩
        _ < K * (δ_Ψ / (2 * K)) := mul_lt_mul_of_pos_left h1 hK
        _ = δ_Ψ / 2 := by field_simp [hK.ne']
        _ < δ_Ψ := half_lt_self hδ_Ψ
    have hw_left : w_sel lam (τ - lam) = x_star (τ - lam) := by
      simpa using hw_eq (τ - lam) ⟨le_rfl, by linarith [hlam.1]⟩
    have hΦ_left : Set.IccExtend hτ_oo.2.le (Φ (w_sel lam τ)) τ = w_sel lam τ := by
      rw [Set.IccExtend_of_mem hτ_oo.2.le _ (left_mem_Icc.mpr hτ_oo.2.le)]
      have hsol0 := congrArg Prod.fst
        (hΨ_sol (w_sel lam τ, r_ref τ) hw_ball ⟨τ, left_mem_Icc.mpr hτ_oo.2.le⟩)
      simpa [Φ, intervalIntegral.integral_same] using hsol0
    have hx_left (t : ℝ) (ht_m : t ∈ Icc P.t₀ (τ - lam)) : x_lam lam t = x_star t := by
      dsimp only [x_lam]; rw [ite_eq_left_iff.mpr fun h ↦ (h hlam).elim]
      rcases ht_m.2.eq_or_lt with rfl | hlt
      · rw [ite_eq_right_iff.mpr fun h ↦ (lt_irrefl _ h).elim,
          ite_eq_left_iff.mpr fun h ↦ (h (by linarith [hlam.1])).elim, hw_left]
      · exact ite_eq_left_iff.mpr fun h ↦ (h hlt).elim
    have hx_mid (t : ℝ) (ht_m : t ∈ Icc (τ - lam) τ) : x_lam lam t = w_sel lam t := by
      dsimp only [x_lam]; rw [ite_eq_left_iff.mpr fun h ↦ (h hlam).elim,
        ite_eq_right_iff.mpr fun h ↦ (h.not_ge ht_m.1).elim]
      rcases ht_m.2.eq_or_lt with rfl | hlt
      · rw [ite_eq_right_iff.mpr fun h ↦ (lt_irrefl _ h).elim, hΦ_left]
      · exact ite_eq_left_iff.mpr fun h ↦ (h hlt).elim
    have hx_right (t : Icc τ P.t₁) : x_lam lam t.1 = Φ (w_sel lam τ) t := by
      dsimp only [x_lam]; rw [ite_eq_left_iff.mpr fun h ↦ (h hlam).elim,
        ite_eq_right_iff.mpr fun h ↦ (h.not_ge (by linarith [t.2.1, hlam.1])).elim,
        ite_eq_right_iff.mpr fun h ↦ (h.not_ge t.2.1).elim, Set.IccExtend_of_mem hτ_oo.2.le _ t.2]
    have hx_lam_c : ContinuousOn (x_lam lam) (Icc P.t₀ P.t₁) := by
      have hc2 := continuousOn_paste_Icc (by linarith [hlam.1] : τ - lam ≤ τ) hτ_oo.2.le hw_c
        (Φ (w_sel lam τ)).continuous.Icc_extend'.continuousOn hΦ_left.symm
      have hc1 := continuousOn_paste_Icc hlo_t₀.le (by linarith [hlam.1, hτ_oo.2])
        (hx_cont.mono (Icc_subset_Icc_right (by linarith [hlam.1, hτ_oo.2]))) hc2
        (by rw [ite_eq_left_iff.mpr fun h ↦ (h (by linarith [hlam.1])).elim, hw_left])
      refine hc1.congr fun t _ ↦ ?_
      dsimp only [x_lam]; rw [ite_eq_left_iff.mpr fun h ↦ (h hlam).elim]
    have hx_lam_γ₀ (t : ℝ) (ht_m : t ∈ Icc P.t₀ P.t₁) : ‖x_lam lam t - x_star t‖ < γ₀ := by
      rcases le_or_gt t (τ - lam) with h1 | h1
      · rw [hx_left t ⟨ht_m.1, h1⟩]; simp [hγ₀]
      · rcases le_or_gt t τ with h2 | h2
        · rw [hx_mid t ⟨h1.le, h2⟩]; exact (hw_bd t ⟨h1.le, h2⟩).trans_lt hKL_γ
        · rw [hx_right ⟨t, h2.le, ht_m.2⟩]
          have htm := mem_volterraOpenTube_iff.mp
            (hΨ_tube (w_sel lam τ, r_ref τ) hw_ball) ⟨t, h2.le, ht_m.2⟩
          exact (le_max_left ‖(Ψ (w_sel lam τ, r_ref τ) ⟨t, h2.le, ht_m.2⟩).1 -
            x_star t‖ _).trans_lt htm
    have hu_lam_pc := isPiecewiseContinuousOn_needleControl v hu_pc hlam.1 hlo_t₀ hτ_oo.2
    have hu_lam_mem := mapsTo_needleControl τ lam hu_mem hv
    have hcomp_lam := piecewiseLip_comp_pc ht hx_cont hreg hx_lam_c
      (fun t ht' ↦ (hx_lam_γ₀ t ht').trans hγ_lt) hu_lam_pc
    have hcomp_star_lam := piecewiseLip_comp_pc ht hx_cont hreg hx_lam_c
      (fun t ht' ↦ (hx_lam_γ₀ t ht').trans hγ_lt) hu_pc
    have hΨ_eq_right (t : Icc τ P.t₁) :
        Φ (w_sel lam τ) t = w_sel lam τ + ∫ s in τ..t.1, P.φ s (x_lam lam s) (u_star s) ∧
        Φ_r (w_sel lam τ) t = r_ref τ + ∫ s in τ..t.1, P.f s (x_lam lam s) (u_star s) := by
      have hΨs := hΨ_sol (w_sel lam τ, r_ref τ) hw_ball t
      have hi_p : IntervalIntegrable
          (fun s ↦ (P.φ s (x_lam lam s) (u_star s), P.f s (x_lam lam s) (u_star s)))
          volume τ t.1 :=
        ((hcomp_star_lam.2.1.prodMk hcomp_star_lam.1).intervalIntegrable ht.le).mono_set
          (hsub_u τ t.1 hτ_cc ⟨hτ_oo.1.le.trans t.2.1, t.2.2⟩)
      have hcongr_Ψ : ∫ s in τ..t.1,
          (P.φ s (Set.IccExtend hτ_oo.2.le (Ψ (w_sel lam τ, r_ref τ)) s).1 (u_star s),
           P.f s (Set.IccExtend hτ_oo.2.le (Ψ (w_sel lam τ, r_ref τ)) s).1 (u_star s)) =
          ∫ s in τ..t.1, (P.φ s (x_lam lam s) (u_star s), P.f s (x_lam lam s) (u_star s)) := by
        refine intervalIntegral.integral_congr fun s hs_u ↦ ?_
        have hs_m : s ∈ Icc τ P.t₁ := uIcc_subset_Icc (left_mem_Icc.mpr hτ_oo.2.le) t.2 hs_u
        have hxr := hx_right ⟨s, hs_m⟩
        dsimp only [Φ, ContinuousMap.comp_apply, ContinuousMap.coe_mk] at hxr
        rw [Set.IccExtend_of_mem hτ_oo.2.le _ hs_m, ← hxr]
      rw [hcongr_Ψ] at hΨs
      have h1 := congrArg Prod.fst hΨs; rw [Prod.fst_add] at h1
      have h2 := congrArg Prod.snd hΨs; rw [Prod.snd_add] at h2
      exact ⟨h1.trans (congrArg (w_sel lam τ + ·) (ι_fst.intervalIntegral_comp_comm hi_p).symm),
        h2.trans (congrArg (r_ref τ + ·) (ι_snd.intervalIntegral_comp_comm hi_p).symm)⟩
    have h_ae_left (t : ℝ) (ht_m : t ∈ Icc P.t₀ (τ - lam)) :
        ∫ s in P.t₀..t, P.φ s (x_lam lam s) (needleControl u_star τ v lam s) = x_star t - P.x₀ := by
      have hcongr : ∫ s in P.t₀..t, P.φ s (x_lam lam s) (needleControl u_star τ v lam s) =
          ∫ s in P.t₀..t, P.φ s (x_star s) (u_star s) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr (by simp : volume ({τ - lam} : Set ℝ) = 0)] with
          s hs_ne hs_u
        have hs_cc : s ∈ Icc P.t₀ (τ - lam) :=
          uIcc_subset_Icc ⟨le_rfl, ht_m.1.trans ht_m.2⟩ ht_m (uIoc_subset_uIcc hs_u)
        have hslt : s < τ - lam := hs_cc.2.lt_of_ne hs_ne
        rw [hx_left s hs_cc, needleControl_of_notMem _ _ _ _ _ (fun h ↦ hslt.not_ge h.1)]
      rw [hcongr, hx_int t ⟨ht_m.1, ht_m.2.trans (by linarith [hlam.1, hτ_oo.2])⟩]; abel
    have h_ae_mid (t : ℝ) (ht_m : t ∈ Icc (τ - lam) τ) :
        ∫ s in (τ - lam)..t, P.φ s (x_lam lam s) (needleControl u_star τ v lam s) =
          w_sel lam t - x_star (τ - lam) := by
      have hcongr : ∫ s in (τ - lam)..t, P.φ s (x_lam lam s) (needleControl u_star τ v lam s) =
          ∫ s in (τ - lam)..t, P.φ s (w_sel lam s) v := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr (by simp : volume ({τ} : Set ℝ) = 0)] with
          s hs_ne hs_u
        have hs_cc : s ∈ Icc (τ - lam) τ :=
          uIcc_subset_Icc ⟨le_rfl, by linarith [hlam.1]⟩ ht_m (uIoc_subset_uIcc hs_u)
        rw [hx_mid s hs_cc, needleControl_of_mem _ _ _ _ _ ⟨hs_cc.1, hs_cc.2.lt_of_ne hs_ne⟩]
      rw [hcongr, hw_eq t ht_m]; abel
    have hint_lam (t : ℝ) (ht_m : t ∈ Icc P.t₀ P.t₁) : x_lam lam t =
        P.x₀ + ∫ s in P.t₀..t, P.φ s (x_lam lam s) (needleControl u_star τ v lam s) := by
      have hi := hcomp_lam.2.1.intervalIntegrable ht.le
      have hm1 : τ - lam ∈ Icc P.t₀ P.t₁ := ⟨hlo_t₀.le, by linarith [hlam.1, hτ_oo.2]⟩
      rcases le_or_gt t (τ - lam) with h1 | h1
      · rw [hx_left t ⟨ht_m.1, h1⟩, h_ae_left t ⟨ht_m.1, h1⟩]; abel
      · have hadj1 := intervalIntegral.integral_add_adjacent_intervals
          (hi.mono_set (hsub_u P.t₀ (τ - lam) (left_mem_Icc.mpr ht.le) hm1))
          (hi.mono_set (hsub_u (τ - lam) t hm1 ht_m))
        rw [← hadj1, h_ae_left (τ - lam) ⟨hlo_t₀.le, le_rfl⟩]
        rcases le_or_gt t τ with h2 | h2
        · rw [hx_mid t ⟨h1.le, h2⟩, h_ae_mid t ⟨h1.le, h2⟩]; abel
        · have hadj2 := intervalIntegral.integral_add_adjacent_intervals
            (hi.mono_set (hsub_u (τ - lam) τ hm1 hτ_cc)) (hi.mono_set (hsub_u τ t hτ_cc ht_m))
          rw [← hadj2, h_ae_mid τ ⟨by linarith [hlam.1], le_rfl⟩, hx_right ⟨t, h2.le, ht_m.2⟩,
            (hΨ_eq_right ⟨t, h2.le, ht_m.2⟩).1]
          have hcongr3 : ∫ s in τ..t, P.φ s (x_lam lam s) (needleControl u_star τ v lam s) =
              ∫ s in τ..t, P.φ s (x_lam lam s) (u_star s) := by
            refine intervalIntegral.integral_congr fun s hs_u ↦ ?_
            have hs_cc : s ∈ Icc τ P.t₁ := uIcc_subset_Icc ⟨le_rfl, hτ_oo.2.le⟩ ⟨h2.le, ht_m.2⟩ hs_u
            have hs_n : ¬ (s ∈ Ico (τ - lam) τ) := fun h ↦ hs_cc.1.not_gt h.2
            rw [needleControl_of_notMem u_star τ v lam s hs_n]
          rw [hcongr3]; abel
    exact ⟨hw_c, hw_bd, hw_eq, hw_ball,
      P.isAdmissible_of_integral_eq ht hu_lam_pc hu_lam_mem hcomp_lam.2.1 hint_lam,
      hx_left, hx_mid, hx_right, hx_lam_γ₀,
      sub_eq_iff_eq_add'.mpr (hΨ_eq_right ⟨P.t₁, right_mem_Icc.mpr hτ_oo.2.le⟩).2⟩
  have hw_tend : Tendsto (fun lam ↦ w_sel lam τ) (𝓝[>] 0) (𝓝 (x_star τ)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [Ioo_mem_nhdsGT (lt_min hlam₀ (div_pos hε hK))] with lam hlam
    have hlam' : lam ∈ Ioo 0 lam₀ := ⟨hlam.1, hlam.2.trans_le (min_le_left _ _)⟩
    rw [dist_eq_norm]
    calc ‖w_sel lam τ - x_star τ‖ ≤ K * lam :=
          (hprops lam hlam').2.1 τ ⟨by linarith [hlam.1], le_rfl⟩
      _ < K * (ε / K) := mul_lt_mul_of_pos_left (hlam.2.trans_le (min_le_right _ _)) hK
      _ = ε := mul_div_cancel₀ ε hK.ne'
  have hΨ_diff : DifferentiableAt ℝ Ψ (ref_a τ) :=
    ((contDiffOn_one_iff_hasFDerivAt Metric.isOpen_ball).mp hΨ_c1).1 _ (Metric.mem_ball_self hδ_Ψ)
  have hΦ_cont : ContinuousAt Φ (x_star τ) := by
    have h1 : ContinuousAt (fun z : E ↦ (z, r_ref τ)) (x_star τ) :=
      continuousAt_id.prodMk continuousAt_const
    have h2 : ContinuousAt (fun z : E ↦ Ψ (z, r_ref τ)) (x_star τ) :=
      ContinuousAt.comp (g := Ψ) (f := fun z : E ↦ (z, r_ref τ))
        (by simpa [ref_a] using hΨ_diff.continuousAt) h1
    exact ((ι_fst.compLeftContinuous ℝ (Icc τ P.t₁)).continuous.continuousAt.comp h2)
  have hunif_x : TendstoUniformlyOn x_lam x_star (𝓝[>] 0) (Icc P.t₀ P.t₁) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [Ioo_mem_nhdsGT (lt_min hlam₀ (div_pos hε hK)),
      hw_tend.eventually (hΦ_cont.tendsto.eventually (Metric.ball_mem_nhds _ hε))] with
      lam hlam hΦ_near t ht_m
    have hlam' : lam ∈ Ioo 0 lam₀ := ⟨hlam.1, hlam.2.trans_le (min_le_left _ _)⟩
    obtain ⟨_, hw_bd, _, _, _, hx_l, hx_m, hx_r, _, _⟩ := hprops lam hlam'
    rw [dist_comm, dist_eq_norm]
    rcases le_or_gt t (τ - lam) with h1 | h1
    · rw [hx_l t ⟨ht_m.1, h1⟩]; simp [hε]
    · rcases le_or_gt t τ with h2 | h2
      · rw [hx_m t ⟨h1.le, h2⟩]
        calc ‖w_sel lam t - x_star t‖ ≤ K * lam := hw_bd t ⟨h1.le, h2⟩
          _ < K * (ε / K) := mul_lt_mul_of_pos_left (hlam.2.trans_le (min_le_right _ _)) hK
          _ = ε := mul_div_cancel₀ ε hK.ne'
      · rw [hx_r ⟨t, h2.le, ht_m.2⟩, ← hΦ_0 ⟨t, h2.le, ht_m.2⟩, ← dist_eq_norm]
        exact (ContinuousMap.dist_apply_le_dist ⟨t, h2.le, ht_m.2⟩).trans_lt hΦ_near
  have hsub_η : Icc (τ - η₀) τ ⊆ Icc P.t₀ P.t₁ := fun s hs ↦ Ioo_subset_Icc_self (hfree_η s hs).1.1
  have hlam₀_η : lam₀ ≤ η₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hlam₀_γ : K * lam₀ ≤ γ / 2 := by
    have h1 : lam₀ ≤ γ₀ / (2 * K) := (min_le_right _ _).trans (min_le_left _ _)
    calc K * lam₀ ≤ K * (γ₀ / (2 * K)) := mul_le_mul_of_nonneg_left h1 hK.le
      _ = γ₀ / 2 := by field_simp [hK.ne']
      _ ≤ γ / 2 := by dsimp [γ₀]; linarith
  let S_η : Set (ℝ × E) := {p | p.1 ∈ Icc (τ - η₀) τ ∧ ‖p.2 - x_star p.1‖ < γ}
  have hφ_v_cont : ContinuousOn (fun p : ℝ × E ↦ P.φ p.1 p.2 v) S_η :=
    (ContinuousOn.comp (g := fun q : ℝ × E × (Fin (N + 1) × X) ↦ φ_g q.1 q.2.1 q.2.2)
      (f := fun p : ℝ × E ↦ (p.1, p.2, (idx τ, v))) (s := S_η) hφg
      (continuous_fst.continuousOn.prodMk (continuous_snd.continuousOn.prodMk continuousOn_const))
      fun p hp ↦ ⟨hsub_η hp.1, hp.2⟩).congr fun p hp ↦ by
        dsimp only [Function.comp_apply]
        rw [← (hfree_η p.1 hp.1).2, (hag p.1 (hsub_η hp.1) p.2 hp.2 v).2.1]
  have hφ_u_cont : ContinuousOn (fun s ↦ P.φ s (x_star s) (u_star s)) (Icc (τ - η₀) τ) :=
    (ContinuousOn.comp (g := fun q : ℝ × E × (Fin (N + 1) × X) ↦ φ_g q.1 q.2.1 q.2.2)
      (f := fun s ↦ (s, x_star s, (idx τ, u_star s))) (s := Icc (τ - η₀) τ) hφg
      (continuous_id.continuousOn.prodMk ((hx_cont.mono hsub_η).prodMk
        (continuousOn_const.prodMk hu_cont_η)))
      fun s hs ↦ ⟨hsub_η hs, by simp [hγ]⟩).congr fun s hs ↦ by
        dsimp only [Function.comp_apply]
        rw [← (hfree_η s hs).2, (hag s (hsub_η hs) (x_star s) (by simp [hγ]) (u_star s)).2.1]
  have hf_v_cont : ContinuousOn (fun p : ℝ × E ↦ P.f p.1 p.2 v) S_η :=
    (ContinuousOn.comp (g := fun q : ℝ × E × (Fin (N + 1) × X) ↦ f_g q.1 q.2.1 q.2.2)
      (f := fun p : ℝ × E ↦ (p.1, p.2, (idx τ, v))) (s := S_η) hfg
      (continuous_fst.continuousOn.prodMk (continuous_snd.continuousOn.prodMk continuousOn_const))
      fun p hp ↦ ⟨hsub_η hp.1, hp.2⟩).congr fun p hp ↦ by
        dsimp only [Function.comp_apply]
        rw [← (hfree_η p.1 hp.1).2, (hag p.1 (hsub_η hp.1) p.2 hp.2 v).1]
  have hf_u_cont : ContinuousOn (fun s ↦ P.f s (x_star s) (u_star s)) (Icc (τ - η₀) τ) :=
    (ContinuousOn.comp (g := fun q : ℝ × E × (Fin (N + 1) × X) ↦ f_g q.1 q.2.1 q.2.2)
      (f := fun s ↦ (s, x_star s, (idx τ, u_star s))) (s := Icc (τ - η₀) τ) hfg
      (continuous_id.continuousOn.prodMk ((hx_cont.mono hsub_η).prodMk
        (continuousOn_const.prodMk hu_cont_η)))
      fun s hs ↦ ⟨hsub_η hs, by simp [hγ]⟩).congr fun s hs ↦ by
        dsimp only [Function.comp_apply]
        rw [← (hfree_η s hs).2, (hag s (hsub_η hs) (x_star s) (by simp [hγ]) (u_star s)).1]
  have hτ_quot : Tendsto (fun lam ↦ lam⁻¹ • (x_lam lam τ - x_star τ)) (𝓝[>] 0) (𝓝 (y τ)) := by
    rw [hy_τ]
    refine (spike_integral_tendsto (g₁ := fun s x ↦ P.φ s x v)
      hη₀ hγ hK hlam₀ hlam₀_η hlam₀_γ (hx_cont.mono hsub_η)
      hφ_v_cont hφ_u_cont (fun lam hlam ↦ (hprops lam hlam).2.1)
      (fun lam hlam ↦ ?_) (fun lam hlam ↦ ?_)).congr' ?_
    · refine (hφ_v_cont.comp (continuous_id.continuousOn.prodMk (hprops lam hlam).1) fun s hs ↦ by
        dsimp only [id_eq]
        exact ⟨⟨by linarith [hs.1, hlam.2, hlam₀_η], hs.2⟩, ((hprops lam hlam).2.1 s hs).trans_lt
          ((mul_lt_mul_of_pos_left hlam.2 hK).trans_le (hlam₀_γ.trans (half_lt_self hγ).le))⟩)
        |>.intervalIntegrable_of_Icc (by linarith [hlam.1])
    · exact ContinuousOn.intervalIntegrable_of_Icc (by linarith [hlam.1])
        (hφ_u_cont.mono fun s hs ↦ ⟨by linarith [hs.1, hlam.2, hlam₀_η], hs.2⟩)
    · filter_upwards [Ioo_mem_nhdsGT hlam₀] with lam hlam
      have hlo_t₀ : P.t₀ < τ - lam :=
        (hfree_η (τ - lam) ⟨by linarith [hlam.2, hlam₀_η], by linarith [hlam.1]⟩).1.1.1
      obtain ⟨hw_c, hw_bd, hw_eq, _, _, _, hx_m, _, _, _⟩ := hprops lam hlam
      have hi_s := hφs_pc.intervalIntegrable ht.le
      have hm_l : τ - lam ∈ uIcc P.t₀ P.t₁ := uIcc_of_le ht.le ▸
        (⟨hlo_t₀.le, by linarith [hlam.1, hτ_oo.2]⟩ : τ - lam ∈ Icc P.t₀ P.t₁)
      have h2 := hi_s.mono_set (uIcc_subset_uIcc hm_l (uIcc_of_le ht.le ▸ hτ_cc))
      have hx_diff : x_star τ - x_star (τ - lam) =
          ∫ s in (τ - lam)..τ, P.φ s (x_star s) (u_star s) := by
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hi_s.mono_set (uIcc_subset_uIcc left_mem_uIcc hm_l)) h2
        rw [hx_int τ hτ_cc, hx_int (τ - lam) ⟨hlo_t₀.le, by linarith [hlam.1, hτ_oo.2]⟩,
          ← hadj]
        abel
      have hi_w : IntervalIntegrable (fun s ↦ P.φ s (w_sel lam s) v) volume (τ - lam) τ :=
        (hφ_v_cont.comp (continuous_id.continuousOn.prodMk hw_c) fun s hs ↦ by
          dsimp only [id_eq]
          exact ⟨⟨by linarith [hs.1, hlam.2, hlam₀_η], hs.2⟩, (hw_bd s hs).trans_lt
            ((mul_lt_mul_of_pos_left hlam.2 hK).trans_le (hlam₀_γ.trans (half_lt_self hγ).le))⟩)
          |>.intervalIntegrable_of_Icc (by linarith [hlam.1])
      rw [hx_m τ ⟨by linarith [hlam.1], le_rfl⟩, intervalIntegral.integral_sub hi_w h2,
        ← hx_diff, hw_eq τ ⟨by linarith [hlam.1], le_rfl⟩]; congr 1; abel
  let g_τ : ℝ → E × ℝ := fun lam ↦ (if 0 < lam then w_sel lam τ else x_star τ, r_ref τ)
  have hg_τ_0 : g_τ 0 = ref_a τ := by simp [g_τ, ref_a]
  have hg_τ_hd : HasDerivWithinAt g_τ (y_τ, 0) (Ioi 0) 0 := by
    refine HasDerivWithinAt.prodMk ?_ (hasDerivWithinAt_const (0 : ℝ) (Ioi (0 : ℝ)) (r_ref τ))
    rw [hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl 0)]
    refine (hy_τ ▸ hτ_quot).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hlam₀] with lam hlam
    have hg_eq : (g_τ lam).1 = w_sel lam τ := by simp [g_τ, hlam.1]
    have hg0_eq : (g_τ 0).1 = x_star τ := ite_eq_right_iff.mpr fun h ↦ (lt_irrefl 0 h).elim
    rw [slope_def_module, sub_zero]
    change lam⁻¹ • (x_lam lam τ - x_star τ) = lam⁻¹ • ((g_τ lam).1 - (g_τ 0).1)
    rw [hg0_eq, hg_eq, (hprops lam hlam).2.2.2.2.2.2.1 τ ⟨by linarith [hlam.1], le_rfl⟩]
  have hΨg_hd : HasDerivWithinAt (Ψ ∘ g_τ) y_a_C (Ioi 0) 0 :=
    hΨ_diff.hasFDerivAt.comp_hasDerivWithinAt_of_eq 0 hg_τ_hd hg_τ_0.symm
  have hΦg_hd : HasDerivWithinAt ((ι_fst.compLeftContinuous ℝ (Icc τ P.t₁)) ∘ (Ψ ∘ g_τ))
      (ContinuousMap.comp ⟨Prod.fst, continuous_fst⟩ y_a_C) (Ioi 0) 0 :=
    (ι_fst.compLeftContinuous ℝ (Icc τ P.t₁)).hasFDerivAt.comp_hasDerivWithinAt 0 hΨg_hd
  have hΦg_tend : Tendsto (fun lam ↦ lam⁻¹ • (Φ (g_τ lam).1 - Φ (x_star τ))) (𝓝[>] 0)
      (𝓝 (ContinuousMap.comp ⟨Prod.fst, continuous_fst⟩ y_a_C)) := by
    refine ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl 0)).mp hΦg_hd).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam _
    rw [slope_def_module, sub_zero]
    change lam⁻¹ • (ι_fst.compLeftContinuous ℝ (Icc τ P.t₁) (Ψ (g_τ lam)) -
        ι_fst.compLeftContinuous ℝ (Icc τ P.t₁) (Ψ (g_τ 0))) = _
    rw [hg_τ_0]; ext t; rfl
  have hunif_y : TendstoUniformlyOn (fun lam t ↦ lam⁻¹ • (x_lam lam t - x_star t)) y
      (𝓝[>] 0) (Icc τ P.t₁) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [Ioo_mem_nhdsGT hlam₀, hΦg_tend.eventually (Metric.ball_mem_nhds _ hε)]
      with lam hlam hnear t ht_m
    have hg_eq : (g_τ lam).1 = w_sel lam τ := by simp [g_τ, hlam.1]
    have hval : lam⁻¹ • (x_lam lam t - x_star t) =
        (lam⁻¹ • (Φ (g_τ lam).1 - Φ (x_star τ))) ⟨t, ht_m⟩ := by
      rw [hg_eq, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
        (hprops lam hlam).2.2.2.2.2.2.2.1 ⟨t, ht_m⟩, hΦ_0 ⟨t, ht_m⟩]
    have hy_val : y t = (ContinuousMap.comp ⟨Prod.fst, continuous_fst⟩ y_a_C) ⟨t, ht_m⟩ :=
      Set.IccExtend_of_mem hτ_oo.2.le _ ht_m
    rw [dist_comm, hval, hy_val]; exact (ContinuousMap.dist_apply_le_dist ⟨t, ht_m⟩).trans_lt hnear
  let t₁_pt : Icc τ P.t₁ := ⟨P.t₁, right_mem_Icc.mpr hτ_oo.2.le⟩
  let ev : C(Icc τ P.t₁, E × ℝ) →L[ℝ] (E × ℝ) := ContinuousMap.evalCLM ℝ t₁_pt
  have hev_hd : HasDerivWithinAt (ev ∘ (Ψ ∘ g_τ)) (y P.t₁, y_r P.t₁) (Ioi 0) 0 := by
    have hy_t₁ : ev y_a_C = (y P.t₁, y_r P.t₁) := Prod.ext
      (Set.IccExtend_of_mem hτ_oo.2.le
        (ContinuousMap.comp ⟨Prod.fst, continuous_fst⟩ y_a_C) t₁_pt.2).symm
      (Set.IccExtend_of_mem hτ_oo.2.le
        (ContinuousMap.comp ⟨Prod.snd, continuous_snd⟩ y_a_C) t₁_pt.2).symm
    exact hy_t₁ ▸ ev.hasFDerivAt.comp_hasDerivWithinAt 0 hΨg_hd
  have hS_lim : Tendsto (fun lam ↦ lam⁻¹ * (P.S (x_lam lam P.t₁) - P.S (x_star P.t₁)))
      (𝓝[>] 0) (𝓝 ⟪gradient P.S (x_star P.t₁), y P.t₁⟫_ℝ) := by
    have hev1 : HasDerivWithinAt (fun r ↦ (Ψ (g_τ r) t₁_pt).1) (y P.t₁) (Ioi 0) 0 :=
      ι_fst.hasFDerivAt.comp_hasDerivWithinAt 0 hev_hd
    have hS_grad : HasGradientAt P.S (gradient P.S (x_star P.t₁)) (x_star P.t₁) :=
      (hreg'.2.1.differentiableAt one_ne_zero).hasGradientAt
    have hS_0 : (Ψ (g_τ 0) t₁_pt).1 = x_star P.t₁ := by
      rw [hg_τ_0]; exact congrArg Prod.fst (hΨ₀ t₁_pt)
    have hS_hd := (hasGradientAt_iff_hasFDerivAt.mp hS_grad).comp_hasDerivWithinAt_of_eq
      0 hev1 hS_0.symm
    rw [InnerProductSpace.toDual_apply_apply] at hS_hd
    refine ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl 0)).mp hS_hd).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hlam₀] with lam hlam
    have hg_eq : g_τ lam = (w_sel lam τ, r_ref τ) := by simp [g_τ, hlam.1]
    change slope (fun r ↦ P.S (Ψ (g_τ r) t₁_pt).1) 0 lam = _
    rw [slope_def_field, sub_zero, hS_0, hg_eq, div_eq_inv_mul]
    have hxt₁ := (hprops lam hlam).2.2.2.2.2.2.2.1 t₁_pt
    dsimp only [Φ, ContinuousMap.comp_apply, ContinuousMap.coe_mk] at hxt₁
    rw [← hxt₁]
  have hf_tail : Tendsto (fun lam ↦ lam⁻¹ * ∫ t in τ..P.t₁,
      (P.f t (x_lam lam t) (u_star t) - P.f t (x_star t) (u_star t))) (𝓝[>] 0)
      (𝓝 (∫ t in τ..P.t₁, ⟪gradient (fun z ↦ P.f t z (u_star t)) (x_star t), y t⟫_ℝ)) := by
    have hev2 : HasDerivWithinAt (fun r ↦ (Ψ (g_τ r) t₁_pt).2) (y_r P.t₁) (Ioi 0) 0 :=
      ι_snd.hasFDerivAt.comp_hasDerivWithinAt 0 hev_hd
    have hev2_0 : (Ψ (g_τ 0) t₁_pt).2 = r_ref P.t₁ := by
      rw [hg_τ_0]; exact congrArg Prod.snd (hΨ₀ t₁_pt)
    have hcongr_grad : y_r P.t₁ =
        ∫ t in τ..P.t₁, ⟪gradient (fun z ↦ P.f t z (u_star t)) (x_star t), y t⟫_ℝ := by
      rw [hyr_t₁]; refine intervalIntegral.integral_congr fun t ht_u ↦ ?_
      have ht_m : t ∈ Icc P.t₀ P.t₁ := ⟨hτ_oo.1.le.trans (uIcc_of_le hτ_oo.2.le ▸ ht_u).1,
        (uIcc_of_le hτ_oo.2.le ▸ ht_u).2⟩
      have hdf := (hag t ht_m (x_star t) (by simp [hγ]) (u_star t)).2.2.1
      have hfd := (hasGradientAt_iff_hasFDerivAt.mp hdf.hasGradientAt).unique hdf.hasFDerivAt
      rw [← InnerProductSpace.toDual_apply_apply, hfd]
    rw [← hcongr_grad]
    refine ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl 0)).mp hev2).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hlam₀] with lam hlam
    have hg_eq : g_τ lam = (w_sel lam τ, r_ref τ) := by simp [g_τ, hlam.1]
    change slope (fun r ↦ (Ψ (g_τ r) t₁_pt).2) 0 lam = _
    rw [slope_def_field, sub_zero, hev2_0, hg_eq, div_eq_inv_mul]
    have htail_diff := (hprops lam hlam).2.2.2.2.2.2.2.2.2
    have hsub_r : r_ref P.t₁ - r_ref τ = ∫ s in τ..P.t₁, P.f s (x_star s) (u_star s) := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((hfs_pc.intervalIntegrable ht.le).mono_set (hsub_u P.t₀ τ (left_mem_Icc.mpr ht.le) hτ_cc))
        ((hfs_pc.intervalIntegrable ht.le).mono_set (hsub_u τ P.t₁ hτ_cc (right_mem_Icc.mpr ht.le)))
      dsimp [r_ref]; rw [← hadj]; ring
    have hadm_lam := (P.isAdmissible_iff _ _).mp (hprops lam hlam).2.2.2.2.1
    have hi_lam := ((piecewiseLip_comp_pc ht hx_cont hreg (uIcc_of_le ht.le ▸
      hadm_lam.2.1.continuousOn) (fun t ht' ↦
        ((hprops lam hlam).2.2.2.2.2.2.2.2.1 t ht').trans hγ_lt)
      hu_pc).1.mono_left hτ_oo.1.le).intervalIntegrable hτ_oo.2.le
    have hi_star := (hfs_pc.mono_left hτ_oo.1.le).intervalIntegrable hτ_oo.2.le
    have hrew : (Ψ (w_sel lam τ, r_ref τ) t₁_pt).2 - r_ref P.t₁ =
        (Φ_r (w_sel lam τ) t₁_pt - r_ref τ) - (r_ref P.t₁ - r_ref τ) := by
      dsimp only [Φ_r, ContinuousMap.comp_apply, ContinuousMap.coe_mk]; ring
    rw [hrew, htail_diff, hsub_r, intervalIntegral.integral_sub hi_lam hi_star]
  have hf_spike : Tendsto (fun lam ↦ lam⁻¹ * ∫ s in (τ - lam)..τ,
      (P.f s (w_sel lam s) v - P.f s (x_star s) (u_star s)))
      (𝓝[>] 0) (𝓝 (P.f τ (x_star τ) v - P.f τ (x_star τ) (u_star τ))) := by
    refine spike_integral_tendsto (g₁ := fun s x ↦ P.f s x v)
      hη₀ hγ hK hlam₀ hlam₀_η hlam₀_γ (hx_cont.mono hsub_η)
      hf_v_cont hf_u_cont (fun lam hlam ↦ (hprops lam hlam).2.1)
      (fun lam hlam ↦ ?_) (fun lam hlam ↦ ?_)
    · refine (hf_v_cont.comp (continuous_id.continuousOn.prodMk (hprops lam hlam).1) fun s hs ↦ by
        dsimp only [id_eq]
        exact ⟨⟨by linarith [hs.1, hlam.2, hlam₀_η], hs.2⟩, ((hprops lam hlam).2.1 s hs).trans_lt
          ((mul_lt_mul_of_pos_left hlam.2 hK).trans_le (hlam₀_γ.trans (half_lt_self hγ).le))⟩)
        |>.intervalIntegrable_of_Icc (by linarith [hlam.1])
    · exact ContinuousOn.intervalIntegrable_of_Icc (by linarith [hlam.1])
        (hf_u_cont.mono fun s hs ↦ ⟨by linarith [hs.1, hlam.2, hlam₀_η], hs.2⟩)
  have hJ_lim : Tendsto (fun lam ↦ (P.objective (x_lam lam) (needleControl u_star τ v lam) -
      P.objective x_star u_star) / lam) (𝓝[>] 0)
      (𝓝 (P.f τ (x_star τ) v - P.f τ (x_star τ) (u_star τ) +
        (∫ t in τ..P.t₁, ⟪gradient (fun z ↦ P.f t z (u_star t)) (x_star t), y t⟫_ℝ) +
        ⟪gradient P.S (x_star P.t₁), y P.t₁⟫_ℝ)) := by
    refine ((hf_spike.add hf_tail).add hS_lim).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hlam₀] with lam hlam
    have hlo_t₀ : P.t₀ < τ - lam := (hfree_η (τ - lam)
      ⟨by linarith [hlam.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))],
        by linarith [hlam.1]⟩).1.1.1
    obtain ⟨_, _, _, _, hadm_l, hx_l, hx_m, _, hx_γ₀, _⟩ := hprops lam hlam
    have hadm_l' := (P.isAdmissible_iff _ _).mp hadm_l
    have hfl_pc := (piecewiseLip_comp_pc ht hx_cont hreg
      (uIcc_of_le ht.le ▸ hadm_l'.2.1.continuousOn)
      (fun t ht' ↦ (hx_γ₀ t ht').trans hγ_lt) hadm_l'.2.2.1).1
    have hi_d := (hfl_pc.sub hfs_pc).intervalIntegrable ht.le
    have hm1 : τ - lam ∈ Icc P.t₀ P.t₁ := ⟨hlo_t₀.le, by linarith [hlam.1, hτ_oo.2]⟩
    have hadj1 := intervalIntegral.integral_add_adjacent_intervals
      (hi_d.mono_set (hsub_u P.t₀ (τ - lam) (left_mem_Icc.mpr ht.le) hm1))
      (hi_d.mono_set (hsub_u (τ - lam) P.t₁ hm1 (right_mem_Icc.mpr ht.le)))
    have hadj2 := intervalIntegral.integral_add_adjacent_intervals
      (hi_d.mono_set (hsub_u (τ - lam) τ hm1 hτ_cc))
      (hi_d.mono_set (hsub_u τ P.t₁ hτ_cc (right_mem_Icc.mpr ht.le)))
    have h_int_sub : (∫ t in P.t₀..P.t₁, P.f t (x_lam lam t) (needleControl u_star τ v lam t)) -
        (∫ t in P.t₀..P.t₁, P.f t (x_star t) (u_star t)) =
        ∫ t in P.t₀..P.t₁, (P.f t (x_lam lam t) (needleControl u_star τ v lam t) -
          P.f t (x_star t) (u_star t)) :=
      (intervalIntegral.integral_sub (hfl_pc.intervalIntegrable ht.le)
        (hfs_pc.intervalIntegrable ht.le)).symm
    have h_z1 : ∫ t in P.t₀..(τ - lam),
        (P.f t (x_lam lam t) (needleControl u_star τ v lam t) -
          P.f t (x_star t) (u_star t)) = 0 := by
      refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
      filter_upwards [compl_mem_ae_iff.mpr (by simp : volume ({τ - lam} : Set ℝ) = 0)] with
        s hs_ne hs_u
      have hs_cc : s ∈ Icc P.t₀ (τ - lam) := uIcc_of_le hlo_t₀.le ▸ uIoc_subset_uIcc hs_u
      have hslt : s < τ - lam := hs_cc.2.lt_of_ne hs_ne
      rw [hx_l s hs_cc, needleControl_of_notMem _ _ _ _ _ (fun h ↦ hslt.not_ge h.1), sub_self]
    have h_z2 : ∫ t in (τ - lam)..τ,
        (P.f t (x_lam lam t) (needleControl u_star τ v lam t) - P.f t (x_star t) (u_star t)) =
        ∫ t in (τ - lam)..τ, (P.f t (w_sel lam t) v - P.f t (x_star t) (u_star t)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (by simp : volume ({τ} : Set ℝ) = 0)] with s hs_ne hs_u
      have hs_cc : s ∈ Icc (τ - lam) τ :=
        uIcc_of_le (by linarith [hlam.1] : τ - lam ≤ τ) ▸ uIoc_subset_uIcc hs_u
      rw [hx_m s hs_cc, needleControl_of_mem _ _ _ _ _ ⟨hs_cc.1, hs_cc.2.lt_of_ne hs_ne⟩]
    have h_z3 : ∫ t in τ..P.t₁,
        (P.f t (x_lam lam t) (needleControl u_star τ v lam t) - P.f t (x_star t) (u_star t)) =
        ∫ t in τ..P.t₁, (P.f t (x_lam lam t) (u_star t) - P.f t (x_star t) (u_star t)) := by
      refine intervalIntegral.integral_congr fun s hs_u ↦ ?_
      have hs_cc : s ∈ Icc τ P.t₁ := by rwa [uIcc_of_le hτ_oo.2.le] at hs_u
      have hs_n : ¬ (s ∈ Ico (τ - lam) τ) := fun h ↦ hs_cc.1.not_gt h.2
      rw [needleControl_of_notMem u_star τ v lam s hs_n]
    simp only [StandardControlProblem.objective_apply]
    have htot : ((∫ t in P.t₀..P.t₁, P.f t (x_lam lam t) (needleControl u_star τ v lam t)) +
        P.S (x_lam lam P.t₁) -
        ((∫ t in P.t₀..P.t₁, P.f t (x_star t) (u_star t)) + P.S (x_star P.t₁))) / lam =
        lam⁻¹ * ((∫ t in P.t₀..P.t₁, P.f t (x_lam lam t) (needleControl u_star τ v lam t)) -
          (∫ t in P.t₀..P.t₁, P.f t (x_star t) (u_star t))) +
        lam⁻¹ * (P.S (x_lam lam P.t₁) - P.S (x_star P.t₁)) := by ring
    rw [htot, h_int_sub, ← hadj1, ← hadj2, h_z1, h_z2, h_z3]; ring
  refine ⟨lam₀, x_lam, y, hlam₀, hy_pc1, hy_τ, fun t ht_m ↦ hy_τ ▸ hy_int t ht_m, hy_pw,
    fun lam hlam ↦ ⟨(hprops lam hlam).2.2.2.2.1, (hprops lam hlam).2.2.2.2.2.1,
      fun t ht_m ↦ ((hprops lam hlam).2.2.2.2.2.2.2.2.1 t ht_m).trans hγ_lt⟩,
    hunif_x, hτ_quot, hunif_y, hJ_lim⟩

/-- **Marginal objective / total profit rate identity**: outside a finite set `F ⊆ (t₀, t₁)` of
jump points, the marginal objective rate along the needle variation at `τ ∈ (t₀, t₁) \ F` equals
`H^S(τ, x_*(τ), u_*(τ), p(τ)) - H^S(τ, x_*(τ), v, p(τ))`. -/
theorem marginal_objective_pontryagin_diff {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] [TopologicalSpace X]
    {P : StandardControlProblem E X} {x_star p : ℝ → E} {u_star : ℝ → X} {γ : ℝ}
    (hadm : P.IsAdmissible x_star u_star) (hreg : P.IsPiecewiseLipRegularWith x_star γ)
    (hp : TauCeti.IsPiecewiseC1On p P.t₀ P.t₁) (hp_end : p P.t₁ = -gradient P.S (x_star P.t₁))
    (hp_ode : ∀ t ∈ Icc P.t₀ P.t₁, pwDeriv p P.t₁ t =
      -gradient (fun z ↦ standardPontryagin P.φ P.f t z (u_star t) (p t)) (x_star t)) :
    ∃ F : Finset ℝ, (F : Set ℝ) ⊆ Ioo P.t₀ P.t₁ ∧
      ∀ τ ∈ Ioo P.t₀ P.t₁ \ (F : Set ℝ), ∀ v ∈ P.U,
        ∃ (lam₀ : ℝ) (x_lam : ℝ → ℝ → E), 0 < lam₀ ∧
          (∀ lam ∈ Ioo 0 lam₀, P.IsAdmissible (x_lam lam) (needleControl u_star τ v lam)) ∧
          TendstoUniformlyOn x_lam x_star (𝓝[>] 0) (Icc P.t₀ P.t₁) ∧
          Tendsto (fun lam ↦ (P.objective (x_lam lam) (needleControl u_star τ v lam) -
              P.objective x_star u_star) / lam) (𝓝[>] 0)
            (𝓝 (standardPontryagin P.φ P.f τ (x_star τ) (u_star τ) (p τ) -
              standardPontryagin P.φ P.f τ (x_star τ) v (p τ))) := by
  obtain ⟨F, hF_sub, hneedle⟩ := exists_needleVariation_trajectory hadm hreg
  refine ⟨F, hF_sub, fun τ hτ v hv ↦ ?_⟩
  obtain ⟨lam₀, x_lam, y, hlam₀, hy_pc1, hy_τ, _, hy_pw, hadm_l, hunif_x, _, _, hJ_lim⟩ :=
    hneedle τ hτ v hv
  have hsp := shadow_price_opportunity_cost hadm
    ((P.isPiecewiseLipRegular_iff _).mpr ⟨γ, hreg⟩) (Ioo_subset_Icc_self hτ.1)
    hp hp_end hp_ode hy_pc1 hy_pw
  have heq : P.f τ (x_star τ) v - P.f τ (x_star τ) (u_star τ) +
      (∫ t in τ..P.t₁, ⟪gradient (fun z ↦ P.f t z (u_star t)) (x_star t), y t⟫_ℝ) +
      ⟪gradient P.S (x_star P.t₁), y P.t₁⟫_ℝ =
      standardPontryagin P.φ P.f τ (x_star τ) (u_star τ) (p τ) -
        standardPontryagin P.φ P.f τ (x_star τ) v (p τ) := by
    rw [hy_τ, inner_sub_right] at hsp; simp only [standardPontryagin_apply]; linarith
  exact ⟨lam₀, x_lam, hlam₀, fun lam hl ↦ (hadm_l lam hl).1, hunif_x, heq ▸ hJ_lim⟩

end AdjointAndNeedleVariation

/-! ### Pontryagin Maximum Principle and Coupled Differential Game PMP -/

section PontryaginAndGames

/-- Standard maximized Hamiltonian `ℋ^S(t, x, p) = sup_{u ∈ U} H^S(t, x, u, p)`. -/
noncomputable def standardHamiltonian {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : StandardControlProblem E X) (t : ℝ) (x p : E) : ℝ :=
  sSup ((fun u ↦ standardPontryagin P.φ P.f t x u p) '' P.U)

/-- Unapplied definitional unfolding of `standardHamiltonian`. -/
lemma standardHamiltonian_def {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : StandardControlProblem E X) : standardHamiltonian P =
      fun t x p ↦ sSup ((fun u ↦ standardPontryagin P.φ P.f t x u p) '' P.U) := by rfl

/-- Evaluation formula for `standardHamiltonian`. -/
@[simp, grind =] lemma standardHamiltonian_apply {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (P : StandardControlProblem E X) (t : ℝ) (x p : E) :
    standardHamiltonian P t x p =
      sSup ((fun u ↦ standardPontryagin P.φ P.f t x u p) '' P.U) := by rfl

/-- **Pontryagin Maximum Principle under piecewise-in-`t` strip regularity**: if `(x_*, u_*)` is a
strong local minimum and satisfies `IsPiecewiseLipRegular`, there exists a unique adjoint curve
`p ∈ PC₁([t₀, t₁], E)` satisfying the adjoint ODE, terminal transversality
`p(t₁) = -∇S(x_*(t₁))`, and the Pontryagin maximum condition both outside a finite set
`F ⊆ [t₀, t₁]` and almost everywhere on `[t₀, t₁]`. -/
theorem pontryagin_maximum_principle_piecewise {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] [TopologicalSpace X]
    {P : StandardControlProblem E X} {x_star : ℝ → E} {u_star : ℝ → X}
    (hmin : P.IsStrongLocalMin x_star u_star) (hreg : P.IsPiecewiseLipRegular x_star) :
    ∃ p : ℝ → E,
      TauCeti.IsPiecewiseC1On p P.t₀ P.t₁ ∧ p P.t₁ = -gradient P.S (x_star P.t₁) ∧
      (∀ t ∈ Icc P.t₀ P.t₁, pwDeriv p P.t₁ t =
        -gradient (fun y ↦ standardPontryagin P.φ P.f t y (u_star t) (p t)) (x_star t)) ∧
      (∃ F : Finset ℝ, (F : Set ℝ) ⊆ Icc P.t₀ P.t₁ ∧
        (∀ t ∈ Ioo P.t₀ P.t₁ \ (F : Set ℝ), HasDerivAt p
          (-gradient (fun y ↦ standardPontryagin P.φ P.f t y (u_star t) (p t)) (x_star t)) t) ∧
        (∀ t ∈ Icc P.t₀ P.t₁ \ (F : Set ℝ),
          (∀ v ∈ P.U, standardPontryagin P.φ P.f t (x_star t) v (p t) ≤
            standardPontryagin P.φ P.f t (x_star t) (u_star t) (p t)) ∧
          standardPontryagin P.φ P.f t (x_star t) (u_star t) (p t) =
            standardHamiltonian P t (x_star t) (p t))) ∧
      (∀ᵐ t ∂(volume.restrict (Icc P.t₀ P.t₁)),
        (∀ v ∈ P.U, standardPontryagin P.φ P.f t (x_star t) v (p t) ≤
          standardPontryagin P.φ P.f t (x_star t) (u_star t) (p t)) ∧
        standardPontryagin P.φ P.f t (x_star t) (u_star t) (p t) =
          standardHamiltonian P t (x_star t) (p t)) ∧
      (∀ q : ℝ → E, TauCeti.IsPiecewiseC1On q P.t₀ P.t₁ →
        q P.t₁ = -gradient P.S (x_star P.t₁) →
        (∃ F : Finset ℝ, ∀ t ∈ Ioo P.t₀ P.t₁ \ (F : Set ℝ), HasDerivAt q
          (-gradient (fun y ↦ standardPontryagin P.φ P.f t y (u_star t) (q t)) (x_star t)) t) →
        EqOn q p (Icc P.t₀ P.t₁)) := by
  obtain ⟨hadm, ε_min, hε_min, hloc⟩ := (P.isStrongLocalMin_iff _ _).mp hmin
  have hadm' := (P.isAdmissible_iff _ _).mp hadm
  obtain ⟨γ, hreg_γ⟩ := (P.isPiecewiseLipRegular_iff _).mp hreg
  obtain ⟨p, hp_pc1, hp_end, hp_pw, ⟨Fp, hFp_sub, hFp_hd⟩, hp_uniq⟩ :=
    existsUnique_adjoint_piecewise hadm hreg
  obtain ⟨Fn, hFn_sub, hmarg⟩ :=
    marginal_objective_pontryagin_diff hadm hreg_γ hp_pc1 hp_end hp_pw
  let F : Finset ℝ := insert P.t₀ (insert P.t₁ (Fp ∪ Fn))
  have hF_sub : (F : Set ℝ) ⊆ Icc P.t₀ P.t₁ := fun r hr ↦ by
    simp only [F, Finset.coe_insert, Finset.coe_union, mem_insert_iff, mem_union,
      Finset.mem_coe] at hr
    rcases hr with rfl | rfl | hrp | hrn
    · exact left_mem_Icc.mpr hadm'.1.le
    · exact right_mem_Icc.mpr hadm'.1.le
    · exact Ioo_subset_Icc_self (hFp_sub hrp)
    · exact Ioo_subset_Icc_self (hFn_sub hrn)
  have hmax_pt (t : ℝ) (ht_m : t ∈ Icc P.t₀ P.t₁ \ (F : Set ℝ)) :
      (∀ v ∈ P.U, standardPontryagin P.φ P.f t (x_star t) v (p t) ≤
        standardPontryagin P.φ P.f t (x_star t) (u_star t) (p t)) ∧
      standardPontryagin P.φ P.f t (x_star t) (u_star t) (p t) =
        standardHamiltonian P t (x_star t) (p t) := by
    have ht_oo : t ∈ Ioo P.t₀ P.t₁ :=
      ⟨ht_m.1.1.lt_of_ne' (fun h ↦ ht_m.2 (by simp [F, h])),
        ht_m.1.2.lt_of_ne (fun h ↦ ht_m.2 (by simp [F, h]))⟩
    have ht_not_Fn : t ∉ (Fn : Set ℝ) := fun h ↦ ht_m.2 (by simp [F, h])
    have hineq (v : X) (hv : v ∈ P.U) : standardPontryagin P.φ P.f t (x_star t) v (p t) ≤
        standardPontryagin P.φ P.f t (x_star t) (u_star t) (p t) := by
      obtain ⟨lam₀, x_lam, hlam₀, hadm_l, hunif_x, htend⟩ := hmarg t ⟨ht_oo, ht_not_Fn⟩ v hv
      have hev_nonneg : ∀ᶠ lam in 𝓝[>] (0 : ℝ), 0 ≤
          (P.objective (x_lam lam) (needleControl u_star t v lam) -
            P.objective x_star u_star) / lam := by
        filter_upwards [Ioo_mem_nhdsGT hlam₀,
          (Metric.tendstoUniformlyOn_iff.mp hunif_x) ε_min hε_min] with lam hlam hnear
        refine div_nonneg (sub_nonneg.mpr (hloc _ _ (hadm_l lam hlam) fun s hs ↦ ?_)) hlam.1.le
        rw [← dist_eq_norm, dist_comm]; exact hnear s hs
      linarith [ge_of_tendsto htend hev_nonneg]
    refine ⟨hineq, (csSup_eq_of_forall_le_of_forall_lt_exists_gt
      ⟨_, mem_image_of_mem _ (hadm'.2.2.2.1 ht_m.1)⟩ ?_ ?_).symm⟩
    · rintro _ ⟨v, hv, rfl⟩; exact hineq v hv
    · intro w hw; exact ⟨_, mem_image_of_mem _ (hadm'.2.2.2.1 ht_m.1), hw⟩
  have hae : ∀ᵐ t ∂(volume.restrict (Icc P.t₀ P.t₁)),
      (∀ v ∈ P.U, standardPontryagin P.φ P.f t (x_star t) v (p t) ≤
        standardPontryagin P.φ P.f t (x_star t) (u_star t) (p t)) ∧
      standardPontryagin P.φ P.f t (x_star t) (u_star t) (p t) =
        standardHamiltonian P t (x_star t) (p t) := by
    have hnotF : ∀ᵐ t ∂(volume.restrict (Icc P.t₀ P.t₁)), t ∉ (F : Set ℝ) :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (by simpa using F.finite_toSet.measure_zero volume))
    filter_upwards [ae_restrict_mem measurableSet_Icc, hnotF] with t ht_cc ht_nf
    exact hmax_pt t ⟨ht_cc, ht_nf⟩
  refine ⟨p, hp_pc1, hp_end, hp_pw, ⟨F, hF_sub, fun t ht_m ↦ hFp_hd t
    ⟨ht_m.1, fun h ↦ ht_m.2 (by simp [F, h])⟩, hmax_pt⟩, hae, hp_uniq⟩

/-- **Pontryagin Maximum Principle**: if `(x_*, u_*)` is a strong local minimum and satisfies
`IsLipRegular`, there exists a unique adjoint curve `p ∈ PC₁([t₀, t₁], E)` satisfying the adjoint
ODE, terminal transversality `p(t₁) = -∇S(x_*(t₁))`, and the Pontryagin maximum condition both
outside a finite set `F ⊆ [t₀, t₁]` and almost everywhere on `[t₀, t₁]`. -/
theorem pontryagin_maximum_principle {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] [TopologicalSpace X]
    {P : StandardControlProblem E X} {x_star : ℝ → E} {u_star : ℝ → X}
    (hmin : P.IsStrongLocalMin x_star u_star) (hreg : P.IsLipRegular x_star) :
    ∃ p : ℝ → E,
      TauCeti.IsPiecewiseC1On p P.t₀ P.t₁ ∧ p P.t₁ = -gradient P.S (x_star P.t₁) ∧
      (∀ t ∈ Icc P.t₀ P.t₁, pwDeriv p P.t₁ t =
        -gradient (fun y ↦ standardPontryagin P.φ P.f t y (u_star t) (p t)) (x_star t)) ∧
      (∃ F : Finset ℝ, (F : Set ℝ) ⊆ Icc P.t₀ P.t₁ ∧
        (∀ t ∈ Ioo P.t₀ P.t₁ \ (F : Set ℝ), HasDerivAt p
          (-gradient (fun y ↦ standardPontryagin P.φ P.f t y (u_star t) (p t)) (x_star t)) t) ∧
        (∀ t ∈ Icc P.t₀ P.t₁ \ (F : Set ℝ),
          (∀ v ∈ P.U, standardPontryagin P.φ P.f t (x_star t) v (p t) ≤
            standardPontryagin P.φ P.f t (x_star t) (u_star t) (p t)) ∧
          standardPontryagin P.φ P.f t (x_star t) (u_star t) (p t) =
            standardHamiltonian P t (x_star t) (p t))) ∧
      (∀ᵐ t ∂(volume.restrict (Icc P.t₀ P.t₁)),
        (∀ v ∈ P.U, standardPontryagin P.φ P.f t (x_star t) v (p t) ≤
          standardPontryagin P.φ P.f t (x_star t) (u_star t) (p t)) ∧
        standardPontryagin P.φ P.f t (x_star t) (u_star t) (p t) =
          standardHamiltonian P t (x_star t) (p t)) ∧
      (∀ q : ℝ → E, TauCeti.IsPiecewiseC1On q P.t₀ P.t₁ →
        q P.t₁ = -gradient P.S (x_star P.t₁) →
        (∃ F : Finset ℝ, ∀ t ∈ Ioo P.t₀ P.t₁ \ (F : Set ℝ), HasDerivAt q
          (-gradient (fun y ↦ standardPontryagin P.φ P.f t y (u_star t) (q t)) (x_star t)) t) →
        EqOn q p (Icc P.t₀ P.t₁)) :=
  have hadm' := (P.isAdmissible_iff _ _).mp ((P.isStrongLocalMin_iff _ _).mp hmin).1
  pontryagin_maximum_principle_piecewise hmin (hreg.isPiecewiseLipRegular hadm'.1)

/-- Zero-scrap specialization of the Pontryagin Maximum Principle: when `P.S = 0`, the terminal
transversality condition reduces to `p(t₁) = 0`. -/
theorem pontryagin_maximum_principle_zero_scrap {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] [TopologicalSpace X]
    {P : StandardControlProblem E X} {x_star : ℝ → E} {u_star : ℝ → X}
    (hS : P.S = fun _ ↦ 0) (hmin : P.IsStrongLocalMin x_star u_star)
    (hreg : P.IsLipRegular x_star) :
    ∃ p : ℝ → E, TauCeti.IsPiecewiseC1On p P.t₀ P.t₁ ∧ p P.t₁ = 0 ∧
      (∀ t ∈ Icc P.t₀ P.t₁, pwDeriv p P.t₁ t =
        -gradient (fun y ↦ standardPontryagin P.φ P.f t y (u_star t) (p t)) (x_star t)) ∧
      (∀ᵐ t ∂(volume.restrict (Icc P.t₀ P.t₁)), ∀ v ∈ P.U,
        standardPontryagin P.φ P.f t (x_star t) v (p t) ≤
          standardPontryagin P.φ P.f t (x_star t) (u_star t) (p t)) := by
  obtain ⟨p, hp_pc1, hp_end, hp_pw, _, hae, _⟩ := pontryagin_maximum_principle hmin hreg
  have hgrad0 : gradient P.S (x_star P.t₁) = 0 := by
    rw [hS]; exact (hasGradientAt_const (c := (0 : ℝ)) (x := x_star P.t₁)).gradient
  exact ⟨p, hp_pc1, by simpa [hgrad0] using hp_end, hp_pw, hae.mono fun _ h ↦ h.1⟩

/-- Data of a two-player noncooperative finite-horizon differential game with free right
endpoint. -/
structure DifferentialGameProblem (E X₁ X₂ : Type*) where
  /-- Initial time `t₀`. -/ t₀ : ℝ
  /-- Terminal time `t₁`. -/ t₁ : ℝ
  /-- Initial state `x(t₀) = x₀`. -/ x₀ : E
  /-- Control constraint set `U₁` of player 1. -/ U₁ : Set X₁
  /-- Control constraint set `U₂` of player 2. -/ U₂ : Set X₂
  /-- Running cost integrand `f₁(t, x, u₁, u₂)` of player 1. -/ f₁ : ℝ → E → X₁ → X₂ → ℝ
  /-- Running cost integrand `f₂(t, x, u₁, u₂)` of player 2. -/ f₂ : ℝ → E → X₁ → X₂ → ℝ
  /-- Common state dynamics `φ(t, x, u₁, u₂)`. -/ φ : ℝ → E → X₁ → X₂ → E

/-- Player 1's induced optimal control problem against a fixed opponent strategy `u₂_*`. -/
def DifferentialGameProblem.player1Problem {E X₁ X₂ : Type*}
    (G : DifferentialGameProblem E X₁ X₂) (u₂_star : ℝ → X₂) : StandardControlProblem E X₁ :=
  ⟨G.t₀, G.t₁, G.x₀, G.U₁, (fun t x u₁ ↦ G.f₁ t x u₁ (u₂_star t)),
    (fun t x u₁ ↦ G.φ t x u₁ (u₂_star t)), fun _ ↦ 0⟩

/-- Definitional unfolding of `DifferentialGameProblem.player1Problem`. -/
lemma DifferentialGameProblem.player1Problem_def {E X₁ X₂ : Type*}
    (G : DifferentialGameProblem E X₁ X₂) (u₂_star : ℝ → X₂) : G.player1Problem u₂_star =
      ⟨G.t₀, G.t₁, G.x₀, G.U₁, (fun t x u₁ ↦ G.f₁ t x u₁ (u₂_star t)),
        (fun t x u₁ ↦ G.φ t x u₁ (u₂_star t)), fun _ ↦ 0⟩ := by rfl

/-- Player 2's induced optimal control problem against a fixed opponent strategy `u₁_*`. -/
def DifferentialGameProblem.player2Problem {E X₁ X₂ : Type*}
    (G : DifferentialGameProblem E X₁ X₂) (u₁_star : ℝ → X₁) : StandardControlProblem E X₂ :=
  ⟨G.t₀, G.t₁, G.x₀, G.U₂, (fun t x u₂ ↦ G.f₂ t x (u₁_star t) u₂),
    (fun t x u₂ ↦ G.φ t x (u₁_star t) u₂), fun _ ↦ 0⟩

/-- Definitional unfolding of `DifferentialGameProblem.player2Problem`. -/
lemma DifferentialGameProblem.player2Problem_def {E X₁ X₂ : Type*}
    (G : DifferentialGameProblem E X₁ X₂) (u₁_star : ℝ → X₁) : G.player2Problem u₁_star =
      ⟨G.t₀, G.t₁, G.x₀, G.U₂, (fun t x u₂ ↦ G.f₂ t x (u₁_star t) u₂),
        (fun t x u₂ ↦ G.φ t x (u₁_star t) u₂), fun _ ↦ 0⟩ := by rfl

/-- Strong local open-loop Nash equilibrium of a two-player differential game. -/
def DifferentialGameProblem.IsLocalDifferentialGameNash {E X₁ X₂ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X₁] [TopologicalSpace X₂]
    (G : DifferentialGameProblem E X₁ X₂) (x_star : ℝ → E) (u₁_star : ℝ → X₁)
    (u₂_star : ℝ → X₂) : Prop :=
  (G.player1Problem u₂_star).IsStrongLocalMin x_star u₁_star ∧
  (G.player2Problem u₁_star).IsStrongLocalMin x_star u₂_star

/-- Equivalence characterization of `DifferentialGameProblem.IsLocalDifferentialGameNash`. -/
@[simp, grind =] lemma DifferentialGameProblem.isLocalDifferentialGameNash_iff {E X₁ X₂ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X₁] [TopologicalSpace X₂]
    (G : DifferentialGameProblem E X₁ X₂) (x_star : ℝ → E) (u₁_star : ℝ → X₁)
    (u₂_star : ℝ → X₂) : G.IsLocalDifferentialGameNash x_star u₁_star u₂_star ↔
      (G.player1Problem u₂_star).IsStrongLocalMin x_star u₁_star ∧
      (G.player2Problem u₁_star).IsStrongLocalMin x_star u₂_star := by rfl

/-- Global open-loop Nash equilibrium of a two-player differential game. -/
def DifferentialGameProblem.IsDifferentialGameNash {E X₁ X₂ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X₁] [TopologicalSpace X₂]
    (G : DifferentialGameProblem E X₁ X₂) (x_star : ℝ → E) (u₁_star : ℝ → X₁)
    (u₂_star : ℝ → X₂) : Prop :=
  (G.player1Problem u₂_star).IsGlobalMin x_star u₁_star ∧
  (G.player2Problem u₁_star).IsGlobalMin x_star u₂_star

/-- Equivalence characterization of `DifferentialGameProblem.IsDifferentialGameNash`. -/
@[simp, grind =] lemma DifferentialGameProblem.isDifferentialGameNash_iff {E X₁ X₂ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X₁] [TopologicalSpace X₂]
    (G : DifferentialGameProblem E X₁ X₂) (x_star : ℝ → E) (u₁_star : ℝ → X₁)
    (u₂_star : ℝ → X₂) : G.IsDifferentialGameNash x_star u₁_star u₂_star ↔
      (G.player1Problem u₂_star).IsGlobalMin x_star u₁_star ∧
      (G.player2Problem u₁_star).IsGlobalMin x_star u₂_star := by rfl

/-- Every global differential-game Nash equilibrium is a strong local Nash equilibrium. -/
theorem DifferentialGameProblem.IsDifferentialGameNash.isLocalDifferentialGameNash
    {E X₁ X₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X₁]
    [TopologicalSpace X₂] {G : DifferentialGameProblem E X₁ X₂} {x_star : ℝ → E}
    {u₁_star : ℝ → X₁} {u₂_star : ℝ → X₂} (h : G.IsDifferentialGameNash x_star u₁_star u₂_star) :
    G.IsLocalDifferentialGameNash x_star u₁_star u₂_star :=
  ⟨h.1.isStrongLocalMin, h.2.isStrongLocalMin⟩

/-- Joint strip regularity of a two-player differential game around `x_*`. -/
def DifferentialGameProblem.IsGameLipRegular {E X₁ X₂ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X₁] [TopologicalSpace X₂]
    (G : DifferentialGameProblem E X₁ X₂) (x_star : ℝ → E) : Prop :=
  ∃ γ > 0,
    ContinuousOn (fun q : ℝ × E × X₁ × X₂ ↦ G.f₁ q.1 q.2.1 q.2.2.1 q.2.2.2)
      {q | q.1 ∈ Icc G.t₀ G.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
    ContinuousOn (fun q : ℝ × E × X₁ × X₂ ↦ G.f₂ q.1 q.2.1 q.2.2.1 q.2.2.2)
      {q | q.1 ∈ Icc G.t₀ G.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
    ContinuousOn (fun q : ℝ × E × X₁ × X₂ ↦ G.φ q.1 q.2.1 q.2.2.1 q.2.2.2)
      {q | q.1 ∈ Icc G.t₀ G.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
    (∀ t ∈ Icc G.t₀ G.t₁, ∀ x : E, ‖x - x_star t‖ < γ → ∀ u₁ : X₁, ∀ u₂ : X₂,
      DifferentiableAt ℝ (fun z ↦ G.f₁ t z u₁ u₂) x ∧
      DifferentiableAt ℝ (fun z ↦ G.f₂ t z u₁ u₂) x ∧
      DifferentiableAt ℝ (fun z ↦ G.φ t z u₁ u₂) x) ∧
    ContinuousOn (fun q : ℝ × E × X₁ × X₂ ↦ fderiv ℝ (fun z ↦ G.f₁ q.1 z q.2.2.1 q.2.2.2) q.2.1)
      {q | q.1 ∈ Icc G.t₀ G.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
    ContinuousOn (fun q : ℝ × E × X₁ × X₂ ↦ fderiv ℝ (fun z ↦ G.f₂ q.1 z q.2.2.1 q.2.2.2) q.2.1)
      {q | q.1 ∈ Icc G.t₀ G.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
    ContinuousOn (fun q : ℝ × E × X₁ × X₂ ↦ fderiv ℝ (fun z ↦ G.φ q.1 z q.2.2.1 q.2.2.2) q.2.1)
      {q | q.1 ∈ Icc G.t₀ G.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ}

/-- Equivalence characterization of `DifferentialGameProblem.IsGameLipRegular`. -/
@[simp, grind =] lemma DifferentialGameProblem.isGameLipRegular_iff {E X₁ X₂ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X₁] [TopologicalSpace X₂]
    (G : DifferentialGameProblem E X₁ X₂) (x_star : ℝ → E) : G.IsGameLipRegular x_star ↔
      ∃ γ > 0,
        ContinuousOn (fun q : ℝ × E × X₁ × X₂ ↦ G.f₁ q.1 q.2.1 q.2.2.1 q.2.2.2)
          {q | q.1 ∈ Icc G.t₀ G.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
        ContinuousOn (fun q : ℝ × E × X₁ × X₂ ↦ G.f₂ q.1 q.2.1 q.2.2.1 q.2.2.2)
          {q | q.1 ∈ Icc G.t₀ G.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
        ContinuousOn (fun q : ℝ × E × X₁ × X₂ ↦ G.φ q.1 q.2.1 q.2.2.1 q.2.2.2)
          {q | q.1 ∈ Icc G.t₀ G.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
        (∀ t ∈ Icc G.t₀ G.t₁, ∀ x : E, ‖x - x_star t‖ < γ → ∀ u₁ : X₁, ∀ u₂ : X₂,
          DifferentiableAt ℝ (fun z ↦ G.f₁ t z u₁ u₂) x ∧
          DifferentiableAt ℝ (fun z ↦ G.f₂ t z u₁ u₂) x ∧
          DifferentiableAt ℝ (fun z ↦ G.φ t z u₁ u₂) x) ∧
        ContinuousOn (fun q : ℝ × E × X₁ × X₂ ↦
            fderiv ℝ (fun z ↦ G.f₁ q.1 z q.2.2.1 q.2.2.2) q.2.1)
          {q | q.1 ∈ Icc G.t₀ G.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
        ContinuousOn (fun q : ℝ × E × X₁ × X₂ ↦
            fderiv ℝ (fun z ↦ G.f₂ q.1 z q.2.2.1 q.2.2.2) q.2.1)
          {q | q.1 ∈ Icc G.t₀ G.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
        ContinuousOn (fun q : ℝ × E × X₁ × X₂ ↦
            fderiv ℝ (fun z ↦ G.φ q.1 z q.2.2.1 q.2.2.2) q.2.1)
          {q | q.1 ∈ Icc G.t₀ G.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} := by rfl

/-- **Coupled Pontryagin Maximum Principle for two-player differential game Nash equilibria**: if
`(x_*, u₁_*, u₂_*)` is a strong local Nash equilibrium with piecewise-continuous controls (included
in `IsLocalDifferentialGameNash`) and `IsGameLipRegular`, there exist adjoint trajectories
`p₁, p₂ ∈ PC₁([t₀, t₁], E)` with `p₁(t₁) = 0` and `p₂(t₁) = 0` satisfying each player's adjoint ODE
and Pontryagin maximum condition both outside a finite set and almost everywhere on `[t₀, t₁]`. -/
theorem differential_game_nash_pmp {E X₁ X₂ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] [TopologicalSpace X₁] [TopologicalSpace X₂]
    {G : DifferentialGameProblem E X₁ X₂} {x_star : ℝ → E} {u₁_star : ℝ → X₁}
    {u₂_star : ℝ → X₂} (hnash : G.IsLocalDifferentialGameNash x_star u₁_star u₂_star)
    (hreg : G.IsGameLipRegular x_star) :
    ∃ (p₁ p₂ : ℝ → E) (F : Finset ℝ), (F : Set ℝ) ⊆ Icc G.t₀ G.t₁ ∧
      TauCeti.IsPiecewiseC1On p₁ G.t₀ G.t₁ ∧ TauCeti.IsPiecewiseC1On p₂ G.t₀ G.t₁ ∧
      p₁ G.t₁ = 0 ∧ p₂ G.t₁ = 0 ∧
      (∀ t ∈ Icc G.t₀ G.t₁,
        pwDeriv p₁ G.t₁ t = -gradient (fun y ↦ standardPontryagin
          (fun s x u₁ ↦ G.φ s x u₁ (u₂_star s)) (fun s x u₁ ↦ G.f₁ s x u₁ (u₂_star s))
          t y (u₁_star t) (p₁ t)) (x_star t) ∧
        pwDeriv p₂ G.t₁ t = -gradient (fun y ↦ standardPontryagin
          (fun s x u₂ ↦ G.φ s x (u₁_star s) u₂) (fun s x u₂ ↦ G.f₂ s x (u₁_star s) u₂)
          t y (u₂_star t) (p₂ t)) (x_star t)) ∧
      (∀ t ∈ Icc G.t₀ G.t₁ \ (F : Set ℝ),
        (∀ v₁ ∈ G.U₁, standardPontryagin (fun s x u₁ ↦ G.φ s x u₁ (u₂_star s))
          (fun s x u₁ ↦ G.f₁ s x u₁ (u₂_star s)) t (x_star t) v₁ (p₁ t) ≤
          standardPontryagin (fun s x u₁ ↦ G.φ s x u₁ (u₂_star s))
            (fun s x u₁ ↦ G.f₁ s x u₁ (u₂_star s)) t (x_star t) (u₁_star t) (p₁ t)) ∧
        (∀ v₂ ∈ G.U₂, standardPontryagin (fun s x u₂ ↦ G.φ s x (u₁_star s) u₂)
          (fun s x u₂ ↦ G.f₂ s x (u₁_star s) u₂) t (x_star t) v₂ (p₂ t) ≤
          standardPontryagin (fun s x u₂ ↦ G.φ s x (u₁_star s) u₂)
            (fun s x u₂ ↦ G.f₂ s x (u₁_star s) u₂) t (x_star t) (u₂_star t) (p₂ t))) ∧
      (∀ᵐ t ∂(volume.restrict (Icc G.t₀ G.t₁)),
        (∀ v₁ ∈ G.U₁, standardPontryagin (fun s x u₁ ↦ G.φ s x u₁ (u₂_star s))
          (fun s x u₁ ↦ G.f₁ s x u₁ (u₂_star s)) t (x_star t) v₁ (p₁ t) ≤
          standardPontryagin (fun s x u₁ ↦ G.φ s x u₁ (u₂_star s))
            (fun s x u₁ ↦ G.f₁ s x u₁ (u₂_star s)) t (x_star t) (u₁_star t) (p₁ t)) ∧
        (∀ v₂ ∈ G.U₂, standardPontryagin (fun s x u₂ ↦ G.φ s x (u₁_star s) u₂)
          (fun s x u₂ ↦ G.f₂ s x (u₁_star s) u₂) t (x_star t) v₂ (p₂ t) ≤
          standardPontryagin (fun s x u₂ ↦ G.φ s x (u₁_star s) u₂)
            (fun s x u₂ ↦ G.f₂ s x (u₁_star s) u₂) t (x_star t) (u₂_star t) (p₂ t))) := by
  obtain ⟨hmin₁, hmin₂⟩ := (G.isLocalDifferentialGameNash_iff _ _ _).mp hnash
  obtain ⟨γ, hγ, hf₁, hf₂, hφ, hdiff, hfx₁, hfx₂, hφx⟩ := (G.isGameLipRegular_iff _).mp hreg
  have hadm₁ := ((G.player1Problem u₂_star).isAdmissible_iff _ _).mp
    (((G.player1Problem u₂_star).isStrongLocalMin_iff _ _).mp hmin₁).1
  have hadm₂ := ((G.player2Problem u₁_star).isAdmissible_iff _ _).mp
    (((G.player2Problem u₁_star).isStrongLocalMin_iff _ _).mp hmin₂).1
  have ht : G.t₀ < G.t₁ := hadm₁.1
  have hreg₁ : (G.player1Problem u₂_star).IsPiecewiseLipRegular x_star :=
    ((G.player1Problem u₂_star).isPiecewiseLipRegular_iff _).mpr
      ⟨γ, isPiecewiseLipRegular_of_fixed_opponent ht hγ contDiffAt_const hadm₂.2.2.1 hf₁ hφ
        (fun t ht' x hx u₁ u₂ ↦ ⟨(hdiff t ht' x hx u₁ u₂).1, (hdiff t ht' x hx u₁ u₂).2.2⟩)
        hfx₁ hφx⟩
  let swap : ℝ × E × X₂ × X₁ → ℝ × E × X₁ × X₂ := fun q ↦ (q.1, q.2.1, q.2.2.2, q.2.2.1)
  have hswap_c : Continuous swap := continuous_fst.prodMk (continuous_snd.fst.prodMk
    (continuous_snd.snd.snd.prodMk continuous_snd.snd.fst))
  have hswap_m : MapsTo swap {q : ℝ × E × X₂ × X₁ | q.1 ∈ Icc G.t₀ G.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ}
      {q : ℝ × E × X₁ × X₂ | q.1 ∈ Icc G.t₀ G.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} := fun _ hq ↦ hq
  have hreg₂ : (G.player2Problem u₁_star).IsPiecewiseLipRegular x_star :=
    ((G.player2Problem u₁_star).isPiecewiseLipRegular_iff _).mpr
      ⟨γ, isPiecewiseLipRegular_of_fixed_opponent ht hγ contDiffAt_const hadm₁.2.2.1
        (hf₂.comp hswap_c.continuousOn hswap_m) (hφ.comp hswap_c.continuousOn hswap_m)
        (fun t ht' x hx u₂ u₁ ↦ ⟨(hdiff t ht' x hx u₁ u₂).2.1, (hdiff t ht' x hx u₁ u₂).2.2⟩)
        (hfx₂.comp hswap_c.continuousOn hswap_m) (hφx.comp hswap_c.continuousOn hswap_m)⟩
  obtain ⟨p₁, hp₁_pc1, hp₁_end, hp₁_pw, ⟨F₁, hF₁_sub, _, hF₁_max⟩, hae₁, _⟩ :=
    pontryagin_maximum_principle_piecewise hmin₁ hreg₁
  obtain ⟨p₂, hp₂_pc1, hp₂_end, hp₂_pw, ⟨F₂, hF₂_sub, _, hF₂_max⟩, hae₂, _⟩ :=
    pontryagin_maximum_principle_piecewise hmin₂ hreg₂
  have hg0 : gradient (fun _ : E ↦ (0 : ℝ)) (x_star G.t₁) = 0 :=
    (hasGradientAt_const (c := (0 : ℝ)) (x := x_star G.t₁)).gradient
  refine ⟨p₁, p₂, F₁ ∪ F₂, fun r hr ↦ (Finset.mem_union.mp hr).elim (hF₁_sub ·) (hF₂_sub ·),
    hp₁_pc1, hp₂_pc1, by simpa [DifferentialGameProblem.player1Problem_def, hg0] using hp₁_end,
    by simpa [DifferentialGameProblem.player2Problem_def, hg0] using hp₂_end,
    fun t ht_m ↦ ⟨hp₁_pw t ht_m, hp₂_pw t ht_m⟩,
    fun t ht_m ↦ ⟨(hF₁_max t ⟨ht_m.1, fun h ↦ ht_m.2 (Finset.mem_coe.mpr
      (Finset.mem_union_left _ h))⟩).1,
      (hF₂_max t ⟨ht_m.1, fun h ↦ ht_m.2 (Finset.mem_coe.mpr (Finset.mem_union_right _ h))⟩).1⟩,
    by filter_upwards [hae₁, hae₂] with t h₁ h₂; exact ⟨h₁.1, h₂.1⟩⟩

end PontryaginAndGames

end Papers.arxiv_2503_07134

